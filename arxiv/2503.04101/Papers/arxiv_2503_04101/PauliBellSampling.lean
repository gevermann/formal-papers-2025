module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.PauliAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `8n`-Gate `6n`-Qubit Bell Difference Sampling Quantum Circuit

This module constructs the explicit unitary `6n`-qubit Bell difference sampling circuit
`bellDiffCircuit n : Circuit (n * 6)` (`8 * n` gates, all `arity ≤ 3`, zero ancillas) and proves
its exact acceptance probability `measureProb_bellDiffCircuit` (`main.tex:190-196`):
`measureProb ((bellDiffCircuit n).eval (tensorPower ψ 6)) (bellDiffAcceptSet n) =
  1 / 2 + 1 / 2 * pauliBias ψ`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

/-! ### Explicit `8n`-Gate `6n`-Qubit Bell Difference Sampling Quantum Circuit -/

/-- Single-qubit diagonalizing unitary `pauliDiagSingle z x`:
maps `W_{z,x}` to `Z` when `z || x`, and `I` when `z = x = false`. -/
noncomputable def pauliDiagSingle (z x : Bool) : Gate 1 :=
  match z, x with
  | false, false => 1
  | true, false => 1
  | false, true => gateH
  | true, true => gateH * gateS⁻¹

private noncomputable abbrev pdsMat (z x : Bool) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (pauliDiagSingle z x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)

/-- 3-qubit controlled Pauli-diagonalization gate on `(z, x, target)`: applies `pauliDiagSingle z x`
to qubit `2` controlled by classical/quantum bits `(0, 1)`. -/
noncomputable def pauliDiagGateMat : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  fun u y ↦
    if u 0 = y 0 ∧ u 1 = y 1 then
      pdsMat (u 0) (u 1) (fun _ ↦ u 2) (fun _ ↦ y 2)
    else 0

theorem pauliDiagGateMat_mem_unitaryGroup :
    pauliDiagGateMat ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum3 (f : (Fin 3 → Bool) → ℂ) :
      ∑ w : Fin 3 → Bool, f w =
        ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
    let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
        invFun := fun x ↦ (x 0, x 1, x 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]
  rw [hsum3]
  by_cases h01 : u 0 = v 0 ∧ u 1 = v 1
  · rcases h01 with ⟨h0, h1⟩
    have hterm (a b c : Bool) :
        pauliDiagGateMat u ![a, b, c] * (star pauliDiagGateMat) ![a, b, c] v =
          if a = u 0 ∧ b = u 1 then
            pdsMat (u 0) (u 1) (fun _ ↦ u 2) (fun _ ↦ c) *
              (star (pdsMat (u 0) (u 1))) (fun _ ↦ c) (fun _ ↦ v 2)
          else 0 := by
      simp only [pauliDiagGateMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases hab : a = u 0 ∧ b = u 1
      · rcases hab with ⟨rfl, rfl⟩
        simp [h0, h1]
      · have hne : ¬ (u 0 = a ∧ u 1 = b) := fun ⟨p, q⟩ ↦ hab ⟨p.symm, q.symm⟩
        simp [hab, hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (u 0), Finset.sum_eq_single (u 1)]
    · simp only [and_self, ↓reduceIte]
      have hU := (Matrix.mem_unitaryGroup_iff.mp (pauliDiagSingle (u 0) (u 1)).2)
      have hU_entry := congrFun (congrFun hU (fun _ ↦ u 2)) (fun _ ↦ v 2)
      rw [Matrix.mul_apply, Matrix.one_apply] at hU_entry
      let e1 : Bool ≃ (Fin 1 → Bool) :=
        ⟨fun c _ ↦ c, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
      rw [← e1.sum_comp] at hU_entry
      have hcond : ((fun _ : Fin 1 ↦ u 2) = fun _ ↦ v 2) ↔ u = v := by
        constructor
        · intro h; funext i; fin_cases i
          · exact h0
          · exact h1
          · exact congrFun h 0
        · intro h; subst h; rfl
      simpa [e1, hcond, pdsMat] using hU_entry
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have huv : u ≠ v := fun h ↦ h01 (by subst h; exact ⟨rfl, rfl⟩)
    rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [pauliDiagGateMat, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : u 0 = a ∧ u 1 = b
    · by_cases h2 : v 0 = a ∧ v 1 = b
      · exfalso; exact h01 ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      · simp [h1, h2]
    · simp [h1]

/-- The 3-qubit controlled Pauli-diagonalization gate in `Gate 3`. -/
noncomputable def pauliDiagGate : Gate 3 :=
  ⟨pauliDiagGateMat, pauliDiagGateMat_mem_unitaryGroup⟩

theorem pauliDiagSingle_diag_expect {z x : Bool} :
    ∀ u y : Bool,
      ((star (pauliDiagSingle z x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) *
        Matrix.diagonal (fun b : Fin 1 → Bool ↦ if (z || x) && b 0 then (-1 : ℂ) else 1) *
        (pauliDiagSingle z x : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) (fun _ ↦ u) (fun _ ↦ y) =
        if u = (y ^^ x) then pauliBitPhase z x y else 0 := by
  have hsum1 (f : (Fin 1 → Bool) → ℂ) :
      ∑ b : Fin 1 → Bool, f b = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    let e : Bool ≃ (Fin 1 → Bool) :=
      ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
    rw [← e.sum_comp, Fintype.sum_bool, add_comm]; rfl
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsq2' : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq2]
  have htf : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
    have := congrFun h 0; simp at this
  have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := htf.symm
  have hone (p q : Bool) :
      ((1 : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ p) (fun _ ↦ q) =
        if p = q then 1 else 0 := by
    change (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ p) (fun _ ↦ q) = _
    rw [Matrix.one_apply]
    have hiff : ((fun _ : Fin 1 ↦ p) = fun _ ↦ q) ↔ p = q :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ by subst h; rfl⟩
    simp [hiff]
  intro u y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, hsum1]
  cases z <;> cases x
  · -- (false, false): I
    cases u <;> cases y <;> simp [pauliDiagSingle, hone, pauliBitPhase_eq, htf, hft]
  · -- (false, true): H
    cases u <;> cases y <;>
      simp only [pauliDiagSingle, pauliBitPhase_eq, gateH_apply, htf, hft,
        RCLike.star_def, Complex.ofReal_inv, Complex.conj_ofReal, star_inv₀, map_neg, map_inv₀,
        Bool.or_true, Bool.and_false, Bool.and_true, Bool.and_self, Bool.false_eq_true,
        Bool.true_eq_false, Bool.bne_true, Bool.not_false, bne_self_eq_false, ↓reduceIte,
        one_mul, mul_one, mul_neg, mul_zero, neg_mul, neg_neg, add_zero, zero_add] <;>
      ring_nf <;>
      rw [hsq2'] <;>
      ring
  · -- (true, false): I
    cases u <;> cases y <;> simp [pauliDiagSingle, hone, pauliBitPhase_eq, htf, hft]
  · -- (true, true): H * S⁻¹
    have hHS (a b : Bool) :
        ((gateH * gateS⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ a) (fun _ ↦ b) =
          (if a && b then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if b then -Complex.I else 1) := by
      rw [Submonoid.coe_mul, Matrix.mul_apply, hsum1]
      have hSi (p q : Bool) :
          ((gateS⁻¹ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ p) (fun _ ↦ q) =
            if p = q then (if p then -Complex.I else 1) else 0 := by
        change (star (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) (fun _ ↦ p) (fun _ ↦ q) = _
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateS_apply]
        cases p <;> cases q <;> simp
      cases a <;> cases b <;> simp [hSi, gateH_apply]
    simp only [pauliDiagSingle, hHS]
    cases u <;> cases y <;>
      simp only [pauliBitPhase_eq, htf, hft,
        RCLike.star_def, Complex.ofReal_inv, Complex.conj_ofReal, Complex.conj_I,
        star_inv₀, star_neg, star_mul',
        Bool.or_self, Bool.and_false, Bool.and_true, Bool.and_self, Bool.false_eq_true,
        Bool.true_eq_false, Bool.bne_true, Bool.not_false, bne_self_eq_false, ↓reduceIte,
        one_mul, mul_one, mul_neg, mul_zero, neg_mul, neg_neg, add_zero, zero_add] <;>
      ring_nf <;>
      rw [hsq2'] <;>
      ring

/-- Extract register `r : Fin 6` (`n` bits) from a `6n`-bit string `w : Fin (n * 6) → Bool`. -/
def reg6 {n : ℕ} (w : Fin (n * 6) → Bool) (r : Fin 6) : Fin n → Bool :=
  fun i ↦ w (finProdFinEquiv (i, r))

/-- Replace register `r : Fin 6` of `w : Fin (n * 6) → Bool` by `u : Fin n → Bool`. -/
def updateReg6 {n : ℕ} (w : Fin (n * 6) → Bool) (r : Fin 6) (u : Fin n → Bool) :
    Fin (n * 6) → Bool :=
  fun idx ↦ if (finProdFinEquiv.symm idx).2 = r then u (finProdFinEquiv.symm idx).1 else w idx

theorem reg6_updateReg6_self {n : ℕ} (w : Fin (n * 6) → Bool) (r : Fin 6) (u : Fin n → Bool) :
    reg6 (updateReg6 w r u) r = u := by
  funext i; simp [reg6, updateReg6]

theorem reg6_updateReg6_ne {n : ℕ} (w : Fin (n * 6) → Bool) {r r' : Fin 6} (h : r' ≠ r)
    (u : Fin n → Bool) :
    reg6 (updateReg6 w r u) r' = reg6 w r' := by
  funext i; simp [reg6, updateReg6, h]

theorem updateReg6_updateReg6_self {n : ℕ} (w : Fin (n * 6) → Bool) (r : Fin 6)
    (u₁ u₂ : Fin n → Bool) :
    updateReg6 (updateReg6 w r u₁) r u₂ = updateReg6 w r u₂ := by
  funext idx
  dsimp only [updateReg6]
  split_ifs <;> rfl

/-- Single-register qubit embedding `(i, r) : Fin 1 ↪ Fin (n * 6)`. -/
def emb6_1 {n : ℕ} (i : Fin n) (r : Fin 6) : Fin 1 ↪ Fin (n * 6) :=
  ⟨fun _ ↦ finProdFinEquiv (i, r), fun a b _ ↦ Subsingleton.elim a b⟩

/-- Two-register qubit embedding `((i, r₀), (i, r₁)) : Fin 2 ↪ Fin (n * 6)`. -/
def emb6_2 {n : ℕ} (i : Fin n) (r₀ r₁ : Fin 6) (h : r₀ ≠ r₁) : Fin 2 ↪ Fin (n * 6) :=
  { toFun := ![finProdFinEquiv (i, r₀), finProdFinEquiv (i, r₁)]
    inj' := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      · exfalso; exact h (congrArg Prod.snd (finProdFinEquiv.injective hab))
      · exfalso; exact h (congrArg Prod.snd (finProdFinEquiv.injective hab)).symm }

/-- Three-register qubit embedding `((i, rz), (i, rx), (i, rt)) : Fin 3 ↪ Fin (n * 6)`. -/
def emb6_3 {n : ℕ} (i : Fin n) (rz rx rt : Fin 6) (h1 : rz ≠ rx) (h2 : rz ≠ rt) (h3 : rx ≠ rt) :
    Fin 3 ↪ Fin (n * 6) :=
  { toFun := ![finProdFinEquiv (i, rz), finProdFinEquiv (i, rx), finProdFinEquiv (i, rt)]
    inj' := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> try rfl
      · exfalso; exact h1 (congrArg Prod.snd (finProdFinEquiv.injective hab))
      · exfalso; exact h2 (congrArg Prod.snd (finProdFinEquiv.injective hab))
      · exfalso; exact h1 (congrArg Prod.snd (finProdFinEquiv.injective hab)).symm
      · exfalso; exact h3 (congrArg Prod.snd (finProdFinEquiv.injective hab))
      · exfalso; exact h2 (congrArg Prod.snd (finProdFinEquiv.injective hab)).symm
      · exfalso; exact h3 (congrArg Prod.snd (finProdFinEquiv.injective hab)).symm }

/-- Layer of `n` transversal `CNOT` gates from register `r₀` to register `r₁`. -/
noncomputable def cnotLayer (n : ℕ) (r₀ r₁ : Fin 6) (h : r₀ ≠ r₁) : Circuit (n * 6) :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 2 gateCX (emb6_2 i r₀ r₁ h)

/-- Layer of `n` transversal `H` gates on register `r₀`. -/
noncomputable def hadamardLayer (n : ℕ) (r₀ : Fin 6) : Circuit (n * 6) :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 1 gateH (emb6_1 i r₀)

/-- Layer of `n` transversal 3-qubit `pauliDiagGate` gates controlled by `(rz, rx)`
acting on `rt`. -/
noncomputable def pauliDiagLayer (n : ℕ) (rz rx rt : Fin 6) (h1 : rz ≠ rx) (h2 : rz ≠ rt)
    (h3 : rx ≠ rt) : Circuit (n * 6) :=
  (List.finRange n).map fun i ↦ PlacedGate.mk 3 pauliDiagGate (emb6_3 i rz rx rt h1 h2 h3)

/-- The explicit `8n`-gate `6n`-qubit Bell difference sampling distinguisher circuit
(`arity ≤ 3`, zero ancillas, `main.tex:190-196`). -/
noncomputable def bellDiffCircuit (n : ℕ) : Circuit (n * 6) :=
  cnotLayer n 0 1 (by decide) ++
  hadamardLayer n 0 ++
  cnotLayer n 2 3 (by decide) ++
  hadamardLayer n 2 ++
  cnotLayer n 0 2 (by decide) ++
  cnotLayer n 1 3 (by decide) ++
  pauliDiagLayer n 2 3 4 (by decide) (by decide) (by decide) ++
  pauliDiagLayer n 2 3 5 (by decide) (by decide) (by decide)

theorem bellDiffCircuit_length (n : ℕ) : (bellDiffCircuit n).length = 8 * n := by
  simp only [bellDiffCircuit, cnotLayer, hadamardLayer, pauliDiagLayer, List.length_append,
    List.length_map, List.length_finRange]
  ring

theorem bellDiffCircuit_arity_le (n : ℕ) : ∀ g ∈ bellDiffCircuit n, g.arity ≤ 3 := by
  intro g hg
  simp only [bellDiffCircuit, cnotLayer, hadamardLayer, pauliDiagLayer, List.mem_append,
    List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> norm_num

/-- Parity sign `∏ i, (-1)^{(z_i ∨ x_i) ∧ y_i} ∈ {1, -1}`. -/
def maskSign {n : ℕ} (z x y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if (z i || x i) && y i then -1 else 1

/-- Computational-basis acceptance event of `bellDiffCircuit n`: the Pauli measurement parities on
copies 4 and 5 agree. -/
noncomputable def bellDiffAcceptSet (n : ℕ) : Finset (Fin (n * 6) → Bool) :=
  Finset.univ.filter fun w ↦
    maskSign (reg6 w 2) (reg6 w 3) (reg6 w 4) = maskSign (reg6 w 2) (reg6 w 3) (reg6 w 5)

private theorem cnotLayer_eval {n : ℕ} (r₀ r₁ : Fin 6) (h : r₀ ≠ r₁) (Φ : Qubits (n * 6))
    (w : Fin (n * 6) → Bool) :
    ((cnotLayer n r₀ r₁ h).eval Φ).ofLp w =
      Φ.ofLp (updateReg6 w r₁ (fun i ↦ reg6 w r₁ i ^^ reg6 w r₀ i)) := by
  suffices hL : ∀ (L : List (Fin n)), L.Nodup → ∀ (Ψ : Qubits (n * 6)) (w : Fin (n * 6) → Bool),
      (Circuit.eval (L.map fun i ↦ PlacedGate.mk 2 gateCX (emb6_2 i r₀ r₁ h)) Ψ).ofLp w =
        Ψ.ofLp (fun idx ↦
          if (finProdFinEquiv.symm idx).2 = r₁ ∧ (finProdFinEquiv.symm idx).1 ∈ L then
            w idx ^^ w (finProdFinEquiv ((finProdFinEquiv.symm idx).1, r₀))
          else w idx) by
    have h1 := hL (List.finRange n) (List.nodup_finRange n) Φ w
    rw [cnotLayer, h1]
    refine congrArg Φ.ofLp (funext fun idx ↦ ?_)
    dsimp only [updateReg6, reg6]
    by_cases h2 : (finProdFinEquiv.symm idx).2 = r₁
    · have heq : finProdFinEquiv ((finProdFinEquiv.symm idx).1, r₁) = idx := by
        rw [← h2, Equiv.apply_symm_apply]
      have hmem : (finProdFinEquiv.symm idx).2 = r₁ ∧
          (finProdFinEquiv.symm idx).1 ∈ List.finRange n :=
        ⟨h2, List.mem_finRange _⟩
      rw [ite_eq_left hmem, ite_eq_left h2, heq]
    · have hnot : ¬ ((finProdFinEquiv.symm idx).2 = r₁ ∧
          (finProdFinEquiv.symm idx).1 ∈ List.finRange n) := fun h' ↦ h2 h'.1
      rw [ite_eq_right hnot, ite_eq_right h2]
  intro L hnd
  induction L with
  | nil => intro Ψ w; simp [Circuit.eval_nil]
  | cons i t ih =>
    rw [List.nodup_cons] at hnd
    intro Ψ w
    rw [List.map_cons, Circuit.eval_cons, ih hnd.2]
    change (unitaryEquiv (place (emb6_2 i r₀ r₁ h) gateCX) Ψ).ofLp _ = _
    rw [unitaryEquiv_place_gateCX]
    refine congrArg Ψ.ofLp (funext fun idx ↦ ?_)
    have he1 : emb6_2 i r₀ r₁ h 1 = finProdFinEquiv (i, r₁) := rfl
    have he0 : emb6_2 i r₀ r₁ h 0 = finProdFinEquiv (i, r₀) := rfl
    rw [he1, he0]
    by_cases hidx : idx = finProdFinEquiv (i, r₁)
    · subst hidx
      simp [Function.update_self, hnd.1, h]
    · rw [Function.update_of_ne hidx]
      have hne_pair : ¬ ((finProdFinEquiv.symm idx).2 = r₁ ∧ (finProdFinEquiv.symm idx).1 = i) := by
        rintro ⟨h2, h1⟩
        apply hidx
        have hpair : finProdFinEquiv.symm idx = (i, r₁) := Prod.ext h1 h2
        rw [← hpair, Equiv.apply_symm_apply]
      by_cases hmem : (finProdFinEquiv.symm idx).2 = r₁ ∧ (finProdFinEquiv.symm idx).1 ∈ t
      · have hinc : (finProdFinEquiv.symm idx).2 = r₁ ∧ (finProdFinEquiv.symm idx).1 ∈ i :: t :=
          ⟨hmem.1, List.mem_cons_of_mem i hmem.2⟩
        rw [ite_eq_left hmem, ite_eq_left hinc]
      · have hnot :
            ¬ ((finProdFinEquiv.symm idx).2 = r₁ ∧ (finProdFinEquiv.symm idx).1 ∈ i :: t) := by
          rintro ⟨h2, h1⟩
          rcases List.mem_cons.mp h1 with rfl | ht
          · exact hne_pair ⟨h2, rfl⟩
          · exact hmem ⟨h2, ht⟩
        rw [ite_eq_right hmem, ite_eq_right hnot]

private theorem hadamardLayer_eval {n : ℕ} (r₀ : Fin 6) (Φ : Qubits (n * 6))
    (w : Fin (n * 6) → Bool) :
    ((hadamardLayer n r₀).eval Φ).ofLp w =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ u : Fin n → Bool,
          (∏ i : Fin n, if reg6 w r₀ i && u i then (-1 : ℂ) else 1) *
            Φ.ofLp (updateReg6 w r₀ u) := by
  suffices hL : ∀ (L : List (Fin n)), L.Nodup → ∀ (Ψ : Qubits (n * 6)) (w : Fin (n * 6) → Bool),
      (Circuit.eval (L.map fun i ↦ PlacedGate.mk 1 gateH (emb6_1 i r₀)) Ψ).ofLp w =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length *
          ∑ u : { i : Fin n // i ∈ L } → Bool,
            (∏ i : { i : Fin n // i ∈ L }, if reg6 w r₀ i.1 && u i then (-1 : ℂ) else 1) *
              Ψ.ofLp (fun idx ↦
                if hmem : (finProdFinEquiv.symm idx).2 = r₀ ∧ (finProdFinEquiv.symm idx).1 ∈ L then
                  u ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩
                else w idx) by
    have h1 := hL (List.finRange n) (List.nodup_finRange n) Φ w
    rw [hadamardLayer, h1, List.length_finRange]
    congr 1
    let e : (Fin n → Bool) ≃ ({ i : Fin n // i ∈ List.finRange n } → Bool) :=
      { toFun := fun u i ↦ u i.1
        invFun := fun v i ↦ v ⟨i, List.mem_finRange i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    · let eI : Fin n ≃ { i : Fin n // i ∈ List.finRange n } :=
        ⟨fun i ↦ ⟨i, List.mem_finRange i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eI.prod_comp]; rfl
    · refine congrArg Φ.ofLp (funext fun idx ↦ ?_)
      simp [e, updateReg6, List.mem_finRange]
  intro L hnd
  induction L with
  | nil =>
    intro Ψ w
    have : Unique ({ i : Fin n // i ∈ ([] : List (Fin n)) } → Bool) :=
      { default := fun x ↦ False.elim (by simpa using x.2)
        uniq := fun f ↦ funext fun x ↦ False.elim (by simpa using x.2) }
    rw [Fintype.sum_unique]
    simp only [List.map_nil, Circuit.eval_nil, List.length_nil, pow_zero, one_mul, List.not_mem_nil,
      and_false, ↓reduceDIte]
    rw [Finset.prod_eq_one (fun x _ ↦ False.elim (by simpa using x.2)), one_mul]
  | cons i t ih =>
    rw [List.nodup_cons] at hnd
    intro Ψ w
    rw [List.map_cons, Circuit.eval_cons, ih hnd.2]
    let eSplit :
        (Bool × ({ j : Fin n // j ∈ t } → Bool)) ≃ ({ j : Fin n // j ∈ i :: t } → Bool) :=
      { toFun := fun p j ↦
          if hj : j.1 = i then p.1 else p.2 ⟨j.1, (List.mem_cons.mp j.2).resolve_left hj⟩
        invFun := fun f ↦ (f ⟨i, List.mem_cons_self⟩, fun j ↦ f ⟨j.1, List.mem_cons_of_mem i j.2⟩)
        left_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          have hji : j ≠ i := fun h ↦ hnd.1 (h ▸ hj)
          simp [hji])
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji] }
    rw [← eSplit.sum_comp, Fintype.sum_prod_type, List.length_cons, pow_succ]
    rw [Finset.sum_comm]
    have hstep (g : { j : Fin n // j ∈ t } → Bool) :
        (unitaryEquiv (place (emb6_1 i r₀) gateH) Ψ).ofLp
            (fun idx ↦
              if hmem : (finProdFinEquiv.symm idx).2 = r₀ ∧ (finProdFinEquiv.symm idx).1 ∈ t then
                g ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ∑ b : Bool,
              (if reg6 w r₀ i && b then (-1 : ℂ) else 1) *
                Ψ.ofLp (fun idx ↦
                  if hmem : (finProdFinEquiv.symm idx).2 = r₀ ∧
                      (finProdFinEquiv.symm idx).1 ∈ i :: t then
                    eSplit (b, g) ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx) := by
      rw [unitaryEquiv_place_gateH]
      have he0 : emb6_1 i r₀ 0 = finProdFinEquiv (i, r₀) := rfl
      rw [he0, Fintype.sum_bool, add_comm]
      have hwi :
          (if hmem : (finProdFinEquiv.symm (finProdFinEquiv (i, r₀))).2 = r₀ ∧
              (finProdFinEquiv.symm (finProdFinEquiv (i, r₀))).1 ∈ t then
            g ⟨(finProdFinEquiv.symm (finProdFinEquiv (i, r₀))).1, hmem.2⟩
          else w (finProdFinEquiv (i, r₀))) = reg6 w r₀ i := by
        simp [hnd.1, reg6]
      rw [hwi]
      congr 1
      have hbranch (b : Bool) :
          Function.update
              (fun idx ↦
                if hmem : (finProdFinEquiv.symm idx).2 = r₀ ∧
                    (finProdFinEquiv.symm idx).1 ∈ t then
                  g ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx)
              (finProdFinEquiv (i, r₀)) b =
            fun idx ↦
              if hmem : (finProdFinEquiv.symm idx).2 = r₀ ∧
                  (finProdFinEquiv.symm idx).1 ∈ i :: t then
                eSplit (b, g) ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx := by
        funext idx
        by_cases hidx : idx = finProdFinEquiv (i, r₀)
        · subst hidx; simp [eSplit]
        · rw [Function.update_of_ne hidx]
          have hne : ¬ ((finProdFinEquiv.symm idx).2 = r₀ ∧ (finProdFinEquiv.symm idx).1 = i) := by
            rintro ⟨h2, h1⟩; apply hidx
            have hp : finProdFinEquiv.symm idx = (i, r₀) := Prod.ext h1 h2
            rw [← hp, Equiv.apply_symm_apply]
          by_cases ht : (finProdFinEquiv.symm idx).2 = r₀ ∧ (finProdFinEquiv.symm idx).1 ∈ t
          · have hni : (finProdFinEquiv.symm idx).1 ≠ i := fun h ↦ hne ⟨ht.1, h⟩
            have hc : (finProdFinEquiv.symm idx).2 = r₀ ∧ (finProdFinEquiv.symm idx).1 ∈ i :: t :=
              ⟨ht.1, List.mem_cons_of_mem i ht.2⟩
            rw [dite_eq_left ht, dite_eq_left hc]
            simp only [eSplit, Equiv.coe_fn_mk, dite_eq_right hni]
          · have hnc :
                ¬ ((finProdFinEquiv.symm idx).2 = r₀ ∧
                  (finProdFinEquiv.symm idx).1 ∈ i :: t) := by
              rintro ⟨h2, h1⟩
              rcases List.mem_cons.mp h1 with hEq | hmem
              · exact hne ⟨h2, hEq⟩
              · exact ht ⟨h2, hmem⟩
            rw [dite_eq_right ht, dite_eq_right hnc]
      rw [hbranch false, hbranch true]
      simp [Bool.and_false, Bool.and_true]
    have hprod_split (b : Bool) (g : { j : Fin n // j ∈ t } → Bool) :
        (∏ j : { j : Fin n // j ∈ i :: t },
            if reg6 w r₀ j.1 && eSplit (b, g) j then (-1 : ℂ) else 1) =
          (if reg6 w r₀ i && b then (-1 : ℂ) else 1) *
            ∏ j : { j : Fin n // j ∈ t }, if reg6 w r₀ j.1 && g j then (-1 : ℂ) else 1 := by
      let eI : Option { j : Fin n // j ∈ t } ≃ { j : Fin n // j ∈ i :: t } :=
        { toFun := Option.elim' ⟨i, List.mem_cons_self⟩ fun j ↦ ⟨j.1, List.mem_cons_of_mem i j.2⟩
          invFun := fun j ↦
            if hj : j.1 = i then none else some ⟨j.1, (List.mem_cons.mp j.2).resolve_left hj⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some j =>
              have hji : j.1 ≠ i := fun h ↦ hnd.1 (h ▸ j.2)
              simp [hji]
          right_inv := fun j ↦ by
            by_cases hj : j.1 = i
            · ext; simp [hj]
            · ext; simp [hj] }
      rw [← eI.prod_comp, Fintype.prod_option]
      congr 1
      · simp [eI, eSplit]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hji : j.1 ≠ i := fun h ↦ hnd.1 (h ▸ j.2)
        simp [eI, eSplit, hji]
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t.length *
            ∑ g : { j : Fin n // j ∈ t } → Bool,
              (∏ j, if reg6 w r₀ j.1 && g j then (-1 : ℂ) else 1) *
                ((PlacedGate.mk 1 gateH (emb6_1 i r₀)).eval Ψ).ofLp _
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t.length *
            ∑ g : { j : Fin n // j ∈ t } → Bool,
              (∏ j, if reg6 w r₀ j.1 && g j then (-1 : ℂ) else 1) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  ∑ b : Bool, (if reg6 w r₀ i && b then (-1 : ℂ) else 1) * Ψ.ofLp _) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          congr 1
          exact hstep g
      _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t.length * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ∑ g, ∑ b,
              (∏ j, if reg6 w r₀ j.1 && eSplit (b, g) j then (-1 : ℂ) else 1) * Ψ.ofLp _ := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hprod_split b g]
          ring

private theorem unitaryEquiv_place_pauliDiagGate {n : ℕ} (A : Fin 3 ↪ Fin n) (Ψ : Qubits n)
    (w : Fin n → Bool) :
    (unitaryEquiv (place A pauliDiagGate) Ψ).ofLp w =
      ∑ b : Bool,
        (pauliDiagSingle (w (A 0)) (w (A 1)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ w (A 2)) (fun _ ↦ b) * Ψ.ofLp (Function.update w (A 2) b) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hA02 : A 0 ≠ A 2 := fun h ↦ by have := A.injective h; simp at this
  have hA12 : A 1 ≠ A 2 := fun h ↦ by have := A.injective h; simp at this
  have hsum :
      ∑ x : Fin n → Bool, (place A pauliDiagGate : Matrix _ _ ℂ) w x * Ψ.ofLp x =
        ∑ x ∈ ({Function.update w (A 2) false,
            Function.update w (A 2) true} : Finset (Fin n → Bool)),
          (place A pauliDiagGate : Matrix _ _ ℂ) w x * Ψ.ofLp x := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
    rw [place_apply]
    split_ifs with hrest
    · change pauliDiagGateMat (w ∘ A) (x ∘ A) * Ψ.ofLp x = 0
      dsimp only [pauliDiagGateMat]
      split_ifs with h01
      · exfalso
        have hx_eq : x = Function.update w (A 2) (x (A 2)) := by
          funext j
          by_cases hj2 : j = A 2
          · subst hj2; simp
          · rw [Function.update_of_ne hj2]
            by_cases hj : ∃ k : Fin 3, A k = j
            · rcases hj with ⟨k, rfl⟩
              fin_cases k
              · exact h01.1.symm
              · exact h01.2.symm
              · exact absurd rfl hj2
            · exact (hrest j hj).symm
        cases hb : x (A 2)
        · rw [hb] at hx_eq; exact hx (by rw [hx_eq]; simp)
        · rw [hb] at hx_eq; exact hx (by rw [hx_eq]; simp)
      · simp
    · simp
  rw [hsum]
  have hne_upd : Function.update w (A 2) false ≠ Function.update w (A 2) true := fun h ↦ by
    have := congrFun h (A 2); simp at this
  rw [Finset.sum_pair hne_upd, Fintype.sum_bool, add_comm]
  have hterm (b : Bool) :
      (place A pauliDiagGate : Matrix _ _ ℂ) w (Function.update w (A 2) b) =
        pdsMat (w (A 0)) (w (A 1)) (fun _ ↦ w (A 2)) (fun _ ↦ b) := by
    rw [place_apply]
    have hrest : ∀ j, (¬ ∃ k, A k = j) → w j = Function.update w (A 2) b j := fun j hj ↦ by
      have hj2 : j ≠ A 2 := fun h ↦ hj ⟨2, h.symm⟩
      rw [Function.update_of_ne hj2]
    rw [ite_eq_left hrest]
    change pauliDiagGateMat (w ∘ A) (Function.update w (A 2) b ∘ A) = _
    simp only [pauliDiagGateMat, Function.comp_apply, Function.update_of_ne hA02,
      Function.update_of_ne hA12, Function.update_self, and_self, ↓reduceIte]
  rw [hterm false, hterm true]

private theorem pauliDiagLayer_eval {n : ℕ} (rz rx rt : Fin 6) (h1 : rz ≠ rx) (h2 : rz ≠ rt)
    (h3 : rx ≠ rt) (Φ : Qubits (n * 6)) (w : Fin (n * 6) → Bool) :
    ((pauliDiagLayer n rz rx rt h1 h2 h3).eval Φ).ofLp w =
      ∑ u : Fin n → Bool,
        (∏ i : Fin n,
          pdsMat (reg6 w rz i) (reg6 w rx i) (fun _ ↦ reg6 w rt i) (fun _ ↦ u i)) *
          Φ.ofLp (updateReg6 w rt u) := by
  suffices hL : ∀ (L : List (Fin n)), L.Nodup → ∀ (Ψ : Qubits (n * 6)) (w : Fin (n * 6) → Bool),
      (Circuit.eval (L.map fun i ↦ PlacedGate.mk 3 pauliDiagGate (emb6_3 i rz rx rt h1 h2 h3))
          Ψ).ofLp w =
        ∑ u : { i : Fin n // i ∈ L } → Bool,
          (∏ i : { i : Fin n // i ∈ L },
            pdsMat (reg6 w rz i.1) (reg6 w rx i.1) (fun _ ↦ reg6 w rt i.1) (fun _ ↦ u i)) *
            Ψ.ofLp (fun idx ↦
              if hmem : (finProdFinEquiv.symm idx).2 = rt ∧ (finProdFinEquiv.symm idx).1 ∈ L then
                u ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩
              else w idx) by
    have h1' := hL (List.finRange n) (List.nodup_finRange n) Φ w
    rw [pauliDiagLayer, h1']
    let e : (Fin n → Bool) ≃ ({ i : Fin n // i ∈ List.finRange n } → Bool) :=
      ⟨fun u i ↦ u i.1, fun v i ↦ v ⟨i, List.mem_finRange i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    · let eI : Fin n ≃ { i : Fin n // i ∈ List.finRange n } :=
        ⟨fun i ↦ ⟨i, List.mem_finRange i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← eI.prod_comp]; rfl
    · refine congrArg Φ.ofLp (funext fun idx ↦ ?_)
      simp [e, updateReg6, List.mem_finRange]
  intro L hnd
  induction L with
  | nil =>
    intro Ψ w
    have : Unique ({ i : Fin n // i ∈ ([] : List (Fin n)) } → Bool) :=
      { default := fun x ↦ False.elim (by simpa using x.2)
        uniq := fun f ↦ funext fun x ↦ False.elim (by simpa using x.2) }
    rw [Fintype.sum_unique]
    simp only [List.map_nil, Circuit.eval_nil, List.not_mem_nil, and_false, ↓reduceDIte]
    rw [Finset.prod_eq_one (fun x _ ↦ False.elim (by simpa using x.2)), one_mul]
  | cons i t ih =>
    rw [List.nodup_cons] at hnd
    intro Ψ w
    rw [List.map_cons, Circuit.eval_cons, ih hnd.2]
    let eSplit :
        (Bool × ({ j : Fin n // j ∈ t } → Bool)) ≃ ({ j : Fin n // j ∈ i :: t } → Bool) :=
      { toFun := fun p j ↦
          if hj : j.1 = i then p.1 else p.2 ⟨j.1, (List.mem_cons.mp j.2).resolve_left hj⟩
        invFun := fun f ↦ (f ⟨i, List.mem_cons_self⟩, fun j ↦ f ⟨j.1, List.mem_cons_of_mem i j.2⟩)
        left_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
          have hji : j ≠ i := fun h ↦ hnd.1 (h ▸ hj)
          simp [hji])
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji] }
    rw [← eSplit.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (∏ j, _) * (unitaryEquiv (place (emb6_3 i rz rx rt h1 h2 h3) pauliDiagGate) Ψ).ofLp _ = _
    rw [unitaryEquiv_place_pauliDiagGate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have he0 : emb6_3 i rz rx rt h1 h2 h3 0 = finProdFinEquiv (i, rz) := rfl
    have he1 : emb6_3 i rz rx rt h1 h2 h3 1 = finProdFinEquiv (i, rx) := rfl
    have he2 : emb6_3 i rz rx rt h1 h2 h3 2 = finProdFinEquiv (i, rt) := rfl
    rw [he0, he1, he2]
    simp only [Equiv.symm_apply_apply, h2, h3, ↓reduceDIte, hnd.1, and_false]
    have hbranch :
        Function.update
            (fun idx ↦
              if hmem : (finProdFinEquiv.symm idx).2 = rt ∧
                  (finProdFinEquiv.symm idx).1 ∈ t then
                g ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx)
            (finProdFinEquiv (i, rt)) b =
          fun idx ↦
            if hmem : (finProdFinEquiv.symm idx).2 = rt ∧
                (finProdFinEquiv.symm idx).1 ∈ i :: t then
              eSplit (b, g) ⟨(finProdFinEquiv.symm idx).1, hmem.2⟩ else w idx := by
      funext idx
      by_cases hidx : idx = finProdFinEquiv (i, rt)
      · subst hidx; simp [eSplit]
      · rw [Function.update_of_ne hidx]
        have hne : ¬ ((finProdFinEquiv.symm idx).2 = rt ∧ (finProdFinEquiv.symm idx).1 = i) := by
          rintro ⟨ha, hb⟩; apply hidx
          have hp : finProdFinEquiv.symm idx = (i, rt) := Prod.ext hb ha
          rw [← hp, Equiv.apply_symm_apply]
        by_cases ht : (finProdFinEquiv.symm idx).2 = rt ∧ (finProdFinEquiv.symm idx).1 ∈ t
        · have hni : (finProdFinEquiv.symm idx).1 ≠ i := fun h ↦ hne ⟨ht.1, h⟩
          have hc : (finProdFinEquiv.symm idx).2 = rt ∧ (finProdFinEquiv.symm idx).1 ∈ i :: t :=
            ⟨ht.1, List.mem_cons_of_mem i ht.2⟩
          rw [dite_eq_left ht, dite_eq_left hc]
          simp only [eSplit, Equiv.coe_fn_mk, dite_eq_right hni]
        · have hnc :
              ¬ ((finProdFinEquiv.symm idx).2 = rt ∧
                (finProdFinEquiv.symm idx).1 ∈ i :: t) := by
            rintro ⟨ha, hb⟩
            rcases List.mem_cons.mp hb with hEq | hmem
            · exact hne ⟨ha, hEq⟩
            · exact ht ⟨ha, hmem⟩
          rw [dite_eq_right ht, dite_eq_right hnc]
    rw [hbranch]
    have hprod_split :
        (∏ j : { j : Fin n // j ∈ i :: t },
          pdsMat (reg6 w rz j.1) (reg6 w rx j.1) (fun _ ↦ reg6 w rt j.1)
            (fun _ ↦ eSplit (b, g) j)) =
          pdsMat (reg6 w rz i) (reg6 w rx i) (fun _ ↦ reg6 w rt i) (fun _ ↦ b) *
            ∏ j : { j : Fin n // j ∈ t },
              pdsMat (reg6 w rz j.1) (reg6 w rx j.1) (fun _ ↦ reg6 w rt j.1) (fun _ ↦ g j) := by
      let eI : Option { j : Fin n // j ∈ t } ≃ { j : Fin n // j ∈ i :: t } :=
        { toFun := Option.elim' ⟨i, List.mem_cons_self⟩ fun j ↦ ⟨j.1, List.mem_cons_of_mem i j.2⟩
          invFun := fun j ↦
            if hj : j.1 = i then none else some ⟨j.1, (List.mem_cons.mp j.2).resolve_left hj⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some j =>
              have hji : j.1 ≠ i := fun h ↦ hnd.1 (h ▸ j.2)
              simp [hji]
          right_inv := fun j ↦ by
            by_cases hj : j.1 = i
            · ext; simp [hj]
            · ext; simp [hj] }
      rw [← eI.prod_comp, Fintype.prod_option]
      congr 1
      · simp [eI, eSplit]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hji : j.1 ≠ i := fun h ↦ hnd.1 (h ▸ j.2)
        simp [eI, eSplit, hji]
    rw [hprod_split]
    change (∏ j, _) * (pdsMat (reg6 w rz i) (reg6 w rx i) (fun _ ↦ reg6 w rt i) (fun _ ↦ b) * _) = _
    ring

/-- Bell-basis amplitude of `|ψ⟩ ⊗ |ψ⟩` at outcome `a = (z, x)`. -/
noncomputable def bellAmp {n : ℕ} (ψ : Qubits n) (a : (Fin n → Bool) × (Fin n → Bool)) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
    ∑ y : Fin n → Bool,
      (∏ i : Fin n, if a.1 i && y i then (-1 : ℂ) else 1) *
        ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i)

/-- Diagonalized-basis amplitude `(U_diag(c) |ψ⟩)(y)`. -/
noncomputable def diagAmp {n : ℕ} (ψ : Qubits n) (c : (Fin n → Bool) × (Fin n → Bool))
    (y : Fin n → Bool) : ℂ :=
  ∑ u : Fin n → Bool,
    (∏ i : Fin n, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i)) * ψ.ofLp u

/-- Exact Bell-basis probability in the symplectic Pauli basis:
`|bellAmp ψ a|² = 2^{-2n} ∑_u (-1)^{⟨a, u⟩_s} (-1)^{|u₁ ∧ u₂|} ⟨ψ|W_u|ψ⟩²`. -/
theorem norm_sq_bellAmp {n : ℕ} (ψ : Qubits n) (a : (Fin n → Bool) × (Fin n → Bool)) :
    ‖bellAmp ψ a‖ ^ 2 =
      ((2 : ℝ) ^ (2 * n))⁻¹ *
        ∑ u : (Fin n → Bool) × (Fin n → Bool),
          sympSignR a u * conjSignR u * pauliExp u ψ ^ 2 := by
  -- Phase factor `i^{|a.1 ∧ a.2|}` has unit norm, so `‖bellAmp ψ a‖² = 2^{-n} |⟨ψ^*|W_a|ψ⟩|²`.
  let phase : ℂ := ∏ i : Fin n, if a.1 i && a.2 i then Complex.I else 1
  have hphase_norm : ‖phase‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ by cases a.1 i <;> cases a.2 i <;> simp
  have hphase_mul (y : Fin n → Bool) :
      phase * (∏ i : Fin n, if a.1 i && y i then (-1 : ℂ) else 1) =
        ∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i) := by
    simp only [phase, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases a.1 i <;> cases a.2 i <;> cases y i <;> simp [pauliBitPhase_eq]
  have hnorm_eq : ‖bellAmp ψ a‖ ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ *
        ‖∑ y : Fin n → Bool,
          (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)) *
            ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i)‖ ^ 2 := by
    have hmul : phase * bellAmp ψ a =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ∑ y : Fin n → Bool,
            (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)) *
              ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i) := by
      dsimp only [bellAmp]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, hphase_mul y]
    have h1 : ‖phase * bellAmp ψ a‖ ^ 2 = ‖bellAmp ψ a‖ ^ 2 := by
      rw [norm_mul, hphase_norm, one_mul]
    rw [← h1, hmul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, ← pow_mul, mul_comm n 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  rw [hnorm_eq]
  -- Compute `|∑_y φ_a(y) ψ(y) ψ(y ⊕ a.2)|² = Tr(W_a ρ W_a ρ^*)` via `pauli_expansion_entry`.
  suffices hC :
      ((‖∑ y : Fin n → Bool,
          (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)) *
            ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i)‖ ^ 2 : ℝ) : ℂ) =
        ((((2 : ℝ) ^ n)⁻¹ *
          ∑ u : (Fin n → Bool) × (Fin n → Bool),
            sympSignR a u * conjSignR u * pauliExp u ψ ^ 2 : ℝ) : ℂ) by
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre, ← mul_assoc, ← mul_inv, ← pow_add, ← two_mul]
  push_cast
  simp_rw [← sympSign_eq_ofReal]
  let S : ℂ := ∑ y : Fin n → Bool,
    (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)) *
      ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i)
  have hS_sq : ((‖S‖ : ℂ) ^ 2) = S * star S := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [hS_sq]
  -- `S * star S = Tr(W_a ρ W_a ρ^*)`.
  let ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y ↦ ψ.ofLp x * star (ψ.ofLp y)
  let ρc : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y ↦ star (ψ.ofLp x) * ψ.ofLp y
  have hρ_exp : (2 : ℂ) ^ n • ρ = ∑ u, (pauliExp u ψ : ℂ) • pauliMat u := by
    ext x y; simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ρ]
    exact (pauli_expansion_entry ψ x y).symm
  have hρc_exp : (2 : ℂ) ^ n • ρc =
      ∑ u, ((conjSignR u : ℂ) * (pauliExp u ψ : ℂ)) • pauliMat u := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ρc]
    have hpm (u : (Fin n → Bool) × (Fin n → Bool)) :
        star (pauliMat u x y) = (conjSignR u : ℂ) * pauliMat u x y := by
      simp only [pauliMat_apply, conjSignR_eq, Complex.ofReal_prod]
      split_ifs with h
      · rw [star_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hbit := pauliBitPhase_conj_sign (u.1 i) (u.2 i) (y i)
        cases hu1 : u.1 i <;> cases hu2 : u.2 i <;>
          simp only [hu1, hu2, Bool.and_false, Bool.and_true, Bool.false_eq_true,
            ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg] at hbit ⊢ <;>
          exact hbit
      · simp
    calc (2 : ℂ) ^ n * (star (ψ.ofLp x) * ψ.ofLp y)
        = star ((2 : ℂ) ^ n * (ψ.ofLp x * star (ψ.ofLp y))) := by
          simp [star_mul', mul_comm]
      _ = ∑ u, (pauliExp u ψ : ℂ) * star (pauliMat u x y) := by
          rw [← pauli_expansion_entry ψ x y, star_sum]
          refine Finset.sum_congr rfl fun u _ ↦ by simp [star_mul']
      _ = ∑ u, (conjSignR u : ℂ) * (pauliExp u ψ : ℂ) * pauliMat u x y := by
          refine Finset.sum_congr rfl fun u _ ↦ by rw [hpm u]; ring
  have hS_tr : S * star S = (pauliMat a * ρ * pauliMat a * ρc).trace := by
    have htr_expand : (pauliMat a * ρ * pauliMat a * ρc).trace =
        ∑ x, ∑ z, ∑ y, ∑ w,
          pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
            (star (ψ.ofLp z) * ψ.ofLp x) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      dsimp only [ρ, ρc]
    have hS_expand : S * star S =
        ∑ w, ∑ y,
          ((∏ i, pauliBitPhase (a.1 i) (a.2 i) (w i)) * ψ.ofLp w * ψ.ofLp (fun i ↦ w i ^^ a.2 i)) *
            star ((∏ i, pauliBitPhase (a.1 i) (a.2 i) (y i)) *
              ψ.ofLp y * ψ.ofLp (fun i ↦ y i ^^ a.2 i)) := by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.mul_sum _ _ _
    rw [htr_expand, hS_expand]
    symm
    calc ∑ x, ∑ z, ∑ y, ∑ w,
            pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
              (star (ψ.ofLp z) * ψ.ofLp x)
        = ∑ x, ∑ y, ∑ w, ∑ z,
            pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
              (star (ψ.ofLp z) * ψ.ofLp x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = ∑ w, ∑ y, ∑ x, ∑ z,
            pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
              (star (ψ.ofLp z) * ψ.ofLp x) := by
          rw [Finset.sum_comm]
          have hinner :
              ∑ y, ∑ x, ∑ w, ∑ z,
                  pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
                    (star (ψ.ofLp z) * ψ.ofLp x) =
                ∑ y, ∑ w, ∑ x, ∑ z,
                  pauliMat a x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat a y z *
                    (star (ψ.ofLp z) * ψ.ofLp x) :=
            Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
          rw [hinner, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_eq_single (fun i ↦ w i ^^ a.2 i)]
          · rw [Finset.sum_eq_single (fun i ↦ y i ^^ a.2 i)]
            · have hyy : y = fun i ↦ (y i ^^ a.2 i) ^^ a.2 i := funext fun i ↦ by simp
              rw [pauliMat_apply, ite_eq_left rfl, pauliMat_apply, ite_eq_left hyy,
                star_mul', star_mul', star_prod]
              have hstar_y :
                  (∏ i, star (pauliBitPhase (a.1 i) (a.2 i) (y i))) =
                    ∏ i, pauliBitPhase (a.1 i) (a.2 i) (y i ^^ a.2 i) :=
                Finset.prod_congr rfl fun i _ ↦ pauliBitPhase_star _ _ _
              rw [hstar_y]
              ring
            · intro z _ hz
              have hne : y ≠ fun i ↦ z i ^^ a.2 i := by
                intro h; apply hz; funext i; simp [h]
              rw [pauliMat_apply a y z, ite_eq_right hne, mul_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hx
            refine Finset.sum_eq_zero fun z _ ↦ ?_
            rw [pauliMat_apply a x w, ite_eq_right hx, zero_mul, zero_mul, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hS_tr]
  have htr_exp :
      (pauliMat a * ((2 : ℂ) ^ n • ρ) * pauliMat a * ((2 : ℂ) ^ n • ρc)).trace =
        (2 : ℂ) ^ n *
          ∑ u : (Fin n → Bool) × (Fin n → Bool),
            sympSign a u * (conjSignR u : ℂ) * (pauliExp u ψ : ℂ) ^ 2 := by
    rw [hρ_exp, hρc_exp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · have hcomm : pauliMat a * pauliMat u * pauliMat a = sympSign a u • pauliMat u := by
        rw [pauliMat_comm a u, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
      rw [hcomm, Matrix.smul_mul, Matrix.trace_smul, pauliMat_trace_mul, ite_eq_left rfl,
        smul_eq_mul]
      ring
    · intro v _ hvu
      have hcomm : pauliMat a * pauliMat v * pauliMat a = sympSign a v • pauliMat v := by
        rw [pauliMat_comm a v, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
      rw [hcomm, Matrix.smul_mul, Matrix.trace_smul, pauliMat_trace_mul, ite_eq_right hvu,
        smul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  have htr_scale :
      (pauliMat a * ((2 : ℂ) ^ n • ρ) * pauliMat a * ((2 : ℂ) ^ n • ρc)).trace =
        (2 : ℂ) ^ n * (2 : ℂ) ^ n * (pauliMat a * ρ * pauliMat a * ρc).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2n2 : (2 : ℂ) ^ n * (2 : ℂ) ^ n ≠ 0 := mul_ne_zero h2n h2n
  apply mul_left_cancel₀ h2n2
  rw [← htr_scale, htr_exp]
  field_simp [h2n]

theorem diagAmp_expect_eq_pauliExp {n : ℕ} (ψ : Qubits n)
    (c : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ y : Fin n → Bool, maskSign c.1 c.2 y * ‖diagAmp ψ c y‖ ^ 2 = pauliExp c ψ := by
  suffices hC :
      (∑ y : Fin n → Bool, (maskSign c.1 c.2 y : ℂ) * (diagAmp ψ c y * star (diagAmp ψ c y))) =
        (pauliExp c ψ : ℂ) by
    have hre := congrArg Complex.re hC
    have hnorm (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hnorm] at hre
    exact hre
  rw [← inner_pauliOp_eq_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hdiag (y : Fin n → Bool) :
      diagAmp ψ c y =
        ∑ u : Fin n → Bool,
          (∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i)) * ψ.ofLp u := rfl
  simp_rw [hdiag, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ u : Fin n → Bool, ∑ y : Fin n → Bool, ∑ v : Fin n → Bool,
          (maskSign c.1 c.2 y : ℂ) *
            ((∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i)) *
              ψ.ofLp u *
              star ((∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ v i)) * ψ.ofLp v))
      = ∑ u, ∑ v,
          (∑ y, (maskSign c.1 c.2 y : ℂ) *
            (∏ i, star (pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ v i))) *
            (∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i))) *
            (ψ.ofLp u * star (ψ.ofLp v)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [star_mul', star_prod]
        ring
    _ = ∑ v, ∑ u, pauliMat c v u * ψ.ofLp u * star (ψ.ofLp v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        have hmat :
            ∑ y : Fin n → Bool,
                (maskSign c.1 c.2 y : ℂ) *
                  (∏ i, star (pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ v i))) *
                  (∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i)) =
              pauliMat c v u := by
          have hfac :
              ∑ y : Fin n → Bool,
                  (maskSign c.1 c.2 y : ℂ) *
                    (∏ i, star (pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ v i))) *
                    (∏ i, pdsMat (c.1 i) (c.2 i) (fun _ ↦ y i) (fun _ ↦ u i)) =
                ∏ i : Fin n,
                  ∑ b : Bool,
                    (if (c.1 i || c.2 i) && b then (-1 : ℂ) else 1) *
                      star (pdsMat (c.1 i) (c.2 i) (fun _ ↦ b) (fun _ ↦ v i)) *
                      pdsMat (c.1 i) (c.2 i) (fun _ ↦ b) (fun _ ↦ u i) := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp only [maskSign, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            cases (c.1 i || c.2 i) && y i <;> simp
          rw [hfac]
          have h1q (i : Fin n) :
              (∑ b : Bool,
                (if (c.1 i || c.2 i) && b then (-1 : ℂ) else 1) *
                  star (pdsMat (c.1 i) (c.2 i) (fun _ ↦ b) (fun _ ↦ v i)) *
                  pdsMat (c.1 i) (c.2 i) (fun _ ↦ b) (fun _ ↦ u i)) =
                if v i = (u i ^^ c.2 i) then pauliBitPhase (c.1 i) (c.2 i) (u i) else 0 := by
            have h := pauliDiagSingle_diag_expect (z := c.1 i) (x := c.2 i) (v i) (u i)
            rw [← h]
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_apply]
            let e1 : Bool ≃ (Fin 1 → Bool) :=
              ⟨fun b _ ↦ b, fun x ↦ x 0, fun _ ↦ rfl, fun x ↦ funext fun k ↦ by rw [Fin.eq_zero k]⟩
            rw [← e1.sum_comp]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single (fun _ ↦ b)]
            · simp [e1, pdsMat]
            · intro k _ hk
              dsimp only [e1, Equiv.coe_fn_mk]
              rw [ite_eq_right hk, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp_rw [h1q, pauliMat_apply]
          by_cases hvu : v = fun i ↦ u i ^^ c.2 i
          · subst hvu; simp
          · rw [ite_eq_right hvu]
            have hex : ∃ i, v i ≠ (u i ^^ c.2 i) := by
              by_contra h; push Not at h; exact hvu (funext h)
            rcases hex with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hmat]; ring
    _ = ∑ v, (unitaryEquiv (pauliOp c) ψ).ofLp v * star (ψ.ofLp v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_mul, pauliOp_coe]

/-- Exact acceptance probability of the 6-copy `8n`-gate Bell difference sampling circuit:
`measureProb ((bellDiffCircuit n).eval (tensorPower ψ 6)) (bellDiffAcceptSet n) =
  1 / 2 + (1 / 2) * pauliBias ψ` (`main.tex:190-196`). -/
theorem measureProb_bellDiffCircuit {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    measureProb ((bellDiffCircuit n).eval (tensorPower ψ 6)) (bellDiffAcceptSet n) =
      1 / 2 + 1 / 2 * pauliBias ψ := by
  -- Step 1: exact amplitudes of `Φ_out := (bellDiffCircuit n).eval (tensorPower ψ 6)`.
  let Φ_out : Qubits (n * 6) := (bellDiffCircuit n).eval (tensorPower ψ 6)
  have hΦ_apply (w : Fin (n * 6) → Bool) :
      Φ_out.ofLp w =
        bellAmp ψ (reg6 w 0, reg6 w 1) *
          bellAmp ψ (fun i ↦ reg6 w 2 i ^^ reg6 w 0 i, fun i ↦ reg6 w 3 i ^^ reg6 w 1 i) *
          diagAmp ψ (reg6 w 2, reg6 w 3) (reg6 w 4) *
          diagAmp ψ (reg6 w 2, reg6 w 3) (reg6 w 5) := by
    dsimp only [Φ_out, bellDiffCircuit]
    simp only [Circuit.eval_append]
    rw [pauliDiagLayer_eval]
    simp_rw [pauliDiagLayer_eval, cnotLayer_eval, hadamardLayer_eval, cnotLayer_eval,
      hadamardLayer_eval, cnotLayer_eval]
    -- Factor out the 6 independent register sums cleanly!
    have htp (v : Fin (n * 6) → Bool) :
        (tensorPower ψ 6).ofLp v =
          ψ.ofLp (reg6 v 0) * ψ.ofLp (reg6 v 1) * ψ.ofLp (reg6 v 2) *
            ψ.ofLp (reg6 v 3) * ψ.ofLp (reg6 v 4) * ψ.ofLp (reg6 v 5) := by
      rw [tensorPower_apply, Fin.prod_univ_six]; rfl
    simp only [htp, reg6_updateReg6_self, reg6_updateReg6_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    have hsum4_factor (k : ℂ) (f0 f2 f4 f5 g0 g2 g4 g5 : (Fin n → Bool) → ℂ) :
        ∑ u5, f5 u5 * ∑ u4, f4 u4 * (k * ∑ u2, f2 u2 * (k * ∑ u0, f0 u0 *
            (g0 u0 * g2 u2 * g4 u4 * g5 u5))) =
          (k * ∑ u0, f0 u0 * g0 u0) * (k * ∑ u2, f2 u2 * g2 u2) *
            (∑ u4, f4 u4 * g4 u4) * (∑ u5, f5 u5 * g5 u5) := by
      have hstep : ∀ u5 u4 u2,
          ∑ u0, f0 u0 * (g0 u0 * g2 u2 * g4 u4 * g5 u5) =
            (∑ u0, f0 u0 * g0 u0) * (g2 u2 * g4 u4 * g5 u5) := fun u5 u4 u2 ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u0 _ ↦ by ring
      simp_rw [hstep]
      have hstep2 : ∀ u5 u4,
          ∑ u2, f2 u2 * (k * ((∑ u0, f0 u0 * g0 u0) * (g2 u2 * g4 u4 * g5 u5))) =
            (k * ∑ u0, f0 u0 * g0 u0) * (∑ u2, f2 u2 * g2 u2) * (g4 u4 * g5 u5) := fun u5 u4 ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u2 _ ↦ by ring
      simp_rw [hstep2]
      have hstep4 : ∀ u5,
          ∑ u4, f4 u4 * (k * ((k * ∑ u0, f0 u0 * g0 u0) * (∑ u2, f2 u2 * g2 u2) *
              (g4 u4 * g5 u5))) =
            (k * ∑ u0, f0 u0 * g0 u0) * (k * ∑ u2, f2 u2 * g2 u2) *
              (∑ u4, f4 u4 * g4 u4) * g5 u5 := fun u5 ↦ by
        have hpull (A : ℂ) :
            ∑ u4, f4 u4 * (k * (A * (g4 u4 * g5 u5))) =
              k * A * (∑ u4, f4 u4 * g4 u4) * g5 u5 := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u4 _ ↦ by ring
        calc ∑ u4, f4 u4 * (k * ((k * ∑ u0, f0 u0 * g0 u0) * (∑ u2, f2 u2 * g2 u2) *
                (g4 u4 * g5 u5)))
            = k * ((k * ∑ u0, f0 u0 * g0 u0) * (∑ u2, f2 u2 * g2 u2)) *
                (∑ u4, f4 u4 * g4 u4) * g5 u5 := hpull _
          _ = (k * ∑ u0, f0 u0 * g0 u0) * (k * ∑ u2, f2 u2 * g2 u2) *
                (∑ u4, f4 u4 * g4 u4) * g5 u5 := by ring
      simp_rw [hstep4]
      have hpull5 (B : ℂ) : ∑ u5, f5 u5 * (B * g5 u5) = B * ∑ u5, f5 u5 * g5 u5 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u5 _ ↦ by ring
      exact hpull5 _
    have hxor_comm (a b : Fin n → Bool) : (fun i ↦ b i ^^ a i) = fun i ↦ a i ^^ b i :=
      funext fun i ↦ Bool.xor_comm _ _
    have hreg_assoc :
        ∑ u5, (∏ i, pdsMat (reg6 w 2 i) (reg6 w 3 i) (fun _ ↦ reg6 w 5 i) (fun _ ↦ u5 i)) *
          ∑ u4, (∏ i, pdsMat (reg6 w 2 i) (reg6 w 3 i) (fun _ ↦ reg6 w 4 i) (fun _ ↦ u4 i)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            ∑ u2, (∏ i, if (reg6 w 2 i ^^ reg6 w 0 i) && u2 i then (-1 : ℂ) else 1) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
              ∑ u0, (∏ i, if reg6 w 0 i && u0 i then (-1 : ℂ) else 1) *
                (ψ.ofLp u0 * ψ.ofLp (fun i ↦ reg6 w 1 i ^^ u0 i) *
                  ψ.ofLp u2 * ψ.ofLp (fun i ↦ (reg6 w 3 i ^^ reg6 w 1 i) ^^ u2 i) *
                  ψ.ofLp u4 * ψ.ofLp u5))) =
          ∑ u5, (∏ i, pdsMat (reg6 w 2 i) (reg6 w 3 i) (fun _ ↦ reg6 w 5 i) (fun _ ↦ u5 i)) *
            ∑ u4, (∏ i, pdsMat (reg6 w 2 i) (reg6 w 3 i) (fun _ ↦ reg6 w 4 i) (fun _ ↦ u4 i)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
              ∑ u2, (∏ i, if (reg6 w 2 i ^^ reg6 w 0 i) && u2 i then (-1 : ℂ) else 1) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                ∑ u0, (∏ i, if reg6 w 0 i && u0 i then (-1 : ℂ) else 1) *
                  ((ψ.ofLp u0 * ψ.ofLp (fun i ↦ u0 i ^^ reg6 w 1 i)) *
                    (ψ.ofLp u2 * ψ.ofLp (fun i ↦ u2 i ^^ (reg6 w 3 i ^^ reg6 w 1 i))) *
                    ψ.ofLp u4 * ψ.ofLp u5))) := by
      refine Finset.sum_congr rfl fun u5 _ ↦ congrArg _ <|
        Finset.sum_congr rfl fun u4 _ ↦ congrArg _ <| congrArg _ <|
          Finset.sum_congr rfl fun u2 _ ↦ congrArg _ <| congrArg _ <|
            Finset.sum_congr rfl fun u0 _ ↦ congrArg _ ?_
      rw [hxor_comm (reg6 w 1) u0, hxor_comm (fun i ↦ reg6 w 3 i ^^ reg6 w 1 i) u2]
      ring
    rw [hreg_assoc, hsum4_factor]
    dsimp only [bellAmp, diagAmp]
    congr 1; congr 1; congr 1
    · congr 1; refine Finset.sum_congr rfl fun u0 _ ↦ by ring
    · congr 1; refine Finset.sum_congr rfl fun u2 _ ↦ by ring
  -- Step 2: expand `measureProb` using `(1 + maskSign c y4 * maskSign c y5) / 2`.
  have hnorm_out : ‖Φ_out‖ ^ 2 = 1 := by
    dsimp only [Φ_out]
    rw [Circuit.norm_eval, norm_tensorPower, hψ, one_pow, one_pow]
  have hind (w : Fin (n * 6) → Bool) :
      (if w ∈ bellDiffAcceptSet n then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 *
          (maskSign (reg6 w 2) (reg6 w 3) (reg6 w 4) *
            maskSign (reg6 w 2) (reg6 w 3) (reg6 w 5)) := by
    have hpm (z x y : Fin n → Bool) : maskSign z x y = 1 ∨ maskSign z x y = -1 := by
      dsimp only [maskSign]
      have h : ∀ S : Finset (Fin n),
          (∏ i ∈ S, if (z i || x i) && y i then (-1 : ℝ) else 1) = 1 ∨
            (∏ i ∈ S, if (z i || x i) && y i then (-1 : ℝ) else 1) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => left; simp
        | insert i S hi ih =>
          rw [Finset.prod_insert hi]
          by_cases hb : ((z i || x i) && y i) = true
          · rw [ite_eq_left hb]
            rcases ih with h | h <;> rw [h] <;> norm_num
          · rw [ite_eq_right hb]
            rcases ih with h | h <;> rw [h] <;> norm_num
      exact h Finset.univ
    simp only [bellDiffAcceptSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpm (reg6 w 2) (reg6 w 3) (reg6 w 4) with h4 | h4 <;>
      rcases hpm (reg6 w 2) (reg6 w 3) (reg6 w 5) with h5 | h5 <;>
      rw [h4, h5] <;> norm_num
  rw [measureProb]
  have hsplit :
      ∑ w ∈ bellDiffAcceptSet n, ‖Φ_out.ofLp w‖ ^ 2 =
        1 / 2 * (∑ w : Fin (n * 6) → Bool, ‖Φ_out.ofLp w‖ ^ 2) +
        1 / 2 * (∑ w : Fin (n * 6) → Bool,
          maskSign (reg6 w 2) (reg6 w 3) (reg6 w 4) *
            maskSign (reg6 w 2) (reg6 w 3) (reg6 w 5) * ‖Φ_out.ofLp w‖ ^ 2) := by
    have h1 : ∀ w : Fin (n * 6) → Bool,
        (if w ∈ bellDiffAcceptSet n then ‖Φ_out.ofLp w‖ ^ 2 else 0) =
          1 / 2 * ‖Φ_out.ofLp w‖ ^ 2 +
            1 / 2 * (maskSign (reg6 w 2) (reg6 w 3) (reg6 w 4) *
              maskSign (reg6 w 2) (reg6 w 3) (reg6 w 5) * ‖Φ_out.ofLp w‖ ^ 2) := fun w ↦ by
      have hi := hind w
      by_cases hw : w ∈ bellDiffAcceptSet n
      · simp only [hw, ↓reduceIte] at hi ⊢; nlinarith
      · simp only [hw, ↓reduceIte] at hi ⊢; nlinarith
    have hfilt : ∑ w ∈ bellDiffAcceptSet n, ‖Φ_out.ofLp w‖ ^ 2 =
        ∑ w : Fin (n * 6) → Bool, if w ∈ bellDiffAcceptSet n then ‖Φ_out.ofLp w‖ ^ 2 else 0 := by
      rw [← Finset.sum_filter]; simp [bellDiffAcceptSet]
    rw [hfilt]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, ← EuclideanSpace.norm_sq_eq, hnorm_out, mul_one]
  congr 1; congr 1
  -- Step 3: decompose sum over `w : Fin (n * 6) → Bool` into `(a, c, y4, y5)` and apply Fourier!
  have hsymm (i : Fin n) (r : Fin 6) : finProdFinEquiv.symm (finProdFinEquiv (i, r)) = (i, r) :=
    Equiv.symm_apply_apply finProdFinEquiv (i, r)
  let e6 :
      (((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) ×
        (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (n * 6) → Bool) :=
    { toFun := fun p idx ↦
        match (finProdFinEquiv.symm idx).2 with
        | 0 => p.1.1 (finProdFinEquiv.symm idx).1
        | 1 => p.1.2 (finProdFinEquiv.symm idx).1
        | 2 => p.2.1.1 (finProdFinEquiv.symm idx).1
        | 3 => p.2.1.2 (finProdFinEquiv.symm idx).1
        | 4 => p.2.2.1 (finProdFinEquiv.symm idx).1
        | 5 => p.2.2.2 (finProdFinEquiv.symm idx).1
      invFun := fun w ↦ ((reg6 w 0, reg6 w 1), (reg6 w 2, reg6 w 3), reg6 w 4, reg6 w 5)
      left_inv := fun ⟨⟨a0, a1⟩, ⟨c0, c1⟩, y4, y5⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
          (funext i; dsimp only [reg6]; rw [hsymm])
      right_inv := fun w ↦ funext fun idx ↦ by
        have h : finProdFinEquiv (finProdFinEquiv.symm idx) = idx := Equiv.apply_symm_apply _ _
        dsimp only [reg6]
        generalize hp : finProdFinEquiv.symm idx = p
        rcases p with ⟨i, r⟩
        rw [hp] at h
        fin_cases r <;> exact congrArg w h }
  rw [← e6.sum_comp, Fintype.sum_prod_type]
  have hsplit_e6 :
      ∑ a : (Fin n → Bool) × (Fin n → Bool),
          ∑ p : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) × (Fin n → Bool),
            maskSign (reg6 (e6 (a, p)) 2) (reg6 (e6 (a, p)) 3) (reg6 (e6 (a, p)) 4) *
              maskSign (reg6 (e6 (a, p)) 2) (reg6 (e6 (a, p)) 3) (reg6 (e6 (a, p)) 5) *
              ‖Φ_out.ofLp (e6 (a, p))‖ ^ 2 =
        ∑ a : (Fin n → Bool) × (Fin n → Bool),
          ∑ c : (Fin n → Bool) × (Fin n → Bool),
            ∑ y4 : Fin n → Bool,
              ∑ y5 : Fin n → Bool,
                maskSign (reg6 (e6 (a, c, y4, y5)) 2) (reg6 (e6 (a, c, y4, y5)) 3)
                    (reg6 (e6 (a, c, y4, y5)) 4) *
                  maskSign (reg6 (e6 (a, c, y4, y5)) 2) (reg6 (e6 (a, c, y4, y5)) 3)
                    (reg6 (e6 (a, c, y4, y5)) 5) *
                  ‖Φ_out.ofLp (e6 (a, c, y4, y5))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Fintype.sum_prod_type _
  rw [hsplit_e6]
  have hterm6 (a c : (Fin n → Bool) × (Fin n → Bool)) (y4 y5 : Fin n → Bool) :
      maskSign (reg6 (e6 (a, c, y4, y5)) 2) (reg6 (e6 (a, c, y4, y5)) 3)
          (reg6 (e6 (a, c, y4, y5)) 4) *
        maskSign (reg6 (e6 (a, c, y4, y5)) 2) (reg6 (e6 (a, c, y4, y5)) 3)
          (reg6 (e6 (a, c, y4, y5)) 5) *
        ‖Φ_out.ofLp (e6 (a, c, y4, y5))‖ ^ 2 =
      ‖bellAmp ψ a‖ ^ 2 *
        ‖bellAmp ψ (fun i ↦ c.1 i ^^ a.1 i, fun i ↦ c.2 i ^^ a.2 i)‖ ^ 2 *
        (maskSign c.1 c.2 y4 * ‖diagAmp ψ c y4‖ ^ 2) *
        (maskSign c.1 c.2 y5 * ‖diagAmp ψ c y5‖ ^ 2) := by
    rw [hΦ_apply]
    have hr0 : reg6 (e6 (a, c, y4, y5)) 0 = a.1 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    have hr1 : reg6 (e6 (a, c, y4, y5)) 1 = a.2 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    have hr2 : reg6 (e6 (a, c, y4, y5)) 2 = c.1 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    have hr3 : reg6 (e6 (a, c, y4, y5)) 3 = c.2 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    have hr4 : reg6 (e6 (a, c, y4, y5)) 4 = y4 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    have hr5 : reg6 (e6 (a, c, y4, y5)) 5 = y5 := funext fun i ↦ by
      dsimp only [e6, Equiv.coe_fn_mk, reg6]; rw [hsymm]
    rw [hr0, hr1, hr2, hr3, hr4, hr5, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
    ring
  simp_rw [hterm6, ← Finset.mul_sum, diagAmp_expect_eq_pauliExp, ← Finset.sum_mul,
    ← Finset.mul_sum, diagAmp_expect_eq_pauliExp]
  rw [Finset.sum_comm]
  have hconv (c : (Fin n → Bool) × (Fin n → Bool)) :
      ∑ a : (Fin n → Bool) × (Fin n → Bool),
          ‖bellAmp ψ a‖ ^ 2 *
            ‖bellAmp ψ (fun i ↦ c.1 i ^^ a.1 i, fun i ↦ c.2 i ^^ a.2 i)‖ ^ 2 =
        ((2 : ℝ) ^ (2 * n))⁻¹ *
          ∑ u : (Fin n → Bool) × (Fin n → Bool), sympSignR c u * pauliExp u ψ ^ 4 := by
    simp_rw [norm_sq_bellAmp]
    calc ∑ a, (((2 : ℝ) ^ (2 * n))⁻¹ * ∑ u, sympSignR a u * conjSignR u * pauliExp u ψ ^ 2) *
            (((2 : ℝ) ^ (2 * n))⁻¹ *
              ∑ v, sympSignR (fun i ↦ c.1 i ^^ a.1 i, fun i ↦ c.2 i ^^ a.2 i) v *
                conjSignR v * pauliExp v ψ ^ 2)
        = ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (2 * n))⁻¹ *
            ∑ u, ∑ v, (∑ a, sympSignR a u * sympSignR a v) *
              (sympSignR c v * (conjSignR u * conjSignR v) *
                (pauliExp u ψ ^ 2 * pauliExp v ψ ^ 2)) := by
          simp_rw [sympSignR_xor_left]
          rw [Finset.mul_sum]
          have h1 : ∀ a, (((2 : ℝ) ^ (2 * n))⁻¹ *
                ∑ u, sympSignR a u * conjSignR u * pauliExp u ψ ^ 2) *
              (((2 : ℝ) ^ (2 * n))⁻¹ *
                ∑ v, sympSignR c v * sympSignR a v * conjSignR v * pauliExp v ψ ^ 2) =
              ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (2 * n))⁻¹ *
                ∑ u, ∑ v, (sympSignR a u * sympSignR a v) *
                  (sympSignR c v * (conjSignR u * conjSignR v) *
                    (pauliExp u ψ ^ 2 * pauliExp v ψ ^ 2)) := fun a ↦ by
            have hscale :
                (((2 : ℝ) ^ (2 * n))⁻¹ * ∑ u, sympSignR a u * conjSignR u * pauliExp u ψ ^ 2) *
                  (((2 : ℝ) ^ (2 * n))⁻¹ *
                    ∑ v, sympSignR c v * sympSignR a v * conjSignR v * pauliExp v ψ ^ 2) =
                  ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (2 * n))⁻¹ *
                    ((∑ u, sympSignR a u * conjSignR u * pauliExp u ψ ^ 2) *
                      ∑ v, sympSignR c v * sympSignR a v * conjSignR v * pauliExp v ψ ^ 2) := by
              ring
            rw [hscale, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ u, sympSignR c u * pauliExp u ψ ^ 4 := by
          simp_rw [sum_sympSignR]
          have hcollapse (u : (Fin n → Bool) × (Fin n → Bool)) :
              ∑ v, (if u = v then (2 : ℝ) ^ (2 * n) else 0) *
                  (sympSignR c v * (conjSignR u * conjSignR v) *
                    (pauliExp u ψ ^ 2 * pauliExp v ψ ^ 2)) =
                (2 : ℝ) ^ (2 * n) * (sympSignR c u * pauliExp u ψ ^ 4) := by
            rw [Finset.sum_eq_single u]
            · simp only [↓reduceIte, conjSignR_sq, mul_one]; ring
            · intro v _ hvu; simp [Ne.symm hvu]
            · intro h; exact absurd (Finset.mem_univ u) h
          simp_rw [hcollapse, ← Finset.mul_sum]
          have h2n : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
          field_simp [h2n]
  calc ∑ c, ∑ a, ‖bellAmp ψ a‖ ^ 2 *
          ‖bellAmp ψ (fun i ↦ c.1 i ^^ a.1 i, fun i ↦ c.2 i ^^ a.2 i)‖ ^ 2 *
          pauliExp c ψ * pauliExp c ψ
      = ∑ c, (∑ a, ‖bellAmp ψ a‖ ^ 2 *
          ‖bellAmp ψ (fun i ↦ c.1 i ^^ a.1 i, fun i ↦ c.2 i ^^ a.2 i)‖ ^ 2) * pauliExp c ψ ^ 2 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ((2 : ℝ) ^ (2 * n))⁻¹ *
          ∑ u, pauliExp u ψ ^ 4 * (∑ c, sympSignR c u * pauliExp c ψ ^ 2) := by
        simp_rw [hconv]
        have hstep1 :
            ∑ c, (((2 : ℝ) ^ (2 * n))⁻¹ * ∑ u, sympSignR c u * pauliExp u ψ ^ 4) *
                pauliExp c ψ ^ 2 =
              ((2 : ℝ) ^ (2 * n))⁻¹ *
                ∑ c, ∑ u, pauliExp u ψ ^ 4 * (sympSignR c u * pauliExp c ψ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun u _ ↦ by ring
        rw [hstep1, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ = pauliBias ψ := by
        simp_rw [sum_sympSignR_pauliExp_sq]
        rw [pauliBias_eq]
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        calc ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ u, pauliExp u ψ ^ 4 * ((2 : ℝ) ^ n * pauliExp u ψ ^ 2)
            = ((2 : ℝ) ^ (2 * n))⁻¹ * (2 : ℝ) ^ n * ∑ u, pauliExp u ψ ^ 6 := by
              rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by ring
          _ = ((2 : ℝ) ^ n)⁻¹ * ∑ u, pauliExp u ψ ^ 6 := by
              congr 1; rw [two_mul, pow_add]; field_simp [h2n]

theorem maskSign_eq {n : ℕ} (z x y : Fin n → Bool) :
    maskSign z x y = ∏ i : Fin n, if (z i || x i) && y i then (-1 : ℝ) else 1 := by
  rfl

theorem diagAmp_eq {n : ℕ} (ψ : Qubits n) (c : (Fin n → Bool) × (Fin n → Bool))
    (y : Fin n → Bool) :
    diagAmp ψ c y =
      ∑ u : Fin n → Bool,
        (∏ i : Fin n,
          (pauliDiagSingle (c.1 i) (c.2 i) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y i) (fun _ ↦ u i)) * ψ.ofLp u := by
  rfl

end Papers.arxiv_2503_04101

end
