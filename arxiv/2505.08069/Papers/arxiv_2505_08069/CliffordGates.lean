module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Skaras, Paul Ginsparg, "Process
   Tomography for Clifford Unitaries", arXiv:2505.08069, https://arxiv.org/abs/2505.08069, DOI:
   https://doi.org/10.1103/zjfb-3jzb. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2505_08069.Symplectic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Clifford Gates and Their Symplectic Actions

Defines the standard elementary Clifford gate set `{H, S, CNOT}` on `Cslib.Quantum.Circuit`
(`Gate.hadamard`, `gatePhaseS`, `Gate.cnot`), proves that every circuit over `{H, S, CNOT}`
evaluates to a Clifford unitary in `cliffordGroup n`, and computes the exact symplectic matrices
of `H`, `S`, `CNOT`, and `CZ` layers in `Sp(2n, 𝔽₂)`.

## Main definitions

* `Papers.arxiv_2505_08069.gatePhaseS`: the single-qubit `π/2` phase gate `S = diag(1, i)`.
* `Papers.arxiv_2505_08069.cliffordGateSet`: the elementary Clifford gate set
  `{H, S, CNOT}`.
* `Papers.arxiv_2505_08069.placeH`, `placeS`, `placeCNOT`, `czCircuit`: placed Clifford gates
  and the 3-gate `CZ` circuit `[H_k, CNOT_{j,k}, H_k]`.
* `Papers.arxiv_2505_08069.sympHMat`, `sympSMat`, `sympCNOTMat`, `sympCZMat`: their symplectic
  matrices in `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)`.

## Main results

* `circuit_matrix_mem_cliffordGroup`: every circuit over `cliffordGateSet` lies in
  `cliffordGroup n`.
* `cliffordSymplectic_placeH`, `cliffordSymplectic_placeS`, `cliffordSymplectic_placeCNOT`,
  `cliffordSymplectic_czCircuit`: exact symplectic representations of the elementary Clifford
  generators.
-/

public section

namespace Papers.arxiv_2505_08069

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped BigOperators

/-! ### Elementary Clifford gates `{H, S, CNOT}` -/

/-- The single-qubit `π / 2` phase gate `S = diag(1, i)` on `Fin 1 → Bool`. -/
noncomputable def gatePhaseS : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.I else 1) else 0) *
            star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv eqv1 _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp [Complex.conj_I]⟩

theorem gatePhaseS_apply (y x : Fin 1 → Bool) :
    (gatePhaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  rfl

/-- The elementary Clifford gate set `{H, S, CNOT}`. -/
noncomputable def cliffordGateSet : Set (Σ k, Gate k) :=
  { ⟨1, Gate.hadamard⟩, ⟨1, gatePhaseS⟩, ⟨2, Gate.cnot⟩ }

/-- Wire embedding for a single-qubit gate on qubit `j : Fin n`. -/
def wire1 {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Wire embedding for a two-qubit gate on distinct qubits `c, t : Fin n`. -/
def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

private theorem wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

/-- Hadamard gate `H` placed on qubit `j`. -/
noncomputable def placeH {n : ℕ} (j : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wire1 j⟩

/-- Phase gate `S` placed on qubit `j`. -/
noncomputable def placeS {n : ℕ} (j : Fin n) : PlacedGate n :=
  ⟨1, gatePhaseS, wire1 j⟩

/-- Controlled-NOT gate `CNOT` with control `c` and target `t` (`c ≠ t`). -/
noncomputable def placeCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Controlled-`Z` circuit on distinct qubits `j, k` compiled as `[H_k, CNOT_{j, k}, H_k]`
(3 gates in `cliffordGateSet`). -/
noncomputable def czCircuit {n : ℕ} (j k : Fin n) (h : j ≠ k) : Circuit n :=
  [placeH k, placeCNOT j k h, placeH k]

theorem czCircuit_length {n : ℕ} (j k : Fin n) (h : j ≠ k) :
    (czCircuit j k h).length = 3 := by
  rfl

theorem placeH_mem_cliffordGateSet {n : ℕ} (j : Fin n) :
    (⟨(placeH j).arity, (placeH j).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  Or.inl rfl

theorem placeS_mem_cliffordGateSet {n : ℕ} (j : Fin n) :
    (⟨(placeS j).arity, (placeS j).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  Or.inr (Or.inl rfl)

theorem placeCNOT_mem_cliffordGateSet {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (⟨(placeCNOT c t h).arity, (placeCNOT c t h).gate⟩ : Σ k, Gate k) ∈ cliffordGateSet :=
  Or.inr (Or.inr rfl)

theorem czCircuit_isOver {n : ℕ} (j k : Fin n) (h : j ≠ k) :
    (czCircuit j k h).IsOver cliffordGateSet := by
  intro g hg
  simp only [czCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact placeH_mem_cliffordGateSet k
  · exact placeCNOT_mem_cliffordGateSet j k h
  · exact placeH_mem_cliffordGateSet k

/-! ### Helper lemmas for Clifford membership and symplectic matrix identification -/

/-- A unitary `U` lies in `cliffordGroup n` iff it conjugates every `Z_r` and `X_r` into
`pauliGroup n`. -/
theorem mem_cliffordGroup_of_conj_pauliZX {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hZ : ∀ r : Fin n, U * pauliZSingleUnitary r * U⁻¹ ∈ pauliGroup n)
    (hX : ∀ r : Fin n, U * pauliXSingleUnitary r * U⁻¹ ∈ pauliGroup n) :
    U ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff]
  intro P hP
  obtain ⟨k, a, b, hPeq⟩ := (mem_pauliGroup_iff P).mp hP
  have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
    change star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
    exact Matrix.star_eq_conjTranspose _
  have hUunit : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have h : star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUunit' : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := by
    have h : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hmul : ∀ (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (U : Matrix _ _ ℂ) * (A * B) * (U : Matrix _ _ ℂ)ᴴ =
        ((U : Matrix _ _ ℂ) * A * (U : Matrix _ _ ℂ)ᴴ) *
          ((U : Matrix _ _ ℂ) * B * (U : Matrix _ _ ℂ)ᴴ) := fun A B ↦ by
    calc (U : Matrix _ _ ℂ) * (A * B) * (U : Matrix _ _ ℂ)ᴴ
        = (U : Matrix _ _ ℂ) * A * ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) *
            B * (U : Matrix _ _ ℂ)ᴴ := by
          rw [hUunit, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((U : Matrix _ _ ℂ) * A * (U : Matrix _ _ ℂ)ᴴ) *
            ((U : Matrix _ _ ℂ) * B * (U : Matrix _ _ ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hlist : ∀ l : List (Fin n),
      ∃ (m : Fin 4) (c d : Fin n → Bool),
        (U : Matrix _ _ ℂ) *
            (l.map fun r ↦ pauliZSingle r ^ (a r).toNat * pauliXSingle r ^ (b r).toNat).prod *
            (U : Matrix _ _ ℂ)ᴴ =
          Complex.I ^ (m : ℕ) • pauliOp c d := by
    intro l
    induction l with
    | nil =>
      refine ⟨0, 0, 0, ?_⟩
      simp [hUunit']
    | cons r t ih =>
      obtain ⟨mt, ct, dt, iht⟩ := ih
      rw [List.map_cons, List.prod_cons, hmul, iht, hmul]
      have hZr : ∃ (mZ : Fin 4) (cZ dZ : Fin n → Bool),
          (U : Matrix _ _ ℂ) * pauliZSingle r ^ (a r).toNat * (U : Matrix _ _ ℂ)ᴴ =
            Complex.I ^ (mZ : ℕ) • pauliOp cZ dZ := by
        cases a r
        · refine ⟨0, 0, 0, ?_⟩
          simp [hUunit']
        · obtain ⟨mZ, cZ, dZ, hmZ⟩ := (mem_pauliGroup_iff _).mp (hZ r)
          refine ⟨mZ, cZ, dZ, ?_⟩
          simpa [Submonoid.coe_mul, hUinv, coe_pauliZSingleUnitary] using hmZ
      have hXr : ∃ (mX : Fin 4) (cX dX : Fin n → Bool),
          (U : Matrix _ _ ℂ) * pauliXSingle r ^ (b r).toNat * (U : Matrix _ _ ℂ)ᴴ =
            Complex.I ^ (mX : ℕ) • pauliOp cX dX := by
        cases b r
        · refine ⟨0, 0, 0, ?_⟩
          simp [hUunit']
        · obtain ⟨mX, cX, dX, hmX⟩ := (mem_pauliGroup_iff _).mp (hX r)
          refine ⟨mX, cX, dX, ?_⟩
          simpa [Submonoid.coe_mul, hUinv, coe_pauliXSingleUnitary] using hmX
      obtain ⟨mZ, cZ, dZ, hZeq⟩ := hZr
      obtain ⟨mX, cX, dX, hXeq⟩ := hXr
      rw [hZeq, hXeq]
      obtain ⟨k₁, hk₁⟩ := pauliOp_mul_exists_phase cZ dZ cX dX
      obtain ⟨k₂, hk₂⟩ := pauliOp_mul_exists_phase (cZ + cX) (dZ + dX) ct dt
      set tot := (mZ : ℕ) + (mX : ℕ) + (mt : ℕ) + (k₁ : ℕ) + (k₂ : ℕ)
      refine ⟨⟨tot % 4, Nat.mod_lt _ (by decide)⟩, (cZ + cX) + ct, (dZ + dX) + dt, ?_⟩
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hk₁, Matrix.smul_mul, hk₂, smul_smul, smul_smul]
      congr 1
      have hpow : Complex.I ^ (mt : ℕ) * (Complex.I ^ (mX : ℕ) * Complex.I ^ (mZ : ℕ)) *
          Complex.I ^ (k₁ : ℕ) * Complex.I ^ (k₂ : ℕ) = Complex.I ^ tot := by
        simp only [tot, pow_add]
        ring
      rw [hpow]
      conv_lhs => rw [← Nat.div_add_mod tot 4, pow_add, pow_mul]
      have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
        calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [h4, one_pow, one_mul]
  obtain ⟨m, c, d, hm⟩ := hlist (List.finRange n)
  rw [mem_pauliGroup_iff]
  set tot := (k : ℕ) + 3 * dotNat a b + (m : ℕ)
  refine ⟨⟨tot % 4, Nat.mod_lt _ (by decide)⟩, c, d, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hUinv, hPeq, pauliOp_decompose a b,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hm, smul_smul, smul_smul]
  congr 1
  have hnegI : (-Complex.I : ℂ) = Complex.I ^ 3 := by
    calc (-Complex.I : ℂ) = Complex.I ^ 2 * Complex.I := by rw [Complex.I_sq]; ring
      _ = Complex.I ^ 3 := by ring
  rw [hnegI, ← pow_mul, ← pow_add, ← pow_add]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  change Complex.I ^ tot = Complex.I ^ (tot % 4)
  conv_lhs => rw [← Nat.div_add_mod tot 4, pow_add, pow_mul]
  rw [h4, one_pow, one_mul]

/-- Helper to identify `(cliffordSymplectic n C).1` from explicit `Z_r` and `X_r` conjugations. -/
theorem cliffordSymplecticMatrix_eq_of_conj {n : ℕ} (C : cliffordGroup n)
    (a b c d : Fin n → Fin n → Bool) (f h : Fin n → Bool)
    (hZ : ∀ r : Fin n,
      (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle r * (C.1 : Matrix _ _ ℂ)ᴴ =
        (signVal (f r) : ℂ) • pauliOp (a r) (b r))
    (hX : ∀ r : Fin n,
      (C.1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle r * (C.1 : Matrix _ _ ℂ)ᴴ =
        (signVal (h r) : ℂ) • pauliOp (c r) (d r)) :
    (cliffordSymplectic n C).1 =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ bitEquiv.symm (a j i))
        (Matrix.of fun i j ↦ bitEquiv.symm (c j i))
        (Matrix.of fun i j ↦ bitEquiv.symm (b j i))
        (Matrix.of fun i j ↦ bitEquiv.symm (d j i)) := by
  have hsign (s : Bool) : (signVal s : ℂ) ≠ 0 := by cases s <;> simp [signVal]
  have hZeq (r : Fin n) : cliffordZA C r = a r ∧ cliffordZB C r = b r := by
    have heq := (clifford_conj_pauliZSingle C r).symm.trans (hZ r)
    obtain ⟨ha, hb, _⟩ := pauliOp_smul_eq_iff (hsign _) heq
    exact ⟨ha, hb⟩
  have hXeq (r : Fin n) : cliffordXC C r = c r ∧ cliffordXD C r = d r := by
    have heq := (clifford_conj_pauliXSingle C r).symm.trans (hX r)
    obtain ⟨hc, hd, _⟩ := pauliOp_smul_eq_iff (hsign _) heq
    exact ⟨hc, hd⟩
  ext x y
  cases x <;> cases y <;> simp [hZeq, hXeq]

/-! ### Exact conjugation and symplectic action of `placeH`, `placeS`, `placeCNOT`, `czCircuit` -/

private theorem single_dot_bool {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    Pi.single j true ⬝ᵥ x = x j := by
  rw [dotProduct, Finset.sum_eq_single j]
  · simp [Bool.mul_eq_and]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem pauliZSingle_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    pauliZSingle j y x = if y = x then (signVal (x j) : ℂ) else 0 := by
  rw [pauliZSingle_eq_pauliZPow, pauliZPow_apply, single_dot_bool]

private theorem pauliXSingle_apply_add {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    pauliXSingle j y x = if x = y + Pi.single j true then 1 else 0 := by
  rw [pauliXSingle_eq_pauliXPow, pauliXPow_apply]

private theorem add_single_eq_update {n : ℕ} (y : Fin n → Bool) (j : Fin n) :
    y + Pi.single j true = Function.update y j (!y j) := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self, Bool.add_eq_xor]
    cases y i <;> rfl
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, Function.update_of_ne hij]
    exact add_zero (y i)

theorem placeH_matrix_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ i, i ≠ j → y i = x i then
        (if y j && x j then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rw [placeH, PlacedGate.matrix_apply, Gate.hadamard_apply]
  have hcond : (∀ i, (¬∃ a : Fin 1, wire1 j a = i) → y i = x i) ↔ (∀ i, i ≠ j → y i = x i) := by
    constructor <;> intro h i hi <;> apply h i
    · rintro ⟨_, rfl⟩; exact hi rfl
    · intro heq; exact hi ⟨0, heq.symm⟩
  exact if_congr hcond rfl rfl

theorem placeH_isHermitian {n : ℕ} (j : Fin n) :
    ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [Matrix.conjTranspose_apply, placeH_matrix_apply, placeH_matrix_apply]
  have hsymm : (∀ i, i ≠ j → x i = y i) ↔ (∀ i, i ≠ j → y i = x i) :=
    ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  rw [if_congr hsymm rfl rfl]
  by_cases h : ∀ i, i ≠ j → y i = x i
  · rw [ite_eq_left h, ite_eq_left h]
    cases y j <;> cases x j <;> simp [Complex.conj_ofReal]
  · rw [ite_eq_right h, ite_eq_right h, star_zero]

private theorem placeH_conj_pauliZSingle {n : ℕ} (j r : Fin n) :
    ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle r *
        ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      if r = j then pauliXSingle j else pauliZSingle r := by
  rw [placeH_isHermitian]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (placeH j).matrix.1
  have hH (a b : Fin n → Bool) :
      H a b = if ∀ i, i ≠ j → a i = b i then
        (if a j && b j then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
    placeH_matrix_apply j a b
  ext y x
  have hmul : (H * pauliZSingle r * H) y x =
      ∑ z : Fin n → Bool, H y z * (signVal (z r) : ℂ) * H z x := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [pauliZSingle_apply]
    · intro w _ hw
      simp [pauliZSingle_apply, hw]
    · simp
  rw [hmul]
  by_cases hrest : ∀ i, i ≠ j → y i = x i
  · have hsum_bool : (∑ z : Fin n → Bool, H y z * (signVal (z r) : ℂ) * H z x) =
        ∑ b : Bool,
          H y (Function.update y j b) * (signVal (Function.update y j b r) : ℂ) *
            H (Function.update y j b) x := by
      have hsupp : ∀ z : Fin n → Bool,
          (z ≠ Function.update y j false ∧ z ≠ Function.update y j true) →
            H y z * (signVal (z r) : ℂ) * H z x = 0 := by
        intro z ⟨hf, ht⟩
        have hne : ¬∀ i, i ≠ j → y i = z i := by
          intro h
          cases hz : z j
          · apply hf; ext i; by_cases hij : i = j
            · subst hij; simp [hz]
            · simp [Function.update_of_ne hij, (h i hij).symm]
          · apply ht; ext i; by_cases hij : i = j
            · subst hij; simp [hz]
            · simp [Function.update_of_ne hij, (h i hij).symm]
        simp [H, placeH_matrix_apply, hne]
      rw [Fintype.sum_bool]
      have hne_ft : Function.update y j true ≠ Function.update y j false := by
        intro h
        have := congrFun h j
        simp at this
      rw [← Finset.sum_subset (s₁ := {Function.update y j true, Function.update y j false})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_ft]
      · intro z _ hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact hsupp z ⟨hz.2, hz.1⟩
    rw [hsum_bool, Fintype.sum_bool]
    have hrest_upd (b : Bool) : ∀ i, i ≠ j → Function.update y j b i = x i := fun i hi ↦ by
      rw [Function.update_of_ne hi]; exact hrest i hi
    have hrest_y (b : Bool) : ∀ i, i ≠ j → y i = Function.update y j b i := fun i hi ↦ by
      rw [Function.update_of_ne hi]
    simp only [hH, Function.update_self]
    rw [ite_eq_left (hrest_y true), ite_eq_left (hrest_upd true),
      ite_eq_left (hrest_y false), ite_eq_left (hrest_upd false)]
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte, Function.update_self, pauliXSingle_apply_add, add_single_eq_update]
      have hupd_iff : (x = Function.update y r (!y r)) ↔ (x r = !y r) := by
        constructor
        · rintro rfl; simp
        · intro hx; ext i; by_cases hi : i = r
          · subst hi; simp [hx]
          · simp [Function.update_of_ne hi, (hrest i hi).symm]
      rw [if_congr hupd_iff rfl rfl]
      cases y r <;> cases x r <;>
        simp only [Bool.and_self, Bool.and_true, Bool.and_false,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          signVal_true, signVal_false, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_one,
          one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;>
        (first | linear_combination 2 * h2 | linear_combination -2 * h2 | ring)
    · simp only [hrj, ↓reduceIte, Function.update_of_ne hrj, pauliZSingle_apply]
      have heq_iff : (y = x) ↔ (y j = x j) := by
        constructor
        · rintro rfl; rfl
        · intro h; ext i; by_cases hi : i = j
          · subst hi; exact h
          · exact hrest i hi
      rw [if_congr heq_iff rfl rfl]
      have hxr : y r = x r := hrest r hrj
      rw [hxr]
      cases y j <;> cases x j <;> cases x r <;>
        simp only [Bool.and_self, Bool.and_true, Bool.and_false,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, signVal_true, signVal_false,
          Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_one, one_mul, mul_one, neg_mul,
          mul_neg, neg_neg] <;>
        (first | linear_combination 2 * h2 | linear_combination -2 * h2 | ring)
  · have hzero : ∑ z : Fin n → Bool, H y z * (signVal (z r) : ℂ) * H z x = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hyz : ∀ i, i ≠ j → y i = z i
      · have hzx : ¬∀ i, i ≠ j → z i = x i := fun h ↦ hrest fun i hi ↦ (hyz i hi).trans (h i hi)
        simp [hH, hzx]
      · simp [hH, hyz]
    rw [hzero]
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte, pauliXSingle_apply_add, add_single_eq_update]
      have hne : x ≠ Function.update y r (!y r) := by
        intro h; apply hrest; intro i hi
        have := congrFun h i
        simp [Function.update_of_ne hi] at this
        exact this.symm
      simp [hne]
    · simp only [hrj, ↓reduceIte, pauliZSingle_apply]
      have hne : y ≠ x := fun h ↦ hrest fun i _ ↦ congrFun h i
      simp [hne]

private theorem placeH_conj_pauliXSingle {n : ℕ} (j r : Fin n) :
    ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle r *
        ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      if r = j then pauliZSingle j else pauliXSingle r := by
  set H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (placeH j).matrix.1
  have hH (a b : Fin n → Bool) :
      H a b = if ∀ i, i ≠ j → a i = b i then
        (if a j && b j then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
    placeH_matrix_apply j a b
  have hHsq : H * H = 1 := by
    have h : H * star H = 1 := Matrix.mem_unitaryGroup_iff.mp (placeH j).matrix.2
    rw [Matrix.star_eq_conjTranspose, placeH_isHermitian] at h
    exact h
  by_cases hrj : r = j
  · subst hrj
    simp only [↓reduceIte]
    have hZ := placeH_conj_pauliZSingle r r
    simp only [↓reduceIte, placeH_isHermitian] at hZ
    rw [placeH_isHermitian]
    change H * pauliXSingle r * H = pauliZSingle r
    rw [← hZ]
    calc H * (H * pauliZSingle r * H) * H
        = (H * H) * pauliZSingle r * (H * H) := by simp only [Matrix.mul_assoc]
      _ = pauliZSingle r := by rw [hHsq, Matrix.one_mul, Matrix.mul_one]
  · simp only [hrj, ↓reduceIte]
    rw [placeH_isHermitian]
    change H * pauliXSingle r * H = pauliXSingle r
    ext y x
    have hmul : (H * pauliXSingle r * H) y x =
        ∑ z : Fin n → Bool, H y (z + Pi.single r true) * H z x := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (z + Pi.single r true)]
      · simp [pauliXSingle_apply_add, Cslib.BitString.add_cancel_right]
      · intro w _ hw
        have hne : z ≠ w + Pi.single r true := fun h ↦ hw (by
          have := congrArg (· + Pi.single r true) h
          simpa [Cslib.BitString.add_cancel_right] using this.symm)
        simp [pauliXSingle_apply_add, hne]
      · simp
    rw [hmul]
    have hinv : ∀ z : Fin n → Bool, H y (z + Pi.single r true) = H (y + Pi.single r true) z := by
      intro z
      simp only [hH, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hrj), add_zero]
      have hc : (∀ i, i ≠ j → y i = z i + (Pi.single r true : Fin n → Bool) i) ↔
          (∀ i, i ≠ j → y i + (Pi.single r true : Fin n → Bool) i = z i) := by
        constructor <;> intro h i hi
        · have h1 := h i hi
          have h2 := congrArg (· + (Pi.single r true : Fin n → Bool) i) h1
          simpa [add_assoc, Bool.add_eq_xor] using h2
        · have h1 := h i hi
          have h2 := congrArg (· + (Pi.single r true : Fin n → Bool) i) h1
          simpa [add_assoc, Bool.add_eq_xor] using h2
      exact if_congr hc rfl rfl
    simp_rw [hinv]
    rw [← Matrix.mul_apply, hHsq, Matrix.one_apply, pauliXSingle_apply_add]
    exact if_congr eq_comm rfl rfl

theorem placeH_mem_cliffordGroup {n : ℕ} (j : Fin n) :
    (placeH j).matrix ∈ cliffordGroup n := by
  apply mem_cliffordGroup_of_conj_pauliZX
  · intro r
    rw [mem_pauliGroup_iff]
    have h := placeH_conj_pauliZSingle j r
    have hcoe : (((placeH j).matrix * pauliZSingleUnitary r * (placeH j).matrix⁻¹ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeH j).matrix : Matrix _ _ ℂ) * pauliZSingle r *
          ((placeH j).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliZSingleUnitary]
      change _ * star ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, h]
    by_cases hrj : r = j
    · exact ⟨0, 0, Pi.single j true, by simp [hrj, pauliXSingle_eq_pauliOp]⟩
    · exact ⟨0, Pi.single r true, 0, by simp [hrj, pauliZSingle_eq_pauliOp]⟩
  · intro r
    rw [mem_pauliGroup_iff]
    have h := placeH_conj_pauliXSingle j r
    have hcoe : (((placeH j).matrix * pauliXSingleUnitary r * (placeH j).matrix⁻¹ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeH j).matrix : Matrix _ _ ℂ) * pauliXSingle r *
          ((placeH j).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliXSingleUnitary]
      change _ * star ((placeH j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, h]
    by_cases hrj : r = j
    · exact ⟨0, Pi.single j true, 0, by simp [hrj, pauliZSingle_eq_pauliOp]⟩
    · exact ⟨0, 0, Pi.single r true, by simp [hrj, pauliXSingle_eq_pauliOp]⟩

private theorem placeS_matrix_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x j then Complex.I else 1) else 0 := by
  rw [placeS, PlacedGate.matrix_apply]
  change (if ∀ i, (¬∃ a : Fin 1, wire1 j a = i) → y i = x i then
      if y j = x j then (if x j then Complex.I else 1) else 0 else 0) = _
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    by_cases h1 : ∀ i, (¬∃ a : Fin 1, wire1 j a = i) → y i = x i
    · rw [ite_eq_left h1]
      by_cases h2 : y j = x j
      · exfalso; apply hyx; ext i; by_cases hij : i = j
        · subst hij; exact h2
        · exact h1 i (fun ⟨_, heq⟩ ↦ hij heq.symm)
      · rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

private theorem placeS_conj_pauliZSingle {n : ℕ} (j r : Fin n) :
    ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle r *
        ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = pauliZSingle r := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [placeS_matrix_apply, pauliZSingle_apply, Matrix.conjTranspose_apply, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx
        cases y j <;> simp [Complex.conj_I]
        ring_nf
        simp
      · simp [hyx]
    · intro w _ hw
      simp [placeS_matrix_apply, Ne.symm hw]
    · simp
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, placeS_matrix_apply, Ne.symm hz]
  · simp

private theorem placeS_conj_pauliXSingle {n : ℕ} (j r : Fin n) :
    ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle r *
        ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      if r = j then pauliOp (Pi.single j true) (Pi.single j true) else pauliXSingle r := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [placeS_matrix_apply, pauliXSingle_apply_add, Matrix.conjTranspose_apply,
        ↓reduceIte]
      by_cases hrj : r = j
      · subst hrj
        simp only [↓reduceIte, pauliOp_apply, dotNat_single_left, Pi.single_eq_same,
          Bool.toNat_true, pow_one, single_dot_bool]
        by_cases hx : x = y + Pi.single r true
        · subst hx
          simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same, Bool.add_eq_xor]
          cases y r <;> simp [signVal, Complex.conj_I]
        · simp [hx]
      · simp only [hrj, ↓reduceIte, pauliXSingle_apply_add]
        by_cases hx : x = y + Pi.single r true
        · subst hx
          simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hrj), add_zero]
          cases y j <;> simp [Complex.conj_I]
        · simp [hx]
    · intro w _ hw
      simp [placeS_matrix_apply, Ne.symm hw]
    · simp
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, placeS_matrix_apply, Ne.symm hz]
  · simp

theorem placeS_mem_cliffordGroup {n : ℕ} (j : Fin n) :
    (placeS j).matrix ∈ cliffordGroup n := by
  apply mem_cliffordGroup_of_conj_pauliZX
  · intro r
    rw [mem_pauliGroup_iff]
    have hcoe : (((placeS j).matrix * pauliZSingleUnitary r * (placeS j).matrix⁻¹ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeS j).matrix : Matrix _ _ ℂ) * pauliZSingle r *
          ((placeS j).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliZSingleUnitary]
      change _ * star ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, placeS_conj_pauliZSingle]
    exact ⟨0, Pi.single r true, 0, by simp [pauliZSingle_eq_pauliOp]⟩
  · intro r
    rw [mem_pauliGroup_iff]
    have hcoe : (((placeS j).matrix * pauliXSingleUnitary r * (placeS j).matrix⁻¹ :
        Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeS j).matrix : Matrix _ _ ℂ) * pauliXSingle r *
          ((placeS j).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliXSingleUnitary]
      change _ * star ((placeS j).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, placeS_conj_pauliXSingle]
    by_cases hrj : r = j
    · exact ⟨0, Pi.single j true, Pi.single j true, by simp [hrj]⟩
    · exact ⟨0, 0, Pi.single r true, by simp [hrj, pauliXSingle_eq_pauliOp]⟩

private def cnotPerm {n : ℕ} (c t : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x t (x t ^^ x c)

private theorem cnotPerm_involutive {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Function.Involutive (cnotPerm c t) := by
  intro x
  ext i
  by_cases hit : i = t
  · subst hit
    simp [cnotPerm, Function.update_of_ne h]
  · simp [cnotPerm, Function.update_of_ne hit]

private theorem cnotPerm_add {n : ℕ} (c t : Fin n) (x y : Fin n → Bool) :
    cnotPerm c t (x + y) = cnotPerm c t x + cnotPerm c t y := by
  ext i
  by_cases hit : i = t
  · subst hit
    simp only [cnotPerm, Function.update_self, Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases y i <;> cases x c <;> cases y c <;> rfl
  · simp [cnotPerm, Function.update_of_ne hit]

private theorem cnotPerm_single {n : ℕ} (c t r : Fin n) (h : c ≠ t) :
    cnotPerm c t (Pi.single r true) =
      if r = c then Pi.single c true + Pi.single t true else Pi.single r true := by
  ext i
  by_cases hrc : r = c
  · subst hrc
    by_cases hit : i = t
    · subst hit
      simp [cnotPerm, Pi.single_eq_of_ne (Ne.symm h), Bool.zero_eq_false]
    · simp [cnotPerm, Function.update_of_ne hit, Pi.single_eq_of_ne hit]
  · simp only [hrc, ↓reduceIte]
    by_cases hit : i = t
    · subst hit
      simp [cnotPerm, Pi.single_eq_of_ne (Ne.symm hrc), Bool.zero_eq_false]
    · simp [cnotPerm, Function.update_of_ne hit]

private theorem placeCNOT_matrix_apply {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (y x : Fin n → Bool) :
    ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = cnotPerm c t x then 1 else 0 := by
  rw [placeCNOT, PlacedGate.matrix_apply, Gate.cnot_apply]
  have hcond :
      ((∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ∧
        y ∘ wire2 c t h =
          Function.update (x ∘ wire2 c t h) 1 ((x ∘ wire2 c t h) 1 ^^ (x ∘ wire2 c t h) 0)) ↔
      y = cnotPerm c t x := by
    constructor
    · rintro ⟨hrest, hwire⟩
      ext i
      by_cases hic : i = c
      · subst hic
        have h0 := congrFun hwire 0
        simpa [wire2_zero, cnotPerm, Function.update_of_ne h] using h0
      · by_cases hit : i = t
        · subst hit
          have h1 := congrFun hwire 1
          simpa [wire2_zero, wire2_one, cnotPerm, Function.update_self] using h1
        · have hno : ¬∃ a : Fin 2, wire2 c t h a = i := by
            rintro ⟨a, ha⟩
            fin_cases a
            · exact hic (wire2_zero c t h ▸ ha).symm
            · exact hit (wire2_one c t h ▸ ha).symm
          simpa [cnotPerm, Function.update_of_ne hit] using hrest i hno
    · rintro rfl
      refine ⟨?_, ?_⟩
      · intro j hj
        have hjt : j ≠ t := fun heq ↦ hj ⟨1, by rw [wire2_one, heq]⟩
        simp [cnotPerm, Function.update_of_ne hjt]
      · ext a
        fin_cases a
        · simp [wire2_zero, cnotPerm, Function.update_of_ne h]
        · simp [wire2_zero, wire2_one, cnotPerm, Function.update_self]
  by_cases hy : y = cnotPerm c t x
  · have ⟨h1, h2⟩ := hcond.mpr hy
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hy]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y ∘ wire2 c t h =
          Function.update (x ∘ wire2 c t h) 1 ((x ∘ wire2 c t h) 1 ^^ (x ∘ wire2 c t h) 0)
      · exact absurd (hcond.mp ⟨h1, h2⟩) hy
      · rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

theorem placeCNOT_matrix_apply_update {n : ℕ} (c t : Fin n) (h : c ≠ t)
    (y x : Fin n → Bool) :
    ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x t (x t ^^ x c) then 1 else 0 :=
  placeCNOT_matrix_apply c t h y x

theorem placeCNOT_isHermitian {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [Matrix.conjTranspose_apply, placeCNOT_matrix_apply, placeCNOT_matrix_apply]
  have hiff : (x = cnotPerm c t y) ↔ (y = cnotPerm c t x) :=
    ⟨fun hx ↦ by rw [hx, cnotPerm_involutive c t h], fun hy ↦ by rw [hy, cnotPerm_involutive c t h]⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

private theorem placeCNOT_conj_pauliZSingle {n : ℕ} (c t r : Fin n) (h : c ≠ t) :
    ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliZSingle r *
        ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      if r = t then pauliOp (Pi.single c true + Pi.single t true) 0 else pauliZSingle r := by
  rw [placeCNOT_isHermitian]
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm c t x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm c t y)]
    · rw [placeCNOT_matrix_apply, placeCNOT_matrix_apply, cnotPerm_involutive c t h]
      simp only [↓reduceIte, one_mul, mul_one, pauliZSingle_apply]
      have hinv_eq : (cnotPerm c t y = cnotPerm c t x) ↔ y = x :=
        (cnotPerm_involutive c t h).injective.eq_iff
      rw [if_congr hinv_eq rfl rfl]
      by_cases hrt : r = t
      · subst hrt
        simp only [↓reduceIte, pauliOp_apply, dotNat_zero_right, pow_zero, one_mul, add_zero]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, cnotPerm, Function.update_self]
          have hdot : (Pi.single c true + Pi.single r true) ⬝ᵥ y = (y r ^^ y c) := by
            rw [add_dotProduct, single_dot_bool, single_dot_bool, Bool.add_eq_xor, Bool.xor_comm]
          rw [hdot]
        · simp [hyx, Ne.symm hyx]
      · simp only [hrt, ↓reduceIte, pauliZSingle_apply]
        by_cases hyx : y = x
        · subst hyx
          simp [cnotPerm, Function.update_of_ne hrt]
        · simp [hyx]
    · intro w _ hw
      have hne : y ≠ cnotPerm c t w := fun heq ↦ hw (by rw [heq, cnotPerm_involutive c t h])
      simp [placeCNOT_matrix_apply, hne]
    · simp
  · intro z _ hz
    simp [placeCNOT_matrix_apply, hz]
  · simp

private theorem placeCNOT_conj_pauliXSingle {n : ℕ} (c t r : Fin n) (h : c ≠ t) :
    ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliXSingle r *
        ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      if r = c then pauliOp 0 (Pi.single c true + Pi.single t true) else pauliXSingle r := by
  rw [placeCNOT_isHermitian]
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm c t x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (cnotPerm c t y)]
    · rw [placeCNOT_matrix_apply, placeCNOT_matrix_apply, cnotPerm_involutive c t h]
      simp only [↓reduceIte, one_mul, mul_one, pauliXSingle_apply_add]
      have hlin : (cnotPerm c t x = cnotPerm c t y + Pi.single r true) ↔
          x = y + cnotPerm c t (Pi.single r true) := by
        constructor
        · intro heq
          have h1 := congrArg (cnotPerm c t) heq
          rw [cnotPerm_involutive c t h, cnotPerm_add, cnotPerm_involutive c t h] at h1
          exact h1
        · intro heq
          rw [heq, cnotPerm_add, cnotPerm_involutive c t h]
      rw [if_congr hlin rfl rfl, cnotPerm_single c t r h]
      by_cases hrc : r = c
      · simp only [hrc, ↓reduceIte, pauliOp_apply, dotNat_zero_left, pow_zero, one_mul,
          zero_dotProduct]
        have h0 : signVal (0 : Bool) = 1 := signVal_false
        rw [h0, Complex.ofReal_one]
      · simp [hrc, pauliXSingle_apply_add]
    · intro w _ hw
      have hne : y ≠ cnotPerm c t w := fun heq ↦ hw (by rw [heq, cnotPerm_involutive c t h])
      simp [placeCNOT_matrix_apply, hne]
    · simp
  · intro z _ hz
    simp [placeCNOT_matrix_apply, hz]
  · simp

theorem placeCNOT_mem_cliffordGroup {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placeCNOT c t h).matrix ∈ cliffordGroup n := by
  apply mem_cliffordGroup_of_conj_pauliZX
  · intro r
    rw [mem_pauliGroup_iff]
    have hcoe : (((placeCNOT c t h).matrix * pauliZSingleUnitary r *
        (placeCNOT c t h).matrix⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeCNOT c t h).matrix : Matrix _ _ ℂ) * pauliZSingle r *
          ((placeCNOT c t h).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliZSingleUnitary]
      change _ * star ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, placeCNOT_conj_pauliZSingle]
    by_cases hrt : r = t
    · exact ⟨0, Pi.single c true + Pi.single t true, 0, by simp [hrt]⟩
    · exact ⟨0, Pi.single r true, 0, by simp [hrt, pauliZSingle_eq_pauliOp]⟩
  · intro r
    rw [mem_pauliGroup_iff]
    have hcoe : (((placeCNOT c t h).matrix * pauliXSingleUnitary r *
        (placeCNOT c t h).matrix⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((placeCNOT c t h).matrix : Matrix _ _ ℂ) * pauliXSingle r *
          ((placeCNOT c t h).matrix : Matrix _ _ ℂ)ᴴ := by
      simp only [Submonoid.coe_mul, coe_pauliXSingleUnitary]
      change _ * star ((placeCNOT c t h).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = _
      rw [Matrix.star_eq_conjTranspose]
    rw [hcoe, placeCNOT_conj_pauliXSingle]
    by_cases hrc : r = c
    · exact ⟨0, 0, Pi.single c true + Pi.single t true, by simp [hrc]⟩
    · exact ⟨0, 0, Pi.single r true, by simp [hrc, pauliXSingle_eq_pauliOp]⟩

/-- Any placed gate from `cliffordGateSet` evaluates to an element of `cliffordGroup n`. -/
theorem placedGate_mem_cliffordGroup {n : ℕ} (g : PlacedGate n)
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordGateSet) :
    g.matrix ∈ cliffordGroup n := by
  rcases g with ⟨k, G, w⟩
  simp only [cliffordGateSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.injEq] at hg
  rcases hg with ⟨rfl, hG⟩ | ⟨rfl, hG⟩ | ⟨rfl, hG⟩
  · have hG' : G = Gate.hadamard := eq_of_heq hG
    subst hG'
    have hw : w = wire1 (w 0) := by ext i; rw [Fin.eq_zero i]; rfl
    rw [hw]
    exact placeH_mem_cliffordGroup (w 0)
  · have hG' : G = gatePhaseS := eq_of_heq hG
    subst hG'
    have hw : w = wire1 (w 0) := by ext i; rw [Fin.eq_zero i]; rfl
    rw [hw]
    exact placeS_mem_cliffordGroup (w 0)
  · have hG' : G = Gate.cnot := eq_of_heq hG
    subst hG'
    have hne : w 0 ≠ w 1 := fun heq ↦ by
      have := w.injective heq
      omega
    have hw : w = wire2 (w 0) (w 1) hne := by
      ext i; fin_cases i <;> rfl
    rw [hw]
    exact placeCNOT_mem_cliffordGroup (w 0) (w 1) hne

/-- Every circuit built from the elementary Clifford gate set `{H, S, CNOT}` evaluates to an
element of `cliffordGroup n`. -/
theorem circuit_matrix_mem_cliffordGroup {n : ℕ} (C : Circuit n)
    (hC : C.IsOver cliffordGateSet) : C.matrix ∈ cliffordGroup n := by
  induction C with
  | nil =>
    rw [Circuit.matrix_nil]
    exact (cliffordGroup n).one_mem
  | cons g t ih =>
    rw [Circuit.matrix_cons]
    refine (cliffordGroup n).mul_mem (ih fun x hx ↦ hC x (List.mem_cons_of_mem g hx)) ?_
    exact placedGate_mem_cliffordGroup g (hC g List.mem_cons_self)

/-! ### Explicit symplectic matrices of `H`, `S`, `CNOT`, and `CZ` -/

/-- Symplectic matrix of a single-qubit Hadamard gate `H_j`: swaps basis coordinates
`Sum.inl j` and `Sum.inr j`. -/
def sympHMat {n : ℕ} (j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks
    (1 + Matrix.single j j 1)
    (Matrix.single j j 1)
    (Matrix.single j j 1)
    (1 + Matrix.single j j 1)

theorem sympHMat_eq {n : ℕ} (j : Fin n) :
    sympHMat j = Matrix.fromBlocks (1 + Matrix.single j j 1) (Matrix.single j j 1)
      (Matrix.single j j 1) (1 + Matrix.single j j 1) := by
  rfl

/-- Symplectic matrix of a single-qubit phase gate `S_j`: `[[I, e_{jj}], [0, I]]`. -/
def sympSMat {n : ℕ} (j : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 1 (Matrix.single j j 1) 0 1

theorem sympSMat_eq {n : ℕ} (j : Fin n) :
    sympSMat j = Matrix.fromBlocks 1 (Matrix.single j j 1) 0 1 := by
  rfl

/-- Elementary `ZMod 2` transvection `E_{c, t} = I + e_{t, c}` (adds row `c` into row `t`). -/
def elemTransvection {n : ℕ} (c t : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  1 + Matrix.single t c 1

theorem elemTransvection_eq {n : ℕ} (c t : Fin n) :
    elemTransvection c t = 1 + Matrix.single t c 1 := by
  rfl

/-- Symplectic matrix of `CNOT_{c → t}`: `[[Eᵀ, 0], [0, E]]` where `E = I + e_{t, c}`. -/
def sympCNOTMat {n : ℕ} (c t : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks (elemTransvection c t)ᵀ 0 0 (elemTransvection c t)

theorem sympCNOTMat_eq {n : ℕ} (c t : Fin n) :
    sympCNOTMat c t = Matrix.fromBlocks (elemTransvection c t)ᵀ 0 0 (elemTransvection c t) := by
  rfl

/-- Symplectic matrix of `CZ_{j, k}`: `[[I, e_{j,k} + e_{k,j}], [0, I]]`. -/
def sympCZMat {n : ℕ} (j k : Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2) :=
  Matrix.fromBlocks 1 (Matrix.single j k 1 + Matrix.single k j 1) 0 1

theorem sympCZMat_eq {n : ℕ} (j k : Fin n) :
    sympCZMat j k = Matrix.fromBlocks 1 (Matrix.single j k 1 + Matrix.single k j 1) 0 1 := by
  rfl

private theorem bitEquiv_symm_single {n : ℕ} (a b : Fin n) :
    bitEquiv.symm ((Pi.single a true : Fin n → Bool) b) = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [h]

theorem cliffordSymplectic_placeH {n : ℕ} (j : Fin n) :
    (cliffordSymplectic n ⟨(placeH j).matrix, placeH_mem_cliffordGroup j⟩).1 = sympHMat j := by
  have h := cliffordSymplecticMatrix_eq_of_conj
    ⟨(placeH j).matrix, placeH_mem_cliffordGroup j⟩
    (fun r ↦ if r = j then 0 else Pi.single r true)
    (fun r ↦ if r = j then Pi.single j true else 0)
    (fun r ↦ if r = j then Pi.single j true else 0)
    (fun r ↦ if r = j then 0 else Pi.single r true)
    0 0
    (fun r ↦ by
      rw [placeH_conj_pauliZSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul]
      split_ifs <;> simp [pauliXSingle_eq_pauliOp, pauliZSingle_eq_pauliOp])
    (fun r ↦ by
      rw [placeH_conj_pauliXSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul]
      split_ifs <;> simp [pauliXSingle_eq_pauliOp, pauliZSingle_eq_pauliOp])
  rw [h]
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl r =>
      simp only [sympHMat, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, ite_apply, apply_ite ⇑bitEquiv.symm,
        Pi.zero_apply, map_zero, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)
    | inr r =>
      simp only [sympHMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.single_apply,
        ite_apply, apply_ite ⇑bitEquiv.symm, Pi.zero_apply, map_zero, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)
  | inr i =>
    cases y with
    | inl r =>
      simp only [sympHMat, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.single_apply,
        ite_apply, apply_ite ⇑bitEquiv.symm, Pi.zero_apply, map_zero, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)
    | inr r =>
      simp only [sympHMat, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, ite_apply, apply_ite ⇑bitEquiv.symm,
        Pi.zero_apply, map_zero, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)

theorem cliffordSymplectic_placeS {n : ℕ} (j : Fin n) :
    (cliffordSymplectic n ⟨(placeS j).matrix, placeS_mem_cliffordGroup j⟩).1 = sympSMat j := by
  have h := cliffordSymplecticMatrix_eq_of_conj
    ⟨(placeS j).matrix, placeS_mem_cliffordGroup j⟩
    (fun r ↦ Pi.single r true) (fun _ ↦ 0)
    (fun r ↦ if r = j then Pi.single j true else 0) (fun r ↦ Pi.single r true)
    0 0
    (fun r ↦ by
      rw [placeS_conj_pauliZSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul, pauliZSingle_eq_pauliOp])
    (fun r ↦ by
      rw [placeS_conj_pauliXSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul]
      split_ifs with hrj
      · subst hrj; rfl
      · simp [pauliXSingle_eq_pauliOp])
  rw [h]
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl r =>
      simp only [sympSMat, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.one_apply,
        bitEquiv_symm_single]
    | inr r =>
      simp only [sympSMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.single_apply,
        ite_apply, apply_ite ⇑bitEquiv.symm, Pi.zero_apply, map_zero, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)
  | inr i =>
    cases y with
    | inl r => simp [sympSMat]
    | inr r =>
      simp only [sympSMat, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply,
        bitEquiv_symm_single]

theorem cliffordSymplectic_placeCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (cliffordSymplectic n ⟨(placeCNOT c t h).matrix, placeCNOT_mem_cliffordGroup c t h⟩).1 =
      sympCNOTMat c t := by
  have hS := cliffordSymplecticMatrix_eq_of_conj
    ⟨(placeCNOT c t h).matrix, placeCNOT_mem_cliffordGroup c t h⟩
    (fun r ↦ if r = t then Pi.single c true + Pi.single t true else Pi.single r true)
    (fun _ ↦ 0) (fun _ ↦ 0)
    (fun r ↦ if r = c then Pi.single c true + Pi.single t true else Pi.single r true)
    0 0
    (fun r ↦ by
      rw [placeCNOT_conj_pauliZSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul]
      split_ifs <;> simp [pauliZSingle_eq_pauliOp])
    (fun r ↦ by
      rw [placeCNOT_conj_pauliXSingle]
      have h0 : signVal (0 : Bool) = 1 := signVal_false
      rw [Pi.zero_apply, h0, Complex.ofReal_one, one_smul]
      split_ifs <;> simp [pauliXSingle_eq_pauliOp])
  rw [hS]
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl r =>
      simp only [sympCNOTMat, elemTransvection, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        ite_apply, apply_ite ⇑bitEquiv.symm, Pi.add_apply, map_add, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)
    | inr r => simp [sympCNOTMat]
  | inr i =>
    cases y with
    | inl r => simp [sympCNOTMat]
    | inr r =>
      simp only [sympCNOTMat, elemTransvection, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        ite_apply, apply_ite ⇑bitEquiv.symm, Pi.add_apply, map_add, bitEquiv_symm_single]
      split_ifs <;> first | rfl | (exfalso; grind)

theorem cliffordSymplectic_czCircuit {n : ℕ} (j k : Fin n) (h : j ≠ k) :
    (cliffordSymplectic n
        ⟨(czCircuit j k h).matrix,
          circuit_matrix_mem_cliffordGroup _ (czCircuit_isOver j k h)⟩).1 =
      sympCZMat j k := by
  have hmat :
      (⟨(czCircuit j k h).matrix,
          circuit_matrix_mem_cliffordGroup _ (czCircuit_isOver j k h)⟩ : cliffordGroup n) =
        ⟨(placeH k).matrix, placeH_mem_cliffordGroup k⟩ *
          ⟨(placeCNOT j k h).matrix, placeCNOT_mem_cliffordGroup j k h⟩ *
          ⟨(placeH k).matrix, placeH_mem_cliffordGroup k⟩ := by
    apply Subtype.ext
    simp [czCircuit, Circuit.matrix_cons, Circuit.matrix_nil, mul_assoc]
  rw [hmat, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
    cliffordSymplectic_placeH, cliffordSymplectic_placeCNOT]
  set P : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single k k 1
  set Q : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + P
  set Sjk : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single j k 1
  set Skj : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single k j 1
  have hchar2 (A : Matrix (Fin n) (Fin n) (ZMod 2)) : A + A = 0 := by
    ext a b
    have : ∀ z : ZMod 2, z + z = 0 := by decide
    exact this _
  have hPP : P * P = P := by simp [P]
  have hPQ : P * Q = 0 := by simp only [Q, Matrix.mul_add, Matrix.mul_one, hPP, hchar2]
  have hQP : Q * P = 0 := by simp only [Q, Matrix.add_mul, Matrix.one_mul, hPP, hchar2]
  have hQQ : Q * Q = Q := by simp only [Q, Matrix.mul_add, Matrix.mul_one, hQP, add_zero]
  have hSjkP : Sjk * P = Sjk := by simp [Sjk, P]
  have hPSjk : P * Sjk = 0 := by simp [Sjk, P, Ne.symm h]
  have hSkjP : Skj * P = 0 := by simp [Skj, P, h]
  have hPSkj : P * Skj = Skj := by simp [Skj, P]
  have hSjkQ : Sjk * Q = 0 := by simp only [Q, Matrix.mul_add, Matrix.mul_one, hSjkP, hchar2]
  have hQSkj : Q * Skj = 0 := by simp only [Q, Matrix.add_mul, Matrix.one_mul, hPSkj, hchar2]
  have hSkjQ : Skj * Q = Skj := by simp only [Q, Matrix.mul_add, Matrix.mul_one, hSkjP, add_zero]
  have hQSjk : Q * Sjk = Sjk := by simp only [Q, Matrix.add_mul, Matrix.one_mul, hPSjk, add_zero]
  have hEt : (elemTransvection j k)ᵀ = 1 + Sjk := by
    simp [elemTransvection, Sjk, Matrix.transpose_add, Matrix.transpose_single]
  have hE : elemTransvection j k = 1 + Skj := rfl
  have hsympH : sympHMat k = Matrix.fromBlocks Q P P Q := rfl
  have hsympC : sympCNOTMat j k = Matrix.fromBlocks (1 + Sjk) 0 0 (1 + Skj) := by
    rw [sympCNOTMat, hEt, hE]
  rw [hsympH, hsympC, sympCZMat, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · calc (Q * (1 + Sjk) + P * 0) * Q + (Q * 0 + P * (1 + Skj)) * P
        = (Q + Sjk) * Q + (P + Skj) * P := by
          simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_one,
            hQSjk, hPSkj]
      _ = Q + P := by
          simp only [Matrix.add_mul, hQQ, hSjkQ, hPP, hSkjP, add_zero]
      _ = 1 := by
          simp only [Q, add_assoc, hchar2, add_zero]
  · calc (Q * (1 + Sjk) + P * 0) * P + (Q * 0 + P * (1 + Skj)) * Q
        = (Q + Sjk) * P + (P + Skj) * Q := by
          simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_one,
            hQSjk, hPSkj]
      _ = Sjk + Skj := by
          simp only [Matrix.add_mul, hQP, hSjkP, hPQ, hSkjQ, zero_add]
  · calc (P * (1 + Sjk) + Q * 0) * Q + (P * 0 + Q * (1 + Skj)) * P
        = P * Q + Q * P := by
          simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_one,
            hPSjk, hQSkj]
      _ = 0 := by rw [hPQ, hQP, add_zero]
  · calc (P * (1 + Sjk) + Q * 0) * P + (P * 0 + Q * (1 + Skj)) * Q
        = P * P + Q * Q := by
          simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_add, Matrix.mul_one,
            hPSjk, hQSkj]
      _ = 1 := by
          rw [hPP, hQQ]
          simp only [Q, add_comm P (1 + P), add_assoc, hchar2, add_zero]

end Papers.arxiv_2505_08069
