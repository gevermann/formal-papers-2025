module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.QPECircuit
public import Papers.arxiv_2512_10247.QueryCircuit
public import Papers.arxiv_2512_10247.SymmetricQPE

/-!
# Coarse Sign Detection Stage for Catalytic Tomography (`arXiv:2512.10247`)

This module formalizes Stage 1 (coarse sign detection) of the catalytic ground state tomography
circuit from Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"*
(`arXiv:2512.10247`, Section 3.2):
running `K₁`-fold symmetric QPE at coarse precision `M₁ = 13` (`N₁ = 27`), XORing the majority
sign vote into a sign qubit `S`, and uncomputing the coarse register `C` so that eigenbranches
with phases `+θ` and `-θ` (`θ ∈ [π/3, 2π/3]`) are coherently labeled by `|false⟩` and `|true⟩`.

## Main definitions

* `signVote`: majority sign vote on the coarse QPE register `Fin K₁ → Fin 27`.
* `signXorMatrix`, `signXorStep`: reversible sign-XOR gate on `(S, C)`.
* `step1CoreCircuit`: Stage 1 query circuit `U₁ᴴ X_sign U₁` on `Bool × ((Fin K₁ → Fin 27) × α_w)`.
* `step1WireEquiv`: wire equivalence isolating the sign qubit `S` and coarse register `C`.

## Main results

* `circuitBlockEncodingCalls_step1CoreCircuit`, `circuitEvolutionTime_step1CoreCircuit_le`:
  exact call-count and evolution-time bounds for Stage 1.
* `step1CoreCircuit_approx`: Stage 1 coherent sign-labeling error bound
  `26 K₁ η_w + √2 exp(-K₁ / 16)`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix

section SignDetection

/-- Majority sign vote on the coarse QPE register `Fin K₁ → Fin 27`: returns `true` iff strictly
more than `K₁ / 2` outcomes lie in the negative-phase half `{14, ..., 26}`. -/
def signVote (K₁ : ℕ) (x : Fin K₁ → Fin 27) : Bool :=
  majorityBool fun r : Fin K₁ ↦ decide (14 ≤ (x r).val)

/-- Reversible sign-XOR gate `|s, x⟩ ↦ |s ⊕ signVote K₁ x, x⟩` on `Bool × (Fin K₁ → Fin 27)`. -/
def signXorMatrix (K₁ : ℕ) :
    Matrix (Bool × (Fin K₁ → Fin 27)) (Bool × (Fin K₁ → Fin 27)) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 ∧ p.1 = xor q.1 (signVote K₁ q.2) then 1 else 0

/-- `signXorMatrix K₁` is Hermitian (a self-inverse permutation matrix). -/
theorem isHermitian_signXorMatrix (K₁ : ℕ) : (signXorMatrix K₁).IsHermitian := by
  ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
  simp only [Matrix.conjTranspose_apply, signXorMatrix, Matrix.of_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    cases s₁ <;> cases s₂ <;> cases signVote K₁ x₁ <;> simp
  · have hx' : x₂ ≠ x₁ := Ne.symm hx
    simp [hx, hx']

/-- `signXorMatrix K₁` is unitary. -/
theorem signXorMatrix_mem_unitaryGroup (K₁ : ℕ) :
    signXorMatrix K₁ ∈ Matrix.unitaryGroup (Bool × (Fin K₁ → Fin 27)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (isHermitian_signXorMatrix K₁).eq]
  ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
  simp only [Matrix.mul_apply, signXorMatrix, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (xor s₁ (signVote K₁ x₁))]
  · rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂
      · subst hx
        cases s₁ <;> cases s₂ <;> cases signVote K₁ x₁ <;> simp
      · simp [hx]
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x₁ = x
    · subst hx
      have hne : s₁ ≠ xor s (signVote K₁ x₁) := by
        intro heq; apply hs
        subst heq; cases s <;> cases signVote K₁ x₁ <;> rfl
      simp [hne]
    · simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Positive-phase margin at `M₁ = 13` (`N₁ = 27`): if `θ ∈ [π/3, 2π/3]` and
`distToTwoPiZ (2π y / 27 - θ) ≤ 8π / 27`, then `y.val < 14`. -/
theorem signMargin_pos {θ : ℝ} (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3)
    {y : Fin 27} (hd : distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (27 : ℝ) - θ) ≤
      8 * Real.pi / (27 : ℝ)) :
    decide (14 ≤ y.val) = false := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_eq_distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (27 : ℝ) - θ)
  rw [← hk, abs_le] at hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_lt : (y.val : ℝ) ≤ 26 := by exact_mod_cast (by omega : y.val ≤ 26)
  have hy_nn : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < 1 := by exact_mod_cast hk_lt
    omega
  subst hk0
  simp only [Int.cast_zero, mul_zero, sub_zero] at hd
  have hy13 : (y.val : ℝ) ≤ 13 := by nlinarith
  have hnat : y.val ≤ 13 := by exact_mod_cast hy13
  exact decide_eq_false (by omega)

/-- Negative-phase margin at `M₁ = 13` (`N₁ = 27`): if `θ ∈ [π/3, 2π/3]` and
`distToTwoPiZ (2π y / 27 - (-θ)) ≤ 8π / 27`, then `14 ≤ y.val`. -/
theorem signMargin_neg {θ : ℝ} (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3)
    {y : Fin 27} (hd : distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (27 : ℝ) - (-θ)) ≤
      8 * Real.pi / (27 : ℝ)) :
    decide (14 ≤ y.val) = true := by
  obtain ⟨k, hk⟩ :=
    exists_int_abs_sub_eq_distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / (27 : ℝ) - (-θ))
  rw [← hk, abs_le] at hd
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_lt : (y.val : ℝ) ≤ 26 := by exact_mod_cast (by omega : y.val ≤ 26)
  have hy_nn : (0 : ℝ) ≤ (y.val : ℝ) := Nat.cast_nonneg _
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 2 := by nlinarith
  have hk1 : k = 1 := by
    have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < 2 := by exact_mod_cast hk_lt
    omega
  subst hk1
  simp only [Int.cast_one, mul_one] at hd
  have hy14 : (14 : ℝ) ≤ (y.val : ℝ) := by nlinarith
  have hnat : 14 ≤ y.val := by exact_mod_cast hy14
  exact decide_eq_true hnat

/-- Wire equivalence associating `(Bool × ((Fin K₁ → Fin 27) × α_w)) × β` with
`(Bool × (Fin K₁ → Fin 27)) × (α_w × β)`. -/
def signXorAncEquiv (K₁ : ℕ) (α_w β : Type*) :
    ((Bool × ((Fin K₁ → Fin 27) × α_w)) × β) ≃ ((Bool × (Fin K₁ → Fin 27)) × (α_w × β)) :=
  ((Equiv.prodAssoc Bool (Fin K₁ → Fin 27) α_w).symm.prodCongr (Equiv.refl β)).trans
    (Equiv.prodAssoc (Bool × (Fin K₁ → Fin 27)) α_w β)

private theorem signXorAncEquiv_apply (K₁ : ℕ) (α_w β : Type*)
    (p : (Bool × ((Fin K₁ → Fin 27) × α_w)) × β) :
    signXorAncEquiv K₁ α_w β p = ((p.1.1, p.1.2.1), (p.1.2.2, p.2)) := by rfl

/-- Single ancilla-gate step implementing `signXorMatrix K₁` on the `(S, C)` registers. -/
def signXorStep {β α_w ι : Type*} [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ : ℕ) : CatalyticStep β (Bool × ((Fin K₁ → Fin 27) × α_w)) ι :=
  let e := signXorAncEquiv K₁ α_w β
  let M : Matrix ((Bool × (Fin K₁ → Fin 27)) × (α_w × β))
      ((Bool × (Fin K₁ → Fin 27)) × (α_w × β)) ℂ :=
    signXorMatrix K₁ ⊗ₖ (1 : Matrix (α_w × β) (α_w × β) ℂ)
  .ancillaGate (Matrix.reindex e.symm e.symm M)
    (reindex_mem_unitaryGroup e.symm
      (kronecker_mem_unitaryGroup (signXorMatrix_mem_unitaryGroup K₁) (Submonoid.one_mem _)))

/-- Stage 1 core circuit on `Bool × ((Fin K₁ → Fin 27) × α_w)`:
coarse `K₁`-fold QPE at `M₁ = 13`, sign-XOR into `S`, and inverse coarse QPE. -/
noncomputable def step1CoreCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    List (CatalyticStep β (Bool × ((Fin K₁ → Fin 27) × α_w)) ι) :=
  let coarse := ctrlLiftCircuit (fun _ : Bool ↦ true) (kFoldSqpeCircuit K₁ 13 cW)
  coarse ++ [signXorStep K₁] ++ adjCircuit coarse

/-- Call count of `step1CoreCircuit K₁ cW` is `52 * K₁ * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_step1CoreCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitBlockEncodingCalls (step1CoreCircuit K₁ cW) =
      52 * K₁ * circuitBlockEncodingCalls cW := by
  simp only [step1CoreCircuit, signXorStep, circuitBlockEncodingCalls_append,
    circuitBlockEncodingCalls_cons, circuitBlockEncodingCalls_nil,
    circuitBlockEncodingCalls_adjCircuit, circuitBlockEncodingCalls_ctrlLiftCircuit,
    circuitBlockEncodingCalls_kFoldSqpeCircuit, CatalyticStep.blockEncodingCalls_ancillaGate]
  ring

/-- Evolution time of `step1CoreCircuit K₁ cW` is at most `52 * K₁ * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_step1CoreCircuit_le {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitEvolutionTime (step1CoreCircuit K₁ cW) ≤
      52 * (K₁ : ℝ) * circuitEvolutionTime cW := by
  simp only [step1CoreCircuit, signXorStep, circuitEvolutionTime_append,
    circuitEvolutionTime_cons, circuitEvolutionTime_nil, circuitEvolutionTime_adjCircuit,
    CatalyticStep.evolutionTime_ancillaGate, add_zero]
  have h1 := (circuitEvolutionTime_ctrlLiftCircuit_le (fun _ : Bool ↦ true)
    (kFoldSqpeCircuit K₁ 13 cW)).trans (circuitEvolutionTime_kFoldSqpeCircuit_le K₁ 13 cW)
  norm_num at h1
  linarith

/-- Wire equivalence splitting `((Bool × ((Fin K₁ → Fin 27) × α_w)) × β) × ι` into
`Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))`. -/
def step1WireEquiv (K₁ : ℕ) (α_w β ι : Type*) :
    (((Bool × ((Fin K₁ → Fin 27) × α_w)) × β) × ι) ≃
      (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) :=
  (splitOuterEquiv Bool ((Fin K₁ → Fin 27) × α_w) β ι).trans
    ((Equiv.refl Bool).prodCongr (splitOuterEquiv (Fin K₁ → Fin 27) α_w β ι))

/-- Inverse wire map of `step1WireEquiv`. -/
theorem step1WireEquiv_symm_apply (K₁ : ℕ) (α_w β ι : Type*)
    (p : Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) :
    (step1WireEquiv K₁ α_w β ι).symm p =
      (((p.1, (p.2.1, p.2.2.1.1)), p.2.2.1.2), p.2.2.2) := by
  simp [step1WireEquiv, splitOuterEquiv_symm_apply]

/-- Stage 1 approximation lemma: on an `η_w`-approximate unit eigenstate `w` with eigenphase
`φ = if b_sign then -θ else θ` (`θ ∈ [π/3, 2π/3]`), `step1CoreCircuit K₁ cW` flips the sign qubit
from `false` to `b_sign` and restores the coarse register `C` to `|0⟩`, up to error
`26 * K₁ * η_w + √2 * exp(-K₁ / 16)`. -/
theorem step1CoreCircuit_approx {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (K₁ : ℕ) (cW : List (CatalyticStep β α_w ι))
    {w : EuclideanSpace ℂ ((α_w × β) × ι)} {θ η_w : ℝ} (b_sign : Bool)
    (hw : ‖w‖ = 1) (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3) (hη_w : 0 ≤ η_w)
    (happrox : ‖(evalCircuit H V_A cW).toEuclideanLin w -
        Complex.exp (Complex.I * ((if b_sign then -θ else θ : ℝ) : ℂ)) • w‖ ≤ η_w) :
    let e₁ := step1WireEquiv K₁ α_w β ι
    let V₁ := Matrix.reindex e₁ e₁ (evalCircuit H V_A (step1CoreCircuit K₁ cW))
    let z0C : Fin K₁ → Fin 27 := fun _ ↦ ⟨0, by norm_num⟩
    ‖V₁.toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)) -
      Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)‖ ≤
      26 * (K₁ : ℝ) * η_w + Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by
  intro e₁ V₁ z0C
  set φ : ℝ := if b_sign then -θ else θ
  let eC := splitOuterEquiv (Fin K₁ → Fin 27) α_w β ι
  let U_C := Matrix.reindex eC eC (evalCircuit H V_A (kFoldSqpeCircuit K₁ 13 cW))
  let U₁ := (1 : Matrix Bool Bool ℂ) ⊗ₖ U_C
  let eSC := (Equiv.prodAssoc Bool (Fin K₁ → Fin 27) ((α_w × β) × ι)).symm
  let X_sign := Matrix.reindex eSC.symm eSC.symm
    (signXorMatrix K₁ ⊗ₖ (1 : Matrix ((α_w × β) × ι) ((α_w × β) × ι) ℂ))
  have hU₁_eq : Matrix.reindex e₁ e₁
      (evalCircuit H V_A (ctrlLiftCircuit (fun _ : Bool ↦ true) (kFoldSqpeCircuit K₁ 13 cW))) =
      U₁ := by
    rw [evalCircuit_ctrlLiftCircuit]
    ext ⟨s₁, ⟨x₁, ⟨⟨a₁, b₁⟩, i₁⟩⟩⟩ ⟨s₂, ⟨x₂, ⟨⟨a₂, b₂⟩, i₂⟩⟩⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e₁, step1WireEquiv_symm_apply,
      blockCtrlMatrix_apply, ↓reduceIte, U₁, U_C, eC, splitOuterEquiv_symm_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hs : s₁ = s₂ <;> simp [hs]
  have hX_eq : Matrix.reindex e₁ e₁ (CatalyticStep.eval H V_A (signXorStep K₁)) = X_sign := by
    ext ⟨s₁, ⟨x₁, ⟨⟨a₁, b₁⟩, i₁⟩⟩⟩ ⟨s₂, ⟨x₂, ⟨⟨a₂, b₂⟩, i₂⟩⟩⟩
    simp only [signXorStep, CatalyticStep.eval_ancillaGate, Matrix.reindex_apply,
      Matrix.submatrix_apply, e₁, step1WireEquiv_symm_apply, signXorAncEquiv_apply, X_sign, eSC,
      Equiv.symm_symm, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.ext_iff]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> by_cases h3 : i₁ = i₂ <;>
      simp [h1, h2, h3]
  have hV₁_eq : V₁ = U₁ᴴ * X_sign * U₁ := by
    simp only [V₁, step1CoreCircuit, evalCircuit_append, evalCircuit_cons, evalCircuit_nil,
      Matrix.one_mul, evalCircuit_adjCircuit hH V_A, reindex_mul_self, reindex_conjTranspose_self,
      hU₁_eq, hX_eq, Matrix.mul_assoc]
  have hU₁_unit : U₁ ∈ Matrix.unitaryGroup (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (reindex_mem_unitaryGroup eC (evalCircuit_mem_unitaryGroup hH hV _))
  have hU₁H_unit : U₁ᴴ ∈ Matrix.unitaryGroup (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU₁_unit
  have hX_unit : X_sign ∈ Matrix.unitaryGroup (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) ℂ :=
    reindex_mem_unitaryGroup eSC.symm
      (kronecker_mem_unitaryGroup (signXorMatrix_mem_unitaryGroup K₁) (Submonoid.one_mem _))
  have hU₁_inv : U₁ᴴ * U₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₁_unit
  let q_φ : EuclideanSpace ℂ (Fin K₁ → Fin 27) := tensorPow K₁ (sqpeState 13 φ)
  let Φ_in := Cslib.Quantum.prodState (Cslib.Quantum.ket false)
    (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)
  let Φ_tgt := Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
    (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)
  let Φ_id := Cslib.Quantum.prodState (Cslib.Quantum.ket false) (Cslib.Quantum.prodState q_φ w)
  let Φ_id' := Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) (Cslib.Quantum.prodState q_φ w)
  have hU₁_err : ∀ s : Bool,
      ‖U₁.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket s)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket s) (Cslib.Quantum.prodState q_φ w)‖ ≤
      13 * (K₁ : ℝ) * η_w := by
    intro s
    rw [show U₁ = (1 : Matrix Bool Bool ℂ) ⊗ₖ U_C from rfl, kronecker_toEuclideanLin_prodState,
      toEuclideanLin_one_apply]
    have hsub : Cslib.Quantum.prodState (Cslib.Quantum.ket s)
          (U_C.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket s) (Cslib.Quantum.prodState q_φ w) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket s)
          (U_C.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w) -
            Cslib.Quantum.prodState q_φ w) := by
      ext ⟨b, p⟩; simp [Cslib.Quantum.prodState_apply, mul_sub]
    rw [hsub, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
    have hkf : ‖U_C.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w) -
        Cslib.Quantum.prodState q_φ w‖ ≤ (K₁ : ℝ) * ((13 : ℕ) : ℝ) * η_w :=
      norm_kFoldSqpeCircuit_approx_eigenstate hH hV K₁ 13 cW hη_w happrox
    push_cast at hkf
    linarith
  have hX_err : ‖X_sign.toEuclideanLin Φ_id - Φ_id'‖ ≤ Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by
    have hX_apply : ∀ (s : Bool) (x : Fin K₁ → Fin 27) (g : (α_w × β) × ι),
        (X_sign.toEuclideanLin Φ_id).ofLp (s, (x, g)) =
          (Cslib.Quantum.ket (signVote K₁ x)).ofLp s * (q_φ.ofLp x * w.ofLp g) := by
      intro s x g
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, X_sign, eSC,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_symm_apply,
        Matrix.kroneckerMap_apply, signXorMatrix, Matrix.of_apply, Matrix.one_apply, Φ_id,
        Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single false]
      · rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single g]
          · simp only [↓reduceIte, Bool.false_xor, true_and, one_mul, mul_one]
          · intro g' _ hg'; simp [Ne.symm hg']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun g' _ ↦ ?_
          simp [Ne.symm hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun g' _ ↦ ?_
        simp [hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq : ‖X_sign.toEuclideanLin Φ_id - Φ_id'‖ ^ 2 ≤ 2 * Real.exp (-(K₁ : ℝ) / 8) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hcomm : ∑ s : Bool, ∑ p : (Fin K₁ → Fin 27) × ((α_w × β) × ι),
          ‖(X_sign.toEuclideanLin Φ_id - Φ_id').ofLp (s, p)‖ ^ 2 =
          ∑ x : Fin K₁ → Fin 27,
            (∑ s : Bool, ‖(Cslib.Quantum.ket (signVote K₁ x)).ofLp s -
                (Cslib.Quantum.ket b_sign).ofLp s‖ ^ 2) *
            (‖q_φ.ofLp x‖ ^ 2 * ∑ g : (α_w × β) × ι, ‖w.ofLp g‖ ^ 2) := by
        have hsplit : ∀ s : Bool, ∑ p : (Fin K₁ → Fin 27) × ((α_w × β) × ι),
            ‖(X_sign.toEuclideanLin Φ_id - Φ_id').ofLp (s, p)‖ ^ 2 =
            ∑ x : Fin K₁ → Fin 27, ∑ g : (α_w × β) × ι,
              ‖(X_sign.toEuclideanLin Φ_id - Φ_id').ofLp (s, (x, g))‖ ^ 2 :=
          fun s ↦ Fintype.sum_prod_type _
        simp_rw [hsplit]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hinner : ∀ s : Bool, ∑ g : (α_w × β) × ι,
            ‖(X_sign.toEuclideanLin Φ_id - Φ_id').ofLp (s, (x, g))‖ ^ 2 =
            ‖(Cslib.Quantum.ket (signVote K₁ x)).ofLp s - (Cslib.Quantum.ket b_sign).ofLp s‖ ^ 2 *
              (‖q_φ.ofLp x‖ ^ 2 * ∑ g : (α_w × β) × ι, ‖w.ofLp g‖ ^ 2) := fun s ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [PiLp.sub_apply, hX_apply s x g]
          simp only [Φ_id', Cslib.Quantum.prodState_apply, ← sub_mul, norm_mul, mul_pow]
        simp_rw [hinner, ← Finset.sum_mul]
      rw [hcomm]
      have hw_sq : ∑ g : (α_w × β) × ι, ‖w.ofLp g‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
      simp_rw [hw_sq, mul_one]
      have hbool_diff : ∀ x : Fin K₁ → Fin 27,
          (∑ s : Bool, ‖(Cslib.Quantum.ket (signVote K₁ x)).ofLp s -
              (Cslib.Quantum.ket b_sign).ofLp s‖ ^ 2) =
            if signVote K₁ x = b_sign then 0 else 2 := fun x ↦ by
        rw [Fintype.sum_bool]
        cases signVote K₁ x <;> cases b_sign <;> simp [Cslib.Quantum.ket_apply] <;> norm_num
      simp_rw [hbool_diff]
      have hsum_filt : ∑ x : Fin K₁ → Fin 27,
          (if signVote K₁ x = b_sign then (0 : ℝ) else 2) * ‖q_φ.ofLp x‖ ^ 2 =
          2 * ∑ x : Fin K₁ → Fin 27 with signVote K₁ x ≠ b_sign, ‖q_φ.ofLp x‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : signVote K₁ x = b_sign <;> simp [h]
      rw [hsum_filt]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      classical
      let goodY : Fin 27 → Prop := fun y ↦
        distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / ((2 * 13 + 1 : ℕ) : ℝ) - φ) ≤
          8 * Real.pi / ((2 * 13 + 1 : ℕ) : ℝ)
      have hsub : (Finset.univ.filter fun x : Fin K₁ → Fin 27 ↦ signVote K₁ x ≠ b_sign) ⊆
          Finset.univ.filter fun x : Fin K₁ → Fin 27 ↦
            (Finset.univ.filter fun r : Fin K₁ ↦ goodY (x r)).card ≤ K₁ / 2 := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hgt
        push Not at hgt
        have hvote : signVote K₁ x = b_sign := by
          unfold signVote
          refine majorityBool_eq_of_majority (lt_of_lt_of_le hgt (Finset.card_le_card ?_))
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hd : distToTwoPiZ (2 * Real.pi * ((x r).val : ℝ) / (27 : ℝ) - φ) ≤
              8 * Real.pi / (27 : ℝ) := by
            simpa [goodY] using hr.2
          cases b_sign
          · exact signMargin_pos hlo hhi (by simpa [φ] using hd)
          · exact signMargin_neg hlo hhi (by simpa [φ] using hd)
        exact hx.2 hvote
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
      have hgood34 : (3 / 4 : ℝ) ≤ ∑ y : Fin 27 with goodY y, ‖(sqpeState 13 φ).ofLp y‖ ^ 2 := by
        convert sqpeState_good_prob_ge (M := 13) (by norm_num) φ
      exact tensorPow_bad_majority_prob_le K₁ (norm_sqpeState 13 φ) goodY hgood34
    have hsq_rhs : (Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16)) ^ 2 =
      2 * Real.exp (-(K₁ : ℝ) / 8) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hnn : 0 ≤ Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by positivity
    nlinarith [norm_nonneg (X_sign.toEuclideanLin Φ_id - Φ_id')]
  have htele : V₁.toEuclideanLin Φ_in - Φ_tgt =
      U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin (U₁.toEuclideanLin Φ_in - Φ_id)) +
      U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin Φ_id - Φ_id') +
      U₁ᴴ.toEuclideanLin (Φ_id' - U₁.toEuclideanLin Φ_tgt) := by
    have h1 : U₁ᴴ.toEuclideanLin (U₁.toEuclideanLin Φ_tgt) = Φ_tgt := by
      rw [← toEuclideanLin_mul_apply, hU₁_inv, toEuclideanLin_one_apply]
    rw [hV₁_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    simp only [map_sub, h1]
    abel
  change ‖V₁.toEuclideanLin Φ_in - Φ_tgt‖ ≤ _
  rw [htele]
  have hnorm1 : ‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin (U₁.toEuclideanLin Φ_in - Φ_id))‖ ≤
      13 * (K₁ : ℝ) * η_w := by
    rw [norm_toEuclideanLin_of_unitary hU₁H_unit, norm_toEuclideanLin_of_unitary hX_unit]
    exact hU₁_err false
  have hnorm2 : ‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin Φ_id - Φ_id')‖ ≤
      Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by
    rw [norm_toEuclideanLin_of_unitary hU₁H_unit]
    exact hX_err
  have hnorm3 : ‖U₁ᴴ.toEuclideanLin (Φ_id' - U₁.toEuclideanLin Φ_tgt)‖ ≤ 13 * (K₁ : ℝ) * η_w := by
    rw [norm_toEuclideanLin_of_unitary hU₁H_unit, norm_sub_rev]
    exact hU₁_err b_sign
  calc
    ‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin (U₁.toEuclideanLin Φ_in - Φ_id)) +
        U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin Φ_id - Φ_id') +
        U₁ᴴ.toEuclideanLin (Φ_id' - U₁.toEuclideanLin Φ_tgt)‖
      ≤ ‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin (U₁.toEuclideanLin Φ_in - Φ_id)) +
            U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin Φ_id - Φ_id')‖ +
          ‖U₁ᴴ.toEuclideanLin (Φ_id' - U₁.toEuclideanLin Φ_tgt)‖ := norm_add_le _ _
    _ ≤ (‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin (U₁.toEuclideanLin Φ_in - Φ_id))‖ +
            ‖U₁ᴴ.toEuclideanLin (X_sign.toEuclideanLin Φ_id - Φ_id')‖) +
          ‖U₁ᴴ.toEuclideanLin (Φ_id' - U₁.toEuclideanLin Φ_tgt)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (13 * (K₁ : ℝ) * η_w + Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16)) + 13 * (K₁ : ℝ) * η_w := by
        linarith
    _ = 26 * (K₁ : ℝ) * η_w + Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by ring

end SignDetection

end Papers.arxiv_2512_10247
