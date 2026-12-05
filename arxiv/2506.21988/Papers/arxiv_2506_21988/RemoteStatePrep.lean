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

public import Papers.arxiv_2506_21988.AbstractCrypto
public import Papers.arxiv_2506_21988.GraphStates
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collective Remote State Preparation in `RM` (Section 3.2)

This module formalizes Section 3.2 of Wiesner, Eisert, and Pappa (`arXiv:2506.21988`,
`main.tex:520-632`):

1. **Ideal Resource 1 (`RSP`, `main.tex:526-541`)** and honest filter `♮_j` (`c_j = 0, |0⟩⟨0|`).
2. **Protocol 3 (`RM_RSP`, `main.tex:544-571`)**: GHZ preparation via `∏_j CX_{S, j}`, client
   `XY`-plane measurements `{|+^{-θ_j}⟩, |-^{-θ_j}⟩}`, classical correction `δ`, and exact
   honest correctness (`rmRSP_honest_correct`: outputs `|+^θ⟩⟨+^θ|`).
3. **Honest-server, dishonest-clients security (Simulator 1 `sim:sigD`, `main.tex:571-597`)**:
   exact GHZ reduction (eqs. 573 → 577) and exact `ε = 0` indistinguishability
   (`rmRSP_honestServer_eq_sim`, `rmRSP_ac_secure_honestServer`) for any coalition
   `𝒟 ⊆ {1..n} \ {k}` applying arbitrary adaptive quantum-classical operations.
4. **Dishonest-server security (Repaired Simulator 2 `sim:sigDS`, `main.tex:599-629`)**:
   exact `CX_{k, I}` + `Z`-measurement gadget (`cx_measure_zRot_effect`) on arbitrary entangled
   server+environment states, exact `ε = 0` indistinguishability (`rmRSP_dishonestServer_eq_sim`,
   `rmRSP_ac_secure_dishonestServer`) covering both `A = {ℓπ/8}` and `A_BFK = {ℓπ/4}` when
   Simulator 2 outputs `(δ, b)` without flipping `b`, plus the Formalization Note counterexample
   (`simSigDS_flippedBit_distinguishable`) showing that literal `b ⊕ 1` (`main.tex:612, 621, 624`)
   differs from `RM_RSP` (`1/16` vs `0`) at `n = 1, k = 0, θ = π/2, ψ = |+⟩⟨+|`.

## Main definitions

* `Papers.arxiv_2506_21988.rspIdealOutput`, `rspIdealEntangled`: Ideal Resource 1 (`RSP`).
* `Papers.arxiv_2506_21988.cxServerClients`, `rspGHZKet`, `rspCorrectionAngle`: Protocol 3
  GHZ preparation circuit and classical correction angle `δ`.
* `Papers.arxiv_2506_21988.rmRSPHonestServerRealState`, `rmRSPHonestServerSimState`: real
  and Simulator 1 (`sim:sigD`) states for honest server and dishonest clients `𝒟`.
* `Papers.arxiv_2506_21988.cxMeasureZOnAncilla`, `angle16`, `equivFin8BoolFin16`,
  `rmRSPDishonestServerRealMap`, `rmRSPDishonestServerSimMap`: `CX_{k, I}` measurement gadget,
  16-angle ring, and real vs Simulator 2 (`sim:sigDS`) maps for dishonest server.

## Main results

* `Papers.arxiv_2506_21988.cxServerClients_mulVec_init`, `rmRSP_honest_correct`: Protocol 3
  GHZ state preparation and exact honest correctness (`|+^θ⟩⟨+^θ|`).
* `Papers.arxiv_2506_21988.rmRSP_honestServer_reducedGHZ_eq`, `rmRSP_honestServer_eq_sim`,
  `rmRSP_ac_secure_honestServer`: eqs. (573)–(597) and `ε = 0` AC security for honest server.
* `Papers.arxiv_2506_21988.cx_measure_zRot_effect`, `rmRSP_dishonestServer_eq_sim`,
  `rmRSP_ac_secure_dishonestServer`: `CX_{k, I}` identity, eqs. (621)–(628), and `ε = 0` AC
  security for dishonest server (repaired Simulator 2).
* `Papers.arxiv_2506_21988.simSigDS_flippedBit_distinguishable`: Formalization Note
  counterexample to literal `b ⊕ 1` (`main.tex:612, 621, 624`).
-/

public section

namespace Papers.arxiv_2506_21988

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Phase-gate and `X^b Z^δ` commutation helpers -/

section PhaseHelpers

private theorem exp_I_mul_int_two_pi (k : ℤ) :
    Complex.exp (Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ)))) = 1 := by
  have h : Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem zRot_add_two_pi_int (θ : ℝ) (k : ℤ) : zRot (θ + k * (2 * Real.pi)) = zRot θ := by
  ext a b
  cases a <;> cases b <;>
    simp [zRot_apply, mul_add, Complex.exp_add, exp_I_mul_int_two_pi]

theorem ketPlusProj_add_two_pi_int (θ : ℝ) (k : ℤ) :
    ketPlusProj (θ + k * (2 * Real.pi)) = ketPlusProj θ := by
  have h := zRot_mul_ketPlusProj (k * (2 * Real.pi)) θ
  have hz : zRot (k * (2 * Real.pi)) = 1 := by
    have h0 := zRot_add_two_pi_int 0 k
    simpa [zRot_zero] using h0
  rw [hz, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  exact h.symm

theorem zRot_neg_pi : zRot (-Real.pi) = pauliZ := by
  have h := zRot_add_two_pi_int (-Real.pi) 1
  have heq : -Real.pi + (1 : ℤ) * (2 * Real.pi) = Real.pi := by push_cast; ring
  rw [heq, zRot_pi] at h
  exact h.symm

theorem zRot_sum_bool_pi {ι : Type*} (s : Finset ι) (r : ι → Bool) :
    zRot (∑ i ∈ s, if r i then Real.pi else 0) = pauliZBit (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zRot_zero]
    exact pauliZBit_false.symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zRot_add, ih]
    have ha' : zRot (if r a then Real.pi else 0) = pauliZBit (r a) := by
      cases r a <;> simp [zRot_zero, zRot_pi]
    rw [ha', pauliZBit_mul]
    rfl

theorem zRot_neg_sum_bool_pi {ι : Type*} (s : Finset ι) (r : ι → Bool) :
    zRot (-(∑ i ∈ s, if r i then Real.pi else 0)) = pauliZBit (∑ i ∈ s, r i) := by
  rw [← zRot_conjTranspose, zRot_sum_bool_pi, (pauliZBit_isHermitian _).eq]

theorem zRot_bit_pi (b : Bool) : zRot (if b then Real.pi else 0) = pauliZBit b := by
  cases b <;> simp [zRot_zero, zRot_pi]

theorem zRot_neg_bit_pi (b : Bool) : zRot (-(if b then Real.pi else 0)) = pauliZBit b := by
  cases b <;> simp [zRot_zero, zRot_neg_pi]

/-- Key single-qubit identity (`main.tex:575`): conjugating any state by `X^b Z^{(-1)^b θ + φ}`
equals conjugating by `X^b Z^φ` followed by `Z^θ` (the global phase from `X Z^{-θ} = e^{-iθ} Z^θ X`
cancels in density-matrix conjugation). -/
theorem pauliXBit_zRot_conj_eq (b : Bool) (θ φ : ℝ) (ρ : Matrix Bool Bool ℂ) :
    (pauliXBit b * zRot (signVal b * θ + φ)) * ρ *
        (pauliXBit b * zRot (signVal b * θ + φ))ᴴ =
      zRot θ * ((pauliXBit b * zRot φ) * ρ * (pauliXBit b * zRot φ)ᴴ) * (zRot θ)ᴴ := by
  cases b
  · simp only [pauliXBit_false, signVal_false, one_mul, zRot_add, conjTranspose_mul,
      Matrix.mul_assoc]
  · simp only [pauliXBit_true, signVal_true, neg_one_mul]
    rw [zRot_add, ← Matrix.mul_assoc pauliX, pauliX_mul_zRot_neg θ,
      Matrix.smul_mul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    have hphase : star (Complex.exp (-(Complex.I * ↑θ))) * Complex.exp (-(Complex.I * ↑θ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hphase, one_smul]
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Entangled version of `pauliXBit_zRot_conj_eq` on `Bool × E` for an arbitrary environment `E`. -/
theorem pauliXBit_zRot_tensorId_conj_eq {E : Type*} [Fintype E] [DecidableEq E]
    (b : Bool) (θ φ : ℝ) (ρ : Matrix (Bool × E) (Bool × E) ℂ) :
    ((pauliXBit b * zRot (signVal b * θ + φ)) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
        ((pauliXBit b * zRot (signVal b * θ + φ)) ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
      (zRot θ ⊗ₖ (1 : Matrix E E ℂ)) *
        (((pauliXBit b * zRot φ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
          ((pauliXBit b * zRot φ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (zRot θ ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
  cases b
  · simp only [pauliXBit_false, signVal_false, one_mul, zRot_add, conjTranspose_kronecker,
      conjTranspose_mul, conjTranspose_one]
    have hL : (zRot θ * zRot φ) ⊗ₖ (1 : Matrix E E ℂ) =
        (zRot θ ⊗ₖ (1 : Matrix E E ℂ)) * (zRot φ ⊗ₖ (1 : Matrix E E ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have hR : ((zRot φ)ᴴ * (zRot θ)ᴴ) ⊗ₖ (1 : Matrix E E ℂ) =
        ((zRot φ)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * ((zRot θ)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [hL, hR]
    simp only [Matrix.mul_assoc]
  · simp only [pauliXBit_true, signVal_true, neg_one_mul]
    have hmul : pauliX * zRot (-θ + φ) =
        Complex.exp (-(Complex.I * ↑θ)) • (zRot θ * (pauliX * zRot φ)) := by
      rw [zRot_add, ← Matrix.mul_assoc, pauliX_mul_zRot_neg θ, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hmul, smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul]
    have hphase : star (Complex.exp (-(Complex.I * ↑θ))) * Complex.exp (-(Complex.I * ↑θ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hphase, one_smul]
    have hL : (zRot θ * (pauliX * zRot φ)) ⊗ₖ (1 : Matrix E E ℂ) =
        (zRot θ ⊗ₖ (1 : Matrix E E ℂ)) * ((pauliX * zRot φ) ⊗ₖ (1 : Matrix E E ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [hL, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem pauliX_conj_ketPlusProj_neg (θ : ℝ) :
    pauliX * ketPlusProj (-θ) * pauliX = ketPlusProj θ := by
  have h := pauliXBit_zRot_conj_eq true θ 0 (ketPlusProj 0)
  simp only [pauliXBit_true, signVal_true, neg_one_mul, add_zero, zRot_zero, Matrix.mul_one,
    conjTranspose_mul, pauliX_isHermitian.eq] at h
  have h1 : zRot (-θ) * ketPlusProj 0 * (zRot (-θ))ᴴ = ketPlusProj (-θ) := by
    simpa using zRot_mul_ketPlusProj (-θ) 0
  have h2 : pauliX * ketPlusProj 0 * pauliX = ketPlusProj 0 := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, ketPlusProj_apply]
  have h3 : zRot θ * ketPlusProj 0 * (zRot θ)ᴴ = ketPlusProj θ := by
    simpa using zRot_mul_ketPlusProj θ 0
  calc pauliX * ketPlusProj (-θ) * pauliX
      = pauliX * (zRot (-θ) * ketPlusProj 0 * (zRot (-θ))ᴴ) * pauliX := by rw [h1]
    _ = (pauliX * zRot (-θ)) * ketPlusProj 0 * ((zRot (-θ))ᴴ * pauliX) := by
        simp only [Matrix.mul_assoc]
    _ = zRot θ * (pauliX * ketPlusProj 0 * pauliX) * (zRot θ)ᴴ := h
    _ = ketPlusProj θ := by rw [h2, h3]

end PhaseHelpers

/-! ### Resource 1 (`RSP`) and Protocol 3 (`RM_RSP`) correctness -/

section IdealResourceAndProtocol

/-- Index `ℓ = max {j ≠ k | c_j = 1}` of the dishonest client whose state is rotated by `Z^θ` in
Ideal Resource 1 (`RSP`, `main.tex:535`), or `none` if all `j ≠ k` have `c_j = 0`. -/
@[expose] def rspDishonestLeader {n : ℕ} (k : Fin n) (c : Fin n → Bool) : Option (Fin n) :=
  let s := Finset.univ.filter fun j : Fin n => j ≠ k ∧ c j = true
  if h : s.Nonempty then some (s.max' h) else none

/-- **Ideal Resource 1 (`RSP`, `main.tex:526-539`)**: outputs `|+^θ⟩⟨+^θ|` if `c_j = 0` for all
`j ≠ k`, and `Z^θ ρ_ℓ (Z^θ)ᴴ` for `ℓ = max {j ≠ k | c_j = 1}` otherwise. -/
noncomputable def rspIdealOutput {n : ℕ} (k : Fin n) (θ : ℝ) (c : Fin n → Bool)
    (ρ : Fin n → Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  match rspDishonestLeader k c with
  | none => ketPlusProj θ
  | some ℓ => zRot θ * ρ ℓ * (zRot θ)ᴴ

/-- Honest-client filter `♮_j` (`main.tex:541`): inputs `(c_j = 0, |0⟩⟨0|)`. -/
noncomputable def rspHonestFilter : Bool × Matrix Bool Bool ℂ :=
  (false, pureState (ket false))

theorem rspIdealOutput_allHonest {n : ℕ} (k : Fin n) (θ : ℝ) (c : Fin n → Bool)
    (ρ : Fin n → Matrix Bool Bool ℂ) (hall : ∀ j : Fin n, j ≠ k → c j = false) :
    rspIdealOutput k θ c ρ = ketPlusProj θ := by
  unfold rspIdealOutput rspDishonestLeader
  have hempty : ¬ (Finset.univ.filter fun j : Fin n => j ≠ k ∧ c j = true).Nonempty := by
    rintro ⟨j, hj⟩
    obtain ⟨hne, hct⟩ := (Finset.mem_filter.mp hj).2
    rw [hall j hne] at hct
    exact absurd hct (by decide)
  simp [hempty]

theorem rspIdealOutput_dishonest {n : ℕ} (k : Fin n) (θ : ℝ) (c : Fin n → Bool)
    (ρ : Fin n → Matrix Bool Bool ℂ)
    (hdis : (Finset.univ.filter fun j : Fin n => j ≠ k ∧ c j = true).Nonempty) :
    rspIdealOutput k θ c ρ =
      zRot θ * ρ ((Finset.univ.filter fun j : Fin n => j ≠ k ∧ c j = true).max' hdis) *
        (zRot θ)ᴴ := by
  unfold rspIdealOutput rspDishonestLeader
  simp [hdis]

/-- Action of Ideal Resource 1 (`RSP`) on an entangled dishonest-client-plus-environment state
`ρ : Matrix (Bool × E) (Bool × E) ℂ` when a nonempty dishonest coalition feeds qubit `S` into
interface `ℓ = max 𝒟`: applies `Z^θ ⊗ 1_E`. -/
@[expose] noncomputable def rspIdealEntangled {E : Type*} [Fintype E] [DecidableEq E]
    (θ : ℝ) (ρ : Matrix (Bool × E) (Bool × E) ℂ) : Matrix (Bool × E) (Bool × E) ℂ :=
  (zRot θ ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (zRot θ ⊗ₖ (1 : Matrix E E ℂ))ᴴ

/-- Entangling circuit `∏_{j = 1}^n CX_{S, j}` of Protocol 3 Step 2 (`main.tex:553`) on
`Bool × (Fin n → Bool)`. -/
noncomputable def cxServerClients (n : ℕ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = (fun j => q.2 j ^^ q.1) then 1 else 0

theorem cxServerClients_isHermitian (n : ℕ) : (cxServerClients n).IsHermitian := by
  ext ⟨s', x'⟩ ⟨s, x⟩
  simp only [conjTranspose_apply, cxServerClients]
  by_cases h : s = s' ∧ x = (fun j => x' j ^^ s')
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (s' = s ∧ x' = (fun j => x j ^^ s)) := by
      rintro ⟨rfl, rfl⟩
      apply h
      refine ⟨rfl, funext fun j => ?_⟩
      simp
    simp [h, h']

theorem cxServerClients_mul_self (n : ℕ) : cxServerClients n * cxServerClients n = 1 := by
  ext ⟨s', x'⟩ ⟨s, x⟩
  simp only [Matrix.mul_apply, cxServerClients, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (s, fun j => x j ^^ s)]
  · by_cases h : s' = s ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  · intro q _ hq
    have hne : ¬ (q.1 = s ∧ q.2 = fun j => x j ^^ s) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cxServerClients_mem_unitaryGroup (n : ℕ) :
    cxServerClients n ∈ unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  (cxServerClients_isHermitian n).mem_unitaryGroup_of_mul_self (cxServerClients_mul_self n)

/-- The `(n + 1)`-qubit GHZ state `(|0_S 0^n⟩ + |1_S 1^n⟩) / √2` prepared in Steps 1–2 of
Protocol 3 (`main.tex:552-553`). -/
noncomputable def rspGHZKet (n : ℕ) : EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => p.1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem rspGHZKet_apply (n : ℕ) (s : Bool) (x : Fin n → Bool) :
    (rspGHZKet n).ofLp (s, x) = if x = (fun _ => s) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Applying `∏_j CX_{S, j}` to `|+_S⟩ ⊗ |0^n⟩` produces `rspGHZKet n` (`main.tex:552-553`). -/
theorem cxServerClients_mulVec_init (n : ℕ) :
    let init : EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
      WithLp.toLp 2 fun p => if p.2 = (fun _ => false) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0
    cxServerClients n *ᵥ init.ofLp = (rspGHZKet n).ofLp := by
  intro init
  ext ⟨s, x⟩
  simp only [mulVec, dotProduct, cxServerClients, init, rspGHZKet_apply]
  rw [Finset.sum_eq_single (s, fun _ => false)]
  · simp
  · intro q _ hq
    by_cases h1 : q.2 = fun _ => false
    · have hs : q.1 ≠ s := fun hs => hq (Prod.ext hs h1)
      simp [Ne.symm hs]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Classical correction angle `δ = (-1)^b θ - ∑_{i=1}^n θ_i - π ⨁_{i=1}^n r_i` computed by
client `C_k` in Protocol 3 Step 11 (`main.tex:563`). -/
@[expose] noncomputable def rspCorrectionAngle {n : ℕ} (θ : ℝ) (θc : Fin n → ℝ) (r : Fin n → Bool)
    (b : Bool) : ℝ :=
  signVal b * θ - (∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0

/-- Unnormalized server qubit state obtained after all `n` honest clients measure their GHZ qubits
in `{|+^{-θc j}⟩, |-^{-θc j}⟩}` with outcomes `r : Fin n → Bool` (`main.tex:557, 571`). -/
noncomputable def rmRSPPostMeasServerState {n : ℕ} (θc : Fin n → ℝ) (r : Fin n → Bool) :
    Matrix Bool Bool ℂ :=
  let measProj : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ
      tensorOp (fun j : Fin n => ketPlusProj (-(θc j + if r j then Real.pi else 0)))
  fun s s' => ∑ x : Fin n → Bool, (measProj * pureState (rspGHZKet n)) (s, x) (s', x)

private theorem inv_sqrt2_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem rmRSPPostMeasServerState_eq {n : ℕ} (θc : Fin n → ℝ) (r : Fin n → Bool) :
    rmRSPPostMeasServerState θc r =
      ((2 ^ n : ℂ)⁻¹) • ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) := by
  ext s s'
  simp only [rmRSPPostMeasServerState, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, tensorOp_apply, pureState_apply, rspGHZKet_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hinner (x : Fin n → Bool) :
      (∑ s1 : Bool, ∑ x1 : Fin n → Bool,
        (if s = s1 then (1 : ℂ) else 0) *
          (∏ j : Fin n, ketPlusProj (-(θc j + if r j then Real.pi else 0)) (x j) (x1 j)) *
          ((if x1 = fun _ => s1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
            star (if x = fun _ => s' then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0))) =
      if x = fun _ => s' then
        (2⁻¹ : ℂ) * ∏ j : Fin n, ketPlusProj (-(θc j + if r j then Real.pi else 0)) s' s
      else 0 := by
    rw [Finset.sum_eq_single s (fun s1 _ hs1 => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hs1]) (by simp)]
    rw [Finset.sum_eq_single (fun _ => s) (fun x1 _ hx1 => by simp [hx1]) (by simp)]
    by_cases hx : x = fun _ => s'
    · subst hx
      simp only [↓reduceIte, one_mul, Complex.star_def, Complex.conj_ofReal]
      rw [inv_sqrt2_sq, mul_comm]
    · simp [hx]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ => s'), ite_eq_left (Finset.mem_univ _)]
  have hket (j : Fin n) :
      ketPlusProj (-(θc j + if r j then Real.pi else 0)) s' s =
        (2⁻¹ : ℂ) *
          (if s then Complex.exp (Complex.I * ↑(θc j + if r j then Real.pi else 0)) else 1) *
          (if s' then
            Complex.exp (-(Complex.I * ↑(θc j + if r j then Real.pi else 0))) else 1) := by
    rw [ketPlusProj_apply]
    cases s <;> cases s'
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      congr 1; congr 1; push_cast; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      congr 1; congr 1; push_cast; ring
    · simp only [↓reduceIte, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp_rw [hket, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ketPlusProj_apply, inv_pow]
  have hprod1 :
      (∏ j : Fin n, if s then Complex.exp (Complex.I * ↑(θc j + if r j then Real.pi else 0))
        else 1) =
      if s then Complex.exp (Complex.I * ↑(∑ j : Fin n, (θc j + if r j then Real.pi else 0)))
      else 1 := by
    cases s
    · simp
    · simp only [↓reduceIte, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  have hprod2 :
      (∏ j : Fin n,
        if s' then Complex.exp (-(Complex.I * ↑(θc j + if r j then Real.pi else 0))) else 1) =
      if s' then
        Complex.exp (-(Complex.I * ↑(∑ j : Fin n, (θc j + if r j then Real.pi else 0))))
      else 1 := by
    cases s'
    · simp
    · simp only [↓reduceIte, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Complex.exp_sum]
  rw [hprod1, hprod2]
  ring

/-- **Protocol 3 Honesty / Correctness (`main.tex:571`)**: when all `n` clients and the server are
honest, applying `X^b Z^δ` to the post-measurement server state outputs `|+^θ⟩⟨+^θ|`
(`ketPlusProj θ`) identically for every target angle `θ`, client angles `θc`, and bit `b`. -/
theorem rmRSP_honest_correct {n : ℕ} (θ : ℝ) (θc : Fin n → ℝ) (b : Bool) :
    ∑ r : Fin n → Bool,
      (pauliXBit b * zRot (rspCorrectionAngle θ θc r b)) *
        rmRSPPostMeasServerState θc r *
        (pauliXBit b * zRot (rspCorrectionAngle θ θc r b))ᴴ =
      ketPlusProj θ := by
  have hterm (r : Fin n → Bool) :
      (pauliXBit b * zRot (rspCorrectionAngle θ θc r b)) *
        rmRSPPostMeasServerState θc r *
        (pauliXBit b * zRot (rspCorrectionAngle θ θc r b))ᴴ =
      ((2 ^ n : ℂ)⁻¹) • ketPlusProj θ := by
    rw [rmRSPPostMeasServerState_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hδ : rspCorrectionAngle θ θc r b =
        signVal b * θ + (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) := by
      unfold rspCorrectionAngle; ring
    rw [hδ, pauliXBit_zRot_conj_eq]
    have hket0 : ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) =
        zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) * ketPlusProj 0 *
          (zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)))ᴴ := by
      simpa using (zRot_mul_ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) 0).symm
    have hcancel :
        zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
          zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) = 1 := by
      rw [sub_eq_add_neg, zRot_add, Finset.sum_add_distrib, zRot_add,
        zRot_neg_bit_pi, zRot_sum_bool_pi]
      calc zRot (-(∑ i : Fin n, θc i)) * pauliZBit (∑ i : Fin n, r i) *
            (zRot (∑ i : Fin n, θc i) * pauliZBit (∑ i : Fin n, r i))
          = (zRot (-(∑ i : Fin n, θc i)) * zRot (∑ i : Fin n, θc i)) *
              (pauliZBit (∑ i : Fin n, r i) * pauliZBit (∑ i : Fin n, r i)) := by
            have hcomm : pauliZBit (∑ i : Fin n, r i) * zRot (∑ i : Fin n, θc i) =
                zRot (∑ i : Fin n, θc i) * pauliZBit (∑ i : Fin n, r i) := by
              rw [← zRot_bit_pi, ← zRot_add, add_comm, zRot_add]
            calc _ = zRot (-(∑ i : Fin n, θc i)) *
                  (pauliZBit (∑ i : Fin n, r i) * zRot (∑ i : Fin n, θc i)) *
                  pauliZBit (∑ i : Fin n, r i) := by simp only [Matrix.mul_assoc]
              _ = zRot (-(∑ i : Fin n, θc i)) *
                  (zRot (∑ i : Fin n, θc i) * pauliZBit (∑ i : Fin n, r i)) *
                  pauliZBit (∑ i : Fin n, r i) := by rw [hcomm]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← zRot_add, neg_add_cancel, zRot_zero, pauliZBit_mul_self, Matrix.one_mul]
    have hmid :
        zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
          ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) *
          (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0))ᴴ =
        ketPlusProj 0 := by
      rw [hket0]
      have hL :
          zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
            (zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) * ketPlusProj 0 *
              (zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)))ᴴ) *
            (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0))ᴴ =
          (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
            zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0))) * ketPlusProj 0 *
            (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
              zRot (∑ j : Fin n, (θc j + if r j then Real.pi else 0)))ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hL, hcancel, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    have hX0 : pauliXBit b * ketPlusProj 0 * (pauliXBit b)ᴴ = ketPlusProj 0 := by
      cases b
      · simp
      · simpa [pauliX_isHermitian.eq] using pauliX_conj_ketPlusProj_neg 0
    have hinner :
        (pauliXBit b * zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0)) *
          ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) *
          (pauliXBit b * zRot (-(∑ i : Fin n, θc i) -
            if (∑ i : Fin n, r i) then Real.pi else 0))ᴴ =
        ketPlusProj 0 := by
      rw [conjTranspose_mul]
      calc _ = pauliXBit b *
            (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0) *
              ketPlusProj (∑ j : Fin n, (θc j + if r j then Real.pi else 0)) *
              (zRot (-(∑ i : Fin n, θc i) - if (∑ i : Fin n, r i) then Real.pi else 0))ᴴ) *
            (pauliXBit b)ᴴ := by simp only [Matrix.mul_assoc]
        _ = ketPlusProj 0 := by rw [hmid, hX0]
    rw [hinner]
    simpa using zRot_mul_ketPlusProj θ 0
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity), one_smul]

end IdealResourceAndProtocol

/-! ### Honest-server, dishonest-clients security: Simulator 1 (`sim:sigD`, `main.tex:571-597`) -/

section HonestServerSecurity

/-- GHZ state `(|0_S 0^𝒟⟩ + |1_S 1^𝒟⟩) / √2` on the server qubit plus dishonest-client subset
`𝒟 ⊆ Fin n` (`main.tex:577, 584-585`). -/
noncomputable def rspSubsetGHZKet {n : ℕ} (𝒟 : Finset (Fin n)) :
    EuclideanSpace ℂ (Bool × (𝒟 → Bool)) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => p.1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem rspSubsetGHZKet_apply {n : ℕ} (𝒟 : Finset (Fin n)) (s : Bool) (x : 𝒟 → Bool) :
    (rspSubsetGHZKet 𝒟).ofLp (s, x) =
      if x = (fun _ => s) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- Unnormalized reduced state on `Bool × (𝒟 → Bool)` obtained from `pureState (rspGHZKet n)` after
all honest clients `j ∈ ℋ` measure their GHZ qubits in `{|+^{-θH j}⟩, |-^{-θH j}⟩}` with outcomes
`rH : ℋ → Bool` (`main.tex:573`). -/
noncomputable def rmRSPHonestMeasReducedGHZ {n : ℕ} (ℋ : Finset (Fin n))
    (θH : ℋ → ℝ) (rH : ℋ → Bool) :
    Matrix (Bool × (↥(ℋᶜ) → Bool)) (Bool × (↥(ℋᶜ) → Bool)) ℂ :=
  let measProj : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ
      tensorOp (fun j : Fin n =>
        if hj : j ∈ ℋ then ketPlusProj (-(θH ⟨j, hj⟩ + if rH ⟨j, hj⟩ then Real.pi else 0))
        else 1)
  fun ⟨s, xD⟩ ⟨s', xD'⟩ =>
    ∑ xH : ℋ → Bool,
      let combine (a : ℋ → Bool) (b : ↥(ℋᶜ) → Bool) : Fin n → Bool :=
        fun j => if hj : j ∈ ℋ then a ⟨j, hj⟩ else b ⟨j, Finset.mem_compl.mpr hj⟩
      (measProj * pureState (rspGHZKet n)) (s, combine xH xD) (s', combine xH xD')

/-- **Equations (573) → (577) (`main.tex:573-577`)**: measuring the honest clients `ℋ` of the
`(n + 1)`-qubit GHZ state in `|+^{-θ_j - r_j π}⟩` leaves the server and dishonest clients `𝒟 = ℋᶜ`
in the exact rotated GHZ state
`2^{-|ℋ|} (Z_S^{θ_ℋ} ⊗ 1_𝒟) |GHZ_{S, 𝒟}⟩⟨GHZ_{S, 𝒟}| (Z_S^{-θ_ℋ} ⊗ 1_𝒟)`. -/
theorem rmRSP_honestServer_reducedGHZ_eq {n : ℕ} (ℋ : Finset (Fin n))
    (θH : ℋ → ℝ) (rH : ℋ → Bool) :
    rmRSPHonestMeasReducedGHZ ℋ θH rH =
      ((2 ^ ℋ.card : ℂ)⁻¹) •
        ((zRot (∑ j : ℋ, (θH j + if rH j then Real.pi else 0)) ⊗ₖ
            (1 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ)) *
          pureState (rspSubsetGHZKet ℋᶜ) *
          (zRot (∑ j : ℋ, (θH j + if rH j then Real.pi else 0)) ⊗ₖ
            (1 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ))ᴴ) := by
  ext ⟨s, xD⟩ ⟨s', xD'⟩
  let θSum : ℝ := ∑ j : ℋ, (θH j + if rH j then Real.pi else 0)
  let combine (a : ℋ → Bool) (b : ↥(ℋᶜ) → Bool) : Fin n → Bool :=
    fun j => if hj : j ∈ ℋ then a ⟨j, hj⟩ else b ⟨j, Finset.mem_compl.mpr hj⟩
  have hRHS :
      (((2 ^ ℋ.card : ℂ)⁻¹) •
          ((zRot θSum ⊗ₖ (1 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ)) *
            pureState (rspSubsetGHZKet ℋᶜ) *
            (zRot θSum ⊗ₖ (1 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ))ᴴ)) (s, xD) (s', xD') =
      if xD = (fun _ => s) ∧ xD' = (fun _ => s') then
        ((2 ^ ℋ.card : ℂ)⁻¹) * (2⁻¹ : ℂ) *
          (if s then Complex.exp (Complex.I * ↑θSum) else 1) *
          (if s' then Complex.exp (-(Complex.I * ↑θSum)) else 1)
      else 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
      conjTranspose_apply, kroneckerMap_apply, zRot_apply, Matrix.one_apply, pureState_apply,
      rspSubsetGHZKet_apply, Complex.star_def]
    rw [Finset.sum_eq_single s' (fun b _ hb => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single xD' (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    rw [Finset.sum_eq_single s (fun a _ ha => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm ha]) (by simp)]
    rw [Finset.sum_eq_single xD (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    by_cases h : xD = (fun _ => s) ∧ xD' = (fun _ => s')
    · obtain ⟨rfl, rfl⟩ := h
      have hstar : (starRingEnd ℂ) (if s' then Complex.exp (Complex.I * ↑θSum) else 1) =
          if s' then Complex.exp (-(Complex.I * ↑θSum)) else 1 := by
        cases s'
        · simp
        · simp only [↓reduceIte, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, neg_mul]
      simp only [↓reduceIte, and_self, mul_one, Complex.conj_ofReal, hstar]
      have h2 := inv_sqrt2_sq
      linear_combination
        (((2 ^ ℋ.card : ℂ)⁻¹) * (if s then Complex.exp (Complex.I * ↑θSum) else 1) *
          (if s' then Complex.exp (-(Complex.I * ↑θSum)) else 1)) * h2
    · by_cases h1 : xD = fun _ => s
      · have h2 : xD' ≠ fun _ => s' := fun h2 => h ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  rw [hRHS]
  simp only [rmRSPHonestMeasReducedGHZ, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, tensorOp_apply, pureState_apply, rspGHZKet_apply]
  have hinner (xH : ℋ → Bool) :
      (∑ s1 : Bool, ∑ x1 : Fin n → Bool,
        (if s = s1 then (1 : ℂ) else 0) *
          (∏ j : Fin n,
            (if hj : j ∈ ℋ then ketPlusProj (-(θH ⟨j, hj⟩ + if rH ⟨j, hj⟩ then Real.pi else 0))
              else 1) (combine xH xD j) (x1 j)) *
          ((if x1 = fun _ => s1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
            star (if combine xH xD' = fun _ => s' then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0))) =
      if xH = (fun _ => s') ∧ xD = (fun _ => s) ∧ xD' = (fun _ => s') then
        (2⁻¹ : ℂ) *
          ∏ j : ℋ, ketPlusProj (-(θH j + if rH j then Real.pi else 0)) s' s
      else 0 := by
    rw [Finset.sum_eq_single s (fun s1 _ hs1 => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hs1]) (by simp)]
    rw [Finset.sum_eq_single (fun _ => s) (fun x1 _ hx1 => by simp [hx1]) (by simp)]
    have hcomb_eq : combine xH xD' = (fun _ => s') ↔ xH = (fun _ => s') ∧ xD' = (fun _ => s') := by
      constructor
      · intro hc
        refine ⟨funext fun j => ?_, funext fun j => ?_⟩
        · have := congr_fun hc j.1; simpa [combine, j.2] using this
        · have hj : j.1 ∉ ℋ := Finset.mem_compl.mp j.2
          have := congr_fun hc j.1; simpa [combine, hj] using this
      · rintro ⟨rfl, rfl⟩
        funext j; by_cases hj : j ∈ ℋ <;> simp [combine, hj]
    simp only [hcomb_eq]
    by_cases hH : xH = (fun _ => s') ∧ xD' = (fun _ => s')
    · obtain ⟨rfl, rfl⟩ := hH
      have hprod :
          (∏ j : Fin n,
            (if hj : j ∈ ℋ then ketPlusProj (-(θH ⟨j, hj⟩ + if rH ⟨j, hj⟩ then Real.pi else 0))
              else 1) (combine (fun _ => s') xD j) s) =
          (if xD = fun _ => s then (1 : ℂ) else 0) *
            ∏ j : ℋ, ketPlusProj (-(θH j + if rH j then Real.pi else 0)) s' s := by
        rw [← Finset.prod_mul_prod_compl ℋ, mul_comm]
        congr 1
        · by_cases hxD : xD = fun _ => s
          · subst hxD
            rw [ite_eq_left rfl]
            refine Finset.prod_eq_one fun j hj => ?_
            have hnj : j ∉ ℋ := Finset.mem_compl.mp hj
            simp [combine, hnj, Matrix.one_apply]
          · rw [ite_eq_right hxD]
            have hex : ∃ j : ↥(ℋᶜ), xD j ≠ s := by
              by_contra hall; push Not at hall; exact hxD (funext hall)
            obtain ⟨j, hjne⟩ := hex
            refine Finset.prod_eq_zero j.2 ?_
            have hnj : j.1 ∉ ℋ := Finset.mem_compl.mp j.2
            simp [combine, hnj, hjne]
        · rw [← Finset.prod_attach ℋ]
          refine Finset.prod_bij (fun j _ => j) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => h) (fun j _ => ⟨j, Finset.mem_attach _ _, rfl⟩) (fun j _ => ?_)
          simp [combine, j.2]
      rw [hprod]
      by_cases hxD : xD = fun _ => s
      · subst hxD
        simp only [↓reduceIte, one_mul, and_self, Complex.star_def, Complex.conj_ofReal]
        have h2 := inv_sqrt2_sq
        linear_combination
          (∏ j : ℋ, ketPlusProj (-(θH j + if rH j then Real.pi else 0)) s' s) * h2
      · simp [hxD]
    · have hne : ¬ (xH = (fun _ => s') ∧ xD = (fun _ => s) ∧ xD' = (fun _ => s')) :=
        fun ⟨h1, _, h3⟩ => hH ⟨h1, h3⟩
      simp only [hH, hne, ↓reduceIte, star_zero, mul_zero]
  refine (Finset.sum_congr rfl fun xH _ => hinner xH).trans ?_
  by_cases hD : xD = (fun _ => s) ∧ xD' = (fun _ => s')
  · obtain ⟨rfl, rfl⟩ := hD
    simp only [and_self, and_true, ↓reduceIte]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ => s'), ite_eq_left (Finset.mem_univ _)]
    have hket (j : ℋ) :
        ketPlusProj (-(θH j + if rH j then Real.pi else 0)) s' s =
          (2⁻¹ : ℂ) *
            (if s then Complex.exp (Complex.I * ↑(θH j + if rH j then Real.pi else 0)) else 1) *
            (if s' then Complex.exp (-(Complex.I * ↑(θH j + if rH j then Real.pi else 0)))
              else 1) := by
      rw [ketPlusProj_apply]
      cases s <;> cases s'
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        congr 1; congr 1; push_cast; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        congr 1; congr 1; push_cast; ring
      · simp only [↓reduceIte, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    simp_rw [hket, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hprod1 :
        (∏ j : ℋ, if s then Complex.exp (Complex.I * ↑(θH j + if rH j then Real.pi else 0))
          else 1) =
        if s then Complex.exp (Complex.I * ↑θSum) else 1 := by
      cases s
      · simp
      · simp only [↓reduceIte, θSum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    have hprod2 :
        (∏ j : ℋ, if s' then Complex.exp (-(Complex.I * ↑(θH j + if rH j then Real.pi else 0)))
          else 1) =
        if s' then Complex.exp (-(Complex.I * ↑θSum)) else 1 := by
      cases s'
      · simp
      · simp only [↓reduceIte, θSum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
          Complex.exp_sum]
    rw [hprod1, hprod2, inv_pow]
    ring
  · rw [ite_eq_right hD]
    refine Finset.sum_eq_zero fun xH _ => ?_
    have hne : ¬ (xH = (fun _ => s') ∧ xD = (fun _ => s) ∧ xD' = (fun _ => s')) :=
      fun ⟨_, h2, h3⟩ => hD ⟨h2, h3⟩
    exact ite_eq_right hne

/-- Apply a server-qubit operator `U` on `Bool` and a dishonest-coalition linear map `𝒜_𝒟` on
`ℋᶜ → Bool` to a joint state `ρ` on `Bool × (ℋᶜ → Bool)` (linear extension of `M_S ⊗ M_𝒟 ↦
(U M_S Uᴴ) ⊗ 𝒜_𝒟(M_𝒟)`). -/
@[expose] noncomputable def applyServerAndDishonest {n : ℕ} {E : Type*} (𝒟 : Finset (Fin n))
    (U : Matrix Bool Bool ℂ)
    (𝒜 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ)
    (ρ : Matrix (Bool × (𝒟 → Bool)) (Bool × (𝒟 → Bool)) ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ∑ s : Bool, ∑ s' : Bool,
    (U * Matrix.single s s' (1 : ℂ) * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y))

private theorem applyServerAndDishonest_smul {n : ℕ} {E : Type*} (𝒟 : Finset (Fin n))
    (c : ℂ) (U : Matrix Bool Bool ℂ)
    (𝒜 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ)
    (ρ : Matrix (Bool × (𝒟 → Bool)) (Bool × (𝒟 → Bool)) ℂ) :
    applyServerAndDishonest 𝒟 U 𝒜 (c • ρ) = c • applyServerAndDishonest 𝒟 U 𝒜 ρ := by
  simp only [applyServerAndDishonest, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have hslice : Matrix.of (fun x y => (c • ρ) (s, x) (s', y)) =
      c • Matrix.of (fun x y => ρ (s, x) (s', y)) := by
    ext x y; simp
  rw [hslice, map_smul, kronecker_smul]

private theorem kronecker_sum_right {ι m n p q : Type*} (s : Finset ι)
    (A : Matrix m n ℂ) (B : ι → Matrix p q ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem sum_kronecker_left {ι m n p q : Type*} (s : Finset ι)
    (A : ι → Matrix m n ℂ) (B : Matrix p q ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem applyServerAndDishonest_conj_left {n : ℕ} {E : Type*} (𝒟 : Finset (Fin n))
    (U V : Matrix Bool Bool ℂ)
    (𝒜 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ)
    (ρ : Matrix (Bool × (𝒟 → Bool)) (Bool × (𝒟 → Bool)) ℂ) :
    applyServerAndDishonest 𝒟 U 𝒜
        ((V ⊗ₖ (1 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ)) * ρ *
          (V ⊗ₖ (1 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ))ᴴ) =
      applyServerAndDishonest 𝒟 (U * V) 𝒜 ρ := by
  have hslice (a b : Bool) :
      Matrix.of (fun x y => ((V ⊗ₖ (1 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ)) * ρ *
          (V ⊗ₖ (1 : Matrix (𝒟 → Bool) (𝒟 → Bool) ℂ))ᴴ) (a, x) (b, y)) =
        ∑ s : Bool, ∑ s' : Bool,
          (V a s * star (V b s')) • Matrix.of (fun x y => ρ (s, x) (s', y)) := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      conjTranspose_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul']
    have hL :
        (∑ s' : Bool, ∑ y1 : 𝒟 → Bool,
          (∑ s : Bool, ∑ x1 : 𝒟 → Bool,
            V a s * (if x = x1 then 1 else 0) * ρ (s, x1) (s', y1)) *
          (star (V b s') * star (if y = y1 then (1 : ℂ) else 0))) =
        ∑ s' : Bool, ∑ s : Bool, V a s * star (V b s') * ρ (s, x) (s', y) := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [Finset.sum_eq_single y (fun y1 _ hy1 => by simp [Ne.symm hy1]) (by simp)]
      simp only [↓reduceIte, mul_one, star_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single x (fun x1 _ hx1 => by simp [Ne.symm hx1]) (by simp)]
      simp only [↓reduceIte, mul_one]
      ring
    rw [hL, Finset.sum_comm]
  simp only [applyServerAndDishonest]
  simp_rw [hslice, map_sum, map_smul, kronecker_sum_right, kronecker_smul]
  -- Swap sums `(a, b)` inside `(s, s')`
  have hreord :
      (∑ a : Bool, ∑ b : Bool, ∑ s : Bool, ∑ s' : Bool,
        (V a s * star (V b s')) •
          ((U * Matrix.single a b 1 * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y)))) =
      ∑ s : Bool, ∑ s' : Bool,
        (∑ a : Bool, ∑ b : Bool, (V a s * star (V b s')) • (U * Matrix.single a b 1 * Uᴴ)) ⊗ₖ
          𝒜 (Matrix.of fun x y => ρ (s, x) (s', y)) := by
    have hsw1 : ∀ a : Bool,
        (∑ b : Bool, ∑ s : Bool, ∑ s' : Bool,
          (V a s * star (V b s')) •
            ((U * Matrix.single a b 1 * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y)))) =
        ∑ s : Bool, ∑ b : Bool, ∑ s' : Bool,
          (V a s * star (V b s')) •
            ((U * Matrix.single a b 1 * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y))) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsw2 : ∀ a : Bool,
        (∑ b : Bool, ∑ s' : Bool,
          (V a s * star (V b s')) •
            ((U * Matrix.single a b 1 * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y)))) =
        ∑ s' : Bool, ∑ b : Bool,
          (V a s * star (V b s')) •
            ((U * Matrix.single a b 1 * Uᴴ) ⊗ₖ 𝒜 (Matrix.of fun x y => ρ (s, x) (s', y))) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp_rw [← smul_kronecker, ← sum_kronecker_left]
  rw [hreord]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  have hsingle : V * Matrix.single s s' (1 : ℂ) * Vᴴ =
      ∑ a : Bool, ∑ b : Bool, (V a s * star (V b s')) • Matrix.single a b (1 : ℂ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, conjTranspose_apply,
      Matrix.sum_apply, Fintype.sum_bool]
    cases a <;> cases b <;> cases s <;> cases s' <;> simp
  rw [conjTranspose_mul]
  calc ∑ a : Bool, ∑ b : Bool, (V a s * star (V b s')) • (U * Matrix.single a b 1 * Uᴴ)
      = U * (∑ a : Bool, ∑ b : Bool, (V a s * star (V b s')) • Matrix.single a b 1) * Uᴴ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = U * (V * Matrix.single s s' 1 * Vᴴ) * Uᴴ := by rw [← hsingle]
    _ = U * V * Matrix.single s s' 1 * (Vᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]

/-- Joint `(server_qubit, dishonest_view)` state in Protocol 3 (`RM_RSP`) when the server and
honest clients `ℋ` are honest, dishonest clients `𝒟 = ℋᶜ` report `(θD, rD)` and apply arbitrary
linear map `𝒜_𝒟`, and `C_k` chooses random bit `b` (`main.tex:573-577`). -/
@[expose] noncomputable def rmRSPHonestServerRealState {n : ℕ} {E : Type*} (ℋ : Finset (Fin n))
    (θ : ℝ) (θH : ℋ → ℝ) (θD : ↥(ℋᶜ) → ℝ) (rD : ↥(ℋᶜ) → Bool) (b : Bool)
    (𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  ∑ rH : ℋ → Bool,
    let δ : ℝ := signVal b * θ - (∑ j : ℋ, θH j) - (∑ j : ↥(ℋᶜ), θD j) -
      if ((∑ j : ℋ, rH j) ^^ (∑ j : ↥(ℋᶜ), rD j)) then Real.pi else 0
    applyServerAndDishonest ℋᶜ (pauliXBit b * zRot δ) 𝒜 (rmRSPHonestMeasReducedGHZ ℋ θH rH)

/-- Joint `(server_qubit, dishonest_view)` state produced by Simulator 1 (`sim:sigD`,
`main.tex:581-596`) interacting with Ideal Resource 1 (`RSP`) and dishonest clients `𝒟 = ℋᶜ`. -/
@[expose] noncomputable def rmRSPHonestServerSimState {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (ℋ : Finset (Fin n)) (θ : ℝ) (θD : ↥(ℋᶜ) → ℝ) (rD : ↥(ℋᶜ) → Bool) (b : Bool)
    (𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    Matrix (Bool × E) (Bool × E) ℂ :=
  let δSim : ℝ := -(∑ j : ↥(ℋᶜ), θD j) - if (∑ j : ↥(ℋᶜ), rD j) then Real.pi else 0
  rspIdealEntangled θ
    (applyServerAndDishonest ℋᶜ (pauliXBit b * zRot δSim) 𝒜 (pureState (rspSubsetGHZKet ℋᶜ)))

/-- **Headline Theorem (Section 3.2 Honest Server Security, `main.tex:595-597`)**:
Protocol 3 (`RM_RSP`) with honest server and honest client subset `ℋ` (containing `C_k`) is
perfectly indistinguishable (`ε = 0`) from Ideal Resource 1 (`RSP`) composed with Simulator 1
(`sim:sigD`), for EVERY target angle `θ`, honest client angles `θH`, dishonest reports `(θD, rD)`,
random bit `b`, and arbitrary adaptive dishonest-client map `𝒜`. -/
theorem rmRSP_honestServer_eq_sim {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (θ : ℝ) (θH : ℋ → ℝ) (θD : ↥(ℋᶜ) → ℝ) (rD : ↥(ℋᶜ) → Bool) (b : Bool)
    (𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    rmRSPHonestServerRealState ℋ θ θH θD rD b 𝒜 =
      rmRSPHonestServerSimState ℋ θ θD rD b 𝒜 := by
  let δSim : ℝ := -(∑ j : ↥(ℋᶜ), θD j) - if (∑ j : ↥(ℋᶜ), rD j) then Real.pi else 0
  have hterm (rH : ℋ → Bool) :
      let δ : ℝ := signVal b * θ - (∑ j : ℋ, θH j) - (∑ j : ↥(ℋᶜ), θD j) -
        if ((∑ j : ℋ, rH j) ^^ (∑ j : ↥(ℋᶜ), rD j)) then Real.pi else 0
      applyServerAndDishonest ℋᶜ (pauliXBit b * zRot δ) 𝒜 (rmRSPHonestMeasReducedGHZ ℋ θH rH) =
      ((2 ^ ℋ.card : ℂ)⁻¹) • rmRSPHonestServerSimState ℋ θ θD rD b 𝒜 := by
    intro δ
    rw [rmRSP_honestServer_reducedGHZ_eq, applyServerAndDishonest_smul,
      applyServerAndDishonest_conj_left]
    congr 1
    have hprodZ :
        zRot δ * zRot (∑ j : ℋ, (θH j + if rH j then Real.pi else 0)) =
          zRot (signVal b * θ + δSim) := by
      rw [← zRot_add]
      have h1 : δ + ∑ j : ℋ, (θH j + if rH j then Real.pi else 0) =
          (signVal b * θ - ∑ j : ↥(ℋᶜ), θD j) +
            ((-(if ((∑ j : ℋ, rH j) ^^ (∑ j : ↥(ℋᶜ), rD j)) then Real.pi else 0)) +
              (∑ j : ℋ, if rH j then Real.pi else 0)) := by
        simp only [δ, Finset.sum_add_distrib]; ring
      rw [h1, zRot_add, zRot_add, zRot_neg_bit_pi, zRot_sum_bool_pi, pauliZBit_mul]
      have hxor : (((∑ j : ℋ, rH j) ^^ (∑ j : ↥(ℋᶜ), rD j)) ^^ (∑ j : ℋ, rH j)) =
          (∑ j : ↥(ℋᶜ), rD j) := by
        generalize (∑ j : ℋ, rH j) = a
        generalize (∑ j : ↥(ℋᶜ), rD j) = c
        cases a <;> cases c <;> rfl
      rw [hxor, ← zRot_neg_bit_pi, ← zRot_add]
      congr 1; simp only [δSim]; ring
    rw [Matrix.mul_assoc, hprodZ]
    simp only [rmRSPHonestServerSimState, rspIdealEntangled, applyServerAndDishonest,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    congr 1
    exact pauliXBit_zRot_conj_eq b θ δSim (Matrix.single s s' 1)
  simp only [rmRSPHonestServerRealState]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- **Honest-Server AC `ε = 0` Secure Construction** (`main.tex:597, 630-632`). -/
theorem rmRSP_ac_secure_honestServer {n : ℕ} {In E : Type*}
    [Fintype In] [DecidableEq In] [Nonempty In] [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (θ : ℝ) (θH : ℋ → ℝ) (θD : ↥(ℋᶜ) → ℝ) (rD : ↥(ℋᶜ) → Bool) (b : Bool)
    (𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ] (Matrix In In ℂ →ₗ[ℂ] Matrix E E ℂ))
    (chReal chSim : CPTPMap In (Bool × E))
    (hReal : ∀ ρ, chReal.apply ρ = rmRSPHonestServerRealState ℋ θ θH θD rD b (𝒜.flip ρ))
    (hSim : ∀ ρ, chSim.apply ρ = rmRSPHonestServerSimState ℋ θ θD rD b (𝒜.flip ρ)) :
    let A := quantumChannelACSystem (Fin n ⊕ Unit) In (Bool × E)
    let R_real : FilteredResource A := ⟨chReal, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨chSim, fun S => A.idConv S⟩
    SecureConstruction A R_real S_ideal (Sum.inl '' (ℋ : Set (Fin n)) ∪ {Sum.inr ()})
      (Protocol.id A) 0 :=
  quantumChannelACSystem_secureConstruction_zero_of_apply_eq _ chReal chSim fun ρ => by
    rw [hReal ρ, hSim ρ, rmRSP_honestServer_eq_sim]

theorem rmRSPHonestServerSimState_eq_sum {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (θ : ℝ) (θD : ↥(ℋᶜ) → ℝ) (rD : ↥(ℋᶜ) → Bool) (b : Bool)
    (𝒜 : Matrix (↥(ℋᶜ) → Bool) (↥(ℋᶜ) → Bool) ℂ →ₗ[ℂ] Matrix E E ℂ) :
    let δSim : ℝ := -(∑ j : ↥(ℋᶜ), θD j) - if (∑ j : ↥(ℋᶜ), rD j) then Real.pi else 0
    rmRSPHonestServerSimState ℋ θ θD rD b 𝒜 =
      (zRot θ ⊗ₖ (1 : Matrix E E ℂ)) *
        (∑ s : Bool, ∑ s' : Bool,
          ((pauliXBit b * zRot δSim) * Matrix.single s s' (1 : ℂ) * (pauliXBit b * zRot δSim)ᴴ) ⊗ₖ
            𝒜 (Matrix.of fun x y => pureState (rspSubsetGHZKet ℋᶜ) (s, x) (s', y))) *
        (zRot θ ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
  rfl

end HonestServerSecurity

/-! ### Dishonest-server security: Repaired Simulator 2 (`sim:sigDS`, `main.tex:599-629`) -/

section DishonestServerSecurity

/-- Applying `CX_{k, I}` to `(ancilla I in |+^θ⟩⟨+^θ|) ⊗ ρ_{k, E}`, measuring ancilla `I` in the
computational `Z`-basis with outcome `b : Bool`, and tracing out `I` (`main.tex:610, 615`). -/
noncomputable def cxMeasureZOnAncilla {E : Type*} [Fintype E] [DecidableEq E] (b : Bool) (θ : ℝ)
    (ρ : Matrix (Bool × E) (Bool × E) ℂ) : Matrix (Bool × E) (Bool × E) ℂ :=
  let cxKI : Matrix (Bool × (Bool × E)) (Bool × (Bool × E)) ℂ :=
    Matrix.of fun ⟨t', c', e'⟩ ⟨t, c, e⟩ => if t' = (t ^^ c) ∧ c' = c ∧ e' = e then 1 else 0
  let projB : Matrix (Bool × (Bool × E)) (Bool × (Bool × E)) ℂ :=
    pauliEigProj .Z b ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ)
  partialTraceLeft (projB * (cxKI * (ketPlusProj θ ⊗ₖ ρ) * cxKIᴴ))

/-- **Key `CX_{k, I}` + `Z`-measurement gadget (`main.tex:615`)**: for ANY bipartite state
`ρ : Matrix (Bool × E) (Bool × E) ℂ` entangled with an arbitrary environment `E`, angle `θ : ℝ`,
and measurement outcome `b : Bool`, the unnormalized post-measurement state on `(k, E)` is
identically `(1/2) (Z_k^{(-1)^b θ} ⊗ 1_E) ρ (Z_k^{-(-1)^b θ} ⊗ 1_E)`. -/
theorem cx_measure_zRot_effect {E : Type*} [Fintype E] [DecidableEq E]
    (b : Bool) (θ : ℝ) (ρ : Matrix (Bool × E) (Bool × E) ℂ) :
    cxMeasureZOnAncilla b θ ρ =
      (2⁻¹ : ℂ) • ((zRot (signVal b * θ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
        (zRot (signVal b * θ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
  ext ⟨c, e⟩ ⟨c', e'⟩
  -- Compute LHS in two fast steps: first `partialTraceLeft (projB * M)`, then `cxKI * ... * cxKIᴴ`
  have hLHS :
      cxMeasureZOnAncilla b θ ρ (c, e) (c', e') =
        ketPlusProj θ (b ^^ c) (b ^^ c') * ρ (c, e) (c', e') := by
    let cxKI : Matrix (Bool × (Bool × E)) (Bool × (Bool × E)) ℂ :=
      Matrix.of fun ⟨t', c1, e1⟩ ⟨t, c2, e2⟩ =>
        if t' = (t ^^ c2) ∧ c1 = c2 ∧ e1 = e2 then 1 else 0
    have hproj (M : Matrix (Bool × (Bool × E)) (Bool × (Bool × E)) ℂ) :
        partialTraceLeft ((pauliEigProj .Z b ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ)) * M)
          (c, e) (c', e') = M (b, c, e) (b, c', e') := by
      simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, pauliEigProj_Z, pureState_apply, ket_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single b (fun t _ ht => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht]) (by simp)]
      rw [Finset.sum_eq_single b (fun t _ ht => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [ht]) (by simp)]
      rw [Finset.sum_eq_single c (fun x _ hx => Finset.sum_eq_zero fun _ _ => by
        simp [Ne.symm hx]) (by simp)]
      rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
      simp
    have hcx : (cxKI * (ketPlusProj θ ⊗ₖ ρ) * cxKIᴴ) (b, c, e) (b, c', e') =
        ketPlusProj θ (b ^^ c) (b ^^ c') * ρ (c, e) (c', e') := by
      have hleft (t1 c1 : Bool) (e1 : E) :
          (cxKI * (ketPlusProj θ ⊗ₖ ρ)) (b, c, e) (t1, c1, e1) =
            ketPlusProj θ (b ^^ c) t1 * ρ (c, e) (c1, e1) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, cxKI, Matrix.of_apply,
          kroneckerMap_apply]
        rw [Finset.sum_eq_single (b ^^ c) (fun t _ ht => Finset.sum_eq_zero fun c2 _ =>
          Finset.sum_eq_zero fun e2 _ => by
            have hne : ¬ (b = (t ^^ c2) ∧ c = c2 ∧ e = e2) := by
              rintro ⟨h1, rfl, rfl⟩; apply ht; rw [h1]; simp
            simp [hne]) (by simp)]
        rw [Finset.sum_eq_single c (fun c2 _ hc2 => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hc2]) (by simp)]
        rw [Finset.sum_eq_single e (fun e2 _ he2 => by simp [Ne.symm he2]) (by simp)]
        simp
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hleft, conjTranspose_apply, cxKI, Matrix.of_apply]
      rw [Finset.sum_eq_single (b ^^ c') (fun t _ ht => Finset.sum_eq_zero fun c2 _ =>
        Finset.sum_eq_zero fun e2 _ => by
          have hne : ¬ (b = (t ^^ c2) ∧ c' = c2 ∧ e' = e2) := by
            rintro ⟨h1, rfl, rfl⟩; apply ht; rw [h1]; simp
          simp [hne]) (by simp)]
      rw [Finset.sum_eq_single c' (fun c2 _ hc2 => Finset.sum_eq_zero fun _ _ => by
        simp [Ne.symm hc2]) (by simp)]
      rw [Finset.sum_eq_single e' (fun e2 _ he2 => by simp [Ne.symm he2]) (by simp)]
      simp
    exact (hproj _).trans hcx
  -- Compute RHS directly
  have hRHS :
      ((2⁻¹ : ℂ) • ((zRot (signVal b * θ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
          (zRot (signVal b * θ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ)) (c, e) (c', e') =
        (2⁻¹ : ℂ) * (if c then Complex.exp (Complex.I * ↑(signVal b * θ)) else 1) *
          (if c' then Complex.exp (-(Complex.I * ↑(signVal b * θ))) else 1) *
          ρ (c, e) (c', e') := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type,
      conjTranspose_apply, kroneckerMap_apply, zRot_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single c' (fun x _ hx => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single e' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single c (fun x _ hx => Finset.sum_eq_zero fun _ _ => by
      simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    have hstar : star (if c' then Complex.exp (Complex.I * ↑(signVal b * θ)) else 1) =
        if c' then Complex.exp (-(Complex.I * ↑(signVal b * θ))) else 1 := by
      cases c'
      · simp
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, neg_mul]
    simp only [↓reduceIte, mul_one, hstar]
    ring
  rw [hLHS, hRHS, ketPlusProj_apply]
  have hphase : Complex.exp (Complex.I * ↑θ) * Complex.exp (-(Complex.I * ↑θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  cases b <;> cases c <;> cases c'
  · simp
  · simp
  · simp
  · simp
  · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_one]
    linear_combination (2⁻¹ * ρ (false, e) (false, e')) * hphase
  · simp [mul_neg]
  · simp [mul_neg]
  · simp only [Bool.true_xor, Bool.not_true, ↓reduceIte, signVal_true, neg_one_mul,
      Bool.false_eq_true, mul_one, Complex.ofReal_neg, mul_neg, neg_neg]
    linear_combination -(2⁻¹ * ρ (true, e) (true, e')) * hphase

/-- Discrete 16-angle parameterization `m · π/8` (`m : Fin 16`), encompassing both
`A = {ℓπ/8 | 0 ≤ ℓ < 8}` (Protocol 3) and `A_BFK = {ℓπ/4 | 0 ≤ ℓ < 8}` modulo `2π`. -/
@[expose] noncomputable def angle16 (m : Fin 16) : ℝ :=
  (m.val : ℝ) * Real.pi / 8

/-- Exact bijection `(θ_j, r_j) ∈ Fin 8 × Bool ≃ Fin 16` identifying `halfAngle θ_j + r_j π` with
`angle16 m` (`main.tex:556-557, 621-626`). -/
@[expose] def equivFin8BoolFin16 : Fin 8 × Bool ≃ Fin 16 where
  toFun p := ⟨p.1.val + if p.2 then 8 else 0, by cases p.2 <;> simp <;> omega⟩
  invFun m := (⟨m.val % 8, Nat.mod_lt _ (by omega)⟩, decide (8 ≤ m.val))
  left_inv := fun ⟨ℓ, r⟩ => by
    apply Prod.ext
    · apply Fin.ext; cases r <;> dsimp <;> omega
    · cases r <;> dsimp <;> simp
  right_inv m := by
    apply Fin.ext
    by_cases h : 8 ≤ m.val <;> simp [h] <;> omega

theorem angle16_equivFin8BoolFin16 (ℓ : Fin 8) (r : Bool) :
    angle16 (equivFin8BoolFin16 (ℓ, r)) = halfAngle ℓ + if r then Real.pi else 0 := by
  cases r
  · simp [angle16, equivFin8BoolFin16, halfAngle_eq]
  · simp only [angle16, equivFin8BoolFin16, Equiv.coe_fn_mk, halfAngle_eq, ↓reduceIte, Nat.cast_add,
      Nat.cast_ofNat]
    ring

theorem ketPlusProj_angle16_add (a b : Fin 16) :
    ketPlusProj (angle16 (a + b)) = ketPlusProj (angle16 a + angle16 b) := by
  by_cases h : a.val + b.val < 16
  · have hv : (a + b : Fin 16).val = a.val + b.val := by
      change (a.val + b.val) % 16 = a.val + b.val; omega
    have heq : angle16 (a + b) = angle16 a + angle16 b := by
      simp only [angle16, hv, Nat.cast_add]; ring
    rw [heq]
  · have hv : (a + b : Fin 16).val + 16 = a.val + b.val := by
      change (a.val + b.val) % 16 + 16 = a.val + b.val; omega
    have hcast : ((a + b : Fin 16).val : ℝ) + 16 = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hv
    have heq : angle16 a + angle16 b = angle16 (a + b) + (1 : ℤ) * (2 * Real.pi) := by
      simp only [angle16]; push_cast; linear_combination (Real.pi / 8) * hcast.symm
    rw [heq, ketPlusProj_add_two_pi_int]

theorem ketPlusProj_neg_angle16_add (a b : Fin 16) :
    ketPlusProj (-(angle16 (a + b))) = ketPlusProj (-(angle16 a) - angle16 b) := by
  have h : -(angle16 a) - angle16 b = -(angle16 a + angle16 b) := by ring
  rw [h]
  by_cases hlt : a.val + b.val < 16
  · have hv : (a + b : Fin 16).val = a.val + b.val := by
      change (a.val + b.val) % 16 = a.val + b.val; omega
    have heq : angle16 (a + b) = angle16 a + angle16 b := by
      simp only [angle16, hv, Nat.cast_add]; ring
    rw [heq]
  · have hv : (a + b : Fin 16).val + 16 = a.val + b.val := by
      change (a.val + b.val) % 16 + 16 = a.val + b.val; omega
    have hcast : ((a + b : Fin 16).val : ℝ) + 16 = (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hv
    have heq : -(angle16 a + angle16 b) = -(angle16 (a + b)) + (-1 : ℤ) * (2 * Real.pi) := by
      simp only [angle16]; push_cast; linear_combination -(Real.pi / 8) * hcast.symm
    rw [heq, ketPlusProj_add_two_pi_int]

theorem ketPlusProj_neg_angle16_neg (a : Fin 16) :
    ketPlusProj (-(angle16 (-a))) = ketPlusProj (angle16 a) := by
  by_cases h0 : a = 0
  · subst h0; simp [angle16]
  · have hv : (-a : Fin 16).val + a.val = 16 := by
      have ha : 0 < a.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
      change (16 - a.val) % 16 + a.val = 16
      omega
    have hcast : ((-a : Fin 16).val : ℝ) + (a.val : ℝ) = 16 := by exact_mod_cast hv
    have heq : -(angle16 (-a)) = angle16 a + (-1 : ℤ) * (2 * Real.pi) := by
      simp only [angle16]; push_cast; linear_combination -(Real.pi / 8) * hcast
    rw [heq, ketPlusProj_add_two_pi_int]

/-- Trace out the honest-client qubits `ℋ` after projecting each `j ∈ ℋ` onto `M j`, retaining the
arbitrary entangled server/environment register `E`. -/
@[expose] noncomputable def measureHonestClientsTrace {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (ℋ : Finset (Fin n)) (M : ℋ → Matrix Bool Bool ℂ)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) : Matrix E E ℂ :=
  partialTraceLeft ((tensorOp M ⊗ₖ (1 : Matrix E E ℂ)) * ρ)

/-- **Real Protocol 3 (`RM_RSP`) channel for a dishonest server (`main.tex:626`)**:
given arbitrary entangled server+environment state `ρ` on `(ℋ → Bool) × E`, target discrete angle
`t : Fin 16` (`θ = angle16 t`), and dishonest clients' aggregate angle `δD : Fin 16`, produces the
classical-quantum output on `(Fin 16 × Bool) × E` containing `(δ, b)` and the post-measurement
server/environment state. -/
@[expose] noncomputable def rmRSPDishonestServerRealMap {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (ℋ : Finset (Fin n)) (t δD : Fin 16)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    Matrix ((Fin 16 × Bool) × E) ((Fin 16 × Bool) × E) ℂ :=
  ((2 * 8 ^ ℋ.card : ℂ)⁻¹) •
    ∑ b : Bool, ∑ θH : ℋ → Fin 8, ∑ rH : ℋ → Bool,
      let δOut : Fin 16 := (if b then -t else t) -
        (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
      pureState (ket (δOut, b)) ⊗ₖ
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0))) ρ

/-- **Simulator 2 (`sim:sigDS`) channel for a dishonest server (`main.tex:599-624`)**:
applies `CX_{k, I}` + `Z`-measurement (`cx_measure_zRot_effect`, i.e., `Z_k^{(-1)^b θ}` with prob
`1/2`) to honest client `k`'s qubit, measures all `j ∈ ℋ` in `|+^{-θ_j - r_j π}⟩`, and outputs
`(δ_sim, b ^^ flipBit)` where `flipBit = false` is the **repaired** simulator and `flipBit = true`
is the **literal** `b ⊕ 1` written in `main.tex:612, 621`. -/
@[expose] noncomputable def rmRSPDishonestServerSimMap {n : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] {k : Fin n} (ℋ : Finset (Fin n)) (hk : k ∈ ℋ) (t δD : Fin 16) (flipBit : Bool)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    Matrix ((Fin 16 × Bool) × E) ((Fin 16 × Bool) × E) ℂ :=
  ((2 * 8 ^ ℋ.card : ℂ)⁻¹) •
    ∑ b : Bool, ∑ θH : ℋ → Fin 8, ∑ rH : ℋ → Bool,
      let δSim : Fin 16 := -(∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
      let U : Matrix (ℋ → Bool) (ℋ → Bool) ℂ :=
        tensorOp fun j : ℋ => if j = ⟨k, hk⟩ then zRot (signVal b * angle16 t) else 1
      let ρ' : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ :=
        (U ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ
      pureState (ket (δSim, b ^^ flipBit)) ⊗ₖ
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0))) ρ'

private theorem measureHonestClientsTrace_conj_zRot {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (M : ℋ → Matrix Bool Bool ℂ) (φ : ℋ → ℝ)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    measureHonestClientsTrace ℋ M
        (((tensorOp fun j => zRot (φ j)) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
          ((tensorOp fun j => zRot (φ j)) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) =
      measureHonestClientsTrace ℋ (fun j => (zRot (φ j))ᴴ * M j * zRot (φ j)) ρ := by
  ext e e'
  have hL :
      measureHonestClientsTrace ℋ M
          (((tensorOp fun j => zRot (φ j)) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
            ((tensorOp fun j => zRot (φ j)) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) e e' =
      ∑ x : ℋ → Bool, ∑ y : ℋ → Bool,
        (∏ j : ℋ, M j (x j) (y j)) *
          (∏ j : ℋ, zRot (φ j) (y j) (y j)) *
          star (∏ j : ℋ, zRot (φ j) (x j) (x j)) * ρ (y, e) (x, e') := by
    simp only [measureHonestClientsTrace, partialTraceLeft_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply,
      tensorOp_apply, star_mul']
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single e (fun e1 _ he1 => by simp [Ne.symm he1]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single x (fun z _ hz => Finset.sum_eq_zero fun e2 _ => by
      have hex : ∃ j : ℋ, x j ≠ z j := by
        by_contra hall; push Not at hall; exact hz (funext hall).symm
      obtain ⟨j, hj⟩ := hex
      have hp0 : (∏ i : ℋ, zRot (φ i) (x i) (z i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zRot_apply, hj])
      rw [hp0]; simp) (by simp)]
    rw [Finset.sum_eq_single e' (fun e2 _ he2 => by simp [Ne.symm he2]) (by simp)]
    rw [Finset.sum_eq_single y (fun w _ hw => Finset.sum_eq_zero fun e3 _ => by
      have hex : ∃ j : ℋ, y j ≠ w j := by
        by_contra hall; push Not at hall; exact hw (funext hall).symm
      obtain ⟨j, hj⟩ := hex
      have hp0 : (∏ i : ℋ, zRot (φ i) (y i) (w i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zRot_apply, hj])
      rw [hp0]; simp) (by simp)]
    rw [Finset.sum_eq_single e (fun e3 _ he3 => by simp [Ne.symm he3]) (by simp)]
    simp only [↓reduceIte, mul_one, star_one]
    ring
  have hR :
      measureHonestClientsTrace ℋ (fun j => (zRot (φ j))ᴴ * M j * zRot (φ j)) ρ e e' =
      ∑ x : ℋ → Bool, ∑ y : ℋ → Bool,
        (∏ j : ℋ, M j (x j) (y j)) *
          (∏ j : ℋ, zRot (φ j) (y j) (y j)) *
          star (∏ j : ℋ, zRot (φ j) (x j) (x j)) * ρ (y, e) (x, e') := by
    have hpt (j : ℋ) (a b : Bool) :
        ((zRot (φ j))ᴴ * M j * zRot (φ j)) a b =
          star (zRot (φ j) a a) * M j a b * zRot (φ j) b b := by
      simp only [Matrix.mul_apply, conjTranspose_apply]
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [zRot_apply, hc]) (by simp)]
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [zRot_apply, hc]) (by simp)]
    simp only [measureHonestClientsTrace, partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, tensorOp_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single e (fun e1 _ he1 => by simp [Ne.symm he1]) (by simp)]
    simp only [↓reduceIte, mul_one]
    simp_rw [hpt, Finset.prod_mul_distrib]
    have hstar : star (∏ j : ℋ, zRot (φ j) (x j) (x j)) =
        ∏ j : ℋ, star (zRot (φ j) (x j) (x j)) := by
      simp only [Complex.star_def, map_prod]
    rw [hstar]
    ring
  exact hL.trans hR.symm

/-- **Headline Theorem (Section 3.2 Dishonest Server Security, `main.tex:621-628`)**:
For EVERY honest client subset `ℋ` containing `C_k`, EVERY discrete target angle `t : Fin 16`
(`θ = t·π/8`, covering both `A = {ℓπ/8}` and `A_BFK = {ℓπ/4}`), EVERY dishonest report aggregate
`δD : Fin 16`, and EVERY arbitrary entangled server+environment state
`ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ`, the real Protocol 3 (`RM_RSP`) channel equals
the repaired Simulator 2 (`sim:sigDS` outputting `(δ, b)` without flipping `b`) identically
(`ε = 0`). -/
theorem rmRSP_dishonestServer_eq_sim {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {k : Fin n} (ℋ : Finset (Fin n)) (hk : k ∈ ℋ) (t δD : Fin 16)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    rmRSPDishonestServerRealMap ℋ t δD ρ = rmRSPDishonestServerSimMap ℋ hk t δD false ρ := by
  simp only [rmRSPDishonestServerRealMap, rmRSPDishonestServerSimMap, Bool.xor_false]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  -- Reindex `(θH, rH) : (ℋ → Fin 8) × (ℋ → Bool)` into `m : ℋ → Fin 16` via `equivFin8BoolFin16`
  let e16 : ((ℋ → Fin 8) × (ℋ → Bool)) ≃ (ℋ → Fin 16) :=
    { toFun := fun p j => equivFin8BoolFin16 (p.1 j, p.2 j)
      invFun := fun m => (fun j => (equivFin8BoolFin16.symm (m j)).1,
        fun j => (equivFin8BoolFin16.symm (m j)).2)
      left_inv := fun ⟨θH, rH⟩ => by
        apply Prod.ext <;> (funext j; simp)
      right_inv := fun m => by
        funext j; simp }
  -- Rewrite both double sums over `(θH, rH)` as sums over `m : ℋ → Fin 16`
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e16.symm]
  conv_rhs => rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e16.symm]
  have hLHS_rew (m : ℋ → Fin 16) :
      (pureState (ket ((if b then -t else t) -
          (∑ j : ℋ, equivFin8BoolFin16 ((e16.symm m).1 j, (e16.symm m).2 j)) - δD, b)) ⊗ₖ
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle ((e16.symm m).1 j) +
            if (e16.symm m).2 j then Real.pi else 0))) ρ) =
      pureState (ket ((if b then -t else t) - (∑ j : ℋ, m j) - δD, b)) ⊗ₖ
        measureHonestClientsTrace ℋ (fun j => ketPlusProj (-(angle16 (m j)))) ρ := by
    have hm (j : ℋ) : equivFin8BoolFin16 ((e16.symm m).1 j, (e16.symm m).2 j) = m j := by
      simp [e16]
    have hang (j : ℋ) :
        halfAngle ((e16.symm m).1 j) + (if (e16.symm m).2 j then Real.pi else 0) =
          angle16 (m j) := by
      rw [← angle16_equivFin8BoolFin16, hm j]
    simp_rw [hm, hang]
  have hRHS_rew (m : ℋ → Fin 16) :
      let U : Matrix (ℋ → Bool) (ℋ → Bool) ℂ :=
        tensorOp fun j : ℋ => if j = ⟨k, hk⟩ then zRot (signVal b * angle16 t) else 1
      let ρ' : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ :=
        (U ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ
      (pureState (ket (-(∑ j : ℋ, equivFin8BoolFin16 ((e16.symm m).1 j, (e16.symm m).2 j)) - δD,
          b)) ⊗ₖ
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle ((e16.symm m).1 j) +
            if (e16.symm m).2 j then Real.pi else 0))) ρ') =
      pureState (ket (-(∑ j : ℋ, m j) - δD, b)) ⊗ₖ
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(angle16 (m j + if j = ⟨k, hk⟩ then (if b then -t else t)
            else 0)))) ρ := by
    intro U ρ'
    have hm (j : ℋ) : equivFin8BoolFin16 ((e16.symm m).1 j, (e16.symm m).2 j) = m j := by
      simp [e16]
    have hang (j : ℋ) :
        halfAngle ((e16.symm m).1 j) + (if (e16.symm m).2 j then Real.pi else 0) =
          angle16 (m j) := by
      rw [← angle16_equivFin8BoolFin16, hm j]
    simp_rw [hm, hang]
    congr 1
    have hU : U = tensorOp fun j : ℋ => zRot (if j = ⟨k, hk⟩ then signVal b * angle16 t else 0) :=
      congrArg tensorOp (funext fun j => by split_ifs <;> simp [zRot_zero])
    change measureHonestClientsTrace ℋ _ ((U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ) = _
    rw [hU, measureHonestClientsTrace_conj_zRot]
    congr 1; funext j
    by_cases hj : j = ⟨k, hk⟩
    · simp only [hj, ↓reduceIte]
      have hrot :
          (zRot (signVal b * angle16 t))ᴴ * ketPlusProj (-(angle16 (m ⟨k, hk⟩))) *
              zRot (signVal b * angle16 t) =
            ketPlusProj (-(angle16 (m ⟨k, hk⟩)) - signVal b * angle16 t) := by
        have h := zRot_mul_ketPlusProj (-(signVal b * angle16 t)) (-(angle16 (m ⟨k, hk⟩)))
        rw [zRot_conjTranspose] at h ⊢
        rw [neg_neg] at h
        simpa [sub_eq_add_neg] using h
      rw [hrot]
      cases b
      · simp only [signVal_false, one_mul, Bool.false_eq_true, ↓reduceIte]
        exact (ketPlusProj_neg_angle16_add (m ⟨k, hk⟩) t).symm
      · simp only [signVal_true, neg_one_mul, ↓reduceIte, sub_neg_eq_add]
        have h1 := ketPlusProj_neg_angle16_add (m ⟨k, hk⟩) (-t)
        rw [h1]
        have h2 : ketPlusProj (-(angle16 (m ⟨k, hk⟩)) - angle16 (-t)) =
            ketPlusProj (-(angle16 (m ⟨k, hk⟩)) + angle16 t) := by
          have hz := zRot_mul_ketPlusProj (-(angle16 (m ⟨k, hk⟩))) (-(angle16 (-t)))
          have hz' := zRot_mul_ketPlusProj (-(angle16 (m ⟨k, hk⟩))) (angle16 t)
          rw [ketPlusProj_neg_angle16_neg t] at hz
          have heq := hz.symm.trans hz'
          convert heq using 2 <;> ring
        exact h2.symm
    · simp [hj, zRot_zero]
  simp_rw [hLHS_rew, hRHS_rew]
  -- Apply the shift bijection `m ↦ m - Pi.single ⟨k, hk⟩ (if b then -t else t)` on `ℋ → Fin 16`!
  let δt : Fin 16 := if b then -t else t
  let eShift : (ℋ → Fin 16) ≃ (ℋ → Fin 16) :=
    { toFun := fun m j => m j - if j = ⟨k, hk⟩ then δt else 0
      invFun := fun m j => m j + if j = ⟨k, hk⟩ then δt else 0
      left_inv := fun m => by funext j; simp
      right_inv := fun m => by funext j; simp }
  conv_rhs => rw [← Equiv.sum_comp eShift]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsum : (∑ j : ℋ, (m j - if j = ⟨k, hk⟩ then δt else 0)) = (∑ j : ℋ, m j) - δt := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (⟨k, hk⟩ : ℋ) (fun j _ hj => by simp [hj]) (by simp)]
    simp only [↓reduceIte]
  have h1 : -(∑ j : ℋ, (m j - if j = ⟨k, hk⟩ then δt else 0)) - δD = δt - (∑ j : ℋ, m j) - δD := by
    rw [hsum]; abel
  simp only [eShift, Equiv.coe_fn_mk]
  rw [h1]
  congr 2; funext j; exact congrArg (fun x => ketPlusProj (-(angle16 x))) (sub_add_cancel _ _).symm

/-- **Dishonest-Server AC `ε = 0` Secure Construction** (`main.tex:628-632`). -/
theorem rmRSP_ac_secure_dishonestServer {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {k : Fin n} (ℋ : Finset (Fin n)) (hk : k ∈ ℋ) (t δD : Fin 16)
    (chReal chSim : CPTPMap ((ℋ → Bool) × E) ((Fin 16 × Bool) × E))
    (hReal : ∀ ρ, chReal.apply ρ = rmRSPDishonestServerRealMap ℋ t δD ρ)
    (hSim : ∀ ρ, chSim.apply ρ = rmRSPDishonestServerSimMap ℋ hk t δD false ρ) :
    let A := quantumChannelACSystem (Fin n ⊕ Unit) ((ℋ → Bool) × E) ((Fin 16 × Bool) × E)
    let R_real : FilteredResource A := ⟨chReal, fun S => A.idConv S⟩
    let S_ideal : FilteredResource A := ⟨chSim, fun S => A.idConv S⟩
    SecureConstruction A R_real S_ideal (Sum.inl '' (ℋ : Set (Fin n))) (Protocol.id A) 0 :=
  quantumChannelACSystem_secureConstruction_zero_of_apply_eq _ chReal chSim fun ρ => by
    rw [hReal ρ, hSim ρ, rmRSP_dishonestServer_eq_sim]

theorem rmRSPDishonestServerRealMap_eq_sum {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ℋ : Finset (Fin n)) (t δD : Fin 16)
    (ρ : Matrix ((ℋ → Bool) × E) ((ℋ → Bool) × E) ℂ) :
    rmRSPDishonestServerRealMap ℋ t δD ρ =
      ((2 * 8 ^ ℋ.card : ℂ)⁻¹) •
        ∑ b : Bool, ∑ θH : ℋ → Fin 8, ∑ rH : ℋ → Bool,
          let δOut : Fin 16 := (if b then -t else t) -
            (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - δD
          pureState (ket (δOut, b)) ⊗ₖ
            partialTraceLeft ((tensorOp (fun j =>
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0))) ⊗ₖ
                (1 : Matrix E E ℂ)) * ρ) := by
  rfl

/-- **Formalization Note Counterexample (`main.tex:612, 621, 624`)**:
In literal Simulator 2 (`sim:sigDS`), outputting `(δ_sim, b ⊕ 1)` instead of `(δ_sim, b)` flips
the sign of `θ` in the output distribution. Concretely, for `n = 1, k = 0, ℋ = {0}, θ = π/2`
(`t = 4 : Fin 16`), `δD = 0`, and server state `ψ_0 = |+⟩⟨+|`, the probability of outputting
`(δ = π/2, b_out = false)` is `1/16` in Protocol 3 (`RM_RSP`), whereas literal Simulator 2
outputs `(δ = π/2, b_out = false)` with probability `0`! -/
theorem simSigDS_flippedBit_distinguishable :
    let ℋ : Finset (Fin 1) := Finset.univ
    let hk : (0 : Fin 1) ∈ ℋ := Finset.mem_univ 0
    let ρ : Matrix ((ℋ → Bool) × Unit) ((ℋ → Bool) × Unit) ℂ :=
      tensorOp (fun _ : ℋ => ketPlusProj 0) ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rmRSPDishonestServerRealMap ℋ 4 0 ρ ((4, false), ()) ((4, false), ()) = (16⁻¹ : ℂ) ∧
      rmRSPDishonestServerSimMap ℋ hk 4 0 true ρ ((4, false), ()) ((4, false), ()) = 0 := by
  intro ℋ hk ρ
  have htr_meas (φ : ℝ) :
      measureHonestClientsTrace ℋ (fun _ => ketPlusProj φ) ρ () () =
        (ketPlusProj φ * ketPlusProj 0).trace := by
    simp only [measureHonestClientsTrace, ρ, partialTraceLeft_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
      Fintype.sum_unique, tensorOp_apply]
    let e0 : (ℋ → Bool) ≃ Bool :=
      { toFun := fun f => f ⟨0, hk⟩, invFun := fun b _ => b
        left_inv := fun f => funext fun ⟨j, _⟩ => by
          obtain rfl : j = 0 := Subsingleton.elim j 0; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e0.symm]
    simp_rw [← Equiv.sum_comp e0.symm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, e0, Equiv.coe_fn_symm_mk]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hcard : ℋ = {0} := by ext j; simp [ℋ, Subsingleton.elim j 0]
    have hprod (M : Matrix Bool Bool ℂ) (x y : Bool) : (∏ _j : ℋ, M x y) = M x y := by
      simp [Finset.prod_const, hcard]
    rw [hprod, hprod]
  have hcardH : ℋ.card = 1 := by decide
  have htr0 : (ketPlusProj 0 * ketPlusProj 0).trace = 1 := by
    have h := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .I .I
    rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_I, Matrix.mul_one, Matrix.mul_one] at h
    simpa using h
  have htrPi : (ketPlusProj (-Real.pi) * ketPlusProj 0).trace = 0 := by
    have hneg : ketPlusProj (-Real.pi) = ketPlusProj Real.pi := by
      have h := ketPlusProj_add_two_pi_int (-Real.pi) 1
      rw [show -Real.pi + (1 : ℤ) * (2 * Real.pi) = Real.pi by push_cast; ring] at h
      exact h.symm
    have hp : ketPlusProj Real.pi = pauliZ * ketPlusProj 0 * pauliZ := by
      simpa using (pauliZ_mul_ketPlusProj 0).symm
    rw [hneg, hp, show (pauliZ * ketPlusProj 0 * pauliZ) * ketPlusProj 0 =
        pauliZ * (ketPlusProj 0 * pauliZ * ketPlusProj 0) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    have hz := trace_ketPlusProj_pauli_ketPlusProj_pauli 0 .Z .Z
    rw [trace_ketPlusProj_singlePauliMat, singlePauliMat_Z] at hz
    simpa only [Matrix.mul_assoc, mul_zero] using hz
  constructor
  · simp only [rmRSPDishonestServerRealMap, hcardH, pow_one, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_bool, Matrix.add_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
      ket_apply, Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add]
    have hR : (∑ θH : ℋ → Fin 8, ∑ rH : ℋ → Bool,
        (if (4 : Fin 16) = (4 : Fin 16) - (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - 0 ∧ True
          then (1 : ℂ) else 0) *
        star (if (4 : Fin 16) = (4 : Fin 16) - (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - 0 ∧
          True then (1 : ℂ) else 0) *
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0))) ρ () ()) =
        1 := by
      have huniq : ∀ j : ℋ, j = ⟨0, hk⟩ := fun ⟨j, hj⟩ => Subtype.ext (Subsingleton.elim j 0)
      rw [Finset.sum_eq_single (fun _ : ℋ => (0 : Fin 8))]
      · rw [Finset.sum_eq_single (fun _ : ℋ => false)]
        · have hsum0 : (∑ j : ℋ, equivFin8BoolFin16 ((0 : Fin 8), false)) = 0 := by
            simp [equivFin8BoolFin16]
          simp only [hsum0, sub_zero, and_self, ↓reduceIte, star_one, one_mul, Bool.false_eq_true,
            halfAngle_zero, add_zero, neg_zero]
          exact (htr_meas 0).trans htr0
        · intro rH _ hrH
          have hrT : rH ⟨0, hk⟩ = true := by
            by_contra hf
            apply hrH; funext j; rw [huniq j]; exact Bool.eq_false_iff.mpr hf
          have hsum : (∑ j : ℋ, equivFin8BoolFin16 ((0 : Fin 8), rH j)) = 8 := by
            have h1 : (∑ j : ℋ, equivFin8BoolFin16 ((0 : Fin 8), rH j)) =
                equivFin8BoolFin16 ((0 : Fin 8), rH ⟨0, hk⟩) := by
              rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => absurd (huniq j) hj) (by simp)]
            rw [h1, hrT]; decide
          rw [hsum]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro θH _ hθH
        refine Finset.sum_eq_zero fun rH _ => ?_
        have hne0 : θH ⟨0, hk⟩ ≠ 0 := by
          intro h0; apply hθH; funext j; rw [huniq j]; exact h0
        have hsum : (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) =
            equivFin8BoolFin16 (θH ⟨0, hk⟩, rH ⟨0, hk⟩) := by
          rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => absurd (huniq j) hj) (by simp)]
        have hne :
            (4 : Fin 16) ≠ (4 : Fin 16) - equivFin8BoolFin16 (θH ⟨0, hk⟩, rH ⟨0, hk⟩) - 0 := by
          intro heq
          have hm0 : equivFin8BoolFin16 (θH ⟨0, hk⟩, rH ⟨0, hk⟩) = 0 := by
            have := congrArg (fun x => (4 : Fin 16) - x) heq.symm
            simpa using this
          have hval : (θH ⟨0, hk⟩).val = 0 := by
            have hv := congrArg Fin.val hm0
            simp only [equivFin8BoolFin16, Equiv.coe_fn_mk, Fin.val_zero] at hv
            cases rH ⟨0, hk⟩ <;> omega
          exact hne0 (Fin.ext hval)
        rw [hsum, ite_eq_right (by intro ⟨h1, _⟩; exact hne h1)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hR]
    norm_num
  · simp only [rmRSPDishonestServerSimMap, hcardH, pow_one, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_bool, Matrix.add_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
      ket_apply, Prod.mk.injEq, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    have huniq : ∀ j : ℋ, j = ⟨0, hk⟩ := fun ⟨j, hj⟩ => Subtype.ext (Subsingleton.elim j 0)
    have hsum0 : (∑ θH : ℋ → Fin 8, ∑ rH : ℋ → Bool,
        (if (4 : Fin 16) = -(∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - 0 ∧ True
          then (1 : ℂ) else 0) *
        star (if (4 : Fin 16) = -(∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - 0 ∧ True
          then (1 : ℂ) else 0) *
        measureHonestClientsTrace ℋ
          (fun j => ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)))
          (((tensorOp fun j : ℋ => if j = ⟨0, hk⟩ then zRot (signVal true * angle16 4) else 1) ⊗ₖ
              (1 : Matrix Unit Unit ℂ)) * ρ *
            ((tensorOp fun j : ℋ => if j = ⟨0, hk⟩ then zRot (signVal true * angle16 4) else 1) ⊗ₖ
              (1 : Matrix Unit Unit ℂ))ᴴ) () ()) = 0 := by
      refine Finset.sum_eq_zero fun θH _ => Finset.sum_eq_zero fun rH _ => ?_
      by_cases hcond : (4 : Fin 16) = -(∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) - 0
      · have hsum : (∑ j : ℋ, equivFin8BoolFin16 (θH j, rH j)) =
            equivFin8BoolFin16 (θH ⟨0, hk⟩, rH ⟨0, hk⟩) := by
          rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => absurd (huniq j) hj) (by simp)]
        have hm12 : equivFin8BoolFin16 (θH ⟨0, hk⟩, rH ⟨0, hk⟩) = 12 := by
          rw [hsum, sub_zero] at hcond
          have := congrArg (fun x : Fin 16 => -x) hcond.symm
          simpa [show (-4 : Fin 16) = 12 by decide] using this
        have hU : (tensorOp fun j : ℋ => if j = ⟨0, hk⟩ then zRot (signVal true * angle16 4)
            else 1) = tensorOp (fun _ : ℋ => zRot (-(angle16 4))) := by
          congr 1; funext j; rw [huniq j]; simp [signVal_true]
        rw [hU, measureHonestClientsTrace_conj_zRot]
        have hang : ∀ j : ℋ,
            (zRot (-(angle16 4)))ᴴ *
              ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) *
              zRot (-(angle16 4)) = ketPlusProj (-Real.pi) := by
          intro j
          rw [huniq j, ← angle16_equivFin8BoolFin16, hm12]
          have hrot := zRot_mul_ketPlusProj (angle16 4) (-(angle16 12))
          rw [zRot_conjTranspose] at hrot ⊢
          rw [neg_neg, hrot]
          congr 1; simp only [angle16]; norm_num; ring
        have hM : (fun j : ℋ => (zRot (-(angle16 4)))ᴴ *
            ketPlusProj (-(halfAngle (θH j) + if rH j then Real.pi else 0)) *
            zRot (-(angle16 4))) = fun _ : ℋ => ketPlusProj (-Real.pi) := funext hang
        rw [hM, htr_meas (-Real.pi), htrPi, mul_zero]
      · rw [ite_eq_right (by intro ⟨h1, _⟩; exact hcond h1)]; simp
    rw [hsum0, mul_zero]

end DishonestServerSecurity

end Papers.arxiv_2506_21988
