module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Read-Only Opacity and
   Restricted-Access Inference on Quantum Memories via U-QRAM", arXiv:2512.18526,
   https://arxiv.org/abs/2512.18526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Papers.arxiv_2512_18526.Defs

/-!
# U-QRAM Read Unitary, Controlled Decomposition, and Phase Kickback

This module formalizes Section 2 of Leonardo Bohac, *"Read-Only Opacity and Restricted-Access
Inference on Quantum Memories via U-QRAM"* (`arXiv:2512.18526`):

* Definition 2.1 (`def:uqram`, `eq:uqram`): unitarity and computational-basis action of
  `uqramUnitary`.
* Lemma 2.2 (`lem:controlled`, `eq:controlled`): controlled decomposition
  `U_UQRAM = ∑ m, V_m ⊗ |m⟩⟨m|` and the corresponding block-diagonal decomposition and projector
  commutation of the extended read unitary `Ũ`.
* Lemma 2.3 (`lem:phase`): phase-kickback reduction `V_m(|ψ⟩_A |-⟩_D) = (O_m|ψ⟩_A) |-⟩_D` with
  `O_m|a⟩ = (-1)^{m_a}|a⟩`.
-/

public section

namespace Papers.arxiv_2512_18526

open Matrix Cslib.Quantum
open scoped Kronecker

/-! ### Definition 2.1: Unitarity and basis action of `U_UQRAM` -/

/-- `uqramUnitary n` is Hermitian. -/
theorem uqramUnitary_isHermitian (n : ℕ) : (uqramUnitary n)ᴴ = uqramUnitary n := by
  ext ⟨⟨a₁, y₁⟩, m₁⟩ ⟨⟨a₂, y₂⟩, m₂⟩
  simp only [Matrix.conjTranspose_apply, uqramUnitary_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂ <;> by_cases hm : m₁ = m₂
  · subst ha; subst hm
    cases y₁ <;> cases y₂ <;> cases m₁ a₁ <;> simp
  · simp [ha, hm, Ne.symm hm]
  · simp [ha, hm, Ne.symm ha]
  · simp [ha, hm, Ne.symm ha]

/-- `uqramUnitary n` is involutive: `U_UQRAM * U_UQRAM = 1`. -/
theorem uqramUnitary_mul_self (n : ℕ) : uqramUnitary n * uqramUnitary n = 1 := by
  ext ⟨⟨a₁, y₁⟩, m₁⟩ ⟨⟨a₂, y₂⟩, m₂⟩
  simp only [Matrix.mul_apply, uqramUnitary_apply, Matrix.one_apply]
  let mid : (Addr n × Bool) × TruthTable n := ((a₂, xor y₂ (m₂ a₂)), m₂)
  rw [Finset.sum_eq_single mid]
  · simp only [mid, ↓reduceIte, mul_one, Prod.mk.injEq]
    by_cases ha : a₁ = a₂ <;> by_cases hm : m₁ = m₂
    · subst ha; subst hm
      cases y₁ <;> cases y₂ <;> cases m₁ a₁ <;> simp
    · simp [ha, hm]
    · simp [ha, hm]
    · simp [ha, hm]
  · intro q _ hq
    simp [mid, hq]
  · intro h; exact (h (Finset.mem_univ mid)).elim

/-- **Definition 2.1 (`def:uqram`)**: `U_UQRAM` is unitary on `A ⊗ D ⊗ M`. -/
theorem uqramUnitary_mem_unitaryGroup (n : ℕ) :
    uqramUnitary n ∈ unitaryGroup ((Addr n × Bool) × TruthTable n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, uqramUnitary_isHermitian]
  exact uqramUnitary_mul_self n

/-- **Definition 2.1 (`eq:uqram`)**: on computational basis states,
`U_UQRAM |a⟩_A |y⟩_D |m⟩_M = |a⟩_A |y ⊕ m_a⟩_D |m⟩_M`. -/
theorem uqramUnitary_action_ket (n : ℕ) (a : Addr n) (y : Bool) (m : TruthTable n) :
    (uqramUnitary n).toEuclideanLin (prodState (prodState (ket a) (ket y)) (ket m)) =
      prodState (prodState (ket a) (ket (xor y (m a)))) (ket m) := by
  rw [prodState_ket, prodState_ket, prodState_ket, prodState_ket]
  ext p
  change ((uqramUnitary n) *ᵥ (ket ((a, y), m)).ofLp) p = (ket ((a, xor y (m a)), m)).ofLp p
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((a, y), m)]
  · simp [uqramUnitary_apply, ket_apply]
  · intro q _ hq
    simp [ket_apply, hq]
  · intro h; exact (h (Finset.mem_univ ((a, y), m))).elim

/-! ### Lemma 2.2: Controlled decomposition -/

/-- Each controlled operator `V_m` is Hermitian. -/
theorem controlledReadUnitary_isHermitian (n : ℕ) (m : TruthTable n) :
    (controlledReadUnitary n m)ᴴ = controlledReadUnitary n m := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [Matrix.conjTranspose_apply, controlledReadUnitary_apply, Prod.mk.injEq]
  by_cases ha : a₁ = a₂
  · subst ha
    cases y₁ <;> cases y₂ <;> cases m a₁ <;> simp
  · simp [ha, Ne.symm ha]

/-- Each controlled operator `V_m` is involutive: `V_m * V_m = 1`. -/
theorem controlledReadUnitary_mul_self (n : ℕ) (m : TruthTable n) :
    controlledReadUnitary n m * controlledReadUnitary n m = 1 := by
  ext ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
  simp only [Matrix.mul_apply, controlledReadUnitary_apply, Matrix.one_apply]
  let mid : Addr n × Bool := (a₂, xor y₂ (m a₂))
  rw [Finset.sum_eq_single mid]
  · simp only [mid, ↓reduceIte, mul_one, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      cases y₁ <;> cases y₂ <;> cases m a₁ <;> simp
    · simp [ha]
  · intro q _ hq
    simp [mid, hq]
  · intro h; exact (h (Finset.mem_univ mid)).elim

/-- Each controlled operator `V_m` is unitary on `A ⊗ D`. -/
theorem controlledReadUnitary_mem_unitaryGroup (n : ℕ) (m : TruthTable n) :
    controlledReadUnitary n m ∈ unitaryGroup (Addr n × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    controlledReadUnitary_isHermitian]
  exact controlledReadUnitary_mul_self n m

/-- Action of `V_m` on computational basis states:
`V_m |a⟩_A |y⟩_D = |a⟩_A |y ⊕ m_a⟩_D` (`main.tex`, Lemma 2.2). -/
theorem controlledReadUnitary_action_ket (n : ℕ) (m : TruthTable n) (a : Addr n) (y : Bool) :
    (controlledReadUnitary n m).toEuclideanLin (prodState (ket a) (ket y)) =
      prodState (ket a) (ket (xor y (m a))) := by
  rw [prodState_ket, prodState_ket]
  ext p
  change ((controlledReadUnitary n m) *ᵥ (ket (a, y)).ofLp) p = (ket (a, xor y (m a))).ofLp p
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (a, y)]
  · simp [controlledReadUnitary_apply, ket_apply]
  · intro q _ hq
    simp [ket_apply, hq]
  · intro h; exact (h (Finset.mem_univ (a, y))).elim

/-- **Lemma 2.2 (`lem:controlled`, `eq:controlled`)**: explicit controlled decomposition
`U_UQRAM = ∑ m, V_m ⊗ |m⟩⟨m|_M`. -/
theorem uqramUnitary_eq_sum_controlled (n : ℕ) :
    uqramUnitary n = ∑ m : TruthTable n, controlledReadUnitary n m ⊗ₖ pureState (ket m) := by
  ext ⟨p₁, m₁⟩ ⟨q₁, m₂⟩
  rw [uqramUnitary_apply, Matrix.sum_apply]
  simp only [kroneckerMap_apply, controlledReadUnitary_apply, pureState_ket_eq_single,
    Matrix.single, Matrix.of_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [Finset.sum_eq_single m₁]
    · by_cases hp : p₁ = (q₁.1, xor q₁.2 (m₁ q₁.1)) <;> simp [hp]
    · intro m _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ m₁)).elim
  · have hne : (p₁, m₁) ≠ ((q₁.1, xor q₁.2 (m₂ q₁.1)), m₂) := fun h ↦
      hm (congr_arg Prod.snd h)
    simp only [hne, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : ¬(m = m₁ ∧ m = m₂) := fun ⟨h₁, h₂⟩ ↦ hm (h₁.symm.trans h₂)
    simp [this]

/-- **Lemma 2.2 (`lem:controlled`, existential statement)**: there exist unitaries
`{V_m}_{m ∈ {0, 1}^N}` on `A ⊗ D` acting by `V_m |a⟩|y⟩ = |a⟩|y ⊕ m_a⟩` such that
`U_UQRAM = ∑ m, V_m ⊗ |m⟩⟨m|_M`. -/
theorem exists_controlled_decomposition (n : ℕ) :
    ∃ V : TruthTable n → Matrix (Addr n × Bool) (Addr n × Bool) ℂ,
      (∀ m, V m ∈ unitaryGroup (Addr n × Bool) ℂ) ∧
      (∀ m a y, (V m).toEuclideanLin (prodState (ket a) (ket y)) =
        prodState (ket a) (ket (xor y (m a)))) ∧
      uqramUnitary n = ∑ m : TruthTable n, V m ⊗ₖ pureState (ket m) :=
  ⟨controlledReadUnitary n, controlledReadUnitary_mem_unitaryGroup n,
    controlledReadUnitary_action_ket n, uqramUnitary_eq_sum_controlled n⟩

/-- Block-diagonal controlled decomposition of the extended read unitary `Ũ` on `S ⊗ M`:
`Ũ = ∑ m, (V_m ⊗ Id_R) ⊗ |m⟩⟨m|_M` (`main.tex`, proof of Lemma 4.1). -/
theorem extendedUqramUnitary_eq_sum_controlled (n : ℕ) (R : Type*) [DecidableEq R] :
    extendedUqramUnitary n R =
      ∑ m : TruthTable n,
        (controlledReadUnitary n m ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ pureState (ket m) := by
  ext ⟨⟨p₁, r₁⟩, m₁⟩ ⟨⟨q₁, r₂⟩, m₂⟩
  rw [extendedUqramUnitary_apply, Matrix.sum_apply]
  simp only [kroneckerMap_apply, controlledReadUnitary_apply, Matrix.one_apply,
    pureState_ket_eq_single, Matrix.single, Matrix.of_apply]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [Finset.sum_eq_single m₁]
    · by_cases hp : p₁ = (q₁.1, xor q₁.2 (m₁ q₁.1)) <;> by_cases hr : r₁ = r₂ <;> simp [hp, hr]
    · intro m _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ m₁)).elim
  · have hne : ((p₁, r₁), m₁) ≠ (((q₁.1, xor q₁.2 (m₂ q₁.1)), r₂), m₂) := fun h ↦
      hm (congr_arg Prod.snd h)
    simp only [hne, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have : ¬(m = m₁ ∧ m = m₂) := fun ⟨h₁, h₂⟩ ↦ hm (h₁.symm.trans h₂)
    simp [this]

/-- The extended read unitary `Ũ` commutes with every truth-table projector `Id_S ⊗ |m⟩⟨m|_M`
(`main.tex`, proof of Lemma 4.1). -/
theorem extendedUqramUnitary_commute_proj (n : ℕ) (R : Type*) [Fintype R] [DecidableEq R]
    (m : TruthTable n) :
    ((1 : Matrix (Accessible n R) (Accessible n R) ℂ) ⊗ₖ pureState (ket m)) *
        extendedUqramUnitary n R =
      extendedUqramUnitary n R *
        ((1 : Matrix (Accessible n R) (Accessible n R) ℂ) ⊗ₖ pureState (ket m)) := by
  rw [extendedUqramUnitary_eq_sum_controlled n R, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    pureState_ket_eq_single, pureState_ket_eq_single]
  by_cases h : m = m'
  · subst h
    simp [Matrix.single_mul_single_same]
  · have h1 : Matrix.single m m (1 : ℂ) * Matrix.single m' m' (1 : ℂ) = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = m
      · subst hk; simp [Matrix.single, Ne.symm h]
      · simp [Matrix.single, Ne.symm hk]
    have h2 : Matrix.single m' m' (1 : ℂ) * Matrix.single m m (1 : ℂ) = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = m'
      · subst hk; simp [Matrix.single, h]
      · simp [Matrix.single, Ne.symm hk]
    rw [h1, h2, Matrix.kronecker_zero]

/-! ### Lemma 2.3: Phase-kickback reduction -/

/-- The phase oracle `O_m` is unitary on the address register `A`. -/
theorem phaseOracle_mem_unitaryGroup (n : ℕ) (m : TruthTable n) :
    phaseOracle n m ∈ unitaryGroup (Addr n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.conjTranspose_apply, phaseOracle_apply, ↓reduceIte]
    by_cases h : a = b
    · subst h
      cases m a <;> simp
    · simp [h]
  · intro c _ hc
    simp [Matrix.conjTranspose_apply, phaseOracle_apply, hc]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- Action of the phase oracle on computational basis vectors:
`O_m |a⟩ = (-1)^{m_a} |a⟩` (`main.tex`, Lemma 2.3). -/
theorem phaseOracle_action_ket (n : ℕ) (m : TruthTable n) (a : Addr n) :
    (phaseOracle n m).toEuclideanLin (ket a) = ((-1 : ℂ) ^ (m a).toNat) • ket a := by
  ext b
  change ((phaseOracle n m) *ᵥ (ket a).ofLp) b = (((-1 : ℂ) ^ (m a).toNat) • ket a).ofLp b
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
  · by_cases h : b = a
    · subst h
      cases hb : m b <;> simp [phaseOracle_apply, ket_apply, hb]
    · simp [phaseOracle_apply, ket_apply, h]
  · intro c _ hc
    simp [ket_apply, hc]
  · intro h; exact (h (Finset.mem_univ a)).elim

/-- **Lemma 2.3 (`lem:phase`)**: Phase-kickback reduction. For any truth table `m` and any address
state `|ψ⟩_A`, `V_m(|ψ⟩_A |-⟩_D) = (O_m |ψ⟩_A) |-⟩_D`. -/
theorem controlledReadUnitary_phase_kickback (n : ℕ) (m : TruthTable n)
    (ψ : EuclideanSpace ℂ (Addr n)) :
    (controlledReadUnitary n m).toEuclideanLin (prodState ψ ketMinus) =
      prodState ((phaseOracle n m).toEuclideanLin ψ) ketMinus := by
  ext ⟨a, y⟩
  change ((controlledReadUnitary n m) *ᵥ (prodState ψ ketMinus).ofLp) (a, y) =
    (prodState ((phaseOracle n m).toEuclideanLin ψ) ketMinus).ofLp (a, y)
  rw [Matrix.mulVec, dotProduct]
  let q₀ : Addr n × Bool := (a, xor y (m a))
  rw [Finset.sum_eq_single q₀]
  · have hq₀ : (a, y) = (q₀.1, xor q₀.2 (m q₀.1)) := by
      cases y <;> cases hm : m a <;> simp [q₀, hm]
    simp only [controlledReadUnitary_apply, hq₀, ↓reduceIte, one_mul, prodState_apply]
    have hO : ((phaseOracle n m).toEuclideanLin ψ).ofLp a =
        (if m a then (-1 : ℂ) else 1) * ψ.ofLp a := by
      change ((phaseOracle n m) *ᵥ ψ.ofLp) a = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
      · simp [phaseOracle_apply]
      · intro b _ hb; simp [phaseOracle_apply, Ne.symm hb]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [hO]
    cases y <;> cases hm : m a <;> simp [q₀, hm, ketMinus_apply]
  · intro ⟨b, z⟩ _ hne
    have hnot : (a, y) ≠ (b, xor z (m b)) := by
      intro heq
      apply hne
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      cases z <;> cases m a <;> simp [q₀]
    simp [controlledReadUnitary_apply, hnot]
  · intro h; exact (h (Finset.mem_univ q₀)).elim

end Papers.arxiv_2512_18526
