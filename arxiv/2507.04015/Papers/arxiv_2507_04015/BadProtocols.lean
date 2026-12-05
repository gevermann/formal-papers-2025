module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.Defs
public import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Protocols 1 and 2 (Section 1.2): Two Bad ROT Protocols

Formalizes Protocol 1 (`protocol:firstBad`, `main.tex:272-290`) and Protocol 2
(`protocol:secondBad`, `main.tex:292-311`) from Andersson, Bansal, Peat, Sikora, and Wu,
*"Quantum protocols for Rabin oblivious transfer"* (`arXiv:2507.04015`):

* `protocolFirstBad`: Bob chooses `y ∈ {0, 1}` uniformly and flips a fair coin to announce either
  `some y` or `none` (`NULL`). Complete ROT protocol with `P_A^* = 3/4`, `P_B^* = 1`, `γ_A = 1`,
  `γ_B = 2`, and `γ = 2`.
* `protocolSecondBad`: Bob sends `|y⟩` for uniform `y ∈ {0, 1}`, and Alice flips a fair coin to
  either measure `y` or discard the qubit and output `NULL`. Complete ROT protocol with `P_A^* = 1`,
  `P_B^* = 1/2`, `γ_A = 4/3`, `γ_B = 1`, and `γ = 4/3`.
* Both protocols simultaneously witness non-vacuity of `IsROTComplete`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section HelperGates

/-- Computational basis ket `|i₀⟩ ∈ ℂ^ι`. -/
@[expose] noncomputable def basisKet {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => if i = i₀ then (1 : ℂ) else 0)

theorem basisKet_apply {ι : Type*} [DecidableEq ι] (i₀ i : ι) :
    (basisKet i₀).ofLp i = if i = i₀ then (1 : ℂ) else 0 :=
  rfl

theorem norm_basisKet {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ‖basisKet i₀‖ = 1 := by
  have hsq : ‖basisKet i₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [basisKet, apply_ite norm, norm_one, norm_zero, apply_ite (fun x : ℝ => x ^ 2),
      one_pow, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  nlinarith [norm_nonneg (basisKet i₀)]

/-- Uniform superposition `|+⟩ = (|false⟩ + |true⟩) / √2` on a qubit. -/
@[expose] noncomputable def plusKet : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun _ => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ))

theorem plusKet_apply (b : Bool) : plusKet.ofLp b = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) :=
  rfl

theorem norm_plusKet : ‖plusKet‖ = 1 := by
  have hsq : ‖plusKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    change ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 + ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg plusKet]

/-- Uniform superposition over `Bool × Bool`: `(1/2) ∑ (y, c), |(y, c)⟩`. -/
@[expose] noncomputable def uniformPairKet : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 (fun _ => (2⁻¹ : ℂ))

theorem norm_uniformPairKet : ‖uniformPairKet‖ = 1 := by
  have hsq : ‖uniformPairKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    change ‖(2⁻¹ : ℂ)‖ ^ 2 + ‖(2⁻¹ : ℂ)‖ ^ 2 + (‖(2⁻¹ : ℂ)‖ ^ 2 + ‖(2⁻¹ : ℂ)‖ ^ 2) = 1
    simp only [norm_inv, Complex.norm_ofNat]
    norm_num
  nlinarith [norm_nonneg uniformPairKet]

/-- Permutation unitary matrix `P_f` mapping `|j⟩ ↦ |f j⟩`. -/
@[expose] noncomputable def permUnitary {ι : Type*} [DecidableEq ι] (f : ι ≃ ι) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => if f j = i then 1 else 0

theorem permUnitary_apply {ι : Type*} [DecidableEq ι] (f : ι ≃ ι) (i j : ι) :
    permUnitary f i j = if f j = i then 1 else 0 :=
  rfl

theorem permUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ≃ ι) :
    permUnitary f ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, permUnitary, of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, f.injective.eq_iff]
  by_cases h : j = k <;> simp [h, eq_comm]

theorem applyMat_permUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ≃ ι)
    (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (applyMat (permUnitary f) ψ).ofLp i = ψ.ofLp (f.symm i) := by
  simp only [applyMat_apply, mulVec, dotProduct, permUnitary, of_apply, ite_mul, one_mul, zero_mul]
  have hcongr : ∀ j : ι, (if f j = i then ψ.ofLp j else 0) =
      if j = f.symm i then ψ.ofLp j else 0 := by
    intro j
    by_cases h : j = f.symm i
    · simp [h]
    · have h' : f j ≠ i := fun heq => h (f.eq_symm_apply.mpr heq)
      simp [h, h']
  simp_rw [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem applyMat_liftA_permUnitary_apply {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] (f : (A × M) ≃ (A × M))
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftA (permUnitary f)) ψ).ofLp (a, m, b) =
      ψ.ofLp ((f.symm (a, m)).1, (f.symm (a, m)).2, b) := by
  simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, permUnitary, of_apply,
    Fintype.sum_prod_type]
  have hcongr : ∀ a' : A, ∀ m' : M, ∀ b' : B,
      (if b = b' then if f (a', m') = (a, m) then (1 : ℂ) else 0 else 0) *
        ψ.ofLp (a', m', b') =
      if b' = b then if (a', m') = f.symm (a, m) then ψ.ofLp (a', m', b') else 0 else 0 := by
    intro a' m' b'
    by_cases hb : b' = b
    · subst hb
      by_cases h : (a', m') = f.symm (a, m)
      · simp [h]
      · have h' : f (a', m') ≠ (a, m) := fun heq => h (f.eq_symm_apply.mpr heq)
        simp [h, h']
    · have hb' : b ≠ b' := Ne.symm hb
      simp [hb, hb']
  simp_rw [hcongr]
  have hinner : ∀ a' : A, ∀ m' : M,
      ∑ b' : B, (if b' = b then if (a', m') = f.symm (a, m) then ψ.ofLp (a', m', b') else 0
        else 0) =
      if (a', m') = f.symm (a, m) then ψ.ofLp (a', m', b) else 0 := by
    intro a' m'
    simp [Finset.sum_ite_eq']
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type']
  simp [Finset.sum_ite_eq']

theorem applyMat_liftB_permUnitary_apply {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] (g : (M × B) ≃ (M × B))
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftB (permUnitary g)) ψ).ofLp (a, m, b) =
      ψ.ofLp (a, (g.symm (m, b)).1, (g.symm (m, b)).2) := by
  simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, permUnitary, of_apply,
    Fintype.sum_prod_type]
  have hcongr : ∀ a' : A, ∀ m' : M, ∀ b' : B,
      (if a = a' then if g (m', b') = (m, b) then (1 : ℂ) else 0 else 0) *
        ψ.ofLp (a', m', b') =
      if a' = a then if (m', b') = g.symm (m, b) then ψ.ofLp (a', m', b') else 0 else 0 := by
    intro a' m' b'
    by_cases ha : a' = a
    · subst ha
      by_cases h : (m', b') = g.symm (m, b)
      · simp [h]
      · have h' : g (m', b') ≠ (m, b) := fun heq => h (g.eq_symm_apply.mpr heq)
        simp [h, h']
    · have ha' : a ≠ a' := Ne.symm ha
      simp [ha, ha']
  simp_rw [hcongr]
  have hinner : ∀ a' : A,
      ∑ m' : M, ∑ b' : B,
        (if a' = a then if (m', b') = g.symm (m, b) then ψ.ofLp (a', m', b') else 0 else 0) =
      if a' = a then ψ.ofLp (a', (g.symm (m, b)).1, (g.symm (m, b)).2) else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      simp only [ite_true]
      rw [← Fintype.sum_prod_type']
      simp [Finset.sum_ite_eq']
    · simp [ha]
  simp_rw [hinner]
  simp [Finset.sum_ite_eq']

theorem povm_basis_map_effect {ι Out : Type*} [Fintype ι] [DecidableEq ι] [Fintype Out]
    [DecidableEq Out] (f : ι → Out) (o : Out) (x y : ι) :
    (((POVM.basis (ι := ι)).map f).effect o) x y = if x = y ∧ f x = o then 1 else 0 := by
  rw [POVM.map_effect, Matrix.sum_apply]
  simp only [POVM.basis_effect, Matrix.single_apply, Finset.sum_filter]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, true_and]
    have hc : ∀ a : ι, (if f a = o then if a = x then (1 : ℂ) else 0 else 0) =
        if a = x then if f x = o then 1 else 0 else 0 := by
      intro a
      by_cases h : a = x
      · subst h; simp
      · simp [h]
    simp_rw [hc]
    simp [Finset.sum_ite_eq']
  · have hzero : ∀ a : ι, (if f a = o then if a = x ∧ a = y then (1 : ℂ) else 0 else 0) = 0 := by
      intro a
      split_ifs with h1 h2
      · exact absurd (h2.1.symm.trans h2.2) hxy
      all_goals rfl
    simp [hxy, hzero]

theorem jointProb_basis_map {A M B OutA OutB : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] [Fintype OutA] [DecidableEq OutA]
    [Fintype OutB] [DecidableEq OutB]
    (fA : A → OutA) (fB : B → OutB) (ψ : EuclideanSpace ℂ (A × (M × B)))
    (a₀ : OutA) (b₀ : OutB) :
    jointProb (M := M) ((POVM.basis (ι := A)).map fA) ((POVM.basis (ι := B)).map fB) ψ a₀ b₀ =
      ∑ p : A × (M × B), if fA p.1 = a₀ ∧ fB p.2.2 = b₀ then ‖ψ.ofLp p‖ ^ 2 else 0 := by
  rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, pureState_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinner : ∑ q : A × (M × B),
      (((POVM.basis (ι := A)).map fA).effect a₀ p.1 q.1 *
        ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) *
          ((POVM.basis (ι := B)).map fB).effect b₀ p.2.2 q.2.2)) *
        (ψ.ofLp q * star (ψ.ofLp p)) =
      if fA p.1 = a₀ ∧ fB p.2.2 = b₀ then ψ.ofLp p * star (ψ.ofLp p) else 0 := by
    have hterm : ∀ q : A × (M × B),
        (((POVM.basis (ι := A)).map fA).effect a₀ p.1 q.1 *
          ((if p.2.1 = q.2.1 then (1 : ℂ) else 0) *
            ((POVM.basis (ι := B)).map fB).effect b₀ p.2.2 q.2.2)) *
          (ψ.ofLp q * star (ψ.ofLp p)) =
        if q = p then if fA p.1 = a₀ ∧ fB p.2.2 = b₀ then ψ.ofLp p * star (ψ.ofLp p) else 0
        else 0 := by
      intro q
      rw [povm_basis_map_effect, povm_basis_map_effect]
      by_cases hqp : q = p
      · subst hqp
        simp only [ite_true, true_and]
        by_cases hA : fA q.1 = a₀ <;> by_cases hB : fB q.2.2 = b₀ <;> simp [hA, hB]
      · have hne : ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) := by
          rintro ⟨h1, h2, h3⟩
          apply hqp
          ext <;> simp [h1, h2, h3]
        simp only [hqp, ite_false]
        by_cases h1 : p.1 = q.1
        · by_cases h2 : p.2.1 = q.2.1
          · have h3 : p.2.2 ≠ q.2.2 := fun h3 => hne ⟨h1, h2, h3⟩
            simp [h3]
          · simp [h2]
        · simp [h1]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  rw [hinner]
  split_ifs
  · rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp

end HelperGates

section Protocol1

/-- Involution on `Option Bool` swapping `none ↔ some y` and fixing `some (!y)`. -/
@[expose] def swapNone (y : Bool) : Option Bool → Option Bool
  | none => some y
  | some b => if b = y then none else some b

private lemma swapNone_involutive (y : Bool) (m : Option Bool) :
    swapNone y (swapNone y m) = m := by
  cases m with
  | none => simp [swapNone]
  | some b =>
    by_cases h : b = y
    · subst h; simp [swapNone]
    · simp [swapNone, h]

/-- Controlled announcement unitary on `M × B = Option Bool × (Bool × Bool)` for Protocol 1:
when Bob's coin `c = false` (HEADS), swap `none ↔ some y` in the message register; when
`c = true` (TAILS), act as the identity. -/
@[expose] def p1BobEquiv : (Option Bool × (Bool × Bool)) ≃ (Option Bool × (Bool × Bool)) where
  toFun p := if p.2.2 then p else (swapNone p.2.1 p.1, p.2)
  invFun p := if p.2.2 then p else (swapNone p.2.1 p.1, p.2)
  left_inv := by
    rintro ⟨m, y, c⟩
    cases c <;> simp [swapNone_involutive]
  right_inv := by
    rintro ⟨m, y, c⟩
    cases c <;> simp [swapNone_involutive]

/-- Protocol 1 (`protocol:firstBad`, `main.tex:272-282`): Bob chooses `y ∈ {0, 1}` uniformly and
flips a fair coin `c`; if `c = false` (HEADS) he announces `some y` to Alice, and if `c = true`
(TAILS) he announces `none` (`NULL`). -/
noncomputable abbrev protocolFirstBad : ROTProtocol where
  rounds := 2
  A := Option Bool
  M := Option Bool
  B := Bool × Bool
  initA := basisKet none
  initA_norm := norm_basisKet none
  initM := basisKet none
  initM_norm := norm_basisKet none
  initB := uniformPairKet
  initB_norm := norm_uniformPairKet
  unitaryA r := if r = 0 then 1 else permUnitary (Equiv.prodComm (Option Bool) (Option Bool))
  unitaryA_mem r := by
    split_ifs
    · exact one_mem _
    · exact permUnitary_mem_unitaryGroup _
  unitaryB r := if r = 0 then permUnitary p1BobEquiv else 1
  unitaryB_mem r := by
    split_ifs
    · exact permUnitary_mem_unitaryGroup _
    · exact one_mem _
  measA := (POVM.basis (ι := Option Bool)).map id
  measB := (POVM.basis (ι := Bool × Bool)).map Prod.fst

private lemma protocolFirstBad_finalState_apply (a m : Option Bool) (y c : Bool) :
    protocolFirstBad.finalState.ofLp (a, m, y, c) =
      if m = none ∧ a = (if c then none else some y) then (2⁻¹ : ℂ) else 0 := by
  have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
  rw [TwoPartyProtocol.finalState_eq, TwoPartyProtocol.initState_eq]
  dsimp only [protocolFirstBad]
  rw [runRounds_succ, runRounds_succ, runRounds_zero]
  simp only [h1, h0', h0, ↓reduceIte, liftA_one, liftB_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
  simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, p1BobEquiv,
    Equiv.coe_fn_symm_mk, prodState_apply, basisKet, uniformPairKet]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases a with
    | none =>
      by_cases hm : m = none <;> simp [hm, swapNone]
    | some b =>
      by_cases hm : m = none <;> by_cases hby : b = y <;> simp [hm, hby, swapNone]
  · simp only [↓reduceIte]
    by_cases hm : m = none <;> by_cases ha : a = none <;> simp [hm, ha]

/-- Protocol 1 is a complete Rabin oblivious transfer protocol (`main.tex:272-282`). -/
theorem protocolFirstBad_complete : IsROTComplete protocolFirstBad := by
  constructor
  · intro y
    rw [TwoPartyProtocol.honestProb_eq]
    change jointProb (M := Option Bool) ((POVM.basis (ι := Option Bool)).map id)
      ((POVM.basis (ι := Bool × Bool)).map Prod.fst) protocolFirstBad.finalState (some y) y = 1 / 4
    rw [jointProb_basis_map]
    simp_rw [Fintype.sum_prod_type]
    have hsum : ∀ a : Option Bool, ∀ m : Option Bool, ∀ y' c : Bool,
        (if a = some y ∧ y' = y then ‖protocolFirstBad.finalState.ofLp (a, m, y', c)‖ ^ 2
          else 0) =
        if a = some y ∧ m = none ∧ y' = y ∧ c = false then (1 / 4 : ℝ) else 0 := by
      intro a m y' c
      rw [protocolFirstBad_finalState_apply]
      by_cases h1 : a = some y <;> by_cases h2 : m = none <;> by_cases h3 : y' = y <;>
        cases c <;> simp [h1, h2, h3]; norm_num
    simp only [id_eq]
    simp_rw [hsum]
    cases y <;> simp [Fintype.sum_option]
  · intro y
    rw [TwoPartyProtocol.honestProb_eq]
    change jointProb (M := Option Bool) ((POVM.basis (ι := Option Bool)).map id)
      ((POVM.basis (ι := Bool × Bool)).map Prod.fst) protocolFirstBad.finalState none y = 1 / 4
    rw [jointProb_basis_map]
    simp_rw [Fintype.sum_prod_type]
    have hsum : ∀ a : Option Bool, ∀ m : Option Bool, ∀ y' c : Bool,
        (if a = none ∧ y' = y then ‖protocolFirstBad.finalState.ofLp (a, m, y', c)‖ ^ 2
          else 0) =
        if a = none ∧ m = none ∧ y' = y ∧ c = true then (1 / 4 : ℝ) else 0 := by
      intro a m y' c
      rw [protocolFirstBad_finalState_apply]
      by_cases h1 : a = none <;> by_cases h2 : m = none <;> by_cases h3 : y' = y <;>
        cases c <;> simp [h1, h2, h3]; norm_num
    simp only [id_eq]
    simp_rw [hsum]
    cases y <;> simp [Fintype.sum_option]

/-- Dishonest Alice's cheating probability in Protocol 1 is `P_A^* = 3/4` (`main.tex:284`). -/
theorem protocolFirstBad_aliceCheatingProb :
    rotAliceCheatingProb protocolFirstBad = 3 / 4 := by
  apply le_antisymm
  · refine rotAliceCheatingProb_le fun S => ?_
    let φ₀ : EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool) :=
      applyMat (S.unitaryA 0) (prodState S.initA (basisKet none))
    let φTrue : EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool) :=
      applyMat (S.unitaryA 1) φ₀
    let φFalse : Bool → EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool) := fun y =>
      applyMat (S.unitaryA 1) (WithLp.toLp 2 fun am => φ₀.ofLp (am.1, swapNone y am.2))
    have hnorm0 : ‖φ₀‖ = 1 := by
      rw [norm_applyMat (S.unitaryA_mem 0), norm_prodState, S.initA_norm, norm_basisKet, mul_one]
    have hnormTrue : ‖φTrue‖ = 1 := by
      rw [norm_applyMat (S.unitaryA_mem 1), hnorm0]
    have hnormFalse : ∀ y : Bool, ‖φFalse y‖ = 1 := by
      intro y
      rw [norm_applyMat (S.unitaryA_mem 1)]
      have hsq : ‖(WithLp.toLp 2 (fun am : Fin (S.ancDim + 1) × Option Bool =>
          φ₀.ofLp (am.1, swapNone y am.2)) :
          EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool))‖ ^ 2 = ‖φ₀‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        let sw : Option Bool ≃ Option Bool :=
          ⟨swapNone y, swapNone y, swapNone_involutive y, swapNone_involutive y⟩
        exact Fintype.sum_equiv ((Equiv.refl _).prodCongr sw) _ _ fun _ => rfl
      rw [hnorm0, one_pow] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun am : Fin (S.ancDim + 1) × Option Bool =>
        φ₀.ofLp (am.1, swapNone y am.2)) :
        EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool))]
    have hstate : ∀ (a' : Fin (S.ancDim + 1)) (m : Option Bool) (y c : Bool),
        (protocolFirstBad.aliceCheatState S).ofLp (a', m, y, c) =
          (2⁻¹ : ℂ) * (if c then φTrue.ofLp (a', m) else (φFalse y).ofLp (a', m)) := by
      intro a' m y c
      have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
      have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
      rw [TwoPartyProtocol.aliceCheatState_eq]
      dsimp only [protocolFirstBad]
      rw [runRounds_succ, runRounds_succ, runRounds_zero]
      simp only [h1, h0', h0, ↓reduceIte, liftB_one, applyMat_one]
      have hstep1 : ∀ (a₁ : Fin (S.ancDim + 1)) (m₁ : Option Bool) (y₁ c₁ : Bool),
          (applyMat (liftA (S.unitaryA 0))
            (prodState S.initA (prodState (basisKet none) uniformPairKet))).ofLp (a₁, m₁, y₁, c₁) =
            (2⁻¹ : ℂ) * φ₀.ofLp (a₁, m₁) := by
        intro a₁ m₁ y₁ c₁
        simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, prodState_apply, uniformPairKet,
          Fintype.sum_prod_type]
        have hsum_b : ∀ a₂ : Fin (S.ancDim + 1), ∀ m₂ : Option Bool,
            ∑ y₂ : Bool, ∑ c₂ : Bool,
              (if (y₁, c₁) = (y₂, c₂) then S.unitaryA 0 (a₁, m₁) (a₂, m₂) else 0) *
                (S.initA.ofLp a₂ * ((basisKet none).ofLp m₂ * (2⁻¹ : ℂ))) =
            (2⁻¹ : ℂ) * (S.unitaryA 0 (a₁, m₁) (a₂, m₂) *
              (S.initA.ofLp a₂ * (basisKet none).ofLp m₂)) := by
          intro a₂ m₂
          have hpair : ∑ p : Bool × Bool,
              (if (y₁, c₁) = p then S.unitaryA 0 (a₁, m₁) (a₂, m₂) else 0) *
                (S.initA.ofLp a₂ * ((basisKet none).ofLp m₂ * (2⁻¹ : ℂ))) =
              (2⁻¹ : ℂ) * (S.unitaryA 0 (a₁, m₁) (a₂, m₂) *
                (S.initA.ofLp a₂ * (basisKet none).ofLp m₂)) := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            ring
          rwa [Fintype.sum_prod_type] at hpair
        simp_rw [hsum_b, ← Finset.mul_sum]
        congr 1
        simp only [φ₀, applyMat_apply, mulVec, dotProduct, prodState_apply, Fintype.sum_prod_type]
      set ψMid := applyMat (liftB (permUnitary p1BobEquiv))
        (applyMat (liftA (S.unitaryA 0))
          (prodState S.initA (prodState (basisKet none) uniformPairKet)))
      simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, Fintype.sum_prod_type]
      have hsum_b2 : ∀ a₂ : Fin (S.ancDim + 1), ∀ m₂ : Option Bool,
          ∑ y₂ : Bool, ∑ c₂ : Bool,
            (if (y, c) = (y₂, c₂) then S.unitaryA 1 (a', m) (a₂, m₂) else 0) *
              ψMid.ofLp (a₂, m₂, y₂, c₂) =
          (2⁻¹ : ℂ) * (S.unitaryA 1 (a', m) (a₂, m₂) *
            if c then φ₀.ofLp (a₂, m₂) else φ₀.ofLp (a₂, swapNone y m₂)) := by
        intro a₂ m₂
        have hpair : ∑ p : Bool × Bool,
            (if (y, c) = p then S.unitaryA 1 (a', m) (a₂, m₂) else 0) *
              ψMid.ofLp (a₂, m₂, p) =
            S.unitaryA 1 (a', m) (a₂, m₂) * ψMid.ofLp (a₂, m₂, y, c) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Fintype.sum_prod_type] at hpair
        rw [hpair]
        dsimp only [ψMid]
        rw [applyMat_liftB_permUnitary_apply]
        cases c
        · simp only [p1BobEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte]
          rw [hstep1]
          ring
        · simp only [p1BobEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte]
          rw [hstep1]
          ring
      trans (∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool,
          (2⁻¹ : ℂ) * (S.unitaryA 1 (a', m) (a₂, m₂) *
            if c then φ₀.ofLp (a₂, m₂) else φ₀.ofLp (a₂, swapNone y m₂)))
      · exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun m₂ _ => hsum_b2 a₂ m₂
      simp_rw [← Finset.mul_sum]
      congr 1
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, φFalse, applyMat_apply, mulVec, dotProduct,
          Fintype.sum_prod_type]
      · simp only [↓reduceIte, φTrue, applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type]
    let MExt : POVM Bool (Fin (S.ancDim + 1) × Option Bool) :=
      S.measA.kronecker (POVM.const ()) |> fun M =>
        { effect g := M.effect (g, ())
          posSemidef g := M.posSemidef (g, ())
          sum_effect := by
            simpa [Fintype.sum_prod_type] using M.sum_effect }
    have hprob : ∀ y : Bool, protocolFirstBad.aliceCheatProb S y y =
        (1 / 4) * MExt.prob (φFalse y) y + (1 / 4) * MExt.prob φTrue y := by
      intro y
      rw [TwoPartyProtocol.aliceCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
        jointPOVM_effect]
      have hM : ∀ (ψ : EuclideanSpace ℂ (Fin (S.ancDim + 1) × Option Bool)),
          MExt.prob ψ y = ((S.measA.effect y ⊗ₖ (1 : Matrix (Option Bool) (Option Bool) ℂ)) *
            pureState ψ).trace.re := by
        intro ψ
        rw [← POVM.densityProb_pureState, POVM.densityProb]
        rfl
      rw [hM (φFalse y), hM φTrue]
      have htr : ((S.measA.effect y ⊗ₖ ((1 : Matrix (Option Bool) (Option Bool) ℂ) ⊗ₖ
            protocolFirstBad.measB.effect y)) *
          pureState (protocolFirstBad.aliceCheatState S)).trace =
          ((4⁻¹ : ℂ) * ((S.measA.effect y ⊗ₖ (1 : Matrix (Option Bool) (Option Bool) ℂ)) *
            pureState (φFalse y)).trace +
          (4⁻¹ : ℂ) * ((S.measA.effect y ⊗ₖ (1 : Matrix (Option Bool) (Option Bool) ℂ)) *
            pureState φTrue).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Matrix.one_apply, pureState_apply, Fintype.sum_prod_type, povm_basis_map_effect, hstate]
        have hstep : ∀ (a₁ : Fin (S.ancDim + 1)) (m₁ : Option Bool) (y₁ c₁ : Bool),
            ∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool, ∑ y₂ : Bool, ∑ c₂ : Bool,
              (S.measA.effect y a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
                (if (y₁, c₁) = (y₂, c₂) ∧ y₁ = y then 1 else 0))) *
              ((2⁻¹ : ℂ) * (if c₂ then φTrue.ofLp (a₂, m₂) else (φFalse y₂).ofLp (a₂, m₂)) *
                star ((2⁻¹ : ℂ) * (if c₁ then φTrue.ofLp (a₁, m₁)
                  else (φFalse y₁).ofLp (a₁, m₁)))) =
            if y₁ = y then
              (4⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool,
                (S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                ((if c₁ then φTrue.ofLp (a₂, m₂) else (φFalse y₁).ofLp (a₂, m₂)) *
                  star (if c₁ then φTrue.ofLp (a₁, m₁) else (φFalse y₁).ofLp (a₁, m₁)))
            else 0 := by
          intro a₁ m₁ y₁ c₁
          by_cases hy : y₁ = y
          · simp only [hy, and_true, ite_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            have hpair : ∑ p : Bool × Bool,
                (S.measA.effect y a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
                  (if (y, c₁) = p then 1 else 0))) *
                ((2⁻¹ : ℂ) * (if p.2 then φTrue.ofLp (a₂, m₂) else (φFalse p.1).ofLp (a₂, m₂)) *
                  star ((2⁻¹ : ℂ) * (if c₁ then φTrue.ofLp (a₁, m₁)
                    else (φFalse y).ofLp (a₁, m₁)))) =
                (4⁻¹ : ℂ) * ((S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                  ((if c₁ then φTrue.ofLp (a₂, m₂) else (φFalse y).ofLp (a₂, m₂)) *
                    star (if c₁ then φTrue.ofLp (a₁, m₁) else (φFalse y).ofLp (a₁, m₁)))) := by
              have hc : ∀ p : Bool × Bool,
                  (S.measA.effect y a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
                    (if (y, c₁) = p then 1 else 0))) *
                  ((2⁻¹ : ℂ) * (if p.2 then φTrue.ofLp (a₂, m₂) else (φFalse p.1).ofLp (a₂, m₂)) *
                    star ((2⁻¹ : ℂ) * (if c₁ then φTrue.ofLp (a₁, m₁)
                      else (φFalse y).ofLp (a₁, m₁)))) =
                  if p = (y, c₁) then
                    (4⁻¹ : ℂ) * ((S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                      ((if c₁ then φTrue.ofLp (a₂, m₂) else (φFalse y).ofLp (a₂, m₂)) *
                        star (if c₁ then φTrue.ofLp (a₁, m₁) else (φFalse y).ofLp (a₁, m₁))))
                  else 0 := by
                intro p
                by_cases hp : p = (y, c₁)
                · subst hp
                  simp only [ite_true, star_mul', star_inv₀, star_ofNat]
                  ring
                · have hp' : (y, c₁) ≠ p := Ne.symm hp
                  simp [hp, hp']
              simp_rw [hc]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            rwa [Fintype.sum_prod_type] at hpair
          · simp [hy]
        simp_rw [hstep]
        have hsum_yc : ∀ (a₁ : Fin (S.ancDim + 1)) (m₁ : Option Bool),
            ∑ y₁ : Bool, ∑ c₁ : Bool,
              (if y₁ = y then
                (4⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool,
                  (S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                  ((if c₁ then φTrue.ofLp (a₂, m₂) else (φFalse y₁).ofLp (a₂, m₂)) *
                    star (if c₁ then φTrue.ofLp (a₁, m₁) else (φFalse y₁).ofLp (a₁, m₁)))
              else 0) =
            (4⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool,
              (S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                ((φFalse y).ofLp (a₂, m₂) * star ((φFalse y).ofLp (a₁, m₁))) +
            (4⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ m₂ : Option Bool,
              (S.measA.effect y a₁ a₂ * (if m₁ = m₂ then 1 else 0)) *
                (φTrue.ofLp (a₂, m₂) * star (φTrue.ofLp (a₁, m₁))) := by
          intro a₁ m₁
          rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
          cases y <;>
            simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero] <;>
            exact add_comm _ _
        simp_rw [hsum_yc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htr, Complex.add_re]
      simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im]
      ring
    rw [rotAliceSuccessProb_eq, Fintype.sum_bool, hprob true, hprob false]
    have hsumTrue : MExt.prob φTrue true + MExt.prob φTrue false = 1 := by
      have hs := MExt.sum_prob φTrue
      rw [Fintype.sum_bool, hnormTrue, one_pow] at hs
      exact hs
    have hle1 : MExt.prob (φFalse true) true ≤ 1 := by
      have hs := MExt.sum_prob (φFalse true)
      rw [Fintype.sum_bool, hnormFalse true, one_pow] at hs
      linarith [MExt.prob_nonneg (φFalse true) false]
    have hle2 : MExt.prob (φFalse false) false ≤ 1 := by
      have hs := MExt.sum_prob (φFalse false)
      rw [Fintype.sum_bool, hnormFalse false, one_pow] at hs
      linarith [MExt.prob_nonneg (φFalse false) true]
    linarith
  · exact rotAliceCheatingProb_ge_three_fourths protocolFirstBad_complete

/-- Dishonest Bob's cheating probability in Protocol 1 is `P_B^* = 1` (`main.tex:285`). -/
theorem protocolFirstBad_bobCheatingProb :
    rotBobCheatingProb protocolFirstBad = 1 := by
  apply le_antisymm (rotBobCheatingProb_le_one protocolFirstBad)
  let S := CheatingBob.honestWithPOVM protocolFirstBad
    ((POVM.basis (ι := Bool × Bool)).map Prod.snd)
  have hS : rotBobSuccessProb protocolFirstBad S = 1 := by
    rw [rotBobSuccessProb_eq]
    have hterm : ∀ a : Option Bool,
        protocolFirstBad.bobCheatProb S a (assertBit a) =
          ∑ p : Option Bool × (Option Bool × (Bool × Bool)),
            if p.1 = a ∧ p.2.2.2 = assertBit a then
              ‖protocolFirstBad.finalState.ofLp p‖ ^ 2
            else 0 := by
      intro a
      rw [protocolFirstBad.bobCheatProb_honestWithPOVM]
      change jointProb (M := Option Bool) ((POVM.basis (ι := Option Bool)).map id)
        ((POVM.basis (ι := Bool × Bool)).map Prod.snd) protocolFirstBad.finalState a
          (assertBit a) = _
      rw [jointProb_basis_map]
      simp only [id_eq]
    simp_rw [hterm]
    rw [← Finset.sum_comm]
    have hinner : ∀ p : Option Bool × (Option Bool × (Bool × Bool)),
        ∑ a : Option Bool,
          (if p.1 = a ∧ p.2.2.2 = assertBit a then ‖protocolFirstBad.finalState.ofLp p‖ ^ 2
            else 0) =
        ‖protocolFirstBad.finalState.ofLp p‖ ^ 2 := by
      rintro ⟨a₀, m, y, c⟩
      rw [protocolFirstBad_finalState_apply]
      by_cases hm : m = none
      · cases c
        · by_cases ha : a₀ = some y
          · subst ha
            simp [hm, Fintype.sum_option, assertBit_some, assertBit_none]
          · simp [hm, ha]
        · by_cases ha : a₀ = none
          · subst ha
            simp [hm, Fintype.sum_option, assertBit_some, assertBit_none]
          · simp [hm, ha]
      · simp [hm]
    simp_rw [hinner]
    rw [← EuclideanSpace.norm_sq_eq, protocolFirstBad.norm_finalState, one_pow]
  exact hS ▸ rotBobSuccessProb_le_cheatingProb protocolFirstBad S

/-- Cheating advantages of Protocol 1: `γ_A = 1`, `γ_B = 2`, `γ = 2` (`main.tex:288`). -/
theorem protocolFirstBad_gammas :
    rotGammaA protocolFirstBad = 1 ∧
    rotGammaB protocolFirstBad = 2 ∧
    rotGamma protocolFirstBad = 2 := by
  rw [rotGamma_eq, rotGammaA_eq, rotGammaB_eq,
    protocolFirstBad_aliceCheatingProb, protocolFirstBad_bobCheatingProb]
  norm_num

end Protocol1

section Protocol2

/-- Controlled-NOT from Bob's bit `y` into the message register `m`: `(m, y) ↦ (xor m y, y)`. -/
@[expose] def cnotBM : (Bool × Bool) ≃ (Bool × Bool) where
  toFun p := (xor p.1 p.2, p.2)
  invFun p := (xor p.1 p.2, p.2)
  left_inv := by rintro ⟨m, y⟩; cases m <;> cases y <;> rfl
  right_inv := by rintro ⟨m, y⟩; cases m <;> cases y <;> rfl

/-- Swap Alice's receive register `r` with the message register `m`, leaving Alice's coin `c`
untouched: `((c, r), m) ↦ ((c, m), r)`. -/
@[expose] def swapRM : ((Bool × Bool) × Bool) ≃ ((Bool × Bool) × Bool) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨⟨c, r⟩, m⟩; rfl
  right_inv := by rintro ⟨⟨c, r⟩, m⟩; rfl

/-- Protocol 2 (`protocol:secondBad`, `main.tex:292-303`): Bob chooses `y ∈ {0, 1}` uniformly and
sends `|y⟩` to Alice; Alice flips a fair coin `c` and measures `|y⟩` if `c = false` (HEADS) or
discards it and outputs `none` (`NULL`) if `c = true` (TAILS). -/
noncomputable abbrev protocolSecondBad : ROTProtocol where
  rounds := 2
  A := Bool × Bool
  M := Bool
  B := Bool
  initA := prodState plusKet (basisKet false)
  initA_norm := by rw [norm_prodState, norm_plusKet, norm_basisKet, mul_one]
  initM := basisKet false
  initM_norm := norm_basisKet false
  initB := plusKet
  initB_norm := norm_plusKet
  unitaryA r := if r = 0 then 1 else permUnitary swapRM
  unitaryA_mem r := by
    split_ifs
    · exact one_mem _
    · exact permUnitary_mem_unitaryGroup _
  unitaryB r := if r = 0 then permUnitary cnotBM else 1
  unitaryB_mem r := by
    split_ifs
    · exact permUnitary_mem_unitaryGroup _
    · exact one_mem _
  measA := (POVM.basis (ι := Bool × Bool)).map (fun p => if p.1 then none else some p.2)
  measB := (POVM.basis (ι := Bool)).map id

private lemma protocolSecondBad_finalState_apply (c r m y : Bool) :
    protocolSecondBad.finalState.ofLp ((c, r), m, y) =
      if m = false ∧ r = y then (2⁻¹ : ℂ) else 0 := by
  have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
  rw [TwoPartyProtocol.finalState_eq, TwoPartyProtocol.initState_eq]
  dsimp only [protocolSecondBad]
  rw [runRounds_succ, runRounds_succ, runRounds_zero]
  simp only [h1, h0', h0, ↓reduceIte, liftA_one, liftB_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
  simp only [swapRM, cnotBM, Equiv.coe_fn_symm_mk, prodState_apply, plusKet, basisKet]
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  cases m <;> cases r <;> cases y <;> simp [hsqrt]

/-- Protocol 2 is a complete Rabin oblivious transfer protocol (`main.tex:292-303`). -/
theorem protocolSecondBad_complete : IsROTComplete protocolSecondBad := by
  constructor
  · intro y
    rw [TwoPartyProtocol.honestProb_eq]
    change jointProb (M := Bool)
      ((POVM.basis (ι := Bool × Bool)).map (fun p => if p.1 then none else some p.2))
      ((POVM.basis (ι := Bool)).map id) protocolSecondBad.finalState (some y) y = 1 / 4
    rw [jointProb_basis_map]
    simp_rw [Fintype.sum_prod_type]
    have hsum : ∀ c r m y' : Bool,
        (if (if c then none else some r) = some y ∧ y' = y then
          ‖protocolSecondBad.finalState.ofLp ((c, r), m, y')‖ ^ 2 else 0) =
        if c = false ∧ r = y ∧ m = false ∧ y' = y then (1 / 4 : ℝ) else 0 := by
      intro c r m y'
      rw [protocolSecondBad_finalState_apply]
      cases c <;> by_cases hr : r = y <;> cases m <;> by_cases hy' : y' = y <;>
        simp [hr, hy']; norm_num
    simp only [id_eq]
    simp_rw [hsum]
    cases y <;> simp
  · intro y
    rw [TwoPartyProtocol.honestProb_eq]
    change jointProb (M := Bool)
      ((POVM.basis (ι := Bool × Bool)).map (fun p => if p.1 then none else some p.2))
      ((POVM.basis (ι := Bool)).map id) protocolSecondBad.finalState none y = 1 / 4
    rw [jointProb_basis_map]
    simp_rw [Fintype.sum_prod_type]
    have hsum : ∀ c r m y' : Bool,
        (if (if c then none else some r) = none ∧ y' = y then
          ‖protocolSecondBad.finalState.ofLp ((c, r), m, y')‖ ^ 2 else 0) =
        if c = true ∧ r = y ∧ m = false ∧ y' = y then (1 / 4 : ℝ) else 0 := by
      intro c r m y'
      rw [protocolSecondBad_finalState_apply]
      cases c <;> by_cases hr : r = y <;> cases m <;> by_cases hy' : y' = y <;>
        simp [hr, hy']; norm_num
    simp only [id_eq]
    simp_rw [hsum]
    cases y <;> simp

/-- Dishonest Alice's cheating probability in Protocol 2 is `P_A^* = 1` (`main.tex:305`). -/
theorem protocolSecondBad_aliceCheatingProb :
    rotAliceCheatingProb protocolSecondBad = 1 := by
  apply le_antisymm (rotAliceCheatingProb_le_one protocolSecondBad)
  let S := CheatingAlice.honestWithPOVM protocolSecondBad
    ((POVM.basis (ι := Bool × Bool)).map Prod.snd)
  have hS : rotAliceSuccessProb protocolSecondBad S = 1 := by
    rw [rotAliceSuccessProb_eq]
    have hterm : ∀ y : Bool, protocolSecondBad.aliceCheatProb S y y = 1 / 2 := by
      intro y
      rw [protocolSecondBad.aliceCheatProb_honestWithPOVM]
      change jointProb (M := Bool) ((POVM.basis (ι := Bool × Bool)).map Prod.snd)
        ((POVM.basis (ι := Bool)).map id) protocolSecondBad.finalState y y = 1 / 2
      rw [jointProb_basis_map]
      simp_rw [Fintype.sum_prod_type]
      have hsum : ∀ c r m y' : Bool,
          (if r = y ∧ y' = y then ‖protocolSecondBad.finalState.ofLp ((c, r), m, y')‖ ^ 2
            else 0) =
          if r = y ∧ m = false ∧ y' = y then (1 / 4 : ℝ) else 0 := by
        intro c r m y'
        rw [protocolSecondBad_finalState_apply]
        by_cases hr : r = y <;> cases m <;> by_cases hy' : y' = y <;>
          simp [hr, hy']; norm_num
      simp only [id_eq]
      simp_rw [hsum]
      cases y <;> simp <;> norm_num
    rw [Fintype.sum_bool, hterm true, hterm false]
    norm_num
  exact hS ▸ rotAliceSuccessProb_le_cheatingProb protocolSecondBad S

/-- Dishonest Bob's cheating probability in Protocol 2 is `P_B^* = 1/2` (`main.tex:306`). -/
theorem protocolSecondBad_bobCheatingProb :
    rotBobCheatingProb protocolSecondBad = 1 / 2 := by
  apply le_antisymm
  · refine rotBobCheatingProb_le fun S => ?_
    let uA1 : Matrix (Bool × Bool) (Bool × Bool) ℂ := permUnitary (Equiv.prodComm Bool Bool)
    let φ : EuclideanSpace ℂ (Bool × (Bool × Fin (S.ancDim + 1))) :=
      runRounds 2 (fun r => if r = 0 then 1 else uA1) S.unitaryB
        (prodState (basisKet false) (prodState (basisKet false) S.initB))
    have hnormφ : ‖φ‖ = 1 := by
      have huA : ∀ r : Fin 2, (if r = 0 then (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) else uA1) ∈
          unitaryGroup (Bool × Bool) ℂ := by
        intro r
        split_ifs
        · exact one_mem _
        · exact permUnitary_mem_unitaryGroup _
      rw [norm_runRounds 2 _ _ huA S.unitaryB_mem, norm_prodState, norm_prodState,
        norm_basisKet, S.initB_norm]
      ring
    have hstate : ∀ (c r m : Bool) (b' : Fin (S.ancDim + 1)),
        (protocolSecondBad.bobCheatState S).ofLp ((c, r), m, b') =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r, m, b') := by
      intro c r m b'
      have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
      have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
      rw [TwoPartyProtocol.bobCheatState_eq]
      dsimp only [protocolSecondBad]
      rw [runRounds_succ, runRounds_succ, runRounds_zero]
      simp only [h1, h0', h0, ↓reduceIte, liftA_one, applyMat_one]
      have hstep1 : ∀ (c₁ r₁ m₁ : Bool) (b₁ : Fin (S.ancDim + 1)),
          (applyMat (liftB (S.unitaryB 0))
            (prodState (prodState plusKet (basisKet false))
              (prodState (basisKet false) S.initB))).ofLp ((c₁, r₁), m₁, b₁) =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            (applyMat (liftB (S.unitaryB 0))
              (prodState (basisKet false) (prodState (basisKet false) S.initB))).ofLp
              (r₁, m₁, b₁) := by
        intro c₁ r₁ m₁ b₁
        simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, prodState_apply, plusKet,
          Fintype.sum_prod_type]
        have hsum_c : ∀ (r₂ m₂ : Bool) (b₂ : Fin (S.ancDim + 1)),
            ∑ c₂ : Bool,
              (if (c₁, r₁) = (c₂, r₂) then S.unitaryB 0 (m₁, b₁) (m₂, b₂) else 0) *
                ((((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (basisKet false).ofLp r₂) *
                  ((basisKet false).ofLp m₂ * S.initB.ofLp b₂)) =
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
              ((if r₁ = r₂ then S.unitaryB 0 (m₁, b₁) (m₂, b₂) else 0) *
                ((basisKet false).ofLp r₂ * ((basisKet false).ofLp m₂ * S.initB.ofLp b₂))) := by
          intro r₂ m₂ b₂
          cases c₁ <;> cases r₁ <;> cases r₂ <;> simp <;> ring
        have hcomm : ∀ f : Bool → Bool → Bool → Fin (S.ancDim + 1) → ℂ,
            (∑ c₂ : Bool, ∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1), f c₂ r₂ m₂ b₂) =
            ∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1), ∑ c₂ : Bool, f c₂ r₂ m₂ b₂ := by
          intro f
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]
        rw [hcomm]
        simp_rw [hsum_c, ← Finset.mul_sum]
      set ψMid := applyMat (liftA (permUnitary swapRM))
        (applyMat (liftB (S.unitaryB 0))
          (prodState (prodState plusKet (basisKet false))
            (prodState (basisKet false) S.initB)))
      set φMid := applyMat (liftA uA1)
        (applyMat (liftB (S.unitaryB 0))
          (prodState (basisKet false) (prodState (basisKet false) S.initB)))
      have hφ_eq : φ = applyMat (liftB (S.unitaryB 1)) φMid := by
        dsimp only [φ, φMid]
        rw [runRounds_succ, runRounds_succ, runRounds_zero]
        simp only [h1, h0', h0, ↓reduceIte, liftA_one, applyMat_one]
      rw [hφ_eq]
      simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, Fintype.sum_prod_type]
      have hcomm2 : ∀ f : Bool → Bool → Bool → Fin (S.ancDim + 1) → ℂ,
          (∑ c₂ : Bool, ∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1), f c₂ r₂ m₂ b₂) =
          ∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1), ∑ c₂ : Bool, f c₂ r₂ m₂ b₂ := by
        intro f
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_comm]
      rw [hcomm2]
      have hsum_c2 : ∀ (r₂ m₂ : Bool) (b₂ : Fin (S.ancDim + 1)),
          ∑ c₂ : Bool,
            (if (c, r) = (c₂, r₂) then S.unitaryB 1 (m, b') (m₂, b₂) else 0) *
              ψMid.ofLp ((c₂, r₂), m₂, b₂) =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            ((if r = r₂ then S.unitaryB 1 (m, b') (m₂, b₂) else 0) * φMid.ofLp (r₂, m₂, b₂)) := by
        intro r₂ m₂ b₂
        have hswap : ∀ c₂ : Bool,
            ψMid.ofLp ((c₂, r₂), m₂, b₂) =
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φMid.ofLp (r₂, m₂, b₂) := by
          intro c₂
          dsimp only [ψMid, φMid]
          rw [applyMat_liftA_permUnitary_apply, applyMat_liftA_permUnitary_apply]
          simp only [swapRM, Equiv.coe_fn_symm_mk, Equiv.prodComm_symm, Equiv.prodComm_apply,
            Prod.swap_prod_mk]
          exact hstep1 c₂ m₂ r₂ b₂
        simp_rw [hswap]
        cases c <;> cases r <;> cases r₂ <;> simp <;> ring
      trans (∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            ((if r = r₂ then S.unitaryB 1 (m, b') (m₂, b₂) else 0) * φMid.ofLp (r₂, m₂, b₂)))
      · exact Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun m₂ _ =>
          Finset.sum_congr rfl fun b₂ _ => hsum_c2 r₂ m₂ b₂
      simp_rw [← Finset.mul_sum]
    have hprob : ∀ (a : Option Bool) (g : Bool),
        protocolSecondBad.bobCheatProb S a g =
          (if a = none then (1 / 2) *
            (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect g) *
              partialTraceLeft (pureState φ)).trace.re
          else match a with
            | none => 0
            | some r₀ => (1 / 2) *
              ∑ m : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
                (S.measB.effect g b₁ b₂ *
                  (φ.ofLp (r₀, m, b₂) * star (φ.ofLp (r₀, m, b₁)))).re) := by
      intro a g
      rw [TwoPartyProtocol.bobCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
        jointPOVM_effect]
      have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        norm_num
      have htr : ((protocolSecondBad.measA.effect a ⊗ₖ
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect g)) *
          pureState (protocolSecondBad.bobCheatState S)).trace =
          (2⁻¹ : ℂ) * ∑ c₁ : Bool, ∑ r₁ : Bool,
            if (if c₁ then none else some r₁) = a then
              ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
                S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
            else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Matrix.one_apply, pureState_apply, Fintype.sum_prod_type, povm_basis_map_effect, hstate]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        by_cases ha : (if c₁ then none else some r₁) = a
        · simp only [ha, and_true, ite_true]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          have hcollapse :
              ∑ c₂ : Bool, ∑ r₂ : Bool, ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
                ((if (c₁, r₁) = (c₂, r₂) then (1 : ℂ) else 0) *
                  ((if m₁ = m₂ then 1 else 0) * S.measB.effect g b₁ b₂)) *
                (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r₂, m₂, b₂) *
                  star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r₁, m₁, b₁))) =
              (2⁻¹ : ℂ) * ∑ b₂ : Fin (S.ancDim + 1),
                S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
            have hinner : ∀ (c₂ r₂ m₂ : Bool),
                ∑ b₂ : Fin (S.ancDim + 1),
                  ((if (c₁, r₁) = (c₂, r₂) then (1 : ℂ) else 0) *
                    ((if m₁ = m₂ then 1 else 0) * S.measB.effect g b₁ b₂)) *
                  (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r₂, m₂, b₂) *
                    star (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r₁, m₁, b₁))) =
                if (c₂, r₂, m₂) = (c₁, r₁, m₁) then
                  (2⁻¹ : ℂ) * ∑ b₂ : Fin (S.ancDim + 1),
                    S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
                else 0 := by
              intro c₂ r₂ m₂
              by_cases hcrm : (c₂, r₂, m₂) = (c₁, r₁, m₁)
              · rcases Prod.mk.inj hcrm with ⟨hc, hrm⟩
                rcases Prod.mk.inj hrm with ⟨hr, hm⟩
                subst hc hr hm
                simp only [ite_true, one_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₂ _ => ?_
                rw [star_mul]
                calc S.measB.effect g b₁ b₂ *
                      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * φ.ofLp (r₂, m₂, b₂) *
                        (star (φ.ofLp (r₂, m₂, b₁)) * star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)))
                    = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
                        (S.measB.effect g b₁ b₂ *
                          (φ.ofLp (r₂, m₂, b₂) * star (φ.ofLp (r₂, m₂, b₁)))) := by ring
                  _ = _ := by rw [hhalf]
              · simp only [hcrm, ite_false]
                have hne : ¬ ((c₁, r₁) = (c₂, r₂) ∧ m₁ = m₂) := by
                  rintro ⟨h1, h2⟩
                  rcases Prod.mk.inj h1 with ⟨hc, hr⟩
                  exact hcrm (by simp [hc, hr, h2])
                by_cases h1 : (c₁, r₁) = (c₂, r₂)
                · have h2 : m₁ ≠ m₂ := fun h2 => hne ⟨h1, h2⟩
                  simp [h2]
                · simp [h1]
            simp_rw [hinner]
            cases c₁ <;> cases r₁ <;> cases m₁ <;> simp
          exact hcollapse
        · simp [ha]
      rw [htr]
      cases a with
      | none =>
        simp only [ite_true]
        have hpt : (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect g) *
            partialTraceLeft (pureState φ)).trace =
            ∑ r₁ : Bool, ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
              S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
            Matrix.one_apply, partialTraceLeft_apply, pureState_apply, Fintype.sum_prod_type]
          have hcollapse : ∀ (m₁ : Bool) (b₁ : Fin (S.ancDim + 1)),
              ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
                ((if m₁ = m₂ then (1 : ℂ) else 0) * S.measB.effect g b₁ b₂) *
                  ∑ r₁ : Bool, φ.ofLp (r₁, m₂, b₂) * star (φ.ofLp (r₁, m₁, b₁)) =
              ∑ r₁ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
                S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
            intro m₁ b₁
            have hm : ∀ m₂ : Bool,
                ∑ b₂ : Fin (S.ancDim + 1),
                  ((if m₁ = m₂ then (1 : ℂ) else 0) * S.measB.effect g b₁ b₂) *
                    ∑ r₁ : Bool, φ.ofLp (r₁, m₂, b₂) * star (φ.ofLp (r₁, m₁, b₁)) =
                if m₂ = m₁ then
                  ∑ r₁ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
                    S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
                else 0 := by
              intro m₂
              by_cases hm12 : m₂ = m₁
              · subst hm12
                simp only [ite_true, one_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
              · have hne : m₁ ≠ m₂ := Ne.symm hm12
                simp [hm12, hne]
            simp_rw [hm]
            simp [Finset.sum_ite_eq']
          simp_rw [hcollapse]
          have hswap3 : ∀ f : Bool → Fin (S.ancDim + 1) → Bool → ℂ,
              (∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ r₁ : Bool, f m₁ b₁ r₁) =
              ∑ r₁ : Bool, ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), f m₁ b₁ r₁ := by
            intro f
            trans (∑ m₁ : Bool, ∑ r₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), f m₁ b₁ r₁)
            · exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
          exact hswap3 _
        rw [hpt]
        have hsumc : (∑ c₁ : Bool, ∑ r₁ : Bool,
            if (if c₁ then none else some r₁) = (none : Option Bool) then
              ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
                S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
            else 0) =
            ∑ r₁ : Bool, ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
              S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
          simp
        rw [hsumc]
        simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, Complex.inv_im]
        ring
      | some r₀ =>
        simp only [reduceCtorEq, ↓reduceIte]
        have hsumc : (∑ c₁ : Bool, ∑ r₁ : Bool,
            if (if c₁ then none else some r₁) = some r₀ then
              ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
                S.measB.effect g b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
            else 0) =
            ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
              S.measB.effect g b₁ b₂ * (φ.ofLp (r₀, m₁, b₂) * star (φ.ofLp (r₀, m₁, b₁))) := by
          cases r₀ <;> simp
        rw [hsumc]
        simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, Complex.inv_im, Complex.re_sum]
        ring
    rw [rotBobSuccessProb_eq, Fintype.sum_option, Fintype.sum_bool, hprob none, hprob (some true),
      hprob (some false)]
    simp only [assertBit_some, assertBit_none, ↓reduceIte, reduceCtorEq]
    have hfalse_sum :
        (1 / 2) * ∑ m : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
          (S.measB.effect false b₁ b₂ * (φ.ofLp (true, m, b₂) * star (φ.ofLp (true, m, b₁)))).re +
        (1 / 2) * ∑ m : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
          (S.measB.effect false b₁ b₂ *
            (φ.ofLp (false, m, b₂) * star (φ.ofLp (false, m, b₁)))).re =
        (1 / 2) * (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect false) *
          partialTraceLeft (pureState φ)).trace.re := by
      have hpt : (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect false) *
          partialTraceLeft (pureState φ)).trace =
          ∑ r₁ : Bool, ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ b₂ : Fin (S.ancDim + 1),
            S.measB.effect false b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
          Matrix.one_apply, partialTraceLeft_apply, pureState_apply, Fintype.sum_prod_type]
        have hcollapse : ∀ (m₁ : Bool) (b₁ : Fin (S.ancDim + 1)),
            ∑ m₂ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
              ((if m₁ = m₂ then (1 : ℂ) else 0) * S.measB.effect false b₁ b₂) *
                ∑ r₁ : Bool, φ.ofLp (r₁, m₂, b₂) * star (φ.ofLp (r₁, m₁, b₁)) =
            ∑ r₁ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
              S.measB.effect false b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁))) := by
          intro m₁ b₁
          have hm : ∀ m₂ : Bool,
              ∑ b₂ : Fin (S.ancDim + 1),
                ((if m₁ = m₂ then (1 : ℂ) else 0) * S.measB.effect false b₁ b₂) *
                  ∑ r₁ : Bool, φ.ofLp (r₁, m₂, b₂) * star (φ.ofLp (r₁, m₁, b₁)) =
              if m₂ = m₁ then
                ∑ r₁ : Bool, ∑ b₂ : Fin (S.ancDim + 1),
                  S.measB.effect false b₁ b₂ * (φ.ofLp (r₁, m₁, b₂) * star (φ.ofLp (r₁, m₁, b₁)))
              else 0 := by
            intro m₂
            by_cases hm12 : m₂ = m₁
            · subst hm12
              simp only [ite_true, one_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
            · have hne : m₁ ≠ m₂ := Ne.symm hm12
              simp [hm12, hne]
          simp_rw [hm]
          simp [Finset.sum_ite_eq']
        simp_rw [hcollapse]
        have hswap3 : ∀ f : Bool → Fin (S.ancDim + 1) → Bool → ℂ,
            (∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), ∑ r₁ : Bool, f m₁ b₁ r₁) =
            ∑ r₁ : Bool, ∑ m₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), f m₁ b₁ r₁ := by
          intro f
          trans (∑ m₁ : Bool, ∑ r₁ : Bool, ∑ b₁ : Fin (S.ancDim + 1), f m₁ b₁ r₁)
          · exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
        exact hswap3 _
      rw [hpt]
      conv_rhs => rw [Fintype.sum_bool]
      rw [Complex.add_re]
      simp only [Complex.re_sum]
      ring
    rw [hfalse_sum]
    have hsum_eff : S.measB.effect true + S.measB.effect false = 1 := by
      have hs := S.measB.sum_effect
      rwa [Fintype.sum_bool] at hs
    have htot :
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect true) *
          partialTraceLeft (pureState φ)).trace.re +
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ S.measB.effect false) *
          partialTraceLeft (pureState φ)).trace.re = 1 := by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.kronecker_add, hsum_eff,
        one_kronecker_one, Matrix.one_mul, trace_partialTraceLeft, trace_pureState, hnormφ]
      norm_num
    linarith
  · exact rotBobCheatingProb_ge_half protocolSecondBad

/-- Cheating advantages of Protocol 2: `γ_A = 4/3`, `γ_B = 1`, `γ = 4/3` (`main.tex:309`). -/
theorem protocolSecondBad_gammas :
    rotGammaA protocolSecondBad = 4 / 3 ∧
    rotGammaB protocolSecondBad = 1 ∧
    rotGamma protocolSecondBad = 4 / 3 := by
  rw [rotGamma_eq, rotGammaA_eq, rotGammaB_eq,
    protocolSecondBad_aliceCheatingProb, protocolSecondBad_bobCheatingProb]
  norm_num

end Protocol2

end Papers.arxiv_2507_04015
