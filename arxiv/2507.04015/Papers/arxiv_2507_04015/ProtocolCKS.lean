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


public import Papers.arxiv_2507_04015.BadProtocols
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Protocol 3: CKS-Based Quantum ROT Protocol and Completeness (Section 1.3)

Formalizes the two-qutrit quantum ROT Protocol 3 (`protocol:reductionFromCKS`,
`main.tex:372-400`) from Andersson, Bansal, Peat, Sikora, and Wu, *"Quantum protocols for Rabin
oblivious transfer"* (`arXiv:2507.04015`), together with its completeness proof and shared
discrimination helper lemmas:

* `protocolReductionFromCKS`: Protocol 3 using two-qutrit states
  `|φ_a⟩ = (|aa⟩ + |22⟩)/√2` and phase encoding `U_{x₀, x₁} = diag((-1)^{x₀}, (-1)^{x₁}, 1)`.
* `protocolReductionFromCKS_complete`: completeness of Protocol 3 (`IsROTComplete`).
* `cos_sq_pi_div_eight` and `two_re_inner_povm_diff_le`: exact trig identity and elementary
  2-outcome PSD discrimination inequality used in security proofs.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section Protocol3

/-- Map Alice's choice bit `a : Bool` to qutrit index `0` (`false`) or `1` (`true`). -/
@[expose] def boolToQutrit : Bool → Fin 3
  | false => 0
  | true => 1

theorem boolToQutrit_false : boolToQutrit false = 0 := rfl

theorem boolToQutrit_true : boolToQutrit true = 1 := rfl

/-- Two-qutrit maximally entangled state `|φ_a⟩ = (|aa⟩ + |22⟩) / √2` (`main.tex:377`). -/
@[expose] noncomputable def cksPhiKet (a : Bool) : EuclideanSpace ℂ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun q =>
    if q = (boolToQutrit a, boolToQutrit a) ∨ q = (2, 2) then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else 0

theorem cksPhiKet_apply (a : Bool) (q : Fin 3 × Fin 3) :
    (cksPhiKet a).ofLp q =
      if q = (boolToQutrit a, boolToQutrit a) ∨ q = (2, 2) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := rfl

theorem norm_cksPhiKet (a : Bool) : ‖cksPhiKet a‖ = 1 := by
  have hsq : ‖cksPhiKet a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, cksPhiKet, boolToQutrit]
    cases a <;> simp <;> norm_num
  nlinarith [norm_nonneg (cksPhiKet a)]

/-- Alice's initial state in Protocol 3: uniform over `a ∈ {0, 1}`, holding `|φ_a⟩` on her two
qutrit registers and `|false⟩` on her `p`-receive register. -/
@[expose] noncomputable def cksInitA : EuclideanSpace ℂ ((Bool × Fin 3) × (Fin 3 × Bool)) :=
  WithLp.toLp 2 fun p =>
    if p.2.2 = false then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (cksPhiKet p.1.1).ofLp (p.1.2, p.2.1)
    else 0

theorem cksInitA_apply (p : (Bool × Fin 3) × (Fin 3 × Bool)) :
    cksInitA.ofLp p =
      if p.2.2 = false then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (cksPhiKet p.1.1).ofLp (p.1.2, p.2.1)
      else 0 := rfl

theorem norm_cksInitA : ‖cksInitA‖ = 1 := by
  have hsq : ‖cksInitA‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, cksInitA, Bool.true_eq_false, ↓reduceIte,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, norm_mul, mul_pow]
    have hinv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [hinv, ← Finset.mul_sum]
    have hnorm : ∀ a : Bool,
        ∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ‖(cksPhiKet a).ofLp (q₁, q₂)‖ ^ 2 = 1 := by
      intro a
      rw [← Fintype.sum_prod_type', ← EuclideanSpace.norm_sq_eq, norm_cksPhiKet, one_pow]
    rw [hnorm true, hnorm false]
    norm_num
  nlinarith [norm_nonneg cksInitA]

/-- Bob's initial uniform superposition over `(y, z, p) ∈ Bool × (Bool × Bool)`. -/
@[expose] noncomputable def cksInitB : EuclideanSpace ℂ (Bool × (Bool × Bool)) :=
  WithLp.toLp 2 fun _ => ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem cksInitB_apply (b : Bool × (Bool × Bool)) :
    cksInitB.ofLp b = ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl

theorem norm_cksInitB : ‖cksInitB‖ = 1 := by
  have hsq : ‖cksInitB‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, cksInitB]
    have hinv : ‖((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 8 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [hinv]
    norm_num
  nlinarith [norm_nonneg cksInitB]

/-- Alice's Round-0 swap: sends her second qutrit `q₂` into the message qutrit `mQ`. -/
@[expose, simps] def cksAliceSendEquiv :
    (((Bool × Fin 3) × (Fin 3 × Bool)) × (Fin 3 × Bool)) ≃
    (((Bool × Fin 3) × (Fin 3 × Bool)) × (Fin 3 × Bool)) where
  toFun p := (((p.1.1.1, p.1.1.2), (p.2.1, p.1.2.2)), (p.1.2.1, p.2.2))
  invFun p := (((p.1.1.1, p.1.1.2), (p.2.1, p.1.2.2)), (p.1.2.1, p.2.2))
  left_inv := by rintro ⟨⟨⟨a, q₁⟩, ⟨q₂, pA⟩⟩, ⟨mQ, mP⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a, q₁⟩, ⟨q₂, pA⟩⟩, ⟨mQ, mP⟩⟩; rfl

/-- Alice's Round-1 swap: retrieves both the returned qutrit `mQ` and Bob's bit `mP`. -/
@[expose, simps] def cksAliceRecvEquiv :
    (((Bool × Fin 3) × (Fin 3 × Bool)) × (Fin 3 × Bool)) ≃
    (((Bool × Fin 3) × (Fin 3 × Bool)) × (Fin 3 × Bool)) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨⟨⟨a, q₁⟩, ⟨q₂, pA⟩⟩, ⟨mQ, mP⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a, q₁⟩, ⟨q₂, pA⟩⟩, ⟨mQ, mP⟩⟩; rfl

/-- Bob's phase factor `U_{x₀, x₁}` on qutrit basis state `q`, where `(x₀, x₁) = (y, z)` if
`p = false` and `(z, y)` if `p = true` (`main.tex:384-390`). -/
@[expose] def cksPhase (q : Fin 3) (y z p : Bool) : ℂ :=
  if q = 0 then (if (if p then z else y) then -1 else 1)
  else if q = 1 then (if (if p then y else z) then -1 else 1)
  else 1

theorem cksPhase_apply (q : Fin 3) (y z p : Bool) :
    cksPhase q y z p =
      if q = 0 then (if (if p then z else y) then -1 else 1)
      else if q = 1 then (if (if p then y else z) then -1 else 1)
      else 1 := rfl

private lemma cksPhase_star (q : Fin 3) (y z p : Bool) :
    star (cksPhase q y z p) = cksPhase q y z p := by
  fin_cases q <;> cases y <;> cases z <;> cases p <;> simp [cksPhase]

private lemma cksPhase_mul_self (q : Fin 3) (y z p : Bool) :
    cksPhase q y z p * cksPhase q y z p = 1 := by
  fin_cases q <;> cases y <;> cases z <;> cases p <;> simp [cksPhase]

/-- Bob's Round-0 unitary in Protocol 3: applies `U_{x₀, x₁}` to the message qutrit `mQ` and
copies `p` into the message bit `mP` via XOR. -/
@[expose] noncomputable def cksBobUnitary :
    Matrix ((Fin 3 × Bool) × (Bool × (Bool × Bool)))
      ((Fin 3 × Bool) × (Bool × (Bool × Bool))) ℂ :=
  Matrix.of fun r c =>
    if r.1.1 = c.1.1 ∧ r.1.2 = xor c.1.2 c.2.2.2 ∧ r.2 = c.2 then
      cksPhase c.1.1 c.2.1 c.2.2.1 c.2.2.2
    else 0

theorem cksBobUnitary_mem_unitaryGroup :
    cksBobUnitary ∈ unitaryGroup ((Fin 3 × Bool) × (Bool × (Bool × Bool))) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨⟨q₁, m₁⟩, ⟨y₁, z₁, p₁⟩⟩ ⟨⟨q₂, m₂⟩, ⟨y₂, z₂, p₂⟩⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, cksBobUnitary, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  have hterm : ∀ (q : Fin 3) (m y z p : Bool),
      star (if q = q₁ ∧ m = xor m₁ p₁ ∧ (y, z, p) = (y₁, z₁, p₁) then cksPhase q₁ y₁ z₁ p₁ else 0) *
        (if q = q₂ ∧ m = xor m₂ p₂ ∧ (y, z, p) = (y₂, z₂, p₂) then cksPhase q₂ y₂ z₂ p₂ else 0) =
      if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ ∧ p = p₁ then
        if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0
      else 0 := by
    intro q m y z p
    by_cases h1 : q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ ∧ p = p₁
    · rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [true_and, ite_true]
      by_cases h2 : ((q, m₁), (y, z, p)) = ((q₂, m₂), (y₂, z₂, p₂))
      · rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
        rcases Prod.mk.inj h2a with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2b with ⟨rfl, h2c⟩
        rcases Prod.mk.inj h2c with ⟨rfl, rfl⟩
        simp [cksPhase_star, cksPhase_mul_self]
      · simp only [h2, ite_false]
        have hne : ¬ (q = q₂ ∧ xor m₁ p = xor m₂ p₂ ∧ (y, z, p) = (y₂, z₂, p₂)) := by
          rintro ⟨hq, hm, hyzp⟩
          rcases Prod.mk.inj hyzp with ⟨hy, hzp⟩
          rcases Prod.mk.inj hzp with ⟨hz, hp⟩
          subst hq hy hz hp
          have hm' : m₁ = m₂ := by cases m₁ <;> cases m₂ <;> cases p <;> simp_all
          exact h2 (by simp [hm'])
        simp only [hne, ite_false, mul_zero]
    · simp only [h1, ite_false]
      have h1' : ¬ (q = q₁ ∧ m = xor m₁ p₁ ∧ (y, z, p) = (y₁, z₁, p₁)) := by
        rintro ⟨hq, hm, hyzp⟩
        rcases Prod.mk.inj hyzp with ⟨hy, hzp⟩
        rcases Prod.mk.inj hzp with ⟨hz, hp⟩
        exact h1 ⟨hq, hm, hy, hz, hp⟩
      simp only [h1', ite_false, star_zero, zero_mul]
  simp_rw [hterm]
  have hcollapse :
      (∑ q : Fin 3, ∑ m : Bool, ∑ y : Bool, ∑ z : Bool, ∑ p : Bool,
        if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ ∧ p = p₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then (1 : ℂ) else 0
        else 0) =
      if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0 := by
    have h1 : ∀ q : Fin 3, ∀ m y z : Bool,
        (∑ p : Bool, if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ ∧ p = p₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then (1 : ℂ) else 0 else 0) =
        if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0 else 0 := by
      intro q m y z
      by_cases h : q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁
      · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [← and_assoc]
        have h' : ¬ ((((q = q₁ ∧ m = xor m₁ p₁) ∧ y = y₁) ∧ z = z₁)) := by
          simpa only [and_assoc] using h
        simp only [h', false_and, ite_false, Finset.sum_const_zero]
    simp_rw [h1]
    have h2 : ∀ q : Fin 3, ∀ m y : Bool,
        (∑ z : Bool, if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ ∧ z = z₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then (1 : ℂ) else 0 else 0) =
        if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0 else 0 := by
      intro q m y
      by_cases h : q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁
      · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [← and_assoc]
        have h' : ¬ (((q = q₁ ∧ m = xor m₁ p₁) ∧ y = y₁)) := by
          simpa only [and_assoc] using h
        simp only [h', false_and, ite_false, Finset.sum_const_zero]
    simp_rw [h2]
    have h3 : ∀ q : Fin 3, ∀ m : Bool,
        (∑ y : Bool, if q = q₁ ∧ m = xor m₁ p₁ ∧ y = y₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then (1 : ℂ) else 0 else 0) =
        if q = q₁ ∧ m = xor m₁ p₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0 else 0 := by
      intro q m
      by_cases h : q = q₁ ∧ m = xor m₁ p₁
      · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [← and_assoc, h, false_and, ite_false, Finset.sum_const_zero]
    simp_rw [h3]
    have h4 : ∀ q : Fin 3,
        (∑ m : Bool, if q = q₁ ∧ m = xor m₁ p₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then (1 : ℂ) else 0 else 0) =
        if q = q₁ then
          if ((q₁, m₁), (y₁, z₁, p₁)) = ((q₂, m₂), (y₂, z₂, p₂)) then 1 else 0 else 0 := by
      intro q
      by_cases h : q = q₁
      · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [h, false_and, ite_false, Finset.sum_const_zero]
    simp_rw [h4]
    simp [Finset.sum_ite_eq']
  exact hcollapse

private lemma pureState_cksPhiKet_sq (a : Bool) :
    pureState (cksPhiKet a) * pureState (cksPhiKet a) = pureState (cksPhiKet a) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply]
  have hinner : (∑ k : Fin 3 × Fin 3,
      ((cksPhiKet a).ofLp i * star ((cksPhiKet a).ofLp k)) *
        ((cksPhiKet a).ofLp k * star ((cksPhiKet a).ofLp j))) =
      ((cksPhiKet a).ofLp i * star ((cksPhiKet a).ofLp j)) *
        ∑ k : Fin 3 × Fin 3, (cksPhiKet a).ofLp k * star ((cksPhiKet a).ofLp k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hinner]
  have hnorm : ∑ k : Fin 3 × Fin 3, (cksPhiKet a).ofLp k * star ((cksPhiKet a).ofLp k) = 1 := by
    have h := congrArg (Complex.ofReal) (by rw [norm_cksPhiKet a]; norm_num :
      ‖cksPhiKet a‖ ^ 2 = 1)
    rw [EuclideanSpace.norm_sq_eq] at h
    push_cast at h
    convert h using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj']
  rw [hnorm, mul_one]

/-- Alice's final POVM in Protocol 3 (`main.tex:393-397`): if `a = pA`, measures
`{Π₀ = |φ_a⟩⟨φ_a|, Π₁ = I - |φ_a⟩⟨φ_a|}` on her two qutrits to output `some false` or `some true`;
if `a ≠ pA`, outputs `none` (`NULL`). -/
@[expose] noncomputable def cksMeasA : POVM (Option Bool) ((Bool × Fin 3) × (Fin 3 × Bool)) where
  effect
    | some false => Matrix.of fun r c =>
        if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
          pureState (cksPhiKet r.1.1) (r.1.2, r.2.1) (c.1.2, c.2.1)
        else 0
    | some true => Matrix.of fun r c =>
        if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
          ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
            pureState (cksPhiKet r.1.1)) (r.1.2, r.2.1) (c.1.2, c.2.1)
        else 0
    | none => Matrix.of fun r c =>
        if r = c ∧ r.1.1 ≠ r.2.2 then 1 else 0
  posSemidef o := by
    cases o with
    | none =>
      let P : Matrix ((Bool × Fin 3) × (Fin 3 × Bool)) ((Bool × Fin 3) × (Fin 3 × Bool)) ℂ :=
        Matrix.of fun r c => if r = c ∧ r.1.1 ≠ r.2.2 then 1 else 0
      have hP : P = Pᴴ * P := by
        ext r c
        simp only [Matrix.mul_apply, conjTranspose_apply, P, of_apply]
        by_cases hrc : r = c
        · subst hrc
          have hc : ∀ k : (Bool × Fin 3) × (Fin 3 × Bool),
              star (if k = r ∧ k.1.1 ≠ k.2.2 then (1 : ℂ) else 0) *
                (if k = r ∧ k.1.1 ≠ k.2.2 then 1 else 0) =
              if k = r then (if r.1.1 ≠ r.2.2 then 1 else 0) else 0 := by
            intro k
            by_cases hkr : k = r
            · subst hkr; by_cases hne : k.1.1 ≠ k.2.2 <;> simp [hne]
            · simp [hkr]
          simp_rw [hc]
          simp [Finset.sum_ite_eq']
        · simp only [hrc, false_and, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = r
          · subst hk; simp [hrc]
          · simp [hk]
      change P.PosSemidef
      rw [hP]
      exact Matrix.posSemidef_conjTranspose_mul_self P
    | some b =>
      cases b
      · let P : Matrix ((Bool × Fin 3) × (Fin 3 × Bool)) ((Bool × Fin 3) × (Fin 3 × Bool)) ℂ :=
          Matrix.of fun r c =>
            if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
              pureState (cksPhiKet r.1.1) (r.1.2, r.2.1) (c.1.2, c.2.1)
            else 0
        have hP : P = Pᴴ * P := by
          ext ⟨⟨a₁, q₁⟩, ⟨q₂, p₁⟩⟩ ⟨⟨a₂, q₁'⟩, ⟨q₂', p₂⟩⟩
          simp only [Matrix.mul_apply, conjTranspose_apply, P, of_apply, Fintype.sum_prod_type]
          by_cases h : a₁ = a₂ ∧ p₁ = p₂ ∧ a₁ = p₁
          · rcases h with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            have hcol : ∀ (a : Bool) (q : Fin 3) (q' : Fin 3) (p : Bool),
                star (if a = a₁ ∧ p = a₁ ∧ a = p then
                  pureState (cksPhiKet a) (q, q') (q₁, q₂) else 0) *
                (if a = a₁ ∧ p = a₁ ∧ a = p then
                  pureState (cksPhiKet a) (q, q') (q₁', q₂') else 0) =
                if a = a₁ ∧ p = a₁ then
                  pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                    pureState (cksPhiKet a₁) (q, q') (q₁', q₂')
                else 0 := by
              intro a q q' p
              by_cases hap : a = a₁ ∧ p = a₁
              · rcases hap with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceIte, pureState_apply, star_mul, star_star]
              · have hap' : ¬ (a = a₁ ∧ p = a₁ ∧ a = p) := fun ⟨h1, h2, _⟩ => hap ⟨h1, h2⟩
                simp only [hap, hap', ite_false, star_zero, zero_mul]
            simp_rw [hcol]
            have hsum_ap :
                (∑ a : Bool, ∑ q : Fin 3, ∑ q' : Fin 3, ∑ p : Bool,
                  if a = a₁ ∧ p = a₁ then
                    pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                      pureState (cksPhiKet a₁) (q, q') (q₁', q₂')
                  else 0) =
                ∑ k : Fin 3 × Fin 3,
                  pureState (cksPhiKet a₁) (q₁, q₂) k *
                    pureState (cksPhiKet a₁) k (q₁', q₂') := by
              have h1 : ∀ a : Bool, ∀ q q' : Fin 3,
                  (∑ p : Bool, if a = a₁ ∧ p = a₁ then
                    pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                      pureState (cksPhiKet a₁) (q, q') (q₁', q₂') else 0) =
                  if a = a₁ then
                    pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                      pureState (cksPhiKet a₁) (q, q') (q₁', q₂') else 0 := by
                intro a q q'
                by_cases ha : a = a₁
                · simp [ha, Finset.sum_ite_eq']
                · simp [ha]
              simp_rw [h1]
              have h2 : ∀ a : Bool,
                  (∑ q : Fin 3, ∑ q' : Fin 3, if a = a₁ then
                    pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                      pureState (cksPhiKet a₁) (q, q') (q₁', q₂') else 0) =
                  if a = a₁ then
                    ∑ q : Fin 3, ∑ q' : Fin 3,
                      pureState (cksPhiKet a₁) (q₁, q₂) (q, q') *
                        pureState (cksPhiKet a₁) (q, q') (q₁', q₂') else 0 := by
                intro a; by_cases ha : a = a₁ <;> simp [ha]
              simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type]
            rw [hsum_ap]
            exact (congrFun (congrFun (pureState_cksPhiKet_sq a₁) (q₁, q₂)) (q₁', q₂')).symm
          · simp only [h, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ =>
              Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p _ => ?_
            by_cases h1 : a = a₁ ∧ p = p₁ ∧ a = p
            · rcases h1 with ⟨rfl, rfl, rfl⟩
              have h2 : ¬ (a = a₂ ∧ a = p₂) := fun ⟨h2a, h2b⟩ => h ⟨h2a, h2b, rfl⟩
              simp only [and_true, h2, ite_false, mul_zero]
            · simp only [h1, ite_false, star_zero, zero_mul]
        change P.PosSemidef
        rw [hP]
        exact Matrix.posSemidef_conjTranspose_mul_self P
      · let Q : Matrix ((Bool × Fin 3) × (Fin 3 × Bool)) ((Bool × Fin 3) × (Fin 3 × Bool)) ℂ :=
          Matrix.of fun r c =>
            if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
              ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                pureState (cksPhiKet r.1.1)) (r.1.2, r.2.1) (c.1.2, c.2.1)
            else 0
        have hQ : Q = Qᴴ * Q := by
          ext ⟨⟨a₁, q₁⟩, ⟨q₂, p₁⟩⟩ ⟨⟨a₂, q₁'⟩, ⟨q₂', p₂⟩⟩
          simp only [Matrix.mul_apply, conjTranspose_apply, Q, of_apply, Fintype.sum_prod_type]
          by_cases h : a₁ = a₂ ∧ p₁ = p₂ ∧ a₁ = p₁
          · rcases h with ⟨rfl, rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            have hcol : ∀ (a : Bool) (q : Fin 3) (q' : Fin 3) (p : Bool),
                star (if a = a₁ ∧ p = a₁ ∧ a = p then
                  ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet a)) (q, q') (q₁, q₂) else 0) *
                (if a = a₁ ∧ p = a₁ ∧ a = p then
                  ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet a)) (q, q') (q₁', q₂') else 0) =
                if a = a₁ ∧ p = a₁ then
                  ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                  ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet a₁)) (q, q') (q₁', q₂')
                else 0 := by
              intro a q q' p
              by_cases hap : a = a₁ ∧ p = a₁
              · rcases hap with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceIte]
                have hstar : star (((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet p)) (q, q') (q₁, q₂)) =
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                    pureState (cksPhiKet p)) (q₁, q₂) (q, q') := by
                  simp only [Matrix.sub_apply, Matrix.one_apply, pureState_apply, star_sub,
                    apply_ite star, star_one, star_zero, star_mul, star_star]
                  by_cases heq : (q, q') = (q₁, q₂)
                  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                    simp
                  · have heq' : (q₁, q₂) ≠ (q, q') := Ne.symm heq
                    simp [heq, heq']
                rw [hstar]
              · have hap' : ¬ (a = a₁ ∧ p = a₁ ∧ a = p) := fun ⟨h1, h2, _⟩ => hap ⟨h1, h2⟩
                simp only [hap, hap', ite_false, star_zero, zero_mul]
            simp_rw [hcol]
            have hsum_ap :
                (∑ a : Bool, ∑ q : Fin 3, ∑ q' : Fin 3, ∑ p : Bool,
                  if a = a₁ ∧ p = a₁ then
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q, q') (q₁', q₂')
                  else 0) =
                (((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - pureState (cksPhiKet a₁)) *
                  ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - pureState (cksPhiKet a₁)))
                  (q₁, q₂) (q₁', q₂') := by
              have h1 : ∀ a : Bool, ∀ q q' : Fin 3,
                  (∑ p : Bool, if a = a₁ ∧ p = a₁ then
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q, q') (q₁', q₂') else 0) =
                  if a = a₁ then
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q, q') (q₁', q₂') else 0 := by
                intro a q q'
                by_cases ha : a = a₁
                · simp [ha, Finset.sum_ite_eq']
                · simp [ha]
              simp_rw [h1]
              have h2 : ∀ a : Bool,
                  (∑ q : Fin 3, ∑ q' : Fin 3, if a = a₁ then
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                    ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                      pureState (cksPhiKet a₁)) (q, q') (q₁', q₂') else 0) =
                  if a = a₁ then
                    ∑ q : Fin 3, ∑ q' : Fin 3,
                      ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                        pureState (cksPhiKet a₁)) (q₁, q₂) (q, q') *
                      ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
                        pureState (cksPhiKet a₁)) (q, q') (q₁', q₂') else 0 := by
                intro a; by_cases ha : a = a₁ <;> simp [ha]
              simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rw [hsum_ap]
            have hsq : ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - pureState (cksPhiKet a₁)) *
                ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - pureState (cksPhiKet a₁)) =
                (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - pureState (cksPhiKet a₁) := by
              rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
                Matrix.mul_one, pureState_cksPhiKet_sq, sub_self, sub_zero]
            rw [hsq]
          · simp only [h, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ =>
              Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun p _ => ?_
            by_cases h1 : a = a₁ ∧ p = p₁ ∧ a = p
            · rcases h1 with ⟨rfl, rfl, rfl⟩
              have h2 : ¬ (a = a₂ ∧ a = p₂) := fun ⟨h2a, h2b⟩ => h ⟨h2a, h2b, rfl⟩
              simp only [and_true, h2, ite_false, mul_zero]
            · simp only [h1, ite_false, star_zero, zero_mul]
        change Q.PosSemidef
        rw [hQ]
        exact Matrix.posSemidef_conjTranspose_mul_self Q
  sum_effect := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    ext ⟨⟨a₁, q₁⟩, ⟨q₂, p₁⟩⟩ ⟨⟨a₂, q₁'⟩, ⟨q₂', p₂⟩⟩
    simp only [Matrix.add_apply, of_apply, Matrix.one_apply]
    by_cases h1 : a₁ = a₂
    · by_cases h2 : p₁ = p₂
      · by_cases h3 : a₁ = p₁
        · subst h1 h2 h3
          by_cases hq : (q₁, q₂) = (q₁', q₂')
          · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
            simp
          · have hne : ((a₁, q₁), (q₂, a₁)) ≠ ((a₁, q₁'), (q₂', a₁)) := by
              intro heq
              apply hq
              rcases Prod.mk.inj heq with ⟨ha, hb⟩
              exact Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb).1
            simp [hq, hne]
        · subst h1 h2
          by_cases hq : (q₁, q₂) = (q₁', q₂')
          · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
            simp [h3]
          · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₁, q₁'), (q₂', p₁)) := by
              intro heq
              apply hq
              rcases Prod.mk.inj heq with ⟨ha, hb⟩
              exact Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb).1
            simp [h3, hne]
      · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
          h2 (Prod.mk.inj (Prod.mk.inj heq).2).2
        simp [h2, hne]
    · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
        h1 (Prod.mk.inj (Prod.mk.inj heq).1).1
      simp [h1, hne]

/-- Protocol 3 (`protocol:reductionFromCKS`, `main.tex:372-400`): two-qutrit quantum ROT protocol
derived from Reduction 1 applied to the Chailloux–Kerenidis–Sikora 1-out-of-2 OT protocol. -/
noncomputable abbrev protocolReductionFromCKS : ROTProtocol where
  rounds := 2
  A := (Bool × Fin 3) × (Fin 3 × Bool)
  M := Fin 3 × Bool
  B := Bool × (Bool × Bool)
  initA := cksInitA
  initA_norm := norm_cksInitA
  initM := basisKet ((0 : Fin 3), false)
  initM_norm := norm_basisKet _
  initB := cksInitB
  initB_norm := norm_cksInitB
  unitaryA r := if r = 0 then permUnitary cksAliceSendEquiv else permUnitary cksAliceRecvEquiv
  unitaryA_mem r := by
    split_ifs <;> exact permUnitary_mem_unitaryGroup _
  unitaryB r := if r = 0 then cksBobUnitary else 1
  unitaryB_mem r := by
    split_ifs
    · exact cksBobUnitary_mem_unitaryGroup
    · exact one_mem _
  measA := cksMeasA
  measB := (POVM.basis (ι := Bool × (Bool × Bool))).map Prod.fst

theorem cksMeasA_effect_some_false (r c : (Bool × Fin 3) × (Fin 3 × Bool)) :
    cksMeasA.effect (some false) r c =
      if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
        pureState (cksPhiKet r.1.1) (r.1.2, r.2.1) (c.1.2, c.2.1)
      else 0 := rfl

theorem cksMeasA_effect_some_true (r c : (Bool × Fin 3) × (Fin 3 × Bool)) :
    cksMeasA.effect (some true) r c =
      if r.1.1 = c.1.1 ∧ r.2.2 = c.2.2 ∧ r.1.1 = r.2.2 then
        ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
          pureState (cksPhiKet r.1.1)) (r.1.2, r.2.1) (c.1.2, c.2.1)
      else 0 := rfl

theorem cksMeasA_effect_none (r c : (Bool × Fin 3) × (Fin 3 × Bool)) :
    cksMeasA.effect none r c = if r = c ∧ r.1.1 ≠ r.2.2 then 1 else 0 := rfl

theorem protocolReductionFromCKS_rounds : protocolReductionFromCKS.rounds = 2 := rfl

theorem protocolReductionFromCKS_initA : protocolReductionFromCKS.initA = cksInitA := rfl

theorem protocolReductionFromCKS_initM :
    protocolReductionFromCKS.initM = basisKet ((0 : Fin 3), false) := rfl

theorem protocolReductionFromCKS_initB : protocolReductionFromCKS.initB = cksInitB := rfl

theorem protocolReductionFromCKS_unitaryA (r : Fin 2) :
    protocolReductionFromCKS.unitaryA r =
      if r = 0 then permUnitary cksAliceSendEquiv else permUnitary cksAliceRecvEquiv := rfl

theorem protocolReductionFromCKS_unitaryB (r : Fin 2) :
    protocolReductionFromCKS.unitaryB r = if r = 0 then cksBobUnitary else 1 := rfl

theorem protocolReductionFromCKS_measA : protocolReductionFromCKS.measA = cksMeasA := rfl

theorem protocolReductionFromCKS_measB :
    protocolReductionFromCKS.measB = (POVM.basis (ι := Bool × (Bool × Bool))).map Prod.fst := rfl

theorem applyMat_liftB_cksBobUnitary {A' : Type} [Fintype A'] [DecidableEq A']
    (ψ : EuclideanSpace ℂ (A' × ((Fin 3 × Bool) × (Bool × (Bool × Bool)))))
    (a' : A') (q : Fin 3) (mP y z p : Bool) :
    (applyMat (liftB cksBobUnitary) ψ).ofLp (a', (q, mP), (y, z, p)) =
      cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) := by
  simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, cksBobUnitary, of_apply,
    Fintype.sum_prod_type]
  have hterm : ∀ (a₂ : A') (q₂ : Fin 3) (m₂ y₂ z₂ p₂ : Bool),
      (if a' = a₂ then
        if q = q₂ ∧ mP = xor m₂ p₂ ∧ (y, z, p) = (y₂, z₂, p₂) then
          cksPhase q₂ y₂ z₂ p₂
        else 0
      else 0) * ψ.ofLp (a₂, (q₂, m₂), (y₂, z₂, p₂)) =
      if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z ∧ p₂ = p then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p))
      else 0 := by
    intro a₂ q₂ m₂ y₂ z₂ p₂
    by_cases h : a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z ∧ p₂ = p
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hxor : xor (xor mP p₂) p₂ = mP := by cases mP <;> cases p₂ <;> rfl
      simp only [hxor, and_self, ite_true]
    · simp only [h, ite_false]
      have h' : ¬ (a' = a₂ ∧ q = q₂ ∧ mP = xor m₂ p₂ ∧ (y, z, p) = (y₂, z₂, p₂)) := by
        rintro ⟨rfl, rfl, hm, hyzp⟩
        rcases Prod.mk.inj hyzp with ⟨rfl, hzp⟩
        rcases Prod.mk.inj hzp with ⟨rfl, rfl⟩
        have hm' : m₂ = xor mP p := by revert hm; cases mP <;> cases m₂ <;> cases p <;> decide
        exact h ⟨rfl, rfl, hm', rfl, rfl, rfl⟩
      by_cases ha : a' = a₂
      · have hb : ¬ (q = q₂ ∧ mP = xor m₂ p₂ ∧ (y, z, p) = (y₂, z₂, p₂)) :=
          fun hb => h' ⟨ha, hb⟩
        simp only [ha, hb, ite_true, ite_false, zero_mul]
      · simp only [ha, ite_false, zero_mul]
  simp_rw [hterm]
  have h1 : ∀ (a₂ : A') (q₂ : Fin 3) (m₂ y₂ z₂ : Bool),
      (∑ p₂ : Bool, if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z ∧ p₂ = p then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0) =
      if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0 := by
    intro a₂ q₂ m₂ y₂ z₂
    by_cases h : a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [← and_assoc]
      have h' : ¬ (((((a₂ = a' ∧ q₂ = q) ∧ m₂ = xor mP p) ∧ y₂ = y) ∧ z₂ = z)) := by
        simpa only [and_assoc] using h
      simp only [h', false_and, ite_false, Finset.sum_const_zero]
  simp_rw [h1]
  have h2 : ∀ (a₂ : A') (q₂ : Fin 3) (m₂ y₂ : Bool),
      (∑ z₂ : Bool, if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y ∧ z₂ = z then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0) =
      if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0 := by
    intro a₂ q₂ m₂ y₂
    by_cases h : a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [← and_assoc]
      have h' : ¬ ((((a₂ = a' ∧ q₂ = q) ∧ m₂ = xor mP p) ∧ y₂ = y)) := by
        simpa only [and_assoc] using h
      simp only [h', false_and, ite_false, Finset.sum_const_zero]
  simp_rw [h2]
  have h3 : ∀ (a₂ : A') (q₂ : Fin 3) (m₂ : Bool),
      (∑ y₂ : Bool, if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p ∧ y₂ = y then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0) =
      if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0 := by
    intro a₂ q₂ m₂
    by_cases h : a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [← and_assoc]
      have h' : ¬ (((a₂ = a' ∧ q₂ = q) ∧ m₂ = xor mP p)) := by
        simpa only [and_assoc] using h
      simp only [h', false_and, ite_false, Finset.sum_const_zero]
  simp_rw [h3]
  have h4 : ∀ (a₂ : A') (q₂ : Fin 3),
      (∑ m₂ : Bool, if a₂ = a' ∧ q₂ = q ∧ m₂ = xor mP p then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0) =
      if a₂ = a' ∧ q₂ = q then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0 := by
    intro a₂ q₂
    by_cases h : a₂ = a' ∧ q₂ = q
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [← and_assoc, h, false_and, ite_false, Finset.sum_const_zero]
  simp_rw [h4]
  have h5 : ∀ a₂ : A',
      (∑ q₂ : Fin 3, if a₂ = a' ∧ q₂ = q then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0) =
      if a₂ = a' then
        cksPhase q y z p * ψ.ofLp (a', (q, xor mP p), (y, z, p)) else 0 := by
    intro a₂
    by_cases h : a₂ = a'
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [h, false_and, ite_false, Finset.sum_const_zero]
  simp_rw [h5]
  simp [Finset.sum_ite_eq']

private lemma protocolReductionFromCKS_finalState_apply (a : Bool) (q₁ q₂ : Fin 3) (pA : Bool)
    (mQ : Fin 3) (mP y z p : Bool) :
    protocolReductionFromCKS.finalState.ofLp (((a, q₁), (q₂, pA)), (mQ, mP), (y, z, p)) =
      if mQ = 0 ∧ mP = false ∧ pA = p then
        (4⁻¹ : ℂ) * cksPhase q₂ y z p * (cksPhiKet a).ofLp (q₁, q₂)
      else 0 := by
  have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
  rw [TwoPartyProtocol.finalState_eq, TwoPartyProtocol.initState_eq]
  dsimp only [protocolReductionFromCKS]
  rw [runRounds_succ, runRounds_succ, runRounds_zero]
  simp only [h1, h0', h0, ↓reduceIte, liftB_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_cksBobUnitary,
    applyMat_liftA_permUnitary_apply]
  simp only [cksAliceRecvEquiv, cksAliceSendEquiv, Equiv.coe_fn_symm_mk, prodState_apply,
    cksInitA, basisKet_apply, cksInitB]
  have hmul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (4⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul]
    have h2 : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
      have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    rw [h2]
    norm_num
  by_cases hcond : mQ = 0 ∧ mP = false ∧ pA = p
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    have hxor : xor pA pA = false := by cases pA <;> rfl
    simp only [hxor, and_self, ite_true]
    calc cksPhase q₂ y z pA *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (cksPhiKet a).ofLp (q₁, q₂) *
            (1 * ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹))
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            cksPhase q₂ y z pA * (cksPhiKet a).ofLp (q₁, q₂) := by ring
      _ = (4⁻¹ : ℂ) * cksPhase q₂ y z pA * (cksPhiKet a).ofLp (q₁, q₂) := by rw [hmul]
  · simp only [hcond, ite_false]
    have hnot : ¬ (mP = false ∧ (mQ, xor pA p) = (0, false)) := by
      rintro ⟨rfl, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, hxor⟩
      have hp : pA = p := by cases pA <;> cases p <;> simp_all
      exact hcond ⟨rfl, rfl, hp⟩
    by_cases hmP : mP = false
    · have hne : (mQ, xor pA p) ≠ (0, false) := fun heq => hnot ⟨hmP, heq⟩
      simp [hmP, hne]
    · simp [hmP]

/-- Protocol 3 is a complete Rabin oblivious transfer protocol (`main.tex:402`). -/
theorem protocolReductionFromCKS_complete : IsROTComplete protocolReductionFromCKS := by
  have hinner_phi : ∀ (a y z p : Bool),
      (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
        star ((cksPhiKet a).ofLp (q₁, q₂)) * (cksPhase q₂ y z p * (cksPhiKet a).ofLp (q₁, q₂))) =
      if (if p = a then y else z) then 0 else 1 := by
    intro a y z p
    simp only [Fin.sum_univ_three, cksPhiKet, boolToQutrit, cksPhase]
    have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num
    have hhalf : (2⁻¹ : ℂ) + (2⁻¹ : ℂ) = 1 := by norm_num
    cases a <;> cases y <;> cases z <;> cases p <;>
      simp [hstar, hmul, hhalf, mul_neg, neg_mul]
  have hprob_branch : ∀ (oA : Option Bool) (y₀ : Bool),
      protocolReductionFromCKS.honestProb oA y₀ =
        (1 / 16) * ∑ a : Bool, ∑ z : Bool, ∑ p : Bool,
          match oA with
          | none => if a ≠ p then 1 else 0
          | some false => if a = p ∧ y₀ = false then 1 else 0
          | some true => if a = p ∧ y₀ = true then 1 else 0 := by
    intro oA y₀
    rw [TwoPartyProtocol.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb,
      jointPOVM_effect]
    have htr : ((cksMeasA.effect oA ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
          ((POVM.basis (ι := Bool × (Bool × Bool))).map Prod.fst).effect y₀)) *
        pureState protocolReductionFromCKS.finalState).trace =
        (16⁻¹ : ℂ) * ∑ a : Bool, ∑ z : Bool, ∑ p : Bool,
          match oA with
          | none => if a ≠ p then (1 : ℂ) else 0
          | some false => if a = p ∧ y₀ = false then 1 else 0
          | some true => if a = p ∧ y₀ = true then 1 else 0 := by
      have hflat1 : ∀ g : (((Bool × Fin 3) × (Fin 3 × Bool)) ×
            ((Fin 3 × Bool) × (Bool × (Bool × Bool)))) → ℂ,
          (∑ i, g i) =
          ∑ a₁ : Bool, ∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ pA₁ : Bool,
          ∑ mQ₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
            g (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), (y₁, z₁, p₁))) := fun g => by
        simp only [Fintype.sum_prod_type]
      have hcoll_mb : ∀ (a₁ : Bool) (q₁ q₂ : Fin 3) (pA₁ : Bool)
          (mQ₁ : Fin 3) (mP₁ y₁ z₁ p₁ : Bool),
          (∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3, ∑ pA₂ : Bool,
            ∑ mQ₂ : Fin 3, ∑ mP₂ : Bool, ∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
              (cksMeasA.effect oA ((a₁, q₁), (q₂, pA₁)) ((a₂, q₁'), (q₂', pA₂)) *
                ((if (mQ₁, mP₁) = (mQ₂, mP₂) then (1 : ℂ) else 0) *
                  (if (y₁, z₁, p₁) = (y₂, z₂, p₂) ∧ y₁ = y₀ then 1 else 0))) *
              ((if mQ₂ = 0 ∧ mP₂ = false ∧ pA₂ = p₂ then
                  (4⁻¹ : ℂ) * cksPhase q₂' y₂ z₂ p₂ * (cksPhiKet a₂).ofLp (q₁', q₂') else 0) *
                star (if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ then
                  (4⁻¹ : ℂ) * cksPhase q₂ y₁ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂) else 0))) =
          if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
            (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
              cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
          else 0 := by
        intro a₁ q₁ q₂ pA₁ mQ₁ mP₁ y₁ z₁ p₁
        by_cases hcond : mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀
        · rcases hcond with ⟨rfl, rfl, hp1, hy1⟩
          subst pA₁
          subst y₁
          simp only [and_self, ite_true, and_true]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂' _ => ?_
          have hpA2 : ∀ pA₂ : Bool,
              (∑ mQ₂ : Fin 3, ∑ mP₂ : Bool, ∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
                (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', pA₂)) *
                  ((if (0, false) = (mQ₂, mP₂) then (1 : ℂ) else 0) *
                    (if (y₀, z₁, p₁) = (y₂, z₂, p₂) then 1 else 0))) *
                ((if mQ₂ = 0 ∧ mP₂ = false ∧ pA₂ = p₂ then
                    (4⁻¹ : ℂ) * cksPhase q₂' y₂ z₂ p₂ * (cksPhiKet a₂).ofLp (q₁', q₂') else 0) *
                  star ((4⁻¹ : ℂ) * cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)))) =
              if pA₂ = p₁ then
                (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)))
              else 0 := by
            intro pA₂
            have hm : ∀ (mQ₂ : Fin 3) (mP₂ y₂ z₂ p₂ : Bool),
                (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', pA₂)) *
                  ((if (0, false) = (mQ₂, mP₂) then (1 : ℂ) else 0) *
                    (if (y₀, z₁, p₁) = (y₂, z₂, p₂) then 1 else 0))) *
                ((if mQ₂ = 0 ∧ mP₂ = false ∧ pA₂ = p₂ then
                    (4⁻¹ : ℂ) * cksPhase q₂' y₂ z₂ p₂ * (cksPhiKet a₂).ofLp (q₁', q₂') else 0) *
                  star ((4⁻¹ : ℂ) * cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
                if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁ ∧ p₂ = p₁ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)))
                  else 0
                else 0 := by
              intro mQ₂ mP₂ y₂ z₂ p₂
              by_cases hc : mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁ ∧ p₂ = p₁
              · rcases hc with ⟨rfl, rfl, rfl, rfl, rfl⟩
                by_cases hpA : pA₂ = p₂
                · subst hpA
                  simp only [and_self, ite_true, mul_one, star_mul, star_inv₀, star_ofNat]
                  ring
                · simp [hpA]
              · simp only [hc, ite_false]
                have hnot : ¬ ((0, false) = (mQ₂, mP₂) ∧ (y₀, z₁, p₁) = (y₂, z₂, p₂)) := by
                  rintro ⟨h1, h2⟩
                  rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
                  rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
                  rcases Prod.mk.inj h2b with ⟨h2c, h2d⟩
                  exact hc ⟨h1a.symm, h1b.symm, h2a.symm, h2c.symm, h2d.symm⟩
                by_cases h1 : (0, false) = (mQ₂, mP₂)
                · have h2 : (y₀, z₁, p₁) ≠ (y₂, z₂, p₂) := fun h2 => hnot ⟨h1, h2⟩
                  simp [h1, h2]
                · simp [h1]
            simp_rw [hm]
            have h1 : ∀ (mQ₂ : Fin 3) (mP₂ y₂ z₂ : Bool),
                (∑ p₂ : Bool, if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁ ∧ p₂ = p₁ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) else 0 else 0) =
                if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁,
                        q₂))) else 0 else 0 := by
              intro mQ₂ mP₂ y₂ z₂
              by_cases h : mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁
              · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
              · simp only [← and_assoc]
                have h' : ¬ ((((mQ₂ = 0 ∧ mP₂ = false) ∧ y₂ = y₀) ∧ z₂ = z₁)) := by
                  simpa only [and_assoc] using h
                simp only [h', false_and, ite_false, Finset.sum_const_zero]
            simp_rw [h1]
            have h2 : ∀ (mQ₂ : Fin 3) (mP₂ y₂ : Bool),
                (∑ z₂ : Bool, if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ ∧ z₂ = z₁ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) else 0 else 0) =
                if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁,
                        q₂))) else 0 else 0 := by
              intro mQ₂ mP₂ y₂
              by_cases h : mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀
              · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
              · simp only [← and_assoc]
                have h' : ¬ (((mQ₂ = 0 ∧ mP₂ = false) ∧ y₂ = y₀)) := by
                  simpa only [and_assoc] using h
                simp only [h', false_and, ite_false, Finset.sum_const_zero]
            simp_rw [h2]
            have h3 : ∀ (mQ₂ : Fin 3) (mP₂ : Bool),
                (∑ y₂ : Bool, if mQ₂ = 0 ∧ mP₂ = false ∧ y₂ = y₀ then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) else 0 else 0) =
                if mQ₂ = 0 ∧ mP₂ = false then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁,
                        q₂))) else 0 else 0 := by
              intro mQ₂ mP₂
              by_cases h : mQ₂ = 0 ∧ mP₂ = false
              · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
              · simp only [← and_assoc, h, false_and, ite_false, Finset.sum_const_zero]
            simp_rw [h3]
            have h4 : ∀ (mQ₂ : Fin 3),
                (∑ mP₂ : Bool, if mQ₂ = 0 ∧ mP₂ = false then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) else 0 else 0) =
                if mQ₂ = 0 then
                  if pA₂ = p₁ then
                    (16⁻¹ : ℂ) * (cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁,
                        q₂))) else 0 else 0 := by
              intro mQ₂
              by_cases h : mQ₂ = 0
              · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
              · simp only [h, false_and, ite_false, Finset.sum_const_zero]
            simp_rw [h4]
            simp [Finset.sum_ite_eq']
          rw [Finset.sum_congr rfl fun pA₂ _ => hpA2 pA₂]
          simp [Finset.sum_ite_eq']
        · simp only [hcond, ite_false]
          refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun q₁' _ =>
            Finset.sum_eq_zero fun q₂' _ => Finset.sum_eq_zero fun pA₂ _ =>
            Finset.sum_eq_zero fun mQ₂ _ => Finset.sum_eq_zero fun mP₂ _ =>
            Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun z₂ _ =>
            Finset.sum_eq_zero fun p₂ _ => ?_
          by_cases h1 : mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁
          · have hy : y₁ ≠ y₀ := fun hy => hcond ⟨h1.1, h1.2.1, h1.2.2, hy⟩
            simp [hy]
          · simp [h1]
      have houter : ∀ i : (((Bool × Fin 3) × (Fin 3 × Bool)) ×
            ((Fin 3 × Bool) × (Bool × (Bool × Bool)))),
          ((cksMeasA.effect oA ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
              ((POVM.basis (ι := Bool × (Bool × Bool))).map Prod.fst).effect y₀)) *
            pureState protocolReductionFromCKS.finalState).diag i =
          if i.2.1.1 = 0 ∧ i.2.1.2 = false ∧ i.1.2.2 = i.2.2.2.2 ∧ i.2.2.1 = y₀ then
            (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
              cksMeasA.effect oA ((i.1.1.1, i.1.1.2), (i.1.2.1, i.2.2.2.2))
                ((a₂, q₁'), (q₂', i.2.2.2.2)) *
                (cksPhase q₂' y₀ i.2.2.2.1 i.2.2.2.2 * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                star (cksPhase i.1.2.1 y₀ i.2.2.2.1 i.2.2.2.2 *
                  (cksPhiKet i.1.1.1).ofLp (i.1.1.2, i.1.2.1))
          else 0 := by
        rintro ⟨⟨⟨a₁, q₁⟩, ⟨q₂, pA₁⟩⟩, ⟨mQ₁, mP₁⟩, ⟨y₁, z₁, p₁⟩⟩
        simp only [Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
          pureState_apply, povm_basis_map_effect]
        rw [Finset.sum_congr rfl fun j _ => by
          rw [protocolReductionFromCKS_finalState_apply, protocolReductionFromCKS_finalState_apply]]
        rw [hflat1]
        exact hcoll_mb a₁ q₁ q₂ pA₁ mQ₁ mP₁ y₁ z₁ p₁
      rw [Matrix.trace]
      simp_rw [houter]
      rw [hflat1]
      have hdrop_outer :
          (∑ a₁ : Bool, ∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ pA₁ : Bool,
            ∑ mQ₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
              if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
                (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                    (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
              else 0) =
          (16⁻¹ : ℂ) * ∑ a₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
            ∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
              cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) := by
        have hstep1 : ∀ (a₁ : Bool) (q₁ q₂ : Fin 3),
            (∑ pA₁ : Bool, ∑ mQ₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
              if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
                (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                    (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
              else 0) =
            (16⁻¹ : ℂ) * ∑ z₁ : Bool, ∑ p₁ : Bool,
              ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) := by
          intro a₁ q₁ q₂
          have ha : ∀ pA₁ : Bool,
              (∑ mQ₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
                  (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                    cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                      (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                else 0) =
              ∑ z₁ : Bool,
                (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  cksMeasA.effect oA ((a₁, q₁), (q₂, pA₁)) ((a₂, q₁'), (q₂', pA₁)) *
                    (cksPhase q₂' y₀ z₁ pA₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                    star (cksPhase q₂ y₀ z₁ pA₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) := by
            intro pA₁
            have hm1 : ∀ mQ₁ : Fin 3,
                (∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                  if mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
                    (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                      cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                        (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                        star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                  else 0) =
                if mQ₁ = 0 then
                  ∑ z₁ : Bool,
                    (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                      cksMeasA.effect oA ((a₁, q₁), (q₂, pA₁)) ((a₂, q₁'), (q₂', pA₁)) *
                        (cksPhase q₂' y₀ z₁ pA₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                        star (cksPhase q₂ y₀ z₁ pA₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                else 0 := by
              intro mQ₁
              by_cases hmQ : mQ₁ = 0
              · subst hmQ
                simp only [true_and, ite_true]
                have hmP : ∀ mP₁ : Bool,
                    (∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                      if mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y₀ then
                        (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                          cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                            (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                            star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                      else 0) =
                    if mP₁ = false then
                      ∑ z₁ : Bool,
                        (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                          cksMeasA.effect oA ((a₁, q₁), (q₂, pA₁)) ((a₂, q₁'), (q₂', pA₁)) *
                            (cksPhase q₂' y₀ z₁ pA₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                            star (cksPhase q₂ y₀ z₁ pA₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                    else 0 := by
                  intro mP₁
                  cases mP₁
                  · simp only [true_and, ite_true]
                    have hy : ∀ y₁ : Bool,
                        (∑ z₁ : Bool, ∑ p₁ : Bool,
                          if pA₁ = p₁ ∧ y₁ = y₀ then
                            (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                              cksMeasA.effect oA ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                                (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                                star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                          else 0) =
                        if y₁ = y₀ then
                          ∑ z₁ : Bool,
                            (16⁻¹ : ℂ) * ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                              cksMeasA.effect oA ((a₁, q₁), (q₂, pA₁)) ((a₂, q₁'), (q₂', pA₁)) *
                                (cksPhase q₂' y₀ z₁ pA₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                                star (cksPhase q₂ y₀ z₁ pA₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                        else 0 := by
                      intro y₁
                      by_cases hy1 : y₁ = y₀
                      · subst hy1
                        simp only [and_true, ite_true]
                        refine Finset.sum_congr rfl fun z₁ _ => ?_
                        simp [Finset.sum_ite_eq]
                      · simp [hy1]
                    simp_rw [hy]
                    simp [Finset.sum_ite_eq']
                  · simp
                simp_rw [hmP]
                simp
              · simp [hmQ]
            simp_rw [hm1]
            simp [Finset.sum_ite_eq']
          simp_rw [ha]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun q₂ _ => hstep1 a₁ q₁ q₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        have hswap : ∀ f : Fin 3 → Fin 3 → Bool → Bool → ℂ,
            (∑ q₁ : Fin 3, ∑ q₂ : Fin 3, (16⁻¹ : ℂ) * ∑ z₁ : Bool, ∑ p₁ : Bool, f q₁ q₂ z₁ p₁) =
            (16⁻¹ : ℂ) * ∑ z₁ : Bool, ∑ p₁ : Bool, ∑ q₁ : Fin 3, ∑ q₂ : Fin 3, f q₁ q₂ z₁ p₁ := by
          intro f
          simp_rw [← Finset.mul_sum]
          congr 1
          trans (∑ q₁ : Fin 3, ∑ z₁ : Bool, ∑ p₁ : Bool, ∑ q₂ : Fin 3, f q₁ q₂ z₁ p₁)
          · refine Finset.sum_congr rfl fun q₁ _ => ?_
            trans (∑ z₁ : Bool, ∑ q₂ : Fin 3, ∑ p₁ : Bool, f q₁ q₂ z₁ p₁)
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
          · trans (∑ z₁ : Bool, ∑ q₁ : Fin 3, ∑ p₁ : Bool, ∑ q₂ : Fin 3, f q₁ q₂ z₁ p₁)
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
        exact hswap _
      rw [hdrop_outer]
      congr 1
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun z₁ _ =>
        Finset.sum_congr rfl fun p₁ _ => ?_
      have hnorm_phase :
          ∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
            (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
            star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) = 1 := by
        have h1 : ∀ q₁ q₂ : Fin 3,
            (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
            star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) =
            (cksPhiKet a₁).ofLp (q₁, q₂) * star ((cksPhiKet a₁).ofLp (q₁, q₂)) := by
          intro q₁ q₂
          rw [star_mul, cksPhase_star]
          calc cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂) *
                (star ((cksPhiKet a₁).ofLp (q₁, q₂)) * cksPhase q₂ y₀ z₁ p₁)
              = (cksPhase q₂ y₀ z₁ p₁ * cksPhase q₂ y₀ z₁ p₁) *
                  ((cksPhiKet a₁).ofLp (q₁, q₂) * star ((cksPhiKet a₁).ofLp (q₁, q₂))) := by ring
            _ = _ := by rw [cksPhase_mul_self, one_mul]
        simp_rw [h1]
        have h := congrArg (Complex.ofReal) (by rw [norm_cksPhiKet a₁]; norm_num :
          ‖cksPhiKet a₁‖ ^ 2 = 1)
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h
        push_cast at h
        convert h using 1
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Complex.star_def, Complex.mul_conj']
      cases oA with
      | none =>
        have hnone : ∀ (q₁ q₂ : Fin 3) (a₂ : Bool) (q₁' q₂' : Fin 3),
            cksMeasA.effect none ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
              (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
              star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) =
            if a₂ = a₁ ∧ q₁' = q₁ ∧ q₂' = q₂ then
              if a₁ ≠ p₁ then
                (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
              else 0
            else 0 := by
          intro q₁ q₂ a₂ q₁' q₂'
          simp only [cksMeasA, of_apply]
          by_cases h : a₂ = a₁ ∧ q₁' = q₁ ∧ q₂' = q₂
          · rcases h with ⟨rfl, rfl, rfl⟩
            by_cases hne : a₂ ≠ p₁ <;> simp [hne]
          · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₁)) := by
              intro heq
              apply h
              rcases Prod.mk.inj heq with ⟨ha, hb⟩
              exact ⟨(Prod.mk.inj ha).1.symm, (Prod.mk.inj ha).2.symm, (Prod.mk.inj hb).1.symm⟩
            simp [h, hne]
        simp_rw [hnone]
        have hcol : ∀ q₁ q₂ : Fin 3,
            (∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
              if a₂ = a₁ ∧ q₁' = q₁ ∧ q₂' = q₂ then
                if a₁ ≠ p₁ then
                  (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
                else 0
              else 0) =
            if a₁ ≠ p₁ then
              (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))
            else 0 := by
          intro q₁ q₂
          have hc1 : ∀ (a₂ : Bool) (q₁' : Fin 3),
              (∑ q₂' : Fin 3, if a₂ = a₁ ∧ q₁' = q₁ ∧ q₂' = q₂ then
                if a₁ ≠ p₁ then
                  (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 else 0) =
              if a₂ = a₁ ∧ q₁' = q₁ then
                if a₁ ≠ p₁ then
                  (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 else 0 := by
            intro a₂ q₁'
            by_cases h : a₂ = a₁ ∧ q₁' = q₁
            · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
            · simp only [← and_assoc, h, false_and, ite_false, Finset.sum_const_zero]
          simp_rw [hc1]
          have hc2 : ∀ a₂ : Bool,
              (∑ q₁' : Fin 3, if a₂ = a₁ ∧ q₁' = q₁ then
                if a₁ ≠ p₁ then
                  (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 else 0) =
              if a₂ = a₁ then
                if a₁ ≠ p₁ then
                  (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 else 0 := by
            intro a₂
            by_cases h : a₂ = a₁
            · simp only [h, true_and, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
            · simp only [h, false_and, ite_false, Finset.sum_const_zero]
          simp_rw [hc2]
          simp [Finset.sum_ite_eq']
        simp_rw [hcol]
        by_cases hne : a₁ ≠ p₁
        · simpa [hne] using hnorm_phase
        · simp [hne]
      | some b =>
        have hproj :
            (∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
              (if a₁ = a₂ ∧ a₁ = p₁ then
                pureState (cksPhiKet a₁) (q₁, q₂) (q₁', q₂') else 0) *
                (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
            if a₁ = p₁ ∧ y₀ = false then 1 else 0 := by
          by_cases hap : a₁ = p₁
          · subst hap
            simp only [and_true]
            have ha2 : ∀ (q₁ q₂ : Fin 3),
                (∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  (if a₁ = a₂ then
                    pureState (cksPhiKet a₁) (q₁, q₂) (q₁', q₂') else 0) *
                    (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                    star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
                ((cksPhiKet a₁).ofLp (q₁, q₂) *
                  star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) *
                (∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  star ((cksPhiKet a₁).ofLp (q₁', q₂')) *
                    (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁', q₂'))) := by
              intro q₁ q₂
              have hc : ∀ a₂ : Bool,
                  (∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                    (if a₁ = a₂ then
                      pureState (cksPhiKet a₁) (q₁, q₂) (q₁', q₂') else 0) *
                      (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                      star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
                  if a₂ = a₁ then
                    ((cksPhiKet a₁).ofLp (q₁, q₂) *
                      star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) *
                    (∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                      star ((cksPhiKet a₁).ofLp (q₁', q₂')) *
                        (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁', q₂')))
                  else 0 := by
                intro a₂
                by_cases h2 : a₂ = a₁
                · subst h2
                  simp only [ite_true, pureState_apply]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q₁' _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q₂' _ => by ring
                · have h2' : a₁ ≠ a₂ := Ne.symm h2
                  simp [h2, h2']
              rw [Finset.sum_congr rfl fun a₂ _ => hc a₂]
              simp [Finset.sum_ite_eq']
            rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ha2 q₁ q₂]
            simp_rw [← Finset.sum_mul]
            have hconj_sum :
                (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
                  (cksPhiKet a₁).ofLp (q₁, q₂) *
                    star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
                star (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
                  star ((cksPhiKet a₁).ofLp (q₁, q₂)) *
                    (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) := by
              rw [star_sum]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [star_sum]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              rw [star_mul, star_mul, star_mul, star_star]
              ring
            rw [hconj_sum, hinner_phi a₁ y₀ z₁ a₁]
            cases y₀ <;> simp
          · simp [hap]
        cases b
        · simpa only [cksMeasA, of_apply, true_and] using hproj
        · have hsub :
              (∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                cksMeasA.effect (some true) ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) =
              (if a₁ = p₁ then 1 else 0) -
              (∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                (if a₁ = a₂ ∧ a₁ = p₁ then
                  pureState (cksPhiKet a₁) (q₁, q₂) (q₁', q₂') else 0) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) := by
            have hterm : ∀ (q₁ q₂ : Fin 3) (a₂ : Bool) (q₁' q₂' : Fin 3),
                cksMeasA.effect (some true) ((a₁, q₁), (q₂, p₁)) ((a₂, q₁'), (q₂', p₁)) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) =
                (if a₁ = a₂ ∧ a₁ = p₁ ∧ (q₁, q₂) = (q₁', q₂') then
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0) -
                ((if a₁ = a₂ ∧ a₁ = p₁ then
                  pureState (cksPhiKet a₁) (q₁, q₂) (q₁', q₂') else 0) *
                  (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                  star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂))) := by
              intro q₁ q₂ a₂ q₁' q₂'
              simp only [cksMeasA, of_apply, Matrix.sub_apply, Matrix.one_apply]
              by_cases h1 : a₁ = a₂ ∧ a₁ = p₁
              · rcases h1 with ⟨rfl, rfl⟩
                by_cases hq : (q₁, q₂) = (q₁', q₂')
                · simp only [hq, and_self, ↓reduceIte]; ring
                · simp only [hq, and_self, and_false, ↓reduceIte]; ring
              · have h1' : ¬ (a₁ = a₂ ∧ True ∧ a₁ = p₁) := fun ⟨ha, _, hb⟩ => h1 ⟨ha, hb⟩
                have h2' : ¬ (a₁ = a₂ ∧ a₁ = p₁ ∧ (q₁, q₂) = (q₁', q₂')) :=
                  fun ⟨ha, hb, _⟩ => h1 ⟨ha, hb⟩
                simp only [eq_self, h1, h1', h2', ite_false, zero_mul, sub_zero]
            rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ =>
              Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun q₁' _ =>
              Finset.sum_congr rfl fun q₂' _ => hterm q₁ q₂ a₂ q₁' q₂']
            simp only [Finset.sum_sub_distrib]
            have hfirst :
                (∑ q₁ : Fin 3, ∑ q₂ : Fin 3, ∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                  if a₁ = a₂ ∧ a₁ = p₁ ∧ (q₁, q₂) = (q₁', q₂') then
                    (cksPhase q₂' y₀ z₁ p₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                    star (cksPhase q₂ y₀ z₁ p₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0) =
                if a₁ = p₁ then 1 else 0 := by
              by_cases hap : a₁ = p₁
              · subst hap
                simp only [ite_true, true_and]
                have hc : ∀ q₁ q₂ : Fin 3,
                    (∑ a₂ : Bool, ∑ q₁' : Fin 3, ∑ q₂' : Fin 3,
                      if a₁ = a₂ ∧ (q₁, q₂) = (q₁', q₂') then
                        (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                        star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0) =
                    (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) *
                      star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) := by
                  intro q₁ q₂
                  have hc1 : ∀ (a₂ : Bool) (q₁' : Fin 3),
                      (∑ q₂' : Fin 3, if a₁ = a₂ ∧ (q₁, q₂) = (q₁', q₂') then
                        (cksPhase q₂' y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂')) *
                        star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0) =
                      if a₁ = a₂ ∧ q₁ = q₁' then
                        (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂)) *
                        star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 := by
                    intro a₂ q₁'
                    by_cases h : a₁ = a₂ ∧ q₁ = q₁'
                    · rcases h with ⟨rfl, rfl⟩
                      simp [Finset.sum_ite_eq]
                    · have h' : ∀ q₂' : Fin 3, ¬ (a₁ = a₂ ∧ (q₁, q₂) = (q₁', q₂')) := by
                        rintro q₂' ⟨ha, hq⟩; exact h ⟨ha, (Prod.mk.inj hq).1⟩
                      simp only [h, h', ite_false, Finset.sum_const_zero]
                  simp_rw [hc1]
                  have hc2 : ∀ a₂ : Bool,
                      (∑ q₁' : Fin 3, if a₁ = a₂ ∧ q₁ = q₁' then
                        (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁', q₂)) *
                        star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0) =
                      if a₁ = a₂ then
                        (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₂).ofLp (q₁, q₂)) *
                        star (cksPhase q₂ y₀ z₁ a₁ * (cksPhiKet a₁).ofLp (q₁, q₂)) else 0 := by
                    intro a₂
                    by_cases h : a₁ = a₂
                    · simp only [h, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
                    · simp only [h, false_and, ite_false, Finset.sum_const_zero]
                  simp_rw [hc2]
                  simp [Finset.sum_ite_eq]
                rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => hc q₁ q₂]
                exact hnorm_phase
              · simp [hap]
            rw [hfirst]
          rw [hsub, hproj]
          by_cases hap : a₁ = p₁ <;> cases y₀ <;> simp [hap]
    rw [htr]
    clear htr
    simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, Complex.inv_im, zero_div, zero_mul, sub_zero, neg_zero]
    simp_rw [Complex.re_sum]
    have hre : ∀ (a p : Bool),
        (match oA with
          | none => if a ≠ p then (1 : ℂ) else 0
          | some false => if a = p ∧ y₀ = false then 1 else 0
          | some true => if a = p ∧ y₀ = true then 1 else 0).re =
        match oA with
          | none => if a ≠ p then (1 : ℝ) else 0
          | some false => if a = p ∧ y₀ = false then 1 else 0
          | some true => if a = p ∧ y₀ = true then 1 else 0 := by
      intro a p
      cases oA with
      | none => split_ifs <;> simp
      | some b => cases b <;> split_ifs <;> simp
    simp_rw [hre]
    ring
  constructor
  · intro y
    rw [hprob_branch (some y) y]
    cases y <;> simp <;> norm_num
  · intro y
    rw [hprob_branch none y]
    simp
    norm_num

/-- Exact identity `cos²(π/8) = (2 + √2)/4` (`main.tex:776`). -/
theorem cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h2 := Real.cos_two_mul (Real.pi / 8)
  have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_div_four] at h2
  linarith

/-- Elementary 2-outcome PSD discrimination inequality avoiding matrix square roots:
for any PSD matrices `E₀, E₁` with `E₀ + E₁ = 1`, any `t > 0`, and any vectors `u, v`,
`2 * Re ⟨v, (E₀ - E₁) u⟩ ≤ t^2 * ‖u‖^2 + t⁻¹^2 * ‖v‖^2`. -/
theorem two_re_inner_povm_diff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E₀ E₁ : Matrix ι ι ℂ} (h0 : E₀.PosSemidef) (h1 : E₁.PosSemidef) (hsum : E₀ + E₁ = 1)
    (u v : EuclideanSpace ℂ ι) {t : ℝ} (ht : 0 < t) :
    2 * (star v.ofLp ⬝ᵥ ((E₀ - E₁) *ᵥ u.ofLp)).re ≤
      t ^ 2 * ‖u‖ ^ 2 + t⁻¹ ^ 2 * ‖v‖ ^ 2 := by
  let x : ι → ℂ := fun i => (t : ℂ) * u.ofLp i - ((t⁻¹ : ℝ) : ℂ) * v.ofLp i
  let y : ι → ℂ := fun i => (t : ℂ) * u.ofLp i + ((t⁻¹ : ℝ) : ℂ) * v.ofLp i
  have hx : 0 ≤ (star x ⬝ᵥ (E₀ *ᵥ x)).re := by
    have hnn := h0.dotProduct_mulVec_nonneg x
    rw [Complex.nonneg_iff] at hnn
    exact hnn.1
  have hy : 0 ≤ (star y ⬝ᵥ (E₁ *ᵥ y)).re := by
    have hnn := h1.dotProduct_mulVec_nonneg y
    rw [Complex.nonneg_iff] at hnn
    exact hnn.1
  have hherm : ∀ (E : Matrix ι ι ℂ) (hE : E.PosSemidef),
      star u.ofLp ⬝ᵥ (E *ᵥ v.ofLp) = star (star v.ofLp ⬝ᵥ (E *ᵥ u.ofLp)) := by
    intro E hE
    simp only [dotProduct, mulVec, star_sum, star_mul, Finset.mul_sum, Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : star (E i j) = E j i := by
      have hh := congrFun (congrFun hE.isHermitian j) i
      simpa only [conjTranspose_apply] using hh
    rw [hsym]
    ring
  have hquad : ∀ (E : Matrix ι ι ℂ) (hE : E.PosSemidef) (s : ℝ),
      (star (fun i => (t : ℂ) * u.ofLp i + (s : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i) ⬝ᵥ
        (E *ᵥ (fun i => (t : ℂ) * u.ofLp i + (s : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i))).re =
      t ^ 2 * (star u.ofLp ⬝ᵥ (E *ᵥ u.ofLp)).re +
      s ^ 2 * t⁻¹ ^ 2 * (star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp)).re +
      2 * s * (star v.ofLp ⬝ᵥ (E *ᵥ u.ofLp)).re := by
    intro E hE s
    have hlin :
        star (fun i => (t : ℂ) * u.ofLp i + (s : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i) ⬝ᵥ
          (E *ᵥ (fun i => (t : ℂ) * u.ofLp i + (s : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i)) =
        ((t ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ (E *ᵥ u.ofLp)) +
        ((s ^ 2 * t⁻¹ ^ 2 : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ (E *ᵥ v.ofLp)) +
        (s : ℂ) * (star v.ofLp ⬝ᵥ (E *ᵥ u.ofLp) + star (star v.ofLp ⬝ᵥ (E *ᵥ u.ofLp))) := by
      rw [← hherm E hE]
      simp only [dotProduct, mulVec, Pi.star_apply, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      rw [mul_add (s : ℂ), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (t : ℂ) * (t⁻¹ : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt ht),
          Complex.ofReal_one]
      push_cast
      linear_combination
        (s : ℂ) * E i j * (starRingEnd ℂ) (u.ofLp i) * v.ofLp j * h1 +
        (s : ℂ) * E i j * (starRingEnd ℂ) (v.ofLp i) * u.ofLp j * h1
    rw [hlin]
    have hadd_star : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z => by
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hadd_star]
    ring
  have hx' := hquad E₀ h0 (-1)
  have hy' := hquad E₁ h1 1
  have hxeq : (fun i => (t : ℂ) * u.ofLp i + ((-1 : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i) = x := by
    funext i; simp only [x]; push_cast; ring
  have hyeq : (fun i => (t : ℂ) * u.ofLp i + ((1 : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * v.ofLp i) = y := by
    funext i; simp only [y]; push_cast; ring
  rw [hxeq] at hx'
  rw [hyeq] at hy'
  have hsum_quad : ∀ w : EuclideanSpace ℂ ι,
      (star w.ofLp ⬝ᵥ (E₀ *ᵥ w.ofLp)).re + (star w.ofLp ⬝ᵥ (E₁ *ᵥ w.ofLp)).re = ‖w‖ ^ 2 := by
    intro w
    rw [← Complex.add_re, ← dotProduct_add, ← add_mulVec, hsum, one_mulVec,
      EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiff : (star v.ofLp ⬝ᵥ ((E₀ - E₁) *ᵥ u.ofLp)).re =
      (star v.ofLp ⬝ᵥ (E₀ *ᵥ u.ofLp)).re - (star v.ofLp ⬝ᵥ (E₁ *ᵥ u.ofLp)).re := by
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hdiff]
  have hu_sum := hsum_quad u
  have hv_sum := hsum_quad v
  nlinarith


end Protocol3

end Papers.arxiv_2507_04015
