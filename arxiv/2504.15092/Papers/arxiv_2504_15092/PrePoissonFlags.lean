module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianwen Zhu, Guilai Liu, Qinxiu Sun,
   "Extending structures for pre-Poisson algebras and pre-Poisson bialgebras", arXiv:2504.15092
   (v1), https://arxiv.org/abs/2504.15092, DOI: https://doi.org/10.1080/00927872.2025.2557367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15092.FlagDatums
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pre-Poisson Flag Extending Structures and Codimension-1 Classification

This module formalizes the pre-Poisson half of Section 3.3 (Definition 3.14, Proposition
`\label{82}`, and Theorem 3.16) of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, together with concrete counterexamples to the characteristic-2 division and `ε = 0`
statement discrepancies.

## Main declarations

- `CharFreePrePoissonFlagDatum`, `PrePoissonFlagDatum`, `charFreeFlagDatumEquivOfTwoNeZero`:
  characteristic-free and characteristic-`≠ 2` pre-Poisson flag datums (Definition 3.14).
- `prePoissonExtendingStructEquivCharFreeFlagDatum`, `prePoissonExtendingStructEquivFlagDatum`:
  Proposition `\label{82}`.
- `IsEquivCharFreeFlagDatum`, `IsEquivPrePoissonFlagDatum`, `charFreeFlagDatumSetoid`,
  `prePoissonFlagDatumSetoid`, `h2pEquivCharFreeFlagDatumQuot`, `extdEquivCharFreeFlagDatumQuot`,
  `extdEquivFlagDatumQuot`: Theorem 3.16.
- `counterexample_flag_char_two`, `counterexample_flag_equiv_zero_eps`: counterexamples to
  dividing Eq. `\label{74}` by `2` in characteristic `2` and omitting `ε ≠ 0` in Theorem 3.16.

## Source correspondence

- `zls.tex`, Section 3.3 (lines 1211–1322):
  - Definition 3.14 & Proposition `\label{82}` (lines 1211–1285): `CharFreePrePoissonFlagDatum`,
    `PrePoissonFlagDatum`, `prePoissonExtendingStructEquivCharFreeFlagDatum`,
    `prePoissonExtendingStructEquivFlagDatum`.
  - Theorem 3.16 (lines 1286–1322): `IsEquivCharFreeFlagDatum`, `IsEquivPrePoissonFlagDatum`,
    `h2pEquivCharFreeFlagDatumQuot`, `extdEquivCharFreeFlagDatumQuot`, `extdEquivFlagDatumQuot`.

## Formalization notes

- In Definition 3.14 (`zls.tex`, line 1235), `\omega(\tau(a))` is ill-typed (`\tau(a) \in k` whereas
  `\omega : A \to k`) and is a typo for `\omega(T(a))` (from Eq. `\label{a58}`). Moreover, lines
  1232, 1240, and 1241 divide Eqs. `\label{a65}`, `\label{a63}`, and `\label{a64}` by `2`, requiring
  `(2 : k) ≠ 0`; `CharFreePrePoissonFlagDatum` gives the exact bijection over every field `k`,
  `PrePoissonFlagDatum` gives the simplified form when `(2 : k) ≠ 0`, and
  `counterexample_flag_char_two` exhibits a counterexample over `ZMod 2`.
- In Theorem 3.16 (`zls.tex`, line 1294), `(δ, ε) ∈ A × k` omits `ε ≠ 0` (needed for `η(x) = ε x` to
  be bijective in Lemma `\label{63}` and used implicitly when dividing Eqs. `\label{90}`,
  `\label{93}`, `\label{95}`, `\label{98}` by `ε`); see `counterexample_flag_equiv_zero_eps`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap Submodule

section PrePoissonFlags

variable {k A V E : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]

/-- Characteristic-free flag datum of a pre-Poisson algebra `(A, *_1, ∘_1)` (Definition 3.14,
`zls.tex`, lines 1211–1244, with `\omega(T(a))` repairing `\omega(\tau(a))` on line 1235 and
keeping factor `2` before dividing on lines 1232, 1240, 1241). -/
structure CharFreePrePoissonFlagDatum (P_A : PrePoissonAlgebra k A) where
  /-- Underlying Zinbiel flag datum `(a₁, k₁, τ, ω, P, Q)`. -/
  zinbielFlag : ZinbielFlagDatum P_A.zinbiel
  /-- Underlying pre-Lie flag datum `(a₂, k₂, p, q, S, T)`. -/
  preLieFlag : PreLieFlagDatum P_A.preLie
  /-- Compatibility `τ(a ∘_1 b) = τ(b ∘_1 a)`. -/
  tau_comm : ∀ a b : A, zinbielFlag.τ (P_A.preLie a b) = zinbielFlag.τ (P_A.preLie b a)
  /-- Compatibility `ω(b) q(a) = ω(a ∘_1 b)`. -/
  omega_q : ∀ a b : A, zinbielFlag.ω b * preLieFlag.q a = zinbielFlag.ω (P_A.preLie a b)
  /-- Compatibility `ω(b)(q(a) - p(a)) = q(a *_1 b) - τ(a) q(b)`. -/
  omega_q_sub_p : ∀ a b : A, zinbielFlag.ω b * (preLieFlag.q a - preLieFlag.p a) =
    preLieFlag.q (P_A.mul a b) - zinbielFlag.τ a * preLieFlag.q b
  /-- Compatibility `(q(a) - p(a)) k₁ + τ(S(a) - T(a)) = ω(T(a))`. -/
  q_sub_p_k1_eq_omega_T : ∀ a : A,
    (preLieFlag.q a - preLieFlag.p a) * zinbielFlag.k₁ +
      zinbielFlag.τ (preLieFlag.S a - preLieFlag.T a) = zinbielFlag.ω (preLieFlag.T a)
  /-- Compatibility `ω(T(a)) = q(Q(a))`. -/
  omega_T_eq_q_Q : ∀ a : A,
    zinbielFlag.ω (preLieFlag.T a) = preLieFlag.q (zinbielFlag.Q a)
  /-- Compatibility `ω(a) k₂ + q(P(a)) - q(a) k₁ = 0`. -/
  omega_k2_add_q_P : ∀ a : A,
    zinbielFlag.ω a * preLieFlag.k₂ + preLieFlag.q (zinbielFlag.P a) -
      preLieFlag.q a * zinbielFlag.k₁ = 0
  /-- Compatibility `Q(a ∘_1 b - b ∘_1 a) = a ∘_1 Q(b) + τ(b) T(a) - b *_1 T(a) - p(a) Q(b)`. -/
  Q_bracket : ∀ a b : A, zinbielFlag.Q (P_A.preLie a b - P_A.preLie b a) =
    P_A.preLie a (zinbielFlag.Q b) + zinbielFlag.τ b • preLieFlag.T a -
      P_A.mul b (preLieFlag.T a) - preLieFlag.p a • zinbielFlag.Q b
  /-- Compatibility `(T(a) - S(a)) *_1 b + (p(a) - q(a)) P(b) =
  a ∘_1 P(b) + ω(b) T(a) - P(a ∘_1 b)`. -/
  T_sub_S_mul : ∀ a b : A,
    P_A.mul (preLieFlag.T a - preLieFlag.S a) b +
      (preLieFlag.p a - preLieFlag.q a) • zinbielFlag.P b =
      P_A.preLie a (zinbielFlag.P b) + zinbielFlag.ω b • preLieFlag.T a -
        zinbielFlag.P (P_A.preLie a b)
  /-- Compatibility `(S(a) - T(a)) *_1 b + (q(a) - p(a)) P(b) =
  S(a *_1 b) - a *_1 S(b) - q(b) Q(a)`. -/
  S_sub_T_mul : ∀ a b : A,
    P_A.mul (preLieFlag.S a - preLieFlag.T a) b +
      (preLieFlag.q a - preLieFlag.p a) • zinbielFlag.P b =
      preLieFlag.S (P_A.mul a b) - P_A.mul a (preLieFlag.S b) -
        preLieFlag.q b • zinbielFlag.Q a
  /-- Compatibility `Q(T(a) - S(a)) + (2 p(a) - q(a)) a₁ = a ∘_1 a₁ + k₁ T(a) - P(T(a))`. -/
  Q_T_sub_S : ∀ a : A,
    zinbielFlag.Q (preLieFlag.T a - preLieFlag.S a) +
      (2 * preLieFlag.p a - preLieFlag.q a) • zinbielFlag.a₁ =
      P_A.preLie a zinbielFlag.a₁ + zinbielFlag.k₁ • preLieFlag.T a -
        zinbielFlag.P (preLieFlag.T a)
  /-- Compatibility `Q(S(a) - T(a)) + (q(a) - p(a)) a₁ =
  S(Q(a)) + τ(a) a₂ - a *_1 a₂ - k₂ Q(a)`. -/
  Q_S_sub_T : ∀ a : A,
    zinbielFlag.Q (preLieFlag.S a - preLieFlag.T a) +
      (preLieFlag.q a - preLieFlag.p a) • zinbielFlag.a₁ =
      preLieFlag.S (zinbielFlag.Q a) + zinbielFlag.τ a • preLieFlag.a₂ -
        P_A.mul a preLieFlag.a₂ - preLieFlag.k₂ • zinbielFlag.Q a
  /-- Compatibility `S(P(a)) - P(S(a)) + ω(a) a₂ - q(a) a₁ = 0`. -/
  S_P_comm : ∀ a : A,
    preLieFlag.S (zinbielFlag.P a) - zinbielFlag.P (preLieFlag.S a) +
      zinbielFlag.ω a • preLieFlag.a₂ - preLieFlag.q a • zinbielFlag.a₁ = 0
  /-- Compatibility `S(a₁) + k₁ a₂ - P(a₂) - k₂ a₁ = 0`. -/
  S_a1_sub_P_a2 :
    preLieFlag.S zinbielFlag.a₁ + zinbielFlag.k₁ • preLieFlag.a₂ -
      zinbielFlag.P preLieFlag.a₂ - preLieFlag.k₂ • zinbielFlag.a₁ = 0
  /-- Compatibility `q(a₁) = ω(a₂)`. -/
  q_a1_eq_omega_a2 : preLieFlag.q zinbielFlag.a₁ = zinbielFlag.ω preLieFlag.a₂
  /-- Characteristic-free Eq. `\label{a65}`: `2 p(a₁) = 2 ω(a₂)`. -/
  two_p_a1_eq_two_omega_a2 : 2 * preLieFlag.p zinbielFlag.a₁ = 2 * zinbielFlag.ω preLieFlag.a₂
  /-- Compatibility `p(a *_1 b + b *_1 a) = τ(a) p(b) + τ(b) p(a)`. -/
  p_star : ∀ a b : A, preLieFlag.p (P_A.mul a b + P_A.mul b a) =
    zinbielFlag.τ a * preLieFlag.p b + zinbielFlag.τ b * preLieFlag.p a
  /-- Compatibility `q(b)(τ(a) + ω(a)) = τ(a) q(b) + ω(a ∘_1 b)`. -/
  q_tau_add_omega : ∀ a b : A, preLieFlag.q b * (zinbielFlag.τ a + zinbielFlag.ω a) =
    zinbielFlag.τ a * preLieFlag.q b + zinbielFlag.ω (P_A.preLie a b)
  /-- Repaired line 1235 (`\label{a58}`): `k₂ ω(a) + p(P(a) + Q(a)) = k₁ p(a) + ω(T(a))`. -/
  k2_omega_add_p_P_Q : ∀ a : A,
    preLieFlag.k₂ * zinbielFlag.ω a + preLieFlag.p (zinbielFlag.P a + zinbielFlag.Q a) =
      zinbielFlag.k₁ * preLieFlag.p a + zinbielFlag.ω (preLieFlag.T a)
  /-- Compatibility `ω(S(a)) = 0`. -/
  omega_S : ∀ a : A, zinbielFlag.ω (preLieFlag.S a) = 0
  /-- Compatibility `T(a *_1 b + b *_1 a) = a *_1 T(b) + b *_1 T(a) + p(b) Q(a) + p(a) Q(b)`. -/
  T_star : ∀ a b : A, preLieFlag.T (P_A.mul a b + P_A.mul b a) =
    P_A.mul a (preLieFlag.T b) + P_A.mul b (preLieFlag.T a) +
      preLieFlag.p b • zinbielFlag.Q a + preLieFlag.p a • zinbielFlag.Q b
  /-- Compatibility `(Q(a) + P(a)) ∘_1 b + (τ(a) + ω(a)) S(b) =
  a *_1 S(b) + P(a ∘_1 b) + q(b) Q(a)`. -/
  Q_add_P_preLie : ∀ a b : A,
    P_A.preLie (zinbielFlag.Q a + zinbielFlag.P a) b +
      (zinbielFlag.τ a + zinbielFlag.ω a) • preLieFlag.S b =
      P_A.mul a (preLieFlag.S b) + zinbielFlag.P (P_A.preLie a b) +
        preLieFlag.q b • zinbielFlag.Q a
  /-- Compatibility `T(Q(a) + P(a)) + (τ(a) + ω(a)) a₂ =
  a *_1 a₂ + k₂ Q(a) + P(T(a)) + p(a) a₁`. -/
  T_Q_add_P : ∀ a : A,
    preLieFlag.T (zinbielFlag.Q a + zinbielFlag.P a) +
      (zinbielFlag.τ a + zinbielFlag.ω a) • preLieFlag.a₂ =
      P_A.mul a preLieFlag.a₂ + preLieFlag.k₂ • zinbielFlag.Q a +
        zinbielFlag.P (preLieFlag.T a) + preLieFlag.p a • zinbielFlag.a₁
  /-- Characteristic-free Eq. `\label{a63}`: `2 (a₁ ∘_1 a + k₁ S(a)) = 2 (P(S(a)) + q(a) a₁)`. -/
  two_a1_preLie : ∀ a : A,
    (2 : k) • (P_A.preLie zinbielFlag.a₁ a + zinbielFlag.k₁ • preLieFlag.S a) =
      (2 : k) • (zinbielFlag.P (preLieFlag.S a) + preLieFlag.q a • zinbielFlag.a₁)
  /-- Characteristic-free Eq. `\label{a64}`: `2 (T(a₁) + k₁ a₂) = 2 (P(a₂) + k₂ a₁)`. -/
  two_T_a1 :
    (2 : k) • (preLieFlag.T zinbielFlag.a₁ + zinbielFlag.k₁ • preLieFlag.a₂) =
      (2 : k) • (zinbielFlag.P preLieFlag.a₂ + preLieFlag.k₂ • zinbielFlag.a₁)

@[ext] theorem CharFreePrePoissonFlagDatum.ext {P_A : PrePoissonAlgebra k A}
    {F₁ F₂ : CharFreePrePoissonFlagDatum P_A}
    (hz : F₁.zinbielFlag = F₂.zinbielFlag) (hp : F₁.preLieFlag = F₂.preLieFlag) : F₁ = F₂ := by
  rcases F₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases F₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  subst hz; subst hp; rfl

/-- Simplified pre-Poisson flag datum of Definition 3.14 (`zls.tex`, lines 1211–1244, with
`\omega(T(a))` on line 1235 and lines 1232, 1240, 1241 divided by `2`). -/
structure PrePoissonFlagDatum (P_A : PrePoissonAlgebra k A) extends
    CharFreePrePoissonFlagDatum P_A where
  /-- Divided line 1232: `p(a₁) = ω(a₂)`. -/
  p_a1_eq_omega_a2 : preLieFlag.p zinbielFlag.a₁ = zinbielFlag.ω preLieFlag.a₂
  /-- Divided line 1240: `a₁ ∘_1 a + k₁ S(a) = P(S(a)) + q(a) a₁`. -/
  a1_preLie : ∀ a : A, P_A.preLie zinbielFlag.a₁ a + zinbielFlag.k₁ • preLieFlag.S a =
    zinbielFlag.P (preLieFlag.S a) + preLieFlag.q a • zinbielFlag.a₁
  /-- Divided line 1241 (`\label{74}`): `T(a₁) + k₁ a₂ = P(a₂) + k₂ a₁`. -/
  T_a1 : preLieFlag.T zinbielFlag.a₁ + zinbielFlag.k₁ • preLieFlag.a₂ =
    zinbielFlag.P preLieFlag.a₂ + preLieFlag.k₂ • zinbielFlag.a₁

@[ext] theorem PrePoissonFlagDatum.ext {P_A : PrePoissonAlgebra k A}
    {F₁ F₂ : PrePoissonFlagDatum P_A} (h : F₁.toCharFreePrePoissonFlagDatum =
      F₂.toCharFreePrePoissonFlagDatum) : F₁ = F₂ := by
  rcases F₁ with ⟨_, _, _, _⟩
  rcases F₂ with ⟨_, _, _, _⟩
  subst h; rfl

/-- When `(2 : k) ≠ 0`, `CharFreePrePoissonFlagDatum P_A` and `PrePoissonFlagDatum P_A` are in
canonical bijection. -/
def charFreeFlagDatumEquivOfTwoNeZero {P_A : PrePoissonAlgebra k A} (h2 : (2 : k) ≠ 0) :
    CharFreePrePoissonFlagDatum P_A ≃ PrePoissonFlagDatum P_A where
  toFun F :=
    { toCharFreePrePoissonFlagDatum := F
      p_a1_eq_omega_a2 := mul_left_cancel₀ h2 F.two_p_a1_eq_two_omega_a2
      a1_preLie := fun a ↦ smul_right_injective A h2 (F.two_a1_preLie a)
      T_a1 := smul_right_injective A h2 F.two_T_a1 }
  invFun G := G.toCharFreePrePoissonFlagDatum
  left_inv _ := rfl
  right_inv _ := PrePoissonFlagDatum.ext rfl

/-- Pre-Poisson extending datum associated to a `CharFreePrePoissonFlagDatum` and basis `bV`. -/
noncomputable def CharFreePrePoissonFlagDatum.toExtendingDatum {P_A : PrePoissonAlgebra k A}
    (bV : Module.Basis Unit k V) (F : CharFreePrePoissonFlagDatum P_A) :
    PrePoissonExtendingDatum k A V where
  l₁ := endOnUnitBasis bV F.zinbielFlag.τ
  r₁ := endOnUnitBasis bV F.zinbielFlag.ω
  l₂ := actFromUnitBasis bV F.zinbielFlag.P
  r₂ := actFromUnitBasis bV F.zinbielFlag.Q
  f := bilinFromUnitBasis bV F.zinbielFlag.a₁
  mul₂ := bilinFromUnitBasis bV (F.zinbielFlag.k₁ • bV ())
  ρ₁ := endOnUnitBasis bV F.preLieFlag.p
  μ₁ := endOnUnitBasis bV F.preLieFlag.q
  ρ₂ := actFromUnitBasis bV F.preLieFlag.S
  μ₂ := actFromUnitBasis bV F.preLieFlag.T
  g := bilinFromUnitBasis bV F.preLieFlag.a₂
  preLie₂ := bilinFromUnitBasis bV (F.preLieFlag.k₂ • bV ())

theorem CharFreePrePoissonFlagDatum.isExtendingStruct {P_A : PrePoissonAlgebra k A}
    (bV : Module.Basis Unit k V) (F : CharFreePrePoissonFlagDatum P_A) :
    IsPrePoissonExtendingStruct P_A (F.toExtendingDatum bV) := by
  rw [isPrePoissonExtendingStruct_iff]
  have hz : (F.toExtendingDatum bV).toZinbiel = F.zinbielFlag.toExtendingDatum bV := rfl
  have hpl : (F.toExtendingDatum bV).toPreLie = F.preLieFlag.toExtendingDatum bV := rfl
  have hω : ∀ a : A, F.zinbielFlag.ω a = 0 :=
    fun a ↦ LinearMap.congr_fun F.zinbielFlag.omega_eq_zero a
  have hbx : ∀ x : V, unitCoord bV x • bV () = x := basis_unit_repr_smul bV
  refine ⟨hz ▸ isZinbielExtendingStruct_iff.mp (F.zinbielFlag.isExtendingStruct bV),
    hpl ▸ (isPreLieExtendingStruct_iff P_A.preLie_leftSymm).mp
      (F.preLieFlag.isExtendingStruct P_A.preLie_leftSymm bV),
    ⟨fun a b x ↦ ?_, fun a b x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_,
     fun a x y ↦ ?_, fun a b x ↦ ?_, fun a b x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_,
     fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    ⟨fun a b x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun a b x ↦ ?_,
     fun a b x ↦ ?_, fun a x y ↦ ?_, fun a x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
  · rw [← hbx x]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, LinearMap.sub_apply,
      endOnUnitBasis_apply, map_sub, smul_smul, ← sub_smul]
    congr 1; linear_combination (unitCoord bV x) * F.tau_comm a b
  · simp [CharFreePrePoissonFlagDatum.toExtendingDatum, hω]
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, hω, zero_mul,
      zero_smul, smul_smul, ← sub_smul]
    have he := F.omega_q_sub_p a b; rw [hω b, zero_mul] at he
    rw [← he, zero_smul]
  · rw [← hbx x, ← hbx y]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [hω, map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one,
      smul_smul, ← add_smul, ← sub_smul]
    congr 1
    have he := F.q_sub_p_k1_eq_omega_T a
    rw [hω (F.preLieFlag.T a), map_sub] at he
    linear_combination -(unitCoord bV x) * (unitCoord bV y) * he
  · rw [← hbx x, ← hbx y]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul,
      ← sub_smul]
    congr 1
    have he := (F.q_sub_p_k1_eq_omega_T a).trans (F.omega_T_eq_q_Q a)
    rw [map_sub] at he
    linear_combination (unitCoord bV x) * (unitCoord bV y) * he
  · rw [← hbx x, ← hbx y]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [hω, map_zero, zero_mul, mul_zero, zero_smul, zero_add, sub_zero, map_smul,
      unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← sub_smul]
    have he := F.omega_k2_add_q_P a
    rw [hω a, zero_mul, zero_add] at he
    have h0 : (unitCoord bV y) * F.preLieFlag.q (F.zinbielFlag.P a) * (unitCoord bV x) -
        (unitCoord bV y) * (F.preLieFlag.q a * (unitCoord bV x)) * F.zinbielFlag.k₁ = 0 := by
      linear_combination (unitCoord bV x) * (unitCoord bV y) * he
    rw [h0, zero_smul]
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply]
    simp only [map_smul, smul_eq_mul]
    rw [F.Q_bracket a b]
    simp only [smul_sub, smul_add, smul_smul, mul_comm (unitCoord bV x)]
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply]
    simp only [map_sub, map_smul, smul_eq_mul]
    have he := congrArg ((unitCoord bV x) • ·) (F.T_sub_S_mul a b)
    simp only [map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_add, smul_smul,
      sub_smul] at he ⊢
    have h1 : (unitCoord bV x) * F.preLieFlag.p a = F.preLieFlag.p a * (unitCoord bV x) :=
      mul_comm _ _
    have h2 : (unitCoord bV x) * F.preLieFlag.q a = F.preLieFlag.q a * (unitCoord bV x) :=
      mul_comm _ _
    have h3 : (unitCoord bV x) * F.zinbielFlag.ω b = F.zinbielFlag.ω b * (unitCoord bV x) :=
      mul_comm _ _
    rw [← h1, ← h2, ← h3]
    exact he
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply]
    simp only [map_sub, map_smul, smul_eq_mul]
    have he := congrArg ((unitCoord bV x) • ·) (F.S_sub_T_mul a b)
    simp only [map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_add, smul_smul,
      sub_smul] at he ⊢
    have h1 : (unitCoord bV x) * F.preLieFlag.q a = F.preLieFlag.q a * (unitCoord bV x) :=
      mul_comm _ _
    have h2 : (unitCoord bV x) * F.preLieFlag.p a = F.preLieFlag.p a * (unitCoord bV x) :=
      mul_comm _ _
    have h3 : (unitCoord bV x) * F.preLieFlag.q b = F.preLieFlag.q b * (unitCoord bV x) :=
      mul_comm _ _
    rw [← h1, ← h2, ← h3]
    exact he
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_sub, smul_smul]
    have he := congrArg (((unitCoord bV x) * (unitCoord bV y)) • ·) (F.Q_T_sub_S a)
    simp only [map_sub, smul_add, smul_sub, smul_smul, sub_smul, two_mul, add_smul] at he
    have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    have h2 : (F.preLieFlag.p a * (unitCoord bV x) - F.preLieFlag.q a * (unitCoord bV x)) *
        (unitCoord bV y) = (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.p a -
          (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.q a := by ring
    have h3 : (unitCoord bV x) * (F.preLieFlag.p a * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.p a := by ring
    rw [h1, h2, h3, sub_smul]
    rw [← sub_eq_zero] at he ⊢
    convert he using 1; abel
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_sub, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_sub, smul_smul]
    have he := congrArg (((unitCoord bV x) * (unitCoord bV y)) • ·) (F.Q_S_sub_T a)
    simp only [map_sub, smul_add, smul_sub, smul_smul, sub_smul] at he
    have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    have h2 : (F.preLieFlag.q a * (unitCoord bV x) - F.preLieFlag.p a * (unitCoord bV x)) *
        (unitCoord bV y) = (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.q a -
          (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.p a := by ring
    have h3 : (unitCoord bV x) * (F.zinbielFlag.τ a * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * F.zinbielFlag.τ a := by ring
    rw [h1, h2, h3, sub_smul]
    exact he
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    have h1 : (unitCoord bV x) * (unitCoord bV y) = (unitCoord bV y) * (unitCoord bV x) :=
      mul_comm _ _
    rw [h1]
    simp only [sub_self, map_zero, LinearMap.zero_apply, zero_smul, zero_add, map_smul,
      smul_eq_mul, smul_smul]
    have h2 : (unitCoord bV x) * (F.zinbielFlag.ω a * (unitCoord bV y)) =
        (unitCoord bV y) * (unitCoord bV x) * F.zinbielFlag.ω a := by ring
    have h3 : (unitCoord bV y) * (F.preLieFlag.q a * (unitCoord bV x)) =
        (unitCoord bV y) * (unitCoord bV x) * F.preLieFlag.q a := by ring
    rw [h1, h2, h3]
    have he := congrArg (((unitCoord bV y) * (unitCoord bV x)) • ·) (F.S_P_comm a)
    simp only [smul_sub, smul_add, smul_smul, smul_zero] at he
    rw [← he]; abel
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    have h1 : (unitCoord bV x) * (unitCoord bV y) = (unitCoord bV y) * (unitCoord bV x) :=
      mul_comm _ _
    rw [h1]
    simp only [sub_self, map_zero, zero_mul, smul_zero, zero_smul, zero_add, map_smul,
      unitCoord_self, smul_eq_mul, mul_one, smul_smul]
    have h2 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z)) =
        (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z)) := by ring
    have h3 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z) * F.zinbielFlag.k₁) =
        (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z)) * F.zinbielFlag.k₁ := by ring
    have h4 : (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z) * F.preLieFlag.k₂) =
        (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z)) * F.preLieFlag.k₂ := by ring
    rw [h2, h3, h4]
    have he := congrArg (((unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z))) • ·)
      F.S_a1_sub_P_a2
    simp only [smul_sub, smul_add, smul_smul, smul_zero] at he
    exact he.symm
  · rw [← hbx x, ← hbx y, ← hbx z]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul, ← sub_smul]
    have h1 : (unitCoord bV x) * (unitCoord bV y) = (unitCoord bV y) * (unitCoord bV x) :=
      mul_comm _ _
    rw [h1, sub_self, zero_mul, F.q_a1_eq_omega_a2]
    congr 1; ring
  · rw [← hbx x]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, smul_smul,
      ← add_smul]
    congr 1; linear_combination (unitCoord bV x) * F.p_star a b
  · rw [← hbx x]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, smul_smul,
      ← add_smul]
    congr 1; linear_combination (unitCoord bV x) * F.q_tau_add_omega a b
  · rw [← hbx x, ← hbx y]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_add, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul]
    congr 1
    have he := F.k2_omega_add_p_P_Q a
    rw [add_comm (F.zinbielFlag.P a), map_add] at he
    linear_combination (unitCoord bV x) * (unitCoord bV y) * he
  · rw [← hbx x, ← hbx y]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, F.omega_S a, mul_zero, ← add_smul,
      smul_smul]
    congr 1; ring
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply]
    simp only [map_smul, smul_eq_mul]
    rw [F.T_star a b]
    simp only [smul_add, smul_smul, mul_comm (unitCoord bV x)]
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply]
    simp only [map_add, map_smul, smul_eq_mul]
    have he := congrArg ((unitCoord bV x) • ·) (F.Q_add_P_preLie a b)
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
      add_smul] at he ⊢
    have h1 : (unitCoord bV x) * F.zinbielFlag.τ a = F.zinbielFlag.τ a * (unitCoord bV x) :=
      mul_comm _ _
    have h2 : (unitCoord bV x) * F.zinbielFlag.ω a = F.zinbielFlag.ω a * (unitCoord bV x) :=
      mul_comm _ _
    have h3 : (unitCoord bV x) * F.preLieFlag.q b = F.preLieFlag.q b * (unitCoord bV x) :=
      mul_comm _ _
    rw [← h1, ← h2, ← h3]
    rw [he]; abel
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_add, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_add, smul_smul]
    have he := congrArg (((unitCoord bV x) * (unitCoord bV y)) • ·) (F.T_Q_add_P a)
    simp only [map_add, smul_add, smul_smul, add_smul] at he
    have h1 : (F.zinbielFlag.τ a * (unitCoord bV x) + F.zinbielFlag.ω a * (unitCoord bV x)) *
        (unitCoord bV y) = (unitCoord bV x) * (unitCoord bV y) * F.zinbielFlag.τ a +
          (unitCoord bV x) * (unitCoord bV y) * F.zinbielFlag.ω a := by ring
    have h2 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    have h3 : (unitCoord bV x) * (F.preLieFlag.p a * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.p a := by ring
    rw [h1, h2, h3, add_smul]
    exact he
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      actFromUnitBasis_apply, bilinFromUnitBasis_apply]
    simp only [map_add, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul]
    have he := congrArg (((unitCoord bV x) * (unitCoord bV y)) • ·) (F.two_a1_preLie a)
    simp only [two_smul, smul_add, smul_smul, two_mul, add_smul] at he
    have h1 : (unitCoord bV y) * (unitCoord bV x) = (unitCoord bV x) * (unitCoord bV y) :=
      mul_comm _ _
    have h2 : (unitCoord bV x) * (F.preLieFlag.q a * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.q a := by ring
    have h3 : (unitCoord bV y) * (F.preLieFlag.q a * (unitCoord bV x)) =
        (unitCoord bV x) * (unitCoord bV y) * F.preLieFlag.q a := by ring
    rw [h1, h2, h3]
    simp only [add_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [he]; abel
  · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_add, map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_add, smul_smul]
    have he := congrArg (((unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z)) • ·) F.two_T_a1
    simp only [two_smul, smul_add, smul_smul, two_mul, add_smul] at he
    have h1 : (unitCoord bV z) * ((unitCoord bV x) * (unitCoord bV y)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h2 : (unitCoord bV z) * ((unitCoord bV y) * (unitCoord bV x)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h3 : ((unitCoord bV x) * (unitCoord bV y) * F.zinbielFlag.k₁ +
        (unitCoord bV y) * (unitCoord bV x) * F.zinbielFlag.k₁) * (unitCoord bV z) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.zinbielFlag.k₁ +
          (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.zinbielFlag.k₁ := by ring
    have h4 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h5 : (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z)) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) := by ring
    have h6 : (unitCoord bV x) * ((unitCoord bV y) * (unitCoord bV z) * F.preLieFlag.k₂) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.preLieFlag.k₂ := by ring
    have h7 : (unitCoord bV y) * ((unitCoord bV x) * (unitCoord bV z) * F.preLieFlag.k₂) =
        (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) * F.preLieFlag.k₂ := by ring
    rw [h1, h2, h3, h4, h5, h6, h7, add_smul, he]
    abel
  · rw [← hbx x, ← hbx y, ← hbx z]
    simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
      bilinFromUnitBasis_apply]
    simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul]
    congr 1
    linear_combination (unitCoord bV x) * (unitCoord bV y) * (unitCoord bV z) *
      F.two_p_a1_eq_two_omega_a2

/-- Proposition `\label{82}` (`zls.tex`, lines 1245–1285, characteristic-free form): Bijection
between `PrePoissonExtendingStructure V P_A` and `CharFreePrePoissonFlagDatum P_A` for any
1-dimensional vector space `V` with basis `bV`. -/
noncomputable def prePoissonExtendingStructEquivCharFreeFlagDatum (P_A : PrePoissonAlgebra k A)
    (bV : Module.Basis Unit k V) :
    PrePoissonExtendingStructure V P_A ≃ CharFreePrePoissonFlagDatum P_A where
  toFun Ω :=
    let Ω₀ : PrePoissonExtendingDatum k A V := Ω.1
    have hΩ₀ : IsPrePoissonExtendingStruct P_A Ω₀ := Ω.2
    let x := bV ()
    let c := unitCoord bV
    let zf := zinbielExtendingStructEquivFlagDatum P_A.zinbiel bV ⟨Ω₀.toZinbiel, hΩ₀.1⟩
    let pf := preLieExtendingStructEquivFlagDatum P_A.preLie_leftSymm bV ⟨Ω₀.toPreLie, hΩ₀.2.1⟩
    have hl₁ : ∀ a : A, Ω₀.l₁ a x = zf.τ a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hr₁ : ∀ a : A, Ω₀.r₁ a x = zf.ω a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hρ₁ : ∀ a : A, Ω₀.ρ₁ a x = pf.p a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hμ₁ : ∀ a : A, Ω₀.μ₁ a x = pf.q a • x := fun a ↦ (basis_unit_repr_smul bV _).symm
    have hm₂ : Ω₀.mul₂ x x = zf.k₁ • x := (basis_unit_repr_smul bV _).symm
    have hp₂ : Ω₀.preLie₂ x x = pf.k₂ • x := (basis_unit_repr_smul bV _).symm
    have hP : Ω₀.l₂ x = zf.P := rfl
    have hQ : Ω₀.r₂ x = zf.Q := rfl
    have ha₁ : Ω₀.f x x = zf.a₁ := rfl
    have hS : Ω₀.ρ₂ x = pf.S := rfl
    have hT : Ω₀.μ₂ x = pf.T := rfl
    have ha₂ : Ω₀.g x x = pf.a₂ := rfl
    have hc_x : c x = 1 := by simp [c, x]
    have hc_smul : ∀ r : k, c (r • x) = r := fun r ↦ by rw [map_smul, hc_x, smul_eq_mul, mul_one]
    have hω0 : ∀ a : A, zf.ω a = 0 := fun a ↦ LinearMap.congr_fun zf.omega_eq_zero a
    let h := isPrePoissonExtendingStruct_iff.mp hΩ₀
    let hc := h.2.2.1
    let ht := h.2.2.2
    have he45 : ∀ a : A, (pf.q a - pf.p a) * zf.k₁ + zf.τ (pf.S a - pf.T a) =
        zf.ω (pf.T a) := fun a ↦ by
      obtain ⟨k₁, hk₁, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
      have e := congrArg c (hc.2.2.2.1 a x x)
      simp only [hρ₁, hμ₁, hS, hT, map_add, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, hm₂', hl₁, hr₁, hc_smul, smul_eq_mul] at e
      rw [map_sub, ← hk₁]
      linear_combination -e
    { zinbielFlag := zf
      preLieFlag := pf
      tau_comm := fun a b ↦ by
        have e := congrArg c (hc.1 a b x)
        simp only [LinearMap.sub_apply, hl₁, hρ₁, map_sub, map_smul, hc_smul, smul_eq_mul] at e
        linear_combination e
      omega_q := fun a b ↦ by rw [hω0, hω0, zero_mul]
      omega_q_sub_p := fun a b ↦ by
        have e := congrArg c (hc.2.2.1 a b x)
        simp only [hr₁, hμ₁, hρ₁, hl₁, map_sub, map_smul, hc_smul, smul_eq_mul] at e
        linear_combination e
      q_sub_p_k1_eq_omega_T := he45
      omega_T_eq_q_Q := fun a ↦ by
        obtain ⟨k₁, hk₁, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
        obtain ⟨k₂, _, hp₂'⟩ : ∃ k₂ : k, k₂ = pf.k₂ ∧ Ω₀.preLie₂ x x = k₂ • x := ⟨_, rfl, hp₂⟩
        have e := congrArg c (hc.2.2.2.2.1 a x x)
        simp only [hμ₁, hρ₁, hl₁, hS, hT, hQ, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, hm₂', hp₂', map_add, hc_smul, smul_eq_mul] at e
        have he1 := he45 a
        rw [map_sub, ← hk₁] at he1
        linear_combination e - he1
      omega_k2_add_q_P := fun a ↦ by
        obtain ⟨k₁, hk₁, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
        obtain ⟨k₂, _, hp₂'⟩ : ∃ k₂ : k, k₂ = pf.k₂ ∧ Ω₀.preLie₂ x x = k₂ • x := ⟨_, rfl, hp₂⟩
        have e := congrArg c (hc.2.2.2.2.2.1 a x x)
        simp only [sub_self, map_zero, hr₁, hμ₁, hP, hω0, zero_smul, zero_add, map_smul,
          hm₂', hp₂', map_sub, hc_smul, smul_eq_mul] at e
        rw [hω0 a, zero_mul, zero_add, ← hk₁]
        linear_combination -e
      Q_bracket := fun a b ↦ by
        have e := hc.2.2.2.2.2.2.1 a b x
        rw [hl₁, hρ₁, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at e
        exact e
      T_sub_S_mul := fun a b ↦ by
        have e := hc.2.2.2.2.2.2.2.1 a b x
        rw [hρ₁, hμ₁, hr₁] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_smul] at e ⊢
        exact e
      S_sub_T_mul := fun a b ↦ by
        have e := hc.2.2.2.2.2.2.2.2.1 a b x
        rw [hμ₁, hρ₁, hμ₁] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_smul] at e ⊢
        exact e
      Q_T_sub_S := fun a ↦ by
        have e := hc.2.2.2.2.2.2.2.2.2.1 a x x
        rw [hρ₁, hμ₁, hm₂] at e
        simp only [hP, hQ, ha₁, hS, hT, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, sub_smul, two_mul, add_smul] at e ⊢
        calc zf.Q (pf.T a) - zf.Q (pf.S a) +
              (pf.p a • zf.a₁ + pf.p a • zf.a₁ - pf.q a • zf.a₁)
            = (zf.Q (pf.T a) - zf.Q (pf.S a) +
                (pf.p a • zf.a₁ - pf.q a • zf.a₁)) + pf.p a • zf.a₁ := by abel
          _ = _ := by rw [e]; abel
      Q_S_sub_T := fun a ↦ by
        have e := hc.2.2.2.2.2.2.2.2.2.2.1 a x x
        rw [hμ₁, hρ₁, hl₁, hp₂] at e
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_smul] at e ⊢
        exact e
      S_P_comm := fun a ↦ by
        have e := hc.2.2.2.2.2.2.2.2.2.2.2.1 a x x
        simp only [sub_self, map_zero, LinearMap.zero_apply, zero_add, hr₁, hμ₁, hP, hS, ha₁, ha₂,
          map_smul] at e
        calc pf.S (zf.P a) - zf.P (pf.S a) + zf.ω a • pf.a₂ - pf.q a • zf.a₁
            = pf.S (zf.P a) + zf.ω a • pf.a₂ - zf.P (pf.S a) - pf.q a • zf.a₁ := by abel
          _ = 0 := e.symm
      S_a1_sub_P_a2 := by
        have e := hc.2.2.2.2.2.2.2.2.2.2.2.2.1 x x x
        simp only [sub_self, map_zero, LinearMap.zero_apply, zero_add, hm₂, hp₂, hP, hS, ha₁, ha₂,
          map_smul] at e
        exact e.symm
      q_a1_eq_omega_a2 := by
        obtain ⟨k₁, _, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
        obtain ⟨k₂, _, hp₂'⟩ : ∃ k₂ : k, k₂ = pf.k₂ ∧ Ω₀.preLie₂ x x = k₂ • x := ⟨_, rfl, hp₂⟩
        have e := congrArg c (hc.2.2.2.2.2.2.2.2.2.2.2.2.2 x x x)
        simp only [sub_self, map_zero, LinearMap.zero_apply, add_zero, hμ₁, hr₁, ha₁, ha₂,
          map_smul, hp₂', hm₂', map_sub, map_add, hc_smul, smul_eq_mul] at e
        linear_combination -e
      two_p_a1_eq_two_omega_a2 := by
        obtain ⟨k₁, _, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
        obtain ⟨k₂, _, hp₂'⟩ : ∃ k₂ : k, k₂ = pf.k₂ ∧ Ω₀.preLie₂ x x = k₂ • x := ⟨_, rfl, hp₂⟩
        have e := congrArg c (ht.2.2.2.2.2.2.2.2.2 x x x)
        simp only [hρ₁, hr₁, ha₁, ha₂, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, hm₂', hp₂', hc_smul, smul_eq_mul] at e
        linear_combination e
      p_star := fun a b ↦ by
        have e := congrArg c (ht.1 a b x)
        simp only [LinearMap.add_apply, hρ₁, hl₁, map_add, map_smul, hc_smul, smul_eq_mul] at e
        rw [map_add]
        linear_combination e
      q_tau_add_omega := fun a b ↦ by
        have e := congrArg c (ht.2.1 a b x)
        simp only [hl₁, hr₁, hμ₁, map_add, map_smul, hc_smul, smul_eq_mul] at e
        linear_combination e
      k2_omega_add_p_P_Q := fun a ↦ by
        obtain ⟨k₁, hk₁, hm₂'⟩ : ∃ k₁ : k, k₁ = zf.k₁ ∧ Ω₀.mul₂ x x = k₁ • x := ⟨_, rfl, hm₂⟩
        obtain ⟨k₂, hk₂, hp₂'⟩ : ∃ k₂ : k, k₂ = pf.k₂ ∧ Ω₀.preLie₂ x x = k₂ • x := ⟨_, rfl, hp₂⟩
        have e := congrArg c (ht.2.2.1 a x x)
        simp only [hl₁, hr₁, hρ₁, hP, hQ, hT, map_add, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, hp₂', hm₂', hc_smul, smul_eq_mul] at e
        rw [map_add, ← hk₁, ← hk₂]
        linear_combination e
      omega_S := fun a ↦ hω0 _
      T_star := fun a b ↦ by
        have e := ht.2.2.2.2.1 a b x
        rw [hρ₁, hρ₁, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hT, hQ] at e
        exact e
      Q_add_P_preLie := fun a b ↦ by
        have e := ht.2.2.2.2.2.1 a b x
        rw [hl₁, hr₁, hμ₁] at e
        simp only [hP, hQ, hS, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          add_smul] at e ⊢
        rw [e]; abel
      T_Q_add_P := fun a ↦ by
        have e := ht.2.2.2.2.2.2.1 a x x
        rw [hl₁, hr₁, hp₂, hρ₁] at e
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_smul] at e ⊢
        exact e
      two_a1_preLie := fun a ↦ by
        have e := ht.2.2.2.2.2.2.2.1 a x x
        rw [hm₂, hμ₁] at e
        simp only [ha₁, hS, hP, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          two_smul, smul_add] at e ⊢
        rw [e]; abel
      two_T_a1 := by
        have e := ht.2.2.2.2.2.2.2.2.1 x x x
        rw [hm₂, hp₂] at e
        simp only [hT, ha₁, ha₂, hP, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          two_smul, smul_add] at e ⊢
        rw [e]; abel }
  invFun F := ⟨F.toExtendingDatum bV, F.isExtendingStruct bV⟩
  left_inv Ω := by
    apply Subtype.ext
    have hz := (zinbielExtendingStructEquivFlagDatum P_A.zinbiel bV).left_inv ⟨Ω.1.toZinbiel, Ω.2.1⟩
    have hp := (preLieExtendingStructEquivFlagDatum P_A.preLie_leftSymm bV).left_inv
      ⟨Ω.1.toPreLie, Ω.2.2.1⟩
    have hz' := congrArg Subtype.val hz
    have hp' := congrArg Subtype.val hp
    apply PrePoissonExtendingDatum.ext
    · exact congrArg ZinbielExtendingDatum.l₁ hz'
    · exact congrArg ZinbielExtendingDatum.r₁ hz'
    · exact congrArg ZinbielExtendingDatum.l₂ hz'
    · exact congrArg ZinbielExtendingDatum.r₂ hz'
    · exact congrArg ZinbielExtendingDatum.f hz'
    · exact congrArg ZinbielExtendingDatum.mul₂ hz'
    · exact congrArg PreLieExtendingDatum.ρ₁ hp'
    · exact congrArg PreLieExtendingDatum.μ₁ hp'
    · exact congrArg PreLieExtendingDatum.ρ₂ hp'
    · exact congrArg PreLieExtendingDatum.μ₂ hp'
    · exact congrArg PreLieExtendingDatum.g hp'
    · exact congrArg PreLieExtendingDatum.preLie₂ hp'
  right_inv F := by
    apply CharFreePrePoissonFlagDatum.ext
    · exact (zinbielExtendingStructEquivFlagDatum P_A.zinbiel bV).right_inv F.zinbielFlag
    · exact (preLieExtendingStructEquivFlagDatum P_A.preLie_leftSymm bV).right_inv F.preLieFlag

/-- Proposition `\label{82}` (`zls.tex`, lines 1245–1285): When `(2 : k) ≠ 0`,
`PrePoissonExtendingStructure V P_A` is in bijection with `PrePoissonFlagDatum P_A`. -/
noncomputable def prePoissonExtendingStructEquivFlagDatum (P_A : PrePoissonAlgebra k A)
    (bV : Module.Basis Unit k V) (h2 : (2 : k) ≠ 0) :
    PrePoissonExtendingStructure V P_A ≃ PrePoissonFlagDatum P_A :=
  (prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).trans
    (charFreeFlagDatumEquivOfTwoNeZero h2)

/-- Equivalence relation `F ≡ F'` on `CharFreePrePoissonFlagDatum P_A` (Theorem 3.16,
`zls.tex`, lines 1293–1306, with the required `ε ≠ 0` hypothesis). -/
def IsEquivCharFreeFlagDatum {P_A : PrePoissonAlgebra k A}
    (F F' : CharFreePrePoissonFlagDatum P_A) : Prop :=
  F.zinbielFlag.τ = F'.zinbielFlag.τ ∧
  F.zinbielFlag.ω = F'.zinbielFlag.ω ∧
  F.preLieFlag.p = F'.preLieFlag.p ∧
  F.preLieFlag.q = F'.preLieFlag.q ∧
  ∃ (δ : A) (ε : k), ε ≠ 0 ∧
    (∀ a : A, F.zinbielFlag.τ a • δ =
      P_A.mul a δ - F.zinbielFlag.Q a + ε • F'.zinbielFlag.Q a) ∧
    (∀ a : A, F.zinbielFlag.ω a • δ =
      P_A.mul δ a - F.zinbielFlag.P a + ε • F'.zinbielFlag.P a) ∧
    F.zinbielFlag.k₁ = F'.zinbielFlag.k₁ * ε + F'.zinbielFlag.τ δ + F'.zinbielFlag.ω δ ∧
    F.zinbielFlag.k₁ • δ =
      P_A.mul δ δ + ε • F'.zinbielFlag.P δ + ε • F'.zinbielFlag.Q δ +
        (ε ^ 2) • F'.zinbielFlag.a₁ - F.zinbielFlag.a₁ ∧
    (∀ a : A, F.preLieFlag.p a • δ =
      P_A.preLie a δ - F.preLieFlag.T a + ε • F'.preLieFlag.T a) ∧
    (∀ a : A, F.preLieFlag.q a • δ =
      P_A.preLie δ a - F.preLieFlag.S a + ε • F'.preLieFlag.S a) ∧
    F.preLieFlag.k₂ = F'.preLieFlag.k₂ * ε + F'.preLieFlag.p δ + F'.preLieFlag.q δ ∧
    F.preLieFlag.k₂ • δ =
      P_A.preLie δ δ + ε • F'.preLieFlag.S δ + ε • F'.preLieFlag.T δ +
        (ε ^ 2) • F'.preLieFlag.a₂ - F.preLieFlag.a₂

/-- Equivalence relation `F ≡ F'` on `PrePoissonFlagDatum P_A` (Theorem 3.16). -/
def IsEquivPrePoissonFlagDatum {P_A : PrePoissonAlgebra k A}
    (F F' : PrePoissonFlagDatum P_A) : Prop :=
  IsEquivCharFreeFlagDatum F.toCharFreePrePoissonFlagDatum F'.toCharFreePrePoissonFlagDatum

theorem isEquivExtendingStruct_iff_equivFlag {P_A : PrePoissonAlgebra k A}
    (bV : Module.Basis Unit k V) (F F' : CharFreePrePoissonFlagDatum P_A) :
    IsEquivExtendingStruct
        ((prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm F)
        ((prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm F') ↔
      IsEquivCharFreeFlagDatum F F' := by
  let x := bV ()
  let c := unitCoord bV
  have hbx : ∀ v : V, unitCoord bV v • x = v := basis_unit_repr_smul bV
  have hx0 : x ≠ 0 := bV.ne_zero ()
  have hc_x : c x = 1 := by simp [c, x]
  have hc_smul : ∀ r : k, c (r • x) = r := fun r ↦ by rw [map_smul, hc_x, smul_eq_mul, mul_one]
  rw [isEquivExtendingStruct_def]
  change (∃ (ζ : V →ₗ[k] A) (η : V →ₗ[k] V),
      Function.Bijective η ∧
        IsExtendingMorphismPair P_A (F.toExtendingDatum bV) (F'.toExtendingDatum bV) ζ η) ↔
    IsEquivCharFreeFlagDatum F F'
  constructor
  · rintro ⟨ζ, η, hbij, hp⟩
    rw [isExtendingMorphismPair_def] at hp
    rcases hp with ⟨h90, h91, h92, h93, h94, h95, h96, h97, h98, h99⟩
    let δ := ζ x
    let ε := c (η x)
    have hηx : η x = ε • x := (hbx (η x)).symm
    have hε0 : ε ≠ 0 := by
      intro h0
      have hη0 : η x = 0 := by rw [hηx, h0, zero_smul]
      exact hx0 (hbij.1 (hη0.trans (map_zero η).symm))
    have hτ : F.zinbielFlag.τ = F'.zinbielFlag.τ := by
      ext a
      have e := congrArg c (h90 a x).1
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, hηx,
        map_smul, hc_smul, smul_eq_mul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    have hω : F.zinbielFlag.ω = F'.zinbielFlag.ω := by
      ext a
      have e := congrArg c (h90 a x).2
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, hηx,
        map_smul, hc_smul, smul_eq_mul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    have hp_eq : F.preLieFlag.p = F'.preLieFlag.p := by
      ext a
      have e := congrArg c (h95 a x).1
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, hηx,
        map_smul, hc_smul, smul_eq_mul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    have hq_eq : F.preLieFlag.q = F'.preLieFlag.q := by
      ext a
      have e := congrArg c (h95 a x).2
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, hηx,
        map_smul, hc_smul, smul_eq_mul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    refine ⟨hτ, hω, hp_eq, hq_eq, δ, ε, hε0,
      fun a ↦ ?_, fun a ↦ ?_, ?_, ?_, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
    · have e := h91 a x
      simpa [CharFreePrePoissonFlagDatum.toExtendingDatum, hηx, x, δ] using e
    · have e := h92 a x
      simpa [CharFreePrePoissonFlagDatum.toExtendingDatum, hηx, x, δ] using e
    · have e := congrArg c (h93 x x)
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        bilinFromUnitBasis_apply] at e
      simp only [hηx, x, map_smul, unitCoord_self, smul_eq_mul, mul_one, map_add, hc_smul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    · have e := h94 x x
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
        bilinFromUnitBasis_apply] at e
      simp only [hηx, x, map_smul, unitCoord_self, smul_eq_mul, mul_one, one_smul, smul_smul,
        one_mul] at e
      rwa [sq]
    · have e := h96 a x
      simpa [CharFreePrePoissonFlagDatum.toExtendingDatum, hηx, x, δ] using e
    · have e := h97 a x
      simpa [CharFreePrePoissonFlagDatum.toExtendingDatum, hηx, x, δ] using e
    · have e := congrArg c (h98 x x)
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        bilinFromUnitBasis_apply] at e
      simp only [hηx, x, map_smul, unitCoord_self, smul_eq_mul, mul_one, map_add, hc_smul] at e
      exact mul_right_cancel₀ hε0 (by linear_combination e)
    · have e := h99 x x
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
        bilinFromUnitBasis_apply] at e
      simp only [hηx, x, map_smul, unitCoord_self, smul_eq_mul, mul_one, one_smul, smul_smul,
        one_mul] at e
      rwa [sq]
  · rintro ⟨hτ, hω, hp_eq, hq_eq, δ, ε, hε0, e91, e92, e93, e94, e96, e97, e98, e99⟩
    let ζ : V →ₗ[k] A := c.smulRight δ
    let η : V →ₗ[k] V := ε • LinearMap.id
    have hbij : Function.Bijective η :=
      ⟨fun u v h ↦ smul_right_injective V hε0 h,
       fun v ↦ ⟨ε⁻¹ • v, by simp [η, smul_smul, inv_mul_cancel₀ hε0]⟩⟩
    refine ⟨ζ, η, hbij, (isExtendingMorphismPair_def _ _ _ _ _).mpr
      ⟨fun a v ↦ ⟨?_, ?_⟩, fun a v ↦ ?_, fun a v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_,
       fun a v ↦ ⟨?_, ?_⟩, fun a v ↦ ?_, fun a v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩⟩
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, η, hτ,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact smul_comm _ _ _
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, η, hω,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact smul_comm _ _ _
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        actFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, smul_eq_mul]
      have e := congrArg ((unitCoord bV v) • ·) (e91 a)
      simp only [smul_add, smul_sub, smul_smul, mul_comm (unitCoord bV v)] at e ⊢
      exact e
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        actFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, smul_eq_mul]
      have e := congrArg ((unitCoord bV v) • ·) (e92 a)
      simp only [smul_add, smul_sub, smul_smul, mul_comm (unitCoord bV v)] at e ⊢
      exact e
    · rw [← hbx u, ← hbx v]
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        bilinFromUnitBasis_apply, ζ, η, c, x, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul]
      congr 1
      linear_combination (unitCoord bV u) * (unitCoord bV v) * ε * e93
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
        bilinFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, LinearMap.smul_apply, smul_smul]
      have e := congrArg (((unitCoord bV u) * (unitCoord bV v)) • ·) e94
      simp only [smul_sub, smul_add, smul_smul, sq] at e
      have h1 : (unitCoord bV v) * (unitCoord bV u) = (unitCoord bV u) * (unitCoord bV v) :=
        mul_comm _ _
      have h2 : (ε * (unitCoord bV u)) * (unitCoord bV v) =
          (unitCoord bV u) * (unitCoord bV v) * ε := by ring
      have h3 : (ε * (unitCoord bV v)) * (unitCoord bV u) =
          (unitCoord bV u) * (unitCoord bV v) * ε := by ring
      have h4 : (ε * (unitCoord bV u)) * (ε * (unitCoord bV v)) =
          (unitCoord bV u) * (unitCoord bV v) * (ε * ε) := by ring
      rw [h1, h2, h3, h4]
      exact e
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, η, hp_eq,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact smul_comm _ _ _
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply, η, hq_eq,
        LinearMap.smul_apply, LinearMap.id_apply]
      exact smul_comm _ _ _
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        actFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, smul_eq_mul]
      have e := congrArg ((unitCoord bV v) • ·) (e96 a)
      simp only [smul_add, smul_sub, smul_smul, mul_comm (unitCoord bV v)] at e ⊢
      exact e
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        actFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, smul_eq_mul]
      have e := congrArg ((unitCoord bV v) • ·) (e97 a)
      simp only [smul_add, smul_sub, smul_smul, mul_comm (unitCoord bV v)] at e ⊢
      exact e
    · rw [← hbx u, ← hbx v]
      simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, endOnUnitBasis_apply,
        bilinFromUnitBasis_apply, ζ, η, c, x, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, smul_smul, ← add_smul]
      congr 1
      linear_combination (unitCoord bV u) * (unitCoord bV v) * ε * e98
    · simp only [CharFreePrePoissonFlagDatum.toExtendingDatum, actFromUnitBasis_apply,
        bilinFromUnitBasis_apply, ζ, η, c, LinearMap.smulRight_apply,
        LinearMap.smul_apply, LinearMap.id_apply]
      simp only [map_smul, unitCoord_self, smul_eq_mul, mul_one, LinearMap.smul_apply, smul_smul]
      have e := congrArg (((unitCoord bV u) * (unitCoord bV v)) • ·) e99
      simp only [smul_sub, smul_add, smul_smul, sq] at e
      have h1 : (unitCoord bV v) * (unitCoord bV u) = (unitCoord bV u) * (unitCoord bV v) :=
        mul_comm _ _
      have h2 : (ε * (unitCoord bV u)) * (unitCoord bV v) =
          (unitCoord bV u) * (unitCoord bV v) * ε := by ring
      have h3 : (ε * (unitCoord bV v)) * (unitCoord bV u) =
          (unitCoord bV u) * (unitCoord bV v) * ε := by ring
      have h4 : (ε * (unitCoord bV u)) * (ε * (unitCoord bV v)) =
          (unitCoord bV u) * (unitCoord bV v) * (ε * ε) := by ring
      rw [h1, h2, h3, h4]
      exact e

/-- `Setoid` on `CharFreePrePoissonFlagDatum P_A` induced by `IsEquivCharFreeFlagDatum`. -/
noncomputable def charFreeFlagDatumSetoid (P_A : PrePoissonAlgebra k A) :
    Setoid (CharFreePrePoissonFlagDatum P_A) := by
  let bUnit : Module.Basis Unit k k := Module.Basis.singleton Unit k
  refine
    { r := IsEquivCharFreeFlagDatum
      iseqv :=
        { refl := fun F ↦ (isEquivExtendingStruct_iff_equivFlag bUnit F F).mp
            ((h2pSetoid k P_A).iseqv.refl _)
          symm := fun {F₁ F₂} h ↦ (isEquivExtendingStruct_iff_equivFlag bUnit F₂ F₁).mp
            ((h2pSetoid k P_A).iseqv.symm
              ((isEquivExtendingStruct_iff_equivFlag bUnit F₁ F₂).mpr h))
          trans := fun {F₁ F₂ F₃} h₁ h₂ ↦
            (isEquivExtendingStruct_iff_equivFlag bUnit F₁ F₃).mp
              ((h2pSetoid k P_A).iseqv.trans
                ((isEquivExtendingStruct_iff_equivFlag bUnit F₁ F₂).mpr h₁)
                ((isEquivExtendingStruct_iff_equivFlag bUnit F₂ F₃).mpr h₂)) } }

/-- `Setoid` on `PrePoissonFlagDatum P_A` induced by `IsEquivPrePoissonFlagDatum`. -/
noncomputable def prePoissonFlagDatumSetoid (P_A : PrePoissonAlgebra k A) :
    Setoid (PrePoissonFlagDatum P_A) :=
  Setoid.comap PrePoissonFlagDatum.toCharFreePrePoissonFlagDatum (charFreeFlagDatumSetoid P_A)

/-- Bijection `H^2_p(V, P_A) ≃ CharFreePrePoissonFlagDatum P_A / ≡` for 1D `V` with basis `bV`. -/
noncomputable def h2pEquivCharFreeFlagDatumQuot (P_A : PrePoissonAlgebra k A)
    (bV : Module.Basis Unit k V) :
    H2p V P_A ≃ Quotient (charFreeFlagDatumSetoid P_A) where
  toFun := Quotient.lift
    (fun Ω ↦ Quotient.mk (charFreeFlagDatumSetoid P_A)
      (prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV Ω))
    fun Ω₁ Ω₂ h ↦ Quotient.sound <| by
      apply (isEquivExtendingStruct_iff_equivFlag bV _ _).mp
      rwa [(prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm_apply_apply,
        (prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm_apply_apply]
  invFun := Quotient.lift
    (fun F ↦ Quotient.mk (h2pSetoid V P_A)
      ((prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm F))
    fun F₁ F₂ h ↦ Quotient.sound ((isEquivExtendingStruct_iff_equivFlag bV F₁ F₂).mpr h)
  left_inv q := Quotient.inductionOn q fun Ω ↦
    congrArg (Quotient.mk (h2pSetoid V P_A))
      ((prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).symm_apply_apply Ω)
  right_inv q := Quotient.inductionOn q fun F ↦
    congrArg (Quotient.mk (charFreeFlagDatumSetoid P_A))
      ((prePoissonExtendingStructEquivCharFreeFlagDatum P_A bV).apply_symm_apply F)

/-- Theorem 3.16 (`zls.tex`, lines 1286–1322, characteristic-free form): For a codimension-1
subalgebra `(A, P_A)` of `E` with complement `V` (`hAV : IsCompl A V`) and basis `bV` of `V`,
`Extd(E, A) ≃ CharFreePrePoissonFlagDatum P_A / ≡`. -/
noncomputable def extdEquivCharFreeFlagDatumQuot {A V : Submodule k E} (hAV : IsCompl A V)
    (P_A : PrePoissonAlgebra k A) (bV : Module.Basis Unit k V) :
    Extd A P_A ≃ Quotient (charFreeFlagDatumSetoid P_A) :=
  (h2pEquivExtd hAV P_A).symm.trans (h2pEquivCharFreeFlagDatumQuot P_A bV)

/-- Theorem 3.16 (`zls.tex`, lines 1286–1322): When `(2 : k) ≠ 0`,
`Extd(E, A) ≃ PrePoissonFlagDatum P_A / ≡`. -/
noncomputable def extdEquivFlagDatumQuot {A V : Submodule k E} (hAV : IsCompl A V)
    (P_A : PrePoissonAlgebra k A) (bV : Module.Basis Unit k V) (h2 : (2 : k) ≠ 0) :
    Extd A P_A ≃ Quotient (prePoissonFlagDatumSetoid P_A) :=
  (extdEquivCharFreeFlagDatumQuot hAV P_A bV).trans
    { toFun := Quotient.lift
        (fun F ↦ Quotient.mk (prePoissonFlagDatumSetoid P_A)
          (charFreeFlagDatumEquivOfTwoNeZero h2 F))
        fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift
        (fun G ↦ Quotient.mk (charFreeFlagDatumSetoid P_A) G.toCharFreePrePoissonFlagDatum)
        fun _ _ h ↦ Quotient.sound h
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun G ↦ by
        apply Quotient.sound
        change IsEquivCharFreeFlagDatum G.toCharFreePrePoissonFlagDatum
          G.toCharFreePrePoissonFlagDatum
        exact (charFreeFlagDatumSetoid P_A).iseqv.refl _ }

/-- Characteristic-2 counterexample to the divided Eq. `\label{74}` (`zls.tex`, line 1241): over
`ZMod 2`, there exists a genuine `CharFreePrePoissonFlagDatum` (hence a genuine pre-Poisson
extending structure of `(ZMod 2 × ZMod 2, 0)` through `ZMod 2`) with `T(a₁) + k₁ a₂ ≠
P(a₂) + k₂ a₁`. -/
theorem counterexample_flag_char_two :
    ∃ F : CharFreePrePoissonFlagDatum (0 : PrePoissonAlgebra (ZMod 2) (ZMod 2 × ZMod 2)),
      F.preLieFlag.T F.zinbielFlag.a₁ + F.zinbielFlag.k₁ • F.preLieFlag.a₂ ≠
        F.zinbielFlag.P F.preLieFlag.a₂ + F.preLieFlag.k₂ • F.zinbielFlag.a₁ := by
  let T : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
    { toFun := fun u ↦ (0, u.1)
      map_add' := fun u v ↦ by apply Prod.ext <;> simp
      map_smul' := fun c u ↦ by apply Prod.ext <;> simp }
  let zf : ZinbielFlagDatum (0 : PrePoissonAlgebra (ZMod 2) (ZMod 2 × ZMod 2)).zinbiel :=
    { a₁ := (1, 0), k₁ := 0, τ := 0, ω := 0, P := 0, Q := 0
      tau_mul := fun _ _ ↦ by simp
      omega_mul := fun _ _ ↦ by simp
      omega_mul_omega := fun _ _ ↦ by simp
      omega_Q := fun _ ↦ rfl
      k1_omega := fun _ ↦ by simp
      tau_P_add_Q := fun _ ↦ rfl
      P_mul_right := fun _ _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
      P_mul_left := fun _ _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
      Q_mul := fun _ _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
      P_sq := fun _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
      Q_sq := fun _ ↦ by apply Prod.ext <;> simp
      P_Q := fun _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
      P_a1 := by apply Prod.ext <;> simp
      omega_a1 := by simp }
  let pf : PreLieFlagDatum (0 : PrePoissonAlgebra (ZMod 2) (ZMod 2 × ZMod 2)).preLie :=
    { a₂ := 0, k₂ := 0, p := 0, q := 0, S := 0, T := T
      p_comm := fun _ _ ↦ rfl
      q_mul := fun _ _ ↦ by simp
      S_circ := fun _ _ ↦ by apply Prod.ext <;> simp
      T_comm := fun _ _ ↦ by apply Prod.ext <;> simp [T]
      T_sq := fun _ ↦ by apply Prod.ext <;> simp [T]
      p_S_sub_T := fun _ ↦ by simp }
  have h2z : (2 : ZMod 2) = 0 := rfl
  let F : CharFreePrePoissonFlagDatum (0 : PrePoissonAlgebra (ZMod 2) (ZMod 2 × ZMod 2)) :=
    { zinbielFlag := zf, preLieFlag := pf
      tau_comm := fun _ _ ↦ rfl
      omega_q := fun _ _ ↦ by simp [zf]
      omega_q_sub_p := fun _ _ ↦ by simp [zf, pf]
      q_sub_p_k1_eq_omega_T := fun _ ↦ by simp [zf, pf]
      omega_T_eq_q_Q := fun _ ↦ rfl
      omega_k2_add_q_P := fun _ ↦ by simp [zf, pf]
      Q_bracket := fun _ _ ↦ by apply Prod.ext <;> simp [zf, pf]
      T_sub_S_mul := fun _ _ ↦ by apply Prod.ext <;> simp [zf, pf]
      S_sub_T_mul := fun _ _ ↦ by apply Prod.ext <;> simp [zf, pf]
      Q_T_sub_S := fun _ ↦ by apply Prod.ext <;> simp [zf, pf]
      Q_S_sub_T := fun _ ↦ by apply Prod.ext <;> simp [zf, pf]
      S_P_comm := fun _ ↦ by apply Prod.ext <;> simp [zf, pf]
      S_a1_sub_P_a2 := by apply Prod.ext <;> simp [zf, pf]
      q_a1_eq_omega_a2 := rfl
      two_p_a1_eq_two_omega_a2 := by simp [zf, pf]
      p_star := fun _ _ ↦ by simp [zf, pf]
      q_tau_add_omega := fun _ _ ↦ by simp [zf, pf]
      k2_omega_add_p_P_Q := fun _ ↦ by simp [zf, pf]
      omega_S := fun _ ↦ rfl
      T_star := fun _ _ ↦ by apply Prod.ext <;> simp [zf, pf]
      Q_add_P_preLie := fun _ _ ↦ by apply Prod.ext <;> simp [zf, pf]
      T_Q_add_P := fun _ ↦ by apply Prod.ext <;> simp [zf, pf, T]
      two_a1_preLie := fun _ ↦ by rw [h2z]; simp
      two_T_a1 := by rw [h2z]; simp }
  refine ⟨F, fun hbad ↦ ?_⟩
  have h2 := congrArg Prod.snd hbad
  simp [F, zf, pf, T] at h2

/-- Counterexample showing the necessity of `ε ≠ 0` in Theorem 3.16 (`zls.tex`, line 1294): over
every field `k`, allowing `(δ, ε) = (0, 0)` relates the abelian flag datum `(k₁=0, k₂=0)` to the
non-abelian flag datum `(k'₁=0, k'₂=1)` on `A = PUnit`, even though their unified products are not
isomorphic (one is abelian and the other has non-zero pre-Lie product). -/
theorem counterexample_flag_equiv_zero_eps :
    ∃ F F' : CharFreePrePoissonFlagDatum (0 : PrePoissonAlgebra k PUnit),
      ¬ IsEquivCharFreeFlagDatum F F' ∧
      (∃ (δ : PUnit) (ε : k),
        F.zinbielFlag.k₁ = F'.zinbielFlag.k₁ * ε + F'.zinbielFlag.τ δ + F'.zinbielFlag.ω δ ∧
        F.preLieFlag.k₂ = F'.preLieFlag.k₂ * ε + F'.preLieFlag.p δ + F'.preLieFlag.q δ) := by
  let zf0 : ZinbielFlagDatum (0 : PrePoissonAlgebra k PUnit).zinbiel :=
    { a₁ := 0, k₁ := 0, τ := 0, ω := 0, P := 0, Q := 0
      tau_mul := fun _ _ ↦ by simp
      omega_mul := fun _ _ ↦ by simp
      omega_mul_omega := fun _ _ ↦ by simp
      omega_Q := fun _ ↦ rfl
      k1_omega := fun _ ↦ by simp
      tau_P_add_Q := fun _ ↦ rfl
      P_mul_right := fun _ _ ↦ rfl
      P_mul_left := fun _ _ ↦ rfl
      Q_mul := fun _ _ ↦ rfl
      P_sq := fun _ ↦ rfl
      Q_sq := fun _ ↦ rfl
      P_Q := fun _ ↦ rfl
      P_a1 := rfl
      omega_a1 := by simp }
  let pf0 : PreLieFlagDatum (0 : PrePoissonAlgebra k PUnit).preLie :=
    { a₂ := 0, k₂ := 0, p := 0, q := 0, S := 0, T := 0
      p_comm := fun _ _ ↦ rfl, q_mul := fun _ _ ↦ by simp, S_circ := fun _ _ ↦ rfl
      T_comm := fun _ _ ↦ rfl, T_sq := fun _ ↦ rfl, p_S_sub_T := fun _ ↦ by simp }
  let pf1 : PreLieFlagDatum (0 : PrePoissonAlgebra k PUnit).preLie :=
    { a₂ := 0, k₂ := 1, p := 0, q := 0, S := 0, T := 0
      p_comm := fun _ _ ↦ rfl, q_mul := fun _ _ ↦ by simp, S_circ := fun _ _ ↦ rfl
      T_comm := fun _ _ ↦ rfl, T_sq := fun _ ↦ rfl, p_S_sub_T := fun _ ↦ by simp }
  let mkF (pf : PreLieFlagDatum (0 : PrePoissonAlgebra k PUnit).preLie) :
      CharFreePrePoissonFlagDatum (0 : PrePoissonAlgebra k PUnit) :=
    have hp0 : ∀ u : PUnit, pf.p u = 0 := fun u ↦ by rw [Subsingleton.elim u 0, map_zero]
    have hq0 : ∀ u : PUnit, pf.q u = 0 := fun u ↦ by rw [Subsingleton.elim u 0, map_zero]
    { zinbielFlag := zf0, preLieFlag := pf
      tau_comm := fun _ _ ↦ rfl, omega_q := fun _ _ ↦ by simp [zf0]
      omega_q_sub_p := fun _ _ ↦ by simp [zf0, hq0]
      q_sub_p_k1_eq_omega_T := fun _ ↦ by simp [zf0]
      omega_T_eq_q_Q := fun _ ↦ by simp [zf0, hq0]
      omega_k2_add_q_P := fun _ ↦ by simp [zf0, hq0], Q_bracket := fun _ _ ↦ rfl
      T_sub_S_mul := fun _ _ ↦ rfl, S_sub_T_mul := fun _ _ ↦ rfl, Q_T_sub_S := fun _ ↦ rfl
      Q_S_sub_T := fun _ ↦ rfl, S_P_comm := fun _ ↦ rfl, S_a1_sub_P_a2 := rfl
      q_a1_eq_omega_a2 := by simp [zf0, hq0]
      two_p_a1_eq_two_omega_a2 := by simp [zf0, hp0]
      p_star := fun _ _ ↦ by simp [zf0, hp0]
      q_tau_add_omega := fun _ _ ↦ by simp [zf0, hq0]
      k2_omega_add_p_P_Q := fun _ ↦ by simp [zf0, hp0], omega_S := fun _ ↦ rfl
      T_star := fun _ _ ↦ rfl, Q_add_P_preLie := fun _ _ ↦ rfl, T_Q_add_P := fun _ ↦ rfl
      two_a1_preLie := fun _ ↦ rfl, two_T_a1 := rfl }
  refine ⟨mkF pf0, mkF pf1, ?_, ⟨0, 0, by simp [mkF, zf0], by simp [mkF, pf0, pf1]⟩⟩
  rintro ⟨_, _, _, _, δ, ε, hε0, _, _, _, _, _, _, hk2, _⟩
  simp [mkF, pf0, pf1] at hk2
  exact hε0 hk2.symm

end PrePoissonFlags

end Papers.arxiv_2504_15092
