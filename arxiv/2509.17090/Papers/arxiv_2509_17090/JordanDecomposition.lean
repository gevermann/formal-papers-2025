/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17090.UniversalEnvelopeIso

import Mathlib.Tactic.NoncommRing

/-!
# Standardness and Decomposition of Jordan Homomorphisms on `T_n^0(R)` (`arXiv:2509.17090v1`)

Formalization of Theorems 1–2, the structural
identities `(\ref{Eq1})`, `(\ref{Eq2})`, `(\ref{Eq3})`, and the semidirect decomposition from
Section 1 of `arXiv:2509.17090v1` (Oksana Bezushchak, *Jordan homomorphisms of triangular algebras
over noncommutative algebras*), over arbitrary characteristic and possibly noncommutative unital
`Φ`-algebras `R`:

1. **Theorem 1**: every `Φ`-linear Jordan homomorphism `φ : T_n(R) → B` into
   an associative (possibly non-unital) `Φ`-algebra `B` has standard restriction to `T_n^0(R)`,
   via `Papers.arxiv_2509_17090.symmDiagFactorization`.
2. **Symmetric-diagonal decomposition (`(\ref{Eq1})`, `(\ref{Eq2})`, `(\ref{Eq3})`, split)**:
   `S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` equals
   `\{d + d^{\mathrm{op}} \mid d \in \mathrm{Diag}(\Phi)\} + S_n(R) + S_n(R)^{\mathrm{op}}`
   and splits as `\mathrm{Diag}(\Phi) \ltimes (S_n(R) \oplus S_n(R)^{\mathrm{op}})`, while the
   left and right factor subalgebras `(\ref{Eq2})` and `(\ref{Eq3})` are isomorphic to `T_n^0(R)`
   and `(T_n^0(R))^{\mathrm{op}}`, respectively.
3. **Theorem 2**: every `Φ`-linear Jordan homomorphism `φ : T_n(R) → B`
   determines a unique `Φ`-algebra homomorphism `ψ₁ : T_n^0(R) →ₙₐ[Φ] B` and a unique
   `Φ`-algebra antihomomorphism `ψ₂ : T_n^0(R) →ₙₐ[Φ] Bᵐᵒᵖ` agreeing with `φ` on
   `\mathrm{Diag}(\Phi)`, mutually orthogonal on `S_n(R)`, and summing to `φ` on `S_n(R)`.

## Main declarations

* `Papers.arxiv_2509_17090.symmDiagFactorization`,
  `Papers.arxiv_2509_17090.jordanAlgHom_triZero_isStandard`,
  `Papers.arxiv_2509_17090.jordanAlgHom_triZero_existsUnique_factorization`: canonical
  factorization and Theorem 1.
* `Papers.arxiv_2509_17090.diagPhiInclTriZero`,
  `Papers.arxiv_2509_17090.symmDiagDiagPhiSubalgebra`,
  `Papers.arxiv_2509_17090.strictUpperLeftNonUnitalSubalgebra`,
  `Papers.arxiv_2509_17090.strictUpperRightNonUnitalSubalgebra`,
  `symmetricDiagSubalgebra_toSubmodule_eq_diag_sup_strictLeft_sup_strictRight`,
  `Papers.arxiv_2509_17090.mem_symmetricDiagSubalgebra_triZero_iff`,
  `Papers.arxiv_2509_17090.existsUnique_decomp_of_mem_symmetricDiagSubalgebra`: decomposition
  `(\ref{Eq1})`.
* `Papers.arxiv_2509_17090.leftFactorSubalgebra`,
  `Papers.arxiv_2509_17090.leftFactorSubalgebra_toSubmodule_eq_diag_sup_strictLeft`,
  `Papers.arxiv_2509_17090.triZeroAlgEquivLeftFactor`,
  `Papers.arxiv_2509_17090.rightFactorSubalgebra`,
  `Papers.arxiv_2509_17090.rightFactorSubalgebra_toSubmodule_eq_diag_sup_strictRight`,
  `Papers.arxiv_2509_17090.triZeroOpAlgEquivRightFactor`: factor subalgebras `(\ref{Eq2})`,
  `(\ref{Eq3})` and their isomorphisms with `T_n^0(R)` and `(T_n^0(R))^{\mathrm{op}}`.
* `Papers.arxiv_2509_17090.symmDiagToDiagAlgHom`,
  `Papers.arxiv_2509_17090.symmDiagOfDiagAlgHom`,
  `Papers.arxiv_2509_17090.symmDiagStrictLeftIdeal`,
  `Papers.arxiv_2509_17090.symmDiagStrictRightIdeal`,
  `Papers.arxiv_2509_17090.symmDiagStrictLeftNonUnitalSubalgebra`,
  `Papers.arxiv_2509_17090.symmDiagStrictRightNonUnitalSubalgebra`,
  `Papers.arxiv_2509_17090.symmDiagStrictLeftRingEquiv`,
  `Papers.arxiv_2509_17090.symmDiagStrictLeftLinearEquiv`,
  `Papers.arxiv_2509_17090.symmDiagStrictRightRingEquiv`,
  `Papers.arxiv_2509_17090.symmDiagStrictRightLinearEquiv`,
  `Papers.arxiv_2509_17090.symmDiag_semidirect_decomp`: internal semidirect splitting
  `\mathrm{Diag}(\Phi) \ltimes (S_n(R) \oplus S_n(R)^{\mathrm{op}})`.
* `Papers.arxiv_2509_17090.symmDiagLeftIncl`, `Papers.arxiv_2509_17090.symmDiagRightIncl`,
  `Papers.arxiv_2509_17090.triZeroHomPart`, `Papers.arxiv_2509_17090.triZeroAntiHomPart`,
  `Papers.arxiv_2509_17090.jordanAlgHom_triZero_existsUnique_decomposition`: canonical factor
  embeddings and Theorem 2.

## Source correspondence

* `Jordan_hom_triangular_alg.tex` (Sections 1 & 3):
  * `\label{main_th1}` (lines 145–147, 422–442):
    `Papers.arxiv_2509_17090.jordanAlgHom_triZero_isStandard`.
  * Semidirect decomposition (lines 159–163): `Papers.arxiv_2509_17090.symmDiagToDiagAlgHom`,
    `Papers.arxiv_2509_17090.symmDiagOfDiagAlgHom`,
    `Papers.arxiv_2509_17090.symmDiagStrictLeftIdeal`,
    `Papers.arxiv_2509_17090.symmDiagStrictRightIdeal`,
    `Papers.arxiv_2509_17090.symmDiagStrictLeftRingEquiv`,
    `Papers.arxiv_2509_17090.symmDiagStrictRightRingEquiv`,
    `Papers.arxiv_2509_17090.symmDiag_semidirect_decomp`.
  * `\label{Eq1}` (lines 446–450):
    `symmetricDiagSubalgebra_toSubmodule_eq_diag_sup_strictLeft_sup_strictRight`.
  * `\label{Eq2}` (lines 472–475):
    `Papers.arxiv_2509_17090.leftFactorSubalgebra_toSubmodule_eq_diag_sup_strictLeft`,
    `Papers.arxiv_2509_17090.triZeroAlgEquivLeftFactor`.
  * `\label{Eq3}` (lines 476–479):
    `Papers.arxiv_2509_17090.rightFactorSubalgebra_toSubmodule_eq_diag_sup_strictRight`,
    `Papers.arxiv_2509_17090.triZeroOpAlgEquivRightFactor`.
  * `\label{main_th2}` (lines 168–173, 444–496):
    `Papers.arxiv_2509_17090.jordanAlgHom_triZero_existsUnique_decomposition`.

## Formalization Notes

See `README.md#formalization-notes` for `Φ`-linearity of Jordan homomorphisms in Section 1
(without which both `\label{main_th1}` and `\label{main_th2}` fail in characteristic `2` and
characteristic `0`) and the minor proof-prose typos at lines 428–435 (`S\langle A \oplus
A^{\mathrm{op}}\rangle` vs `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle`) and lines 475/479
(`S_n(R)` and `S_n(R)^{\mathrm{op}}` vs `T_n^0(R)` and `(T_n^0(R))^{\mathrm{op}}`).
-/

@[expose] public section

namespace Papers.arxiv_2509_17090

open Matrix UniversalSpecialEnvelope

/-! ### 1. Theorem 1: standardness on `T_n^0(R)` -/

section Theorem1

variable {Φ n R B : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
  [NonUnitalRing B] [Module Φ B] [IsScalarTower Φ B B] [SMulCommClass Φ B B]

/-- Canonical factorization homomorphism
`S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle →ₙₐ[Φ] B` induced by a non-unital
`Φ`-linear Jordan homomorphism `φ : T_n(R) → B`. -/
noncomputable def symmDiagFactorization
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B :=
  ((UniversalSpecialEnvelope.liftNonUnital Φ φ).comp
    (NonUnitalSubalgebra.inclusion uZeroSubalgebra_le_uSubalgebra)).comp (piZeroSymm Φ n R)

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagFactorization`. -/
theorem symmDiagFactorization_def
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    (y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    symmDiagFactorization φ y =
      UniversalSpecialEnvelope.liftNonUnital Φ φ
        (NonUnitalSubalgebra.inclusion uZeroSubalgebra_le_uSubalgebra (piZeroSymm Φ n R y)) :=
  rfl

@[simp, grind =]
theorem symmDiagFactorization_symmDiagMap
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    (a : triZeroSubalgebra Φ n R) :
    symmDiagFactorization φ (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) = φ a.1 := by
  rw [symmDiagFactorization_def]
  change UniversalSpecialEnvelope.liftNonUnital Φ φ
    ⟨(piZeroSymm Φ n R (symmDiagMap Φ (triZeroSubalgebra Φ n R) a)).1, _⟩ = φ a.1
  simp only [piZeroSymm_symmDiagMap]
  exact liftNonUnital_u φ a.1

/-- For any associative unital `Φ`-algebra `R` over a commutative ring `Φ`, any finite linearly
ordered index type `n`, and any `Φ`-linear non-unital Jordan homomorphism `φ : T_n(R) → B` into an
associative (possibly non-unital) `Φ`-algebra `B`, the restriction of `φ` to `T_n^0(R)` is
standard. -/
theorem jordanAlgHom_triZero_isStandard
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    (φ.compAlgHom (triZeroSubalgebra Φ n R).val).IsStandard :=
  ⟨symmDiagFactorization φ, fun a ↦ symmDiagFactorization_symmDiagMap φ a⟩

/-- Unique factorization witnessing standardness of `φ|_{T_n^0(R)}`. -/
theorem jordanAlgHom_triZero_existsUnique_factorization
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    ∃! χ : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B,
      ∀ a : triZeroSubalgebra Φ n R, χ (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) = φ a.1 :=
  (jordanAlgHom_triZero_isStandard φ).existsUnique

end Theorem1

/-! ### 2. Subalgebras of `T_n^0(R) × (T_n^0(R))^{\mathrm{op}}` and `(\ref{Eq1})`–`(\ref{Eq3})` -/

section Equations

section SubobjectDefs

variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- Canonical `Φ`-algebra inclusion `\mathrm{Diag}(\Phi) →ₐ[Φ] T_n^0(R)`. -/
def diagPhiInclTriZero : diagPhiSubalgebra Φ n R →ₐ[Φ] triZeroSubalgebra Φ n R where
  toFun d := ⟨d.1, diagPhiSubalgebra_le_triZeroSubalgebra d.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

/-- Explicit definition of `Papers.arxiv_2509_17090.diagPhiInclTriZero`. -/
theorem diagPhiInclTriZero_def (d : diagPhiSubalgebra Φ n R) :
    (diagPhiInclTriZero Φ n R d : upperTriangularSubalgebra Φ n R) = d.1 := rfl

@[simp, grind =]
theorem coe_diagPhiInclTriZero (d : diagPhiSubalgebra Φ n R) :
    (diagPhiInclTriZero Φ n R d : upperTriangularSubalgebra Φ n R) = d.1 := rfl

/-- Symmetric diagonal `\mathrm{Diag}(\Phi)` subalgebra `\{d + d^{\mathrm{op}} \mid d \in
\mathrm{Diag}(\Phi)\}` inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
def symmDiagDiagPhiSubalgebra :
    Subalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | ∃ d : diagPhiSubalgebra Φ n R,
    p = symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d)}
  mul_mem' := by
    rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
    refine ⟨d₁ * d₂, Prod.ext rfl ?_⟩
    rw [Prod.snd_mul, symmDiagPair_snd, symmDiagPair_snd, ← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (Subtype.ext (diagPhiSubalgebra_comm d₂.2 d₁.2))
  add_mem' := by rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩; exact ⟨d₁ + d₂, Prod.ext rfl rfl⟩
  algebraMap_mem' r := ⟨algebraMap Φ (diagPhiSubalgebra Φ n R) r,
    Prod.ext (AlgHom.commutes (diagPhiInclTriZero Φ n R) r).symm
      (congrArg MulOpposite.op (AlgHom.commutes (diagPhiInclTriZero Φ n R) r).symm)⟩

/-- Explicit definition of `Papers.arxiv_2509_17090.symmDiagDiagPhiSubalgebra`. -/
theorem symmDiagDiagPhiSubalgebra_def :
    (symmDiagDiagPhiSubalgebra Φ n R :
        Set (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) =
      {p | ∃ d : diagPhiSubalgebra Φ n R,
        p = symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d)} := rfl

/-- The strictly upper-triangular left summand `S_n(R) \times \{0\}` inside
`T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
def strictUpperLeftNonUnitalSubalgebra :
    NonUnitalSubalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | p.1.1 ∈ strictUpperIdeal Φ n R ∧ p.2 = 0}
  zero_mem' := ⟨(strictUpperIdeal Φ n R).zero_mem, rfl⟩
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, rfl⟩ ⟨ha₂, rfl⟩
    exact ⟨(strictUpperIdeal Φ n R).add_mem ha₁ ha₂, add_zero 0⟩
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha₁, rfl⟩ ⟨ha₂, rfl⟩
    exact ⟨(strictUpperIdeal Φ n R).mul_mem_left a₁.1 a₂.1 ha₂, mul_zero 0⟩
  smul_mem' c := by
    rintro ⟨a, b⟩ ⟨ha, rfl⟩
    exact ⟨strictUpperIdeal_smul_mem c ha, smul_zero c⟩

/-- Explicit definition of `Papers.arxiv_2509_17090.strictUpperLeftNonUnitalSubalgebra`. -/
theorem strictUpperLeftNonUnitalSubalgebra_def :
    (strictUpperLeftNonUnitalSubalgebra Φ n R :
        Set (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) =
      {p | p.1.1 ∈ strictUpperIdeal Φ n R ∧ p.2 = 0} := rfl

/-- The strictly upper-triangular right summand `\{0\} \times S_n(R)^{\mathrm{op}}` inside
`T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
def strictUpperRightNonUnitalSubalgebra :
    NonUnitalSubalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | p.1 = 0 ∧ (MulOpposite.unop p.2).1 ∈ strictUpperIdeal Φ n R}
  zero_mem' := ⟨rfl, (strictUpperIdeal Φ n R).zero_mem⟩
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨rfl, hb₁⟩ ⟨rfl, hb₂⟩
    exact ⟨add_zero 0, (strictUpperIdeal Φ n R).add_mem hb₁ hb₂⟩
  mul_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨rfl, hb₁⟩ ⟨rfl, hb₂⟩
    exact ⟨mul_zero 0, (strictUpperIdeal Φ n R).mul_mem_left _ _ hb₁⟩
  smul_mem' c := by
    rintro ⟨a, b⟩ ⟨rfl, hb⟩
    exact ⟨smul_zero c, strictUpperIdeal_smul_mem c hb⟩

/-- Explicit definition of `Papers.arxiv_2509_17090.strictUpperRightNonUnitalSubalgebra`. -/
theorem strictUpperRightNonUnitalSubalgebra_def :
    (strictUpperRightNonUnitalSubalgebra Φ n R :
        Set (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) =
      {p | p.1 = 0 ∧ (MulOpposite.unop p.2).1 ∈ strictUpperIdeal Φ n R} := rfl

/-- The left factor subalgebra `\{(a, \mathrm{diag}(a)^{\mathrm{op}}) \mid a \in T_n^0(R)\}`
inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
def leftFactorSubalgebra :
    Subalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | p.2 = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1))}
  mul_mem' {p q} hp hq := by
    change p.2 * q.2 = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (p.1 * q.1)))
    rw [hp, hq, ← MulOpposite.op_mul, map_mul, map_mul]
    exact congrArg MulOpposite.op (Subtype.ext (diagPhiSubalgebra_comm
      (diagPartZeroAlgHom q.1).2 (diagPartZeroAlgHom p.1).2))
  add_mem' {p q} hp hq := by
    change p.2 + q.2 = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (p.1 + q.1)))
    rw [hp, hq, ← MulOpposite.op_add, map_add, map_add]
  algebraMap_mem' r := by
    change MulOpposite.op (algebraMap Φ (triZeroSubalgebra Φ n R) r) =
      MulOpposite.op (diagPhiInclTriZero Φ n R
        (diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r)))
    rw [AlgHom.commutes, AlgHom.commutes]

/-- Explicit definition of `Papers.arxiv_2509_17090.leftFactorSubalgebra`. -/
theorem leftFactorSubalgebra_def :
    (leftFactorSubalgebra Φ n R :
        Set (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) =
      {p | p.2 = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1))} := rfl

/-- The right factor subalgebra `\{(\mathrm{diag}(b), b^{\mathrm{op}}) \mid b \in T_n^0(R)\}`
inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
def rightFactorSubalgebra :
    Subalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | p.1 = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2))}
  mul_mem' {p q} hp hq := by
    change p.1 * q.1 =
      diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop (p.2 * q.2)))
    rw [hp, hq, MulOpposite.unop_mul, map_mul, map_mul]
    exact Subtype.ext (diagPhiSubalgebra_comm
      (diagPartZeroAlgHom (MulOpposite.unop p.2)).2
      (diagPartZeroAlgHom (MulOpposite.unop q.2)).2)
  add_mem' {p q} hp hq := by
    change p.1 + q.1 =
      diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop (p.2 + q.2)))
    rw [hp, hq, MulOpposite.unop_add, map_add, map_add]
  algebraMap_mem' r := by
    change algebraMap Φ (triZeroSubalgebra Φ n R) r =
      diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r))
    rw [AlgHom.commutes, AlgHom.commutes]

/-- Explicit definition of `Papers.arxiv_2509_17090.rightFactorSubalgebra`. -/
theorem rightFactorSubalgebra_def :
    (rightFactorSubalgebra Φ n R :
        Set (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) =
      {p | p.1 = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2))} := rfl

private def symmDiagEqualDiagSubalgebra :
    Subalgebra Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) where
  carrier := {p | diagPartZeroAlgHom p.1 = diagPartZeroAlgHom (MulOpposite.unop p.2)}
  mul_mem' {p q} hp hq := by
    change diagPartZeroAlgHom (p.1 * q.1) = diagPartZeroAlgHom (MulOpposite.unop (p.2 * q.2))
    rw [MulOpposite.unop_mul, map_mul, map_mul, hp, hq]
    exact Subtype.ext (diagPhiSubalgebra_comm
      (diagPartZeroAlgHom (MulOpposite.unop p.2)).2
      (diagPartZeroAlgHom (MulOpposite.unop q.2)).2)
  add_mem' {p q} hp hq := by
    change diagPartZeroAlgHom (p.1 + q.1) = diagPartZeroAlgHom (MulOpposite.unop (p.2 + q.2))
    rw [MulOpposite.unop_add, map_add, map_add, hp, hq]
  algebraMap_mem' r := by
    change diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r) =
      diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r)
    rfl

end SubobjectDefs

section EqProofs

variable {Φ n R : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

private lemma diagPartZeroAlgHom_eq_zero_iff {a : triZeroSubalgebra Φ n R} :
    diagPartZeroAlgHom a = 0 ↔ a.1 ∈ strictUpperIdeal Φ n R :=
  (RingHom.mem_ker (f := diagPartZeroAlgHom)).symm.trans mem_ker_diagPartZeroAlgHom_iff

@[simp]
theorem diagPartZeroAlgHom_diagPhiInclTriZero (d : diagPhiSubalgebra Φ n R) :
    diagPartZeroAlgHom (diagPhiInclTriZero Φ n R d) = d :=
  diagPartZeroAlgHom_idem d.2

@[simp, grind =]
theorem mem_symmDiagDiagPhiSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ symmDiagDiagPhiSubalgebra Φ n R ↔
      ∃ d : diagPhiSubalgebra Φ n R,
        p = symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d) := Iff.rfl

@[simp, grind =]
theorem mem_strictUpperLeftNonUnitalSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ strictUpperLeftNonUnitalSubalgebra Φ n R ↔ p.1.1 ∈ strictUpperIdeal Φ n R ∧ p.2 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem mem_strictUpperRightNonUnitalSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ strictUpperRightNonUnitalSubalgebra Φ n R ↔
      p.1 = 0 ∧ (MulOpposite.unop p.2).1 ∈ strictUpperIdeal Φ n R := Iff.rfl

@[simp, grind =]
theorem mem_leftFactorSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ leftFactorSubalgebra Φ n R ↔
      p.2 = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1)) := Iff.rfl

@[simp, grind =]
theorem mem_rightFactorSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ rightFactorSubalgebra Φ n R ↔
      p.1 = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2)) := Iff.rfl

/-- Inclusion of `symmDiagDiagPhiSubalgebra Φ n R` into
`symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`. -/
theorem symmDiagDiagPhiSubalgebra_le_symmetricDiagSubalgebra :
    symmDiagDiagPhiSubalgebra Φ n R ≤ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) := by
  rintro p ⟨d, rfl⟩
  exact symmDiagPair_mem_symmetricDiagSubalgebra Φ (diagPhiInclTriZero Φ n R d)

private lemma coe_sum_triZero {ι : Type*} (s : Finset ι) (g : ι → triZeroSubalgebra Φ n R) :
    ((∑ i ∈ s, g i : triZeroSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) =
      ∑ i ∈ s, (g i : upperTriangularSubalgebra Φ n R) :=
  map_sum (triZeroSubalgebra Φ n R).val g s

/-- Any strictly upper-triangular matrix embeds as `(s, 0)` in
`symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`. -/
theorem strictUpperLeft_mem_symmetricDiagSubalgebra {s : triZeroSubalgebra Φ n R}
    (hs : s.1 ∈ strictUpperIdeal Φ n R) :
    (s, (0 : (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) ∈
      symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) := by
  let S := symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)
  let term (i j : n) : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ :=
    if hij : i < j then
      (⟨triSingle Φ hij.le (s.1.1 i j), triSingle_mem_triZeroSubalgebra_of_lt hij (s.1.1 i j)⟩, 0)
    else 0
  have hterm : ∀ i j : n, term i j ∈ S := fun i j ↦ by
    dsimp only [term]
    split_ifs with hij
    · let ei : triZeroSubalgebra Φ n R := ⟨diagIdem Φ R i, diagIdem_mem_triZeroSubalgebra i⟩
      let tij : triZeroSubalgebra Φ n R :=
        ⟨triSingle Φ hij.le (s.1.1 i j), triSingle_mem_triZeroSubalgebra_of_lt hij (s.1.1 i j)⟩
      have heq : symmDiagPair _ ei * symmDiagPair _ tij = (tij, 0) :=
        Prod.ext (Subtype.ext (diagIdem_mul_triSingle_same hij.le (s.1.1 i j)))
          (congrArg MulOpposite.op (Subtype.ext
            (triSingle_mul_diagIdem_of_ne hij.le hij.ne.symm (s.1.1 i j))))
      rw [← heq]
      exact S.mul_mem (symmDiagPair_mem_symmetricDiagSubalgebra Φ ei)
        (symmDiagPair_mem_symmetricDiagSubalgebra Φ tij)
    · exact S.zero_mem
  have hsum : (s, (0 : (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) = ∑ i : n, ∑ j : n, term i j := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [Prod.fst_sum, coe_sum_triZero]
      refine (strictUpperIdeal_eq_sum_triSingle hs).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Prod.fst_sum, coe_sum_triZero]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; split_ifs <;> rfl
    · rw [Prod.snd_sum]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        rw [Prod.snd_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by dsimp only [term]; split_ifs <;> rfl).symm
  rw [hsum]
  exact S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ hterm i j

/-- Inclusion `(strictUpperLeftNonUnitalSubalgebra Φ n R).toSubmodule ≤
(symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).toSubmodule`. -/
theorem strictUpperLeft_toSubmodule_le_symmetricDiagSubalgebra :
    (strictUpperLeftNonUnitalSubalgebra Φ n R).toSubmodule ≤
      (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).toSubmodule := by
  rintro ⟨s, b⟩ ⟨hs, rfl⟩
  exact strictUpperLeft_mem_symmetricDiagSubalgebra hs

/-- Any strictly upper-triangular matrix embeds as `(0, op s)` in
`symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`. -/
theorem strictUpperRight_mem_symmetricDiagSubalgebra {s : triZeroSubalgebra Φ n R}
    (hs : s.1 ∈ strictUpperIdeal Φ n R) :
    ((0 : triZeroSubalgebra Φ n R), MulOpposite.op s) ∈
      symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) :=
  prodOpSwap_mem_symmetricDiagSubalgebra Φ (A := triZeroSubalgebra Φ n R)
    (strictUpperLeft_mem_symmetricDiagSubalgebra hs)

/-- Inclusion `(strictUpperRightNonUnitalSubalgebra Φ n R).toSubmodule ≤
(symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).toSubmodule`. -/
theorem strictUpperRight_toSubmodule_le_symmetricDiagSubalgebra :
    (strictUpperRightNonUnitalSubalgebra Φ n R).toSubmodule ≤
      (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).toSubmodule := by
  rintro ⟨a, b⟩ ⟨rfl, hb⟩
  simpa using strictUpperRight_mem_symmetricDiagSubalgebra hb

/-- Any element `p` with equal `\mathrm{Diag}(\Phi)` parts decomposes into
`symmDiagPair _ d + (s₁, 0) + (0, op s₂)`. -/
theorem symmDiag_triZero_decomp_of_diag_eq
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ}
    (hdiag : diagPartZeroAlgHom p.1 = diagPartZeroAlgHom (MulOpposite.unop p.2)) :
    p = symmDiagPair (triZeroSubalgebra Φ n R)
        (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1)) +
      (p.1 - diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1), 0) +
      (0, MulOpposite.op (MulOpposite.unop p.2 -
        diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2)))) ∧
    (p.1 - diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1)).1 ∈ strictUpperIdeal Φ n R ∧
    (MulOpposite.unop p.2 - diagPhiInclTriZero Φ n R
      (diagPartZeroAlgHom (MulOpposite.unop p.2))).1 ∈ strictUpperIdeal Φ n R := by
  refine ⟨Prod.ext ?_ (MulOpposite.unop_injective ?_),
    sub_diagPartZeroAlgHom_mem_strictUpperIdeal p.1,
    sub_diagPartZeroAlgHom_mem_strictUpperIdeal (MulOpposite.unop p.2)⟩
  · simp [symmDiagPair_fst]
  · simp [symmDiagPair_snd, hdiag]

/-- Membership criterion for `symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`: an element
`(a, op b)` lies in `S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` if and only if
`a` and `b` have identical `\mathrm{Diag}(\Phi)` diagonal parts. -/
theorem mem_symmetricDiagSubalgebra_triZero_iff
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ} :
    p ∈ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) ↔
      diagPartZeroAlgHom p.1 = diagPartZeroAlgHom (MulOpposite.unop p.2) := by
  refine ⟨fun hp ↦ ?_, fun hdiag ↦ ?_⟩
  · have hle : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) ≤
        symmDiagEqualDiagSubalgebra Φ n R :=
      Algebra.adjoin_le fun _ ⟨a, ha⟩ ↦ by subst ha; exact rfl
    exact hle hp
  · obtain ⟨hp_eq, hs₁, hs₂⟩ := symmDiag_triZero_decomp_of_diag_eq hdiag
    rw [hp_eq]
    refine (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).add_mem
      ((symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).add_mem
        (symmDiagPair_mem_symmetricDiagSubalgebra Φ _)
        (strictUpperLeft_mem_symmetricDiagSubalgebra hs₁))
      (strictUpperRight_mem_symmetricDiagSubalgebra hs₂)

/-- Inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`,
`S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle =
\{d + d^{\mathrm{op}} \mid d \in \mathrm{Diag}(\Phi)\} + S_n(R) + S_n(R)^{\mathrm{op}}` as
`Φ`-submodules. -/
theorem symmetricDiagSubalgebra_toSubmodule_eq_diag_sup_strictLeft_sup_strictRight :
    (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).toSubmodule =
      (symmDiagDiagPhiSubalgebra Φ n R).toSubmodule ⊔
        (strictUpperLeftNonUnitalSubalgebra Φ n R).toSubmodule ⊔
        (strictUpperRightNonUnitalSubalgebra Φ n R).toSubmodule := by
  refine le_antisymm ?_ (sup_le (sup_le symmDiagDiagPhiSubalgebra_le_symmetricDiagSubalgebra
    strictUpperLeft_toSubmodule_le_symmetricDiagSubalgebra)
    strictUpperRight_toSubmodule_le_symmetricDiagSubalgebra)
  intro p hp
  obtain ⟨hp_eq, hs₁, hs₂⟩ :=
    symmDiag_triZero_decomp_of_diag_eq (mem_symmetricDiagSubalgebra_triZero_iff.mp hp)
  rw [hp_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨diagPartZeroAlgHom p.1, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨hs₁, rfl⟩)))
    (Submodule.mem_sup_right ⟨rfl, by simpa using hs₂⟩)

/-- Uniqueness of the direct decomposition into `\mathrm{Diag}(\Phi)`, `S_n(R)`, and
`S_n(R)^{\mathrm{op}}` inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`. -/
theorem decomp_of_mem_symmetricDiagSubalgebra_unique
    {d₁ d₂ : diagPhiSubalgebra Φ n R} {s₁ s₁' s₂ s₂' : triZeroSubalgebra Φ n R}
    (hs₁ : s₁.1 ∈ strictUpperIdeal Φ n R) (hs₁' : s₁'.1 ∈ strictUpperIdeal Φ n R)
    (heq : symmDiagPair _ (diagPhiInclTriZero Φ n R d₁) + (s₁, 0) + (0, MulOpposite.op s₂) =
      symmDiagPair _ (diagPhiInclTriZero Φ n R d₂) + (s₁', 0) + (0, MulOpposite.op s₂')) :
    d₁ = d₂ ∧ s₁ = s₁' ∧ s₂ = s₂' := by
  have hfst : (diagPhiInclTriZero Φ n R d₁).1 + s₁.1 = (diagPhiInclTriZero Φ n R d₂).1 + s₁'.1 := by
    simpa [Subalgebra.coe_add] using
      congrArg (fun p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ ↦ p.1.1) heq
  have hsnd : (diagPhiInclTriZero Φ n R d₁).1 + s₂.1 = (diagPhiInclTriZero Φ n R d₂).1 + s₂'.1 := by
    simpa [Subalgebra.coe_add] using
      congrArg (fun p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ ↦
        (MulOpposite.unop p.2).1) heq
  obtain ⟨hd, hs1eq⟩ := diagPhi_add_strictUpper_unique d₁.2 d₂.2 hs₁ hs₁' hfst
  have hd_eq : d₁ = d₂ := Subtype.ext hd
  subst hd_eq
  exact ⟨rfl, Subtype.ext hs1eq, Subtype.ext (add_left_cancel hsnd)⟩

/-- Unique existence of the direct decomposition into `\mathrm{Diag}(\Phi)`, `S_n(R)`, and
`S_n(R)^{\mathrm{op}}` for any element of
`S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
theorem existsUnique_decomp_of_mem_symmetricDiagSubalgebra
    {p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ}
    (hp : p ∈ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    ∃! t : diagPhiSubalgebra Φ n R × triZeroSubalgebra Φ n R × triZeroSubalgebra Φ n R,
      t.2.1.1 ∈ strictUpperIdeal Φ n R ∧ t.2.2.1 ∈ strictUpperIdeal Φ n R ∧
      p = symmDiagPair _ (diagPhiInclTriZero Φ n R t.1) +
        (t.2.1, 0) + (0, MulOpposite.op t.2.2) := by
  obtain ⟨hp_eq, hs₁, hs₂⟩ :=
    symmDiag_triZero_decomp_of_diag_eq (mem_symmetricDiagSubalgebra_triZero_iff.mp hp)
  refine ⟨⟨diagPartZeroAlgHom p.1,
    p.1 - diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1),
    MulOpposite.unop p.2 - diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2))⟩,
    ⟨hs₁, hs₂, hp_eq⟩, ?_⟩
  rintro ⟨d', s₁', s₂'⟩ ⟨hs₁', _, heq'⟩
  obtain ⟨hd, hs1, hs2⟩ := decomp_of_mem_symmetricDiagSubalgebra_unique hs₁' hs₁
    (heq'.symm.trans hp_eq)
  exact Prod.ext hd (Prod.ext hs1 hs2)

/-- `leftFactorSubalgebra Φ n R ≤ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`. -/
theorem leftFactorSubalgebra_le_symmetricDiagSubalgebra :
    leftFactorSubalgebra Φ n R ≤ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) := by
  intro p hp
  rw [mem_leftFactorSubalgebra] at hp
  rw [mem_symmetricDiagSubalgebra_triZero_iff, hp, MulOpposite.unop_op,
    diagPartZeroAlgHom_diagPhiInclTriZero]

/-- `rightFactorSubalgebra Φ n R ≤ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)`. -/
theorem rightFactorSubalgebra_le_symmetricDiagSubalgebra :
    rightFactorSubalgebra Φ n R ≤ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) := by
  intro p hp
  rw [mem_rightFactorSubalgebra] at hp
  rw [mem_symmetricDiagSubalgebra_triZero_iff, hp, diagPartZeroAlgHom_diagPhiInclTriZero]

/-- Inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`, the left factor subalgebra equals
`\{d + d^{\mathrm{op}} \mid d \in \mathrm{Diag}(\Phi)\} + S_n(R)` as `Φ`-submodules. -/
theorem leftFactorSubalgebra_toSubmodule_eq_diag_sup_strictLeft :
    (leftFactorSubalgebra Φ n R).toSubmodule =
      (symmDiagDiagPhiSubalgebra Φ n R).toSubmodule ⊔
        (strictUpperLeftNonUnitalSubalgebra Φ n R).toSubmodule := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro p hp
    rw [Subalgebra.mem_toSubmodule, mem_leftFactorSubalgebra] at hp
    have hsplit : p = symmDiagPair (triZeroSubalgebra Φ n R)
          (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1)) +
        (p.1 - diagPhiInclTriZero Φ n R (diagPartZeroAlgHom p.1), 0) :=
      Prod.ext (by simp [symmDiagPair_fst]) (MulOpposite.unop_injective (by simp [hp]))
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨diagPartZeroAlgHom p.1, rfl⟩)
      (Submodule.mem_sup_right ⟨sub_diagPartZeroAlgHom_mem_strictUpperIdeal p.1, rfl⟩)
  · rintro _ ⟨d, rfl⟩
    change _ = MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom _))
    rw [symmDiagPair_fst, symmDiagPair_snd, diagPartZeroAlgHom_diagPhiInclTriZero]
  · rintro ⟨a, b⟩ ⟨ha, rfl⟩
    change (0 : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) = _
    rw [diagPartZeroAlgHom_eq_zero_iff.mpr ha, map_zero, MulOpposite.op_zero]

/-- Inside `T_n^0(R) \times (T_n^0(R))^{\mathrm{op}}`, the right factor subalgebra equals
`\{d + d^{\mathrm{op}} \mid d \in \mathrm{Diag}(\Phi)\} + S_n(R)^{\mathrm{op}}` as
`Φ`-submodules. -/
theorem rightFactorSubalgebra_toSubmodule_eq_diag_sup_strictRight :
    (rightFactorSubalgebra Φ n R).toSubmodule =
      (symmDiagDiagPhiSubalgebra Φ n R).toSubmodule ⊔
        (strictUpperRightNonUnitalSubalgebra Φ n R).toSubmodule := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro p hp
    rw [Subalgebra.mem_toSubmodule, mem_rightFactorSubalgebra] at hp
    have hsplit : p = symmDiagPair (triZeroSubalgebra Φ n R)
          (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2))) +
        (0, MulOpposite.op (MulOpposite.unop p.2 -
          diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop p.2)))) :=
      Prod.ext (by simp [hp, symmDiagPair_fst]) (MulOpposite.unop_injective (by simp))
    rw [hsplit]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left ⟨diagPartZeroAlgHom (MulOpposite.unop p.2), rfl⟩)
      (Submodule.mem_sup_right
        ⟨rfl, by simpa using sub_diagPartZeroAlgHom_mem_strictUpperIdeal (MulOpposite.unop p.2)⟩)
  · rintro _ ⟨d, rfl⟩
    change _ = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop _))
    rw [symmDiagPair_fst, symmDiagPair_snd, MulOpposite.unop_op,
      diagPartZeroAlgHom_diagPhiInclTriZero]
  · rintro ⟨a, b⟩ ⟨rfl, hb⟩
    change (0 : triZeroSubalgebra Φ n R) = _
    rw [diagPartZeroAlgHom_eq_zero_iff.mpr hb, map_zero]

variable (Φ n R)

/-- Canonical `Φ`-algebra isomorphism
`T_n^0(R) ≃ₐ[Φ] Papers.arxiv_2509_17090.leftFactorSubalgebra Φ n R`; unlike the strictly
upper-triangular nilpotent ideal `S_n(R)`, this subalgebra is unital. -/
def triZeroAlgEquivLeftFactor : triZeroSubalgebra Φ n R ≃ₐ[Φ] leftFactorSubalgebra Φ n R where
  toFun a := ⟨(a, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a))), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (mem_leftFactorSubalgebra.mp p.2).symm)
  map_mul' a b := Subtype.ext (Prod.ext rfl <| by
    change MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (a * b))) =
      MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)) *
        MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom b))
    rw [← MulOpposite.op_mul, map_mul, map_mul]
    exact congrArg MulOpposite.op (Subtype.ext (diagPhiSubalgebra_comm
      (diagPartZeroAlgHom b).2 (diagPartZeroAlgHom a).2).symm))
  map_add' _ _ := Subtype.ext (Prod.ext rfl <| by
    simp only [Subalgebra.coe_add, Prod.snd_add, map_add, MulOpposite.op_add])
  commutes' r := Subtype.ext (Prod.ext rfl <| by
    change MulOpposite.op (diagPhiInclTriZero Φ n R
      (diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r))) =
      MulOpposite.op (algebraMap Φ (triZeroSubalgebra Φ n R) r)
    rw [AlgHom.commutes, AlgHom.commutes])

/-- Explicit formula for `Papers.arxiv_2509_17090.triZeroAlgEquivLeftFactor`. -/
theorem triZeroAlgEquivLeftFactor_def (a : triZeroSubalgebra Φ n R) :
    (triZeroAlgEquivLeftFactor Φ n R a :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (a, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a))) := rfl

@[simp, grind =]
theorem coe_triZeroAlgEquivLeftFactor_apply (a : triZeroSubalgebra Φ n R) :
    (triZeroAlgEquivLeftFactor Φ n R a :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (a, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a))) := rfl

@[simp, grind =]
theorem triZeroAlgEquivLeftFactor_symm_apply (p : leftFactorSubalgebra Φ n R) :
    (triZeroAlgEquivLeftFactor Φ n R).symm p = p.1.1 := rfl

/-- Canonical `Φ`-algebra isomorphism
`(T_n^0(R))^{\mathrm{op}} ≃ₐ[Φ] Papers.arxiv_2509_17090.rightFactorSubalgebra Φ n R`; unlike
the opposite nilpotent ideal `S_n(R)^{\mathrm{op}}`, this subalgebra is unital. -/
def triZeroOpAlgEquivRightFactor :
    (triZeroSubalgebra Φ n R)ᵐᵒᵖ ≃ₐ[Φ] rightFactorSubalgebra Φ n R where
  toFun b := ⟨(diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b)), b), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext (mem_rightFactorSubalgebra.mp p.2).symm rfl)
  map_mul' b₁ b₂ := Subtype.ext (Prod.ext (by
    change diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop (b₁ * b₂))) =
      diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b₁)) *
        diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b₂))
    rw [MulOpposite.unop_mul, map_mul, map_mul]
    exact Subtype.ext (diagPhiSubalgebra_comm
      (diagPartZeroAlgHom (MulOpposite.unop b₁)).2
      (diagPartZeroAlgHom (MulOpposite.unop b₂)).2).symm) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (by
    simp only [Subalgebra.coe_add, Prod.fst_add, MulOpposite.unop_add, map_add]) rfl)
  commutes' r := Subtype.ext (Prod.ext (by
    change diagPhiInclTriZero Φ n R
      (diagPartZeroAlgHom (algebraMap Φ (triZeroSubalgebra Φ n R) r)) =
      algebraMap Φ (triZeroSubalgebra Φ n R) r
    rw [AlgHom.commutes, AlgHom.commutes]) rfl)

/-- Explicit formula for `Papers.arxiv_2509_17090.triZeroOpAlgEquivRightFactor`. -/
theorem triZeroOpAlgEquivRightFactor_def (b : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) :
    (triZeroOpAlgEquivRightFactor Φ n R b :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b)), b) := rfl

@[simp, grind =]
theorem coe_triZeroOpAlgEquivRightFactor_apply (b : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) :
    (triZeroOpAlgEquivRightFactor Φ n R b :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b)), b) := rfl

@[simp, grind =]
theorem triZeroOpAlgEquivRightFactor_symm_apply (p : rightFactorSubalgebra Φ n R) :
    (triZeroOpAlgEquivRightFactor Φ n R).symm p = p.1.2 := rfl

end EqProofs

/-! ### 3. Semidirect splitting `\mathrm{Diag}(\Phi) \ltimes (S_n \oplus S_n^{\mathrm{op}})` -/

section SemidirectSplitting

variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- Projection from `S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` onto
`\mathrm{Diag}(\Phi)`. -/
def symmDiagToDiagAlgHom :
    symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₐ[Φ] diagPhiSubalgebra Φ n R where
  toFun p := diagPartZeroAlgHom p.1.1
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' _ := by simp

/-- Canonical section `\mathrm{Diag}(\Phi) →ₐ[Φ]
S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
def symmDiagOfDiagAlgHom :
    diagPhiSubalgebra Φ n R →ₐ[Φ] symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) where
  toFun d := ⟨symmDiagPair _ (diagPhiInclTriZero Φ n R d),
    symmDiagPair_mem_symmetricDiagSubalgebra Φ (diagPhiInclTriZero Φ n R d)⟩
  map_one' := Subtype.ext (Prod.ext rfl rfl)
  map_mul' d₁ d₂ := Subtype.ext (Prod.ext rfl (congrArg MulOpposite.op (Subtype.ext
    (diagPhiSubalgebra_comm d₂.2 d₁.2).symm)))
  map_zero' := Subtype.ext (Prod.ext rfl rfl)
  map_add' _ _ := Subtype.ext (Prod.ext rfl rfl)
  commutes' r := Subtype.ext (Prod.ext (AlgHom.commutes (diagPhiInclTriZero Φ n R) r)
    (congrArg MulOpposite.op (AlgHom.commutes (diagPhiInclTriZero Φ n R) r)))

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagToDiagAlgHom`. -/
theorem symmDiagToDiagAlgHom_def (p : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    symmDiagToDiagAlgHom Φ n R p = diagPartZeroAlgHom p.1.1 := rfl

@[simp, grind =]
theorem symmDiagToDiagAlgHom_apply (p : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    symmDiagToDiagAlgHom Φ n R p = diagPartZeroAlgHom p.1.1 := rfl

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagOfDiagAlgHom`. -/
theorem symmDiagOfDiagAlgHom_def (d : diagPhiSubalgebra Φ n R) :
    (symmDiagOfDiagAlgHom Φ n R d :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d) := rfl

@[simp, grind =]
theorem coe_symmDiagOfDiagAlgHom_apply (d : diagPhiSubalgebra Φ n R) :
    (symmDiagOfDiagAlgHom Φ n R d :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d) := rfl

/-- `Papers.arxiv_2509_17090.symmDiagOfDiagAlgHom` is a right inverse to
`Papers.arxiv_2509_17090.symmDiagToDiagAlgHom`. -/
theorem symmDiagToDiagAlgHom_symmDiagOfDiagAlgHom (d : diagPhiSubalgebra Φ n R) :
    symmDiagToDiagAlgHom Φ n R (symmDiagOfDiagAlgHom Φ n R d) = d :=
  diagPartZeroAlgHom_diagPhiInclTriZero d

/-- The two-sided ideal `S_n(R) \times \{0\}` inside
`S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
def symmDiagStrictLeftIdeal :
    TwoSidedIdeal (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :=
  TwoSidedIdeal.mk' {x | x.1 ∈ strictUpperLeftNonUnitalSubalgebra Φ n R}
    (strictUpperLeftNonUnitalSubalgebra Φ n R).zero_mem
    (fun ha hb ↦ (strictUpperLeftNonUnitalSubalgebra Φ n R).add_mem ha hb)
    (fun {x} hx ↦ ⟨(strictUpperIdeal Φ n R).neg_mem hx.1, neg_eq_zero.mpr hx.2⟩)
    (fun {x y} hy ↦ ⟨mem_strictUpperIdeal.mpr ((mem_strictUpperIdeal.mp hy.1).mul_left x.1.1.1.2),
      by change x.1.2 * y.1.2 = 0; rw [hy.2, mul_zero]⟩)
    (fun {x y} hx ↦ ⟨mem_strictUpperIdeal.mpr ((mem_strictUpperIdeal.mp hx.1).mul_right y.1.1.1.2),
      by change x.1.2 * y.1.2 = 0; rw [hx.2, zero_mul]⟩)

/-- The two-sided ideal `\{0\} \times S_n(R)^{\mathrm{op}}` inside
`S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
def symmDiagStrictRightIdeal :
    TwoSidedIdeal (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :=
  TwoSidedIdeal.mk' {x | x.1 ∈ strictUpperRightNonUnitalSubalgebra Φ n R}
    (strictUpperRightNonUnitalSubalgebra Φ n R).zero_mem
    (fun ha hb ↦ (strictUpperRightNonUnitalSubalgebra Φ n R).add_mem ha hb)
    (fun {x} hx ↦ ⟨neg_eq_zero.mpr hx.1, (strictUpperIdeal Φ n R).neg_mem (by simpa using hx.2)⟩)
    (fun {x y} hy ↦ ⟨by change x.1.1 * y.1.1 = 0; rw [hy.1, mul_zero],
      mem_strictUpperIdeal.mpr ((mem_strictUpperIdeal.mp hy.2).mul_right
        (MulOpposite.unop x.1.2).1.2)⟩)
    (fun {x y} hx ↦ ⟨by change x.1.1 * y.1.1 = 0; rw [hx.1, zero_mul],
      mem_strictUpperIdeal.mpr ((mem_strictUpperIdeal.mp hx.2).mul_left
        (MulOpposite.unop y.1.2).1.2)⟩)

section IdealAPI

variable {Φ n R}

@[simp, grind =]
theorem mem_symmDiagStrictLeftIdeal {x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)} :
    x ∈ symmDiagStrictLeftIdeal Φ n R ↔ x.1 ∈ strictUpperLeftNonUnitalSubalgebra Φ n R := by
  simp [symmDiagStrictLeftIdeal]

@[simp, grind =]
theorem mem_symmDiagStrictRightIdeal {x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)} :
    x ∈ symmDiagStrictRightIdeal Φ n R ↔ x.1 ∈ strictUpperRightNonUnitalSubalgebra Φ n R := by
  simp [symmDiagStrictRightIdeal]

end IdealAPI

/-- The non-unital `Φ`-subalgebra corresponding to `symmDiagStrictLeftIdeal`. -/
def symmDiagStrictLeftNonUnitalSubalgebra :
    NonUnitalSubalgebra Φ (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) where
  carrier := symmDiagStrictLeftIdeal Φ n R
  zero_mem' := (symmDiagStrictLeftIdeal Φ n R).zero_mem
  add_mem' ha hb := (symmDiagStrictLeftIdeal Φ n R).add_mem ha hb
  mul_mem' {a} _ ha _ := (symmDiagStrictLeftIdeal Φ n R).mul_mem_right _ _ ha
  smul_mem' c {x} hx := by
    change c • x ∈ symmDiagStrictLeftIdeal Φ n R
    rw [mem_symmDiagStrictLeftIdeal, SetLike.val_smul]
    exact (strictUpperLeftNonUnitalSubalgebra Φ n R).smul_mem c
      (mem_symmDiagStrictLeftIdeal.mp hx)

/-- The non-unital `Φ`-subalgebra corresponding to `symmDiagStrictRightIdeal`. -/
def symmDiagStrictRightNonUnitalSubalgebra :
    NonUnitalSubalgebra Φ (symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) where
  carrier := symmDiagStrictRightIdeal Φ n R
  zero_mem' := (symmDiagStrictRightIdeal Φ n R).zero_mem
  add_mem' ha hb := (symmDiagStrictRightIdeal Φ n R).add_mem ha hb
  mul_mem' {a} _ ha _ := (symmDiagStrictRightIdeal Φ n R).mul_mem_right _ _ ha
  smul_mem' c {x} hx := by
    change c • x ∈ symmDiagStrictRightIdeal Φ n R
    rw [mem_symmDiagStrictRightIdeal, SetLike.val_smul]
    exact (strictUpperRightNonUnitalSubalgebra Φ n R).smul_mem c
      (mem_symmDiagStrictRightIdeal.mp hx)

variable {Φ n R}

@[simp, grind =]
theorem mem_symmDiagStrictLeftNonUnitalSubalgebra
    {x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)} :
    x ∈ symmDiagStrictLeftNonUnitalSubalgebra Φ n R ↔
      x.1 ∈ strictUpperLeftNonUnitalSubalgebra Φ n R :=
  mem_symmDiagStrictLeftIdeal

@[simp, grind =]
theorem mem_symmDiagStrictRightNonUnitalSubalgebra
    {x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)} :
    x ∈ symmDiagStrictRightNonUnitalSubalgebra Φ n R ↔
      x.1 ∈ strictUpperRightNonUnitalSubalgebra Φ n R :=
  mem_symmDiagStrictRightIdeal

/-- Mutual orthogonality of `symmDiagStrictLeftIdeal` and `symmDiagStrictRightIdeal`. -/
theorem symmDiagStrictLeftIdeal_mul_right_eq_zero
    {x y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)}
    (hx : x ∈ symmDiagStrictLeftIdeal Φ n R) (hy : y ∈ symmDiagStrictRightIdeal Φ n R) :
    x * y = 0 ∧ y * x = 0 := by
  rw [mem_symmDiagStrictLeftIdeal, mem_strictUpperLeftNonUnitalSubalgebra] at hx
  rw [mem_symmDiagStrictRightIdeal, mem_strictUpperRightNonUnitalSubalgebra] at hy
  exact ⟨Subtype.ext (Prod.ext (by simp [hy.1]) (by simp [hx.2])),
    Subtype.ext (Prod.ext (by simp [hy.1]) (by simp [hx.2]))⟩

/-- `symmDiagStrictLeftIdeal Φ n R` and `symmDiagStrictRightIdeal Φ n R` intersect trivially. -/
theorem disjoint_symmDiagStrictLeftIdeal_rightIdeal :
    Disjoint (symmDiagStrictLeftIdeal Φ n R) (symmDiagStrictRightIdeal Φ n R) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rw [TwoSidedIdeal.mem_inf, mem_symmDiagStrictLeftIdeal, mem_symmDiagStrictRightIdeal] at hx
  exact Subtype.ext (Prod.ext hx.2.1 hx.1.2)

/-- The kernel of `Papers.arxiv_2509_17090.symmDiagToDiagAlgHom` splits as
`symmDiagStrictLeftIdeal Φ n R ⊔ symmDiagStrictRightIdeal Φ n R`. -/
theorem symmDiagStrictLeftIdeal_sup_rightIdeal_eq_ker :
    symmDiagStrictLeftIdeal Φ n R ⊔ symmDiagStrictRightIdeal Φ n R =
      TwoSidedIdeal.ker (symmDiagToDiagAlgHom Φ n R) := by
  apply le_antisymm
  · refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [TwoSidedIdeal.mem_ker, symmDiagToDiagAlgHom_apply, diagPartZeroAlgHom_eq_zero_iff]
      exact (mem_symmDiagStrictLeftIdeal.mp hx).1
    · rw [TwoSidedIdeal.mem_ker, symmDiagToDiagAlgHom_apply,
        mem_symmetricDiagSubalgebra_triZero_iff.mp x.2, diagPartZeroAlgHom_eq_zero_iff]
      exact (mem_symmDiagStrictRightIdeal.mp hx).2
  · intro x hx
    rw [TwoSidedIdeal.mem_ker, symmDiagToDiagAlgHom_apply, diagPartZeroAlgHom_eq_zero_iff] at hx
    have hdx : diagPartZeroAlgHom x.1.1 = 0 := diagPartZeroAlgHom_eq_zero_iff.mpr hx
    have hdy : diagPartZeroAlgHom (MulOpposite.unop x.1.2) = 0 :=
      (mem_symmetricDiagSubalgebra_triZero_iff.mp x.2).symm.trans hdx
    let xl : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) :=
      ⟨(x.1.1, 0), strictUpperLeft_mem_symmetricDiagSubalgebra hx⟩
    let xr : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) :=
      ⟨(0, x.1.2), by
        simpa [MulOpposite.op_unop] using
          strictUpperRight_mem_symmetricDiagSubalgebra (diagPartZeroAlgHom_eq_zero_iff.mp hdy)⟩
    have hsum : x = xl + xr := Subtype.ext (Prod.ext (add_zero _).symm (zero_add _).symm)
    rw [hsum]
    exact (symmDiagStrictLeftIdeal Φ n R ⊔ symmDiagStrictRightIdeal Φ n R).add_mem
      (TwoSidedIdeal.mem_sup_left (mem_symmDiagStrictLeftIdeal.mpr ⟨hx, rfl⟩))
      (TwoSidedIdeal.mem_sup_right (mem_symmDiagStrictRightIdeal.mpr
        ⟨rfl, diagPartZeroAlgHom_eq_zero_iff.mp hdy⟩))

variable (Φ n R)

/-- Ring equivalence between `symmDiagStrictLeftNonUnitalSubalgebra Φ n R` and `S_n(R)`. -/
def symmDiagStrictLeftRingEquiv :
    symmDiagStrictLeftNonUnitalSubalgebra Φ n R ≃+* strictUpperNonUnitalSubalgebra Φ n R where
  toFun x := ⟨x.1.1.1.1, mem_strictUpperNonUnitalSubalgebra.mpr
    (mem_strictUpperIdeal.mp (mem_symmDiagStrictLeftIdeal.mp x.2).1)⟩
  invFun s :=
    ⟨⟨(⟨s.1, strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra s.2⟩, 0),
      strictUpperLeft_mem_symmetricDiagSubalgebra (mem_strictUpperIdeal.mpr s.2)⟩,
      mem_symmDiagStrictLeftIdeal.mpr ⟨mem_strictUpperIdeal.mpr s.2, rfl⟩⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext rfl)
    (mem_symmDiagStrictLeftIdeal.mp x.2).2.symm))
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- `Φ`-linear equivalence between `symmDiagStrictLeftNonUnitalSubalgebra Φ n R` and `S_n(R)`. -/
def symmDiagStrictLeftLinearEquiv :
    symmDiagStrictLeftNonUnitalSubalgebra Φ n R ≃ₗ[Φ] strictUpperNonUnitalSubalgebra Φ n R where
  __ := symmDiagStrictLeftRingEquiv Φ n R
  map_smul' _ _ := Subtype.ext rfl

/-- Explicit coercion of `Papers.arxiv_2509_17090.symmDiagStrictLeftRingEquiv`. -/
theorem symmDiagStrictLeftRingEquiv_def (x : symmDiagStrictLeftNonUnitalSubalgebra Φ n R) :
    (symmDiagStrictLeftRingEquiv Φ n R x : upperTriangularSubalgebra Φ n R) = x.1.1.1.1 := rfl

@[simp, grind =]
theorem symmDiagStrictLeftRingEquiv_apply (x : symmDiagStrictLeftNonUnitalSubalgebra Φ n R) :
    (symmDiagStrictLeftRingEquiv Φ n R x : upperTriangularSubalgebra Φ n R) = x.1.1.1.1 := rfl

@[simp, grind =]
theorem symmDiagStrictLeftRingEquiv_symm_apply (s : strictUpperNonUnitalSubalgebra Φ n R) :
    ((symmDiagStrictLeftRingEquiv Φ n R).symm s :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (⟨s.1, strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra s.2⟩, 0) := rfl

@[simp, grind =]
theorem symmDiagStrictLeftLinearEquiv_apply (x : symmDiagStrictLeftNonUnitalSubalgebra Φ n R) :
    (symmDiagStrictLeftLinearEquiv Φ n R x : upperTriangularSubalgebra Φ n R) = x.1.1.1.1 := rfl

@[simp, grind =]
theorem symmDiagStrictLeftLinearEquiv_symm_apply (s : strictUpperNonUnitalSubalgebra Φ n R) :
    ((symmDiagStrictLeftLinearEquiv Φ n R).symm s :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (⟨s.1, strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra s.2⟩, 0) := rfl

/-- Ring equivalence between `symmDiagStrictRightNonUnitalSubalgebra Φ n R` and
`(S_n(R))^{\mathrm{op}}`. -/
def symmDiagStrictRightRingEquiv :
    symmDiagStrictRightNonUnitalSubalgebra Φ n R ≃+*
      (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨(MulOpposite.unop x.1.1.2).1, mem_strictUpperNonUnitalSubalgebra.mpr
    (mem_strictUpperIdeal.mp (mem_symmDiagStrictRightIdeal.mp x.2).2)⟩
  invFun s :=
    ⟨⟨(0, MulOpposite.op ⟨(MulOpposite.unop s).1,
        strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra (MulOpposite.unop s).2⟩),
      strictUpperRight_mem_symmetricDiagSubalgebra
        (mem_strictUpperIdeal.mpr (MulOpposite.unop s).2)⟩,
      mem_symmDiagStrictRightIdeal.mpr ⟨rfl, mem_strictUpperIdeal.mpr (MulOpposite.unop s).2⟩⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext
    (mem_symmDiagStrictRightIdeal.mp x.2).1.symm
    (MulOpposite.unop_injective (Subtype.ext rfl))))
  right_inv _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_mul' _ _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_add' _ _ := MulOpposite.unop_injective (Subtype.ext rfl)

/-- `Φ`-linear equivalence between `symmDiagStrictRightNonUnitalSubalgebra Φ n R` and
`(S_n(R))^{\mathrm{op}}`. -/
def symmDiagStrictRightLinearEquiv :
    symmDiagStrictRightNonUnitalSubalgebra Φ n R ≃ₗ[Φ]
      (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ where
  __ := symmDiagStrictRightRingEquiv Φ n R
  map_smul' _ _ := MulOpposite.unop_injective (Subtype.ext rfl)

/-- Explicit coercion of `Papers.arxiv_2509_17090.symmDiagStrictRightRingEquiv`. -/
theorem symmDiagStrictRightRingEquiv_def (x : symmDiagStrictRightNonUnitalSubalgebra Φ n R) :
    ((MulOpposite.unop (symmDiagStrictRightRingEquiv Φ n R x) :
        strictUpperNonUnitalSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) =
      (MulOpposite.unop x.1.1.2).1 := rfl

@[simp, grind =]
theorem symmDiagStrictRightRingEquiv_apply (x : symmDiagStrictRightNonUnitalSubalgebra Φ n R) :
    ((MulOpposite.unop (symmDiagStrictRightRingEquiv Φ n R x) :
        strictUpperNonUnitalSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) =
      (MulOpposite.unop x.1.1.2).1 := rfl

@[simp, grind =]
theorem symmDiagStrictRightRingEquiv_symm_apply
    (s : (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ) :
    ((symmDiagStrictRightRingEquiv Φ n R).symm s :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (0, MulOpposite.op ⟨(MulOpposite.unop s).1,
        strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra (MulOpposite.unop s).2⟩) := rfl

@[simp, grind =]
theorem symmDiagStrictRightLinearEquiv_apply (x : symmDiagStrictRightNonUnitalSubalgebra Φ n R) :
    ((MulOpposite.unop (symmDiagStrictRightLinearEquiv Φ n R x) :
        strictUpperNonUnitalSubalgebra Φ n R) : upperTriangularSubalgebra Φ n R) =
      (MulOpposite.unop x.1.1.2).1 := rfl

@[simp, grind =]
theorem symmDiagStrictRightLinearEquiv_symm_apply
    (s : (strictUpperNonUnitalSubalgebra Φ n R)ᵐᵒᵖ) :
    ((symmDiagStrictRightLinearEquiv Φ n R).symm s :
        triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (0, MulOpposite.op ⟨(MulOpposite.unop s).1,
        strictUpperNonUnitalSubalgebra_le_triZeroSubalgebra (MulOpposite.unop s).2⟩) := rfl

/-- Semidirect splitting of `S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` as the
direct sum of the `\mathrm{Diag}(\Phi)` subalgebra section and the split ideal
`S_n(R) \oplus S_n(R)^{\mathrm{op}}`. -/
theorem symmDiag_semidirect_decomp (p : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    ∃! t : diagPhiSubalgebra Φ n R ×
        symmDiagStrictLeftNonUnitalSubalgebra Φ n R ×
        symmDiagStrictRightNonUnitalSubalgebra Φ n R,
      p = symmDiagOfDiagAlgHom Φ n R t.1 + t.2.1.1 + t.2.2.1 := by
  obtain ⟨⟨d, s₁, s₂⟩, ⟨hs₁, hs₂, hp_eq⟩, huniq⟩ :=
    existsUnique_decomp_of_mem_symmetricDiagSubalgebra p.2
  let xl0 : symmDiagStrictLeftNonUnitalSubalgebra Φ n R :=
    ⟨⟨(s₁, 0), strictUpperLeft_mem_symmetricDiagSubalgebra hs₁⟩,
      mem_symmDiagStrictLeftIdeal.mpr ⟨hs₁, rfl⟩⟩
  let xr0 : symmDiagStrictRightNonUnitalSubalgebra Φ n R :=
    ⟨⟨(0, MulOpposite.op s₂), strictUpperRight_mem_symmetricDiagSubalgebra hs₂⟩,
      mem_symmDiagStrictRightIdeal.mpr ⟨rfl, hs₂⟩⟩
  refine ⟨⟨d, xl0, xr0⟩, Subtype.ext ?_, ?_⟩
  · have hsum : (symmDiagOfDiagAlgHom Φ n R d + xl0.1 + xr0.1 :
        symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)).1 =
        (symmDiagOfDiagAlgHom Φ n R d).1 + xl0.1.1 + xr0.1.1 := by
      simp only [Subalgebra.coe_add]
    rw [hsum]
    exact hp_eq
  · rintro ⟨d', ⟨xl, hxl⟩, ⟨xr, hxr⟩⟩ heq
    have hxl' : xl ∈ symmDiagStrictLeftIdeal Φ n R := hxl
    have hxr' : xr ∈ symmDiagStrictRightIdeal Φ n R := hxr
    rw [mem_symmDiagStrictLeftIdeal, mem_strictUpperLeftNonUnitalSubalgebra] at hxl'
    rw [mem_symmDiagStrictRightIdeal, mem_strictUpperRightNonUnitalSubalgebra] at hxr'
    have hxl_eq : xl.1 = (xl.1.1, (0 : (triZeroSubalgebra Φ n R)ᵐᵒᵖ)) :=
      Prod.ext rfl hxl'.2
    have hxr_eq :
        xr.1 = ((0 : triZeroSubalgebra Φ n R), MulOpposite.op (MulOpposite.unop xr.1.2)) :=
      Prod.ext hxr'.1 rfl
    have hcoe := congrArg (fun x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) ↦ x.1) heq
    have h1 : p.1 = (symmDiagOfDiagAlgHom Φ n R d').1 + xl.1 + xr.1 := by
      simpa only [Subalgebra.coe_add] using hcoe
    have hd_val : (symmDiagOfDiagAlgHom Φ n R d').1 =
        symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d') := rfl
    have heq' : p.1 = symmDiagPair (triZeroSubalgebra Φ n R) (diagPhiInclTriZero Φ n R d') +
        (xl.1.1, 0) + (0, MulOpposite.op (MulOpposite.unop xr.1.2)) := by
      rw [← hd_val, ← hxl_eq, ← hxr_eq]
      exact h1
    have htrip := huniq (d', xl.1.1, MulOpposite.unop xr.1.2) ⟨hxl'.1, hxr'.2, heq'⟩
    have hd' : d' = d := congrArg Prod.fst htrip
    have hs1' : xl.1.1 = s₁ := congrArg (fun t ↦ t.2.1) htrip
    have hs2' : MulOpposite.unop xr.1.2 = s₂ := congrArg (fun t ↦ t.2.2) htrip
    have hxl_sub : (⟨xl, hxl⟩ : symmDiagStrictLeftNonUnitalSubalgebra Φ n R) = xl0 :=
      Subtype.ext (Subtype.ext (Prod.ext hs1' hxl'.2))
    have hxr_sub : (⟨xr, hxr⟩ : symmDiagStrictRightNonUnitalSubalgebra Φ n R) = xr0 :=
      Subtype.ext (Subtype.ext (Prod.ext hxr'.1 (congrArg MulOpposite.op hs2')))
    exact Prod.ext hd' (Prod.ext hxl_sub hxr_sub)

end SemidirectSplitting

end Equations

/-! ### 4. Theorem 2: homomorphism-antihomomorphism decomposition -/

section Theorem2

section Embeddings

variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- Canonical `Φ`-algebra embedding `T_n^0(R) →ₐ[Φ]
S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` via
`Papers.arxiv_2509_17090.leftFactorSubalgebra`. -/
def symmDiagLeftIncl :
    triZeroSubalgebra Φ n R →ₐ[Φ] symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) :=
  (Subalgebra.inclusion leftFactorSubalgebra_le_symmetricDiagSubalgebra).comp
    (triZeroAlgEquivLeftFactor Φ n R).toAlgHom

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagLeftIncl`. -/
theorem symmDiagLeftIncl_def (a : triZeroSubalgebra Φ n R) :
    (symmDiagLeftIncl Φ n R a : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (a, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a))) := rfl

@[simp, grind =]
theorem coe_symmDiagLeftIncl_apply (a : triZeroSubalgebra Φ n R) :
    (symmDiagLeftIncl Φ n R a : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (a, MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a))) := rfl

/-- Canonical `Φ`-algebra embedding `(T_n^0(R))^{\mathrm{op}} →ₐ[Φ]
S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` via
`Papers.arxiv_2509_17090.rightFactorSubalgebra`. -/
def symmDiagRightIncl :
    (triZeroSubalgebra Φ n R)ᵐᵒᵖ →ₐ[Φ] symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) :=
  (Subalgebra.inclusion rightFactorSubalgebra_le_symmetricDiagSubalgebra).comp
    (triZeroOpAlgEquivRightFactor Φ n R).toAlgHom

/-- Explicit formula for `Papers.arxiv_2509_17090.symmDiagRightIncl`. -/
theorem symmDiagRightIncl_def (b : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) :
    (symmDiagRightIncl Φ n R b : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b)), b) := rfl

@[simp, grind =]
theorem coe_symmDiagRightIncl_apply (b : (triZeroSubalgebra Φ n R)ᵐᵒᵖ) :
    (symmDiagRightIncl Φ n R b : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) =
      (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop b)), b) := rfl

end Embeddings

variable {Φ n R B : Type*} [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]
  [NonUnitalRing B] [Module Φ B] [IsScalarTower Φ B B] [SMulCommClass Φ B B]

private lemma diagPhiInclTriZero_diagPartZero_eq {a : triZeroSubalgebra Φ n R}
    (ha : a.1 ∈ diagPhiSubalgebra Φ n R) :
    diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a) = a :=
  Subtype.ext (congrArg (fun d : diagPhiSubalgebra Φ n R ↦ d.1) (diagPartZeroAlgHom_idem ha))

private lemma symmDiagLeftIncl_eq_symmDiagMap {a : triZeroSubalgebra Φ n R}
    (ha : a.1 ∈ diagPhiSubalgebra Φ n R) :
    symmDiagLeftIncl Φ n R a = symmDiagMap Φ (triZeroSubalgebra Φ n R) a := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change MulOpposite.op (diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)) = MulOpposite.op a
  rw [diagPhiInclTriZero_diagPartZero_eq ha]

private lemma symmDiagRightIncl_op_eq_symmDiagMap {a : triZeroSubalgebra Φ n R}
    (ha : a.1 ∈ diagPhiSubalgebra Φ n R) :
    symmDiagRightIncl Φ n R (MulOpposite.op a) = symmDiagMap Φ (triZeroSubalgebra Φ n R) a := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  change diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop (MulOpposite.op a))) = a
  rw [MulOpposite.unop_op, diagPhiInclTriZero_diagPartZero_eq ha]

private lemma symmDiagLeftIncl_mem_strictLeftIdeal {a : triZeroSubalgebra Φ n R}
    (ha : a.1 ∈ strictUpperIdeal Φ n R) :
    symmDiagLeftIncl Φ n R a ∈ symmDiagStrictLeftIdeal Φ n R := by
  rw [mem_symmDiagStrictLeftIdeal, mem_strictUpperLeftNonUnitalSubalgebra,
    coe_symmDiagLeftIncl_apply, diagPartZeroAlgHom_eq_zero_iff.mpr ha, map_zero,
    MulOpposite.op_zero]
  exact ⟨ha, rfl⟩

private lemma symmDiagRightIncl_op_mem_strictRightIdeal {b : triZeroSubalgebra Φ n R}
    (hb : b.1 ∈ strictUpperIdeal Φ n R) :
    symmDiagRightIncl Φ n R (MulOpposite.op b) ∈ symmDiagStrictRightIdeal Φ n R := by
  rw [mem_symmDiagStrictRightIdeal, mem_strictUpperRightNonUnitalSubalgebra,
    coe_symmDiagRightIncl_apply, MulOpposite.unop_op, diagPartZeroAlgHom_eq_zero_iff.mpr hb,
    map_zero]
  exact ⟨rfl, hb⟩

/-- The canonical `Φ`-algebra homomorphism component `ψ₁ : T_n^0(R) →ₙₐ[Φ] B` attached to a
`Φ`-linear non-unital Jordan homomorphism `φ : T_n(R) → B`. -/
noncomputable def triZeroHomPart
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    triZeroSubalgebra Φ n R →ₙₐ[Φ] B :=
  (symmDiagFactorization φ).comp (symmDiagLeftIncl Φ n R).toNonUnitalAlgHom

/-- Explicit definition of `Papers.arxiv_2509_17090.triZeroHomPart`. -/
theorem triZeroHomPart_def
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    (a : triZeroSubalgebra Φ n R) :
    triZeroHomPart φ a = symmDiagFactorization φ (symmDiagLeftIncl Φ n R a) := rfl

/-- The canonical `Φ`-algebra antihomomorphism component `ψ₂ : T_n^0(R) →ₙₐ[Φ] Bᵐᵒᵖ`
attached to a `Φ`-linear non-unital Jordan homomorphism `φ : T_n(R) → B`. -/
noncomputable def triZeroAntiHomPart
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    triZeroSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ :=
  let g : (triZeroSubalgebra Φ n R)ᵐᵒᵖ →ₙₐ[Φ] B :=
    (symmDiagFactorization φ).comp (symmDiagRightIncl Φ n R).toNonUnitalAlgHom
  { toFun := fun a ↦ MulOpposite.op (g (MulOpposite.op a))
    map_smul' := fun r a ↦ by
      simp only [MulOpposite.op_smul, map_smul, MonoidHom.id_apply]
    map_zero' := by rw [MulOpposite.op_zero, map_zero, MulOpposite.op_zero]
    map_add' := fun a b ↦ by rw [MulOpposite.op_add, map_add, MulOpposite.op_add]
    map_mul' := fun a b ↦ by rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul] }

/-- Explicit definition of `Papers.arxiv_2509_17090.triZeroAntiHomPart`. -/
theorem triZeroAntiHomPart_def
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    (a : triZeroSubalgebra Φ n R) :
    triZeroAntiHomPart φ a =
      MulOpposite.op (symmDiagFactorization φ (symmDiagRightIncl Φ n R (MulOpposite.op a))) := rfl

/-- Agreement `(i)`: `triZeroHomPart φ a = φ a.1` for all `a ∈ \mathrm{Diag}(\Phi)`. -/
theorem triZeroHomPart_eq_of_mem_diagPhi
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {a : triZeroSubalgebra Φ n R} (ha : a.1 ∈ diagPhiSubalgebra Φ n R) :
    triZeroHomPart φ a = φ a.1 := by
  rw [triZeroHomPart_def, symmDiagLeftIncl_eq_symmDiagMap ha, symmDiagFactorization_symmDiagMap]

/-- Agreement `(i)`: `MulOpposite.unop (triZeroAntiHomPart φ a) = φ a.1` for all
`a ∈ \mathrm{Diag}(\Phi)`. -/
theorem unop_triZeroAntiHomPart_eq_of_mem_diagPhi
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {a : triZeroSubalgebra Φ n R} (ha : a.1 ∈ diagPhiSubalgebra Φ n R) :
    MulOpposite.unop (triZeroAntiHomPart φ a) = φ a.1 := by
  rw [triZeroAntiHomPart_def, MulOpposite.unop_op, symmDiagRightIncl_op_eq_symmDiagMap ha,
    symmDiagFactorization_symmDiagMap]

/-- Mutual orthogonality `(ii)` on `S_n(R)`. -/
theorem triZeroHomPart_mul_antiHomPart_of_mem_strictUpper
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {a b : triZeroSubalgebra Φ n R}
    (ha : a.1 ∈ strictUpperIdeal Φ n R) (hb : b.1 ∈ strictUpperIdeal Φ n R) :
    triZeroHomPart φ a * MulOpposite.unop (triZeroAntiHomPart φ b) = 0 ∧
      MulOpposite.unop (triZeroAntiHomPart φ b) * triZeroHomPart φ a = 0 := by
  rw [triZeroHomPart_def, triZeroAntiHomPart_def, MulOpposite.unop_op]
  obtain ⟨hxy, hyx⟩ := symmDiagStrictLeftIdeal_mul_right_eq_zero
    (symmDiagLeftIncl_mem_strictLeftIdeal ha) (symmDiagRightIncl_op_mem_strictRightIdeal hb)
  exact ⟨by rw [← map_mul, hxy, map_zero], by rw [← map_mul, hyx, map_zero]⟩

/-- Summation `(iii)`: `φ a.1 = triZeroHomPart φ a + MulOpposite.unop (triZeroAntiHomPart φ a)`
for all `a ∈ S_n(R)`. -/
theorem eq_triZeroHomPart_add_antiHomPart_of_mem_strictUpper
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {a : triZeroSubalgebra Φ n R} (ha : a.1 ∈ strictUpperIdeal Φ n R) :
    φ a.1 = triZeroHomPart φ a + MulOpposite.unop (triZeroAntiHomPart φ a) := by
  rw [triZeroHomPart_def, triZeroAntiHomPart_def, MulOpposite.unop_op, ← map_add]
  have hka := diagPartZeroAlgHom_eq_zero_iff.mpr ha
  have hsum : symmDiagMap Φ (triZeroSubalgebra Φ n R) a =
      symmDiagLeftIncl Φ n R a + symmDiagRightIncl Φ n R (MulOpposite.op a) := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_ <;>
      simp only [coe_symmDiagMap_apply, symmDiagPair_fst, symmDiagPair_snd,
        Subalgebra.coe_add, Prod.fst_add, Prod.snd_add, coe_symmDiagLeftIncl_apply,
        coe_symmDiagRightIncl_apply, MulOpposite.unop_op, hka, map_zero, add_zero,
        MulOpposite.op_zero, zero_add]
  rw [← hsum, symmDiagFactorization_symmDiagMap]

private noncomputable def symmetricDiagHomOfPair
    {p₁ : triZeroSubalgebra Φ n R →ₙₐ[Φ] B}
    {p₂ : triZeroSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ}
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    (hi : ∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
      φ a.1 = p₁ a ∧ φ a.1 = MulOpposite.unop (p₂ a))
    (hii : ∀ a b : triZeroSubalgebra Φ n R,
      a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
      p₁ a * MulOpposite.unop (p₂ b) = 0 ∧ MulOpposite.unop (p₂ b) * p₁ a = 0) :
    symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B :=
  let strictPart : triZeroSubalgebra Φ n R →ₗ[Φ] triZeroSubalgebra Φ n R :=
    LinearMap.id - (diagPhiInclTriZero Φ n R).toLinearMap.comp diagPartZeroAlgHom.toLinearMap
  have hstrict_mem : ∀ u : triZeroSubalgebra Φ n R,
      (strictPart u).1 ∈ strictUpperIdeal Φ n R := fun u ↦
    sub_diagPartZeroAlgHom_mem_strictUpperIdeal u
  have hsplit : ∀ u : triZeroSubalgebra Φ n R,
      u = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom u) + strictPart u := fun u ↦
    (add_sub_cancel _ u).symm
  { toFun := fun x ↦ p₁ x.1.1 + MulOpposite.unop (p₂ (strictPart (MulOpposite.unop x.1.2)))
    map_smul' := fun r x ↦ by
      change p₁ (r • x.1.1) +
        MulOpposite.unop (p₂ (strictPart (MulOpposite.unop (r • x.1.2)))) =
        r • (p₁ x.1.1 + MulOpposite.unop (p₂ (strictPart (MulOpposite.unop x.1.2))))
      simp only [MulOpposite.unop_smul, LinearMap.map_smul, NonUnitalAlgHom.map_smul,
        MonoidHom.id_apply, smul_add]
    map_zero' := by simp
    map_add' := fun x y ↦ by
      change p₁ (x.1.1 + y.1.1) +
        MulOpposite.unop (p₂ (strictPart (MulOpposite.unop (x.1.2 + y.1.2)))) = _
      rw [MulOpposite.unop_add, map_add, map_add, map_add, MulOpposite.unop_add]
      abel
    map_mul' := fun x y ↦ by
      let dx : triZeroSubalgebra Φ n R := diagPhiInclTriZero Φ n R (diagPartZeroAlgHom x.1.1)
      let dy : triZeroSubalgebra Φ n R := diagPhiInclTriZero Φ n R (diagPartZeroAlgHom y.1.1)
      let sx₁ := strictPart x.1.1
      let sy₁ := strictPart y.1.1
      let sx₂ := strictPart (MulOpposite.unop x.1.2)
      let sy₂ := strictPart (MulOpposite.unop y.1.2)
      have hdx_mem : dx.1 ∈ diagPhiSubalgebra Φ n R := (diagPartZeroAlgHom x.1.1).2
      have hdy_mem : dy.1 ∈ diagPhiSubalgebra Φ n R := (diagPartZeroAlgHom y.1.1).2
      have hx_diag : diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop x.1.2)) = dx :=
        congrArg (diagPhiInclTriZero Φ n R) (mem_symmetricDiagSubalgebra_triZero_iff.mp x.2).symm
      have hy_diag : diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop y.1.2)) = dy :=
        congrArg (diagPhiInclTriZero Φ n R) (mem_symmetricDiagSubalgebra_triZero_iff.mp y.2).symm
      have hxs : x.1.1 = dx + sx₁ := hsplit x.1.1
      have hys : y.1.1 = dy + sy₁ := hsplit y.1.1
      have hxo : MulOpposite.unop x.1.2 = dx + sx₂ := by
        calc MulOpposite.unop x.1.2
            = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop x.1.2)) + sx₂ :=
              hsplit _
          _ = dx + sx₂ := by rw [hx_diag]
      have hyo : MulOpposite.unop y.1.2 = dy + sy₂ := by
        calc MulOpposite.unop y.1.2
            = diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (MulOpposite.unop y.1.2)) + sy₂ :=
              hsplit _
          _ = dy + sy₂ := by rw [hy_diag]
      have hxy2 : strictPart (MulOpposite.unop (x.1.2 * y.1.2)) =
          dy * sx₂ + sy₂ * dx + sy₂ * sx₂ := by
        rw [MulOpposite.unop_mul, hyo, hxo]
        dsimp only [strictPart, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply]
        have heq : (dy + sy₂) * (dx + sx₂) = dy * dx + (dy * sx₂ + sy₂ * dx + sy₂ * sx₂) := by
          noncomm_ring
        have hdiag_part : diagPartZeroAlgHom (dy * dx + (dy * sx₂ + sy₂ * dx + sy₂ * sx₂)) =
            diagPartZeroAlgHom (dy * dx) := by
          rw [← heq, map_mul, map_add, map_add,
            diagPartZeroAlgHom_eq_zero_iff.mpr (hstrict_mem (MulOpposite.unop y.1.2)),
            diagPartZeroAlgHom_eq_zero_iff.mpr (hstrict_mem (MulOpposite.unop x.1.2)),
            add_zero, add_zero, ← map_mul]
        have hdxdy : diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (dy * dx)) = dy * dx := by
          change diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (diagPhiInclTriZero Φ n R
            (diagPartZeroAlgHom y.1.1 * diagPartZeroAlgHom x.1.1))) = dy * dx
          rw [diagPartZeroAlgHom_diagPhiInclTriZero, map_mul]
        rw [heq, hdiag_part, hdxdy, add_sub_cancel_left]
      have hdx_eq : p₁ dx = MulOpposite.unop (p₂ dx) :=
        (hi dx hdx_mem).1.symm.trans (hi dx hdx_mem).2
      have hdy_eq : p₁ dy = MulOpposite.unop (p₂ dy) :=
        (hi dy hdy_mem).1.symm.trans (hi dy hdy_mem).2
      have h12 := (hii sx₁ sy₂ (hstrict_mem _) (hstrict_mem _)).1
      have h21 := (hii sy₁ sx₂ (hstrict_mem _) (hstrict_mem _)).2
      change p₁ (x.1.1 * y.1.1) +
          MulOpposite.unop (p₂ (strictPart (MulOpposite.unop (x.1.2 * y.1.2)))) =
        (p₁ x.1.1 + MulOpposite.unop (p₂ sx₂)) * (p₁ y.1.1 + MulOpposite.unop (p₂ sy₂))
      rw [hxy2]
      simp only [map_add, MulOpposite.unop_add, map_mul, MulOpposite.unop_mul]
      calc p₁ x.1.1 * p₁ y.1.1 + (MulOpposite.unop (p₂ sx₂) * MulOpposite.unop (p₂ dy) +
            MulOpposite.unop (p₂ dx) * MulOpposite.unop (p₂ sy₂) +
            MulOpposite.unop (p₂ sx₂) * MulOpposite.unop (p₂ sy₂))
          = p₁ x.1.1 * p₁ y.1.1 + (MulOpposite.unop (p₂ sx₂) * p₁ dy +
              p₁ dx * MulOpposite.unop (p₂ sy₂) +
              MulOpposite.unop (p₂ sx₂) * MulOpposite.unop (p₂ sy₂)) := by rw [← hdx_eq, ← hdy_eq]
        _ = (p₁ x.1.1 * p₁ y.1.1 + p₁ (dx + sx₁) * MulOpposite.unop (p₂ sy₂)) +
            (MulOpposite.unop (p₂ sx₂) * p₁ (dy + sy₁) +
              MulOpposite.unop (p₂ sx₂) * MulOpposite.unop (p₂ sy₂)) := by
            rw [map_add, add_mul, h12, add_zero, map_add, mul_add, h21, add_zero]
            abel
        _ = (p₁ x.1.1 + MulOpposite.unop (p₂ sx₂)) * (p₁ y.1.1 + MulOpposite.unop (p₂ sy₂)) := by
            rw [← hxs, ← hys]; noncomm_ring }

private lemma triZeroHomPart_spec
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
      φ a.1 = triZeroHomPart φ a ∧ φ a.1 = MulOpposite.unop (triZeroAntiHomPart φ a)) ∧
    (∀ a b : triZeroSubalgebra Φ n R,
      a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
      triZeroHomPart φ a * MulOpposite.unop (triZeroAntiHomPart φ b) = 0 ∧
        MulOpposite.unop (triZeroAntiHomPart φ b) * triZeroHomPart φ a = 0) ∧
    (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
      φ a.1 = triZeroHomPart φ a + MulOpposite.unop (triZeroAntiHomPart φ a)) :=
  ⟨fun _ ha ↦ ⟨(triZeroHomPart_eq_of_mem_diagPhi φ ha).symm,
      (unop_triZeroAntiHomPart_eq_of_mem_diagPhi φ ha).symm⟩,
    fun _ _ ha hb ↦ triZeroHomPart_mul_antiHomPart_of_mem_strictUpper φ ha hb,
    fun _ ha ↦ eq_triZeroHomPart_add_antiHomPart_of_mem_strictUpper φ ha⟩

/-- For any associative unital `Φ`-algebra `R` over a commutative ring `Φ`, any finite linearly
ordered index type `n`, and any `Φ`-linear non-unital Jordan homomorphism `φ : T_n(R) → B` into an
associative (possibly non-unital) `Φ`-algebra `B`, there exist a unique `Φ`-algebra homomorphism
`ψ₁ : T_n^0(R) →ₙₐ[Φ] B` and a unique `Φ`-algebra antihomomorphism `ψ₂ : T_n^0(R) →ₙₐ[Φ] Bᵐᵒᵖ`
agreeing with `φ` on `\mathrm{Diag}(\Phi)`, having mutually orthogonal images on `S_n(R)`, and
summing to `φ` on `S_n(R)`. -/
theorem jordanAlgHom_triZero_existsUnique_decomposition
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B) :
    ∃! p : (triZeroSubalgebra Φ n R →ₙₐ[Φ] B) × (triZeroSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ),
      (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
        φ a.1 = p.1 a ∧ φ a.1 = MulOpposite.unop (p.2 a)) ∧
      (∀ a b : triZeroSubalgebra Φ n R,
        a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
        p.1 a * MulOpposite.unop (p.2 b) = 0 ∧ MulOpposite.unop (p.2 b) * p.1 a = 0) ∧
      (∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
        φ a.1 = p.1 a + MulOpposite.unop (p.2 a)) := by
  refine ⟨⟨triZeroHomPart φ, triZeroAntiHomPart φ⟩, triZeroHomPart_spec φ, ?_⟩
  rintro ⟨p₁, p₂⟩ ⟨hi, hii, hiii⟩
  let ψ : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B :=
    symmetricDiagHomOfPair φ hi hii
  have hψ_symm : ∀ a : triZeroSubalgebra Φ n R,
      ψ (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) = φ a.1 := fun a ↦ by
    let d : triZeroSubalgebra Φ n R := diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)
    let s : triZeroSubalgebra Φ n R := a - d
    have hd_mem : d.1 ∈ diagPhiSubalgebra Φ n R := (diagPartZeroAlgHom a).2
    have hs_mem : s.1 ∈ strictUpperIdeal Φ n R := sub_diagPartZeroAlgHom_mem_strictUpperIdeal a
    have ha_eq : a = d + s := (add_sub_cancel d a).symm
    change p₁ a + MulOpposite.unop (p₂ s) = φ a.1
    rw [ha_eq, map_add, Subalgebra.coe_add, map_add, ← (hi d hd_mem).1, hiii s hs_mem]
    abel
  have hψ_eq : ψ = symmDiagFactorization φ :=
    symmetricDiagSubalgebra_nonUnitalAlgHom_ext fun a ↦
      (hψ_symm a).trans (symmDiagFactorization_symmDiagMap φ a).symm
  refine Prod.ext (NonUnitalAlgHom.ext fun a ↦ ?_) (NonUnitalAlgHom.ext fun a ↦ ?_)
  · have hleft := congrArg (fun f : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B ↦
      f (symmDiagLeftIncl Φ n R a)) hψ_eq
    have hval : ψ (symmDiagLeftIncl Φ n R a) = p₁ a := by
      change p₁ a + MulOpposite.unop (p₂ ((diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)) -
        diagPhiInclTriZero Φ n R (diagPartZeroAlgHom (diagPhiInclTriZero Φ n R
          (diagPartZeroAlgHom a))))) = p₁ a
      rw [diagPartZeroAlgHom_diagPhiInclTriZero, sub_self, map_zero, MulOpposite.unop_zero,
        add_zero]
    exact hval ▸ hleft.trans (triZeroHomPart_def φ a).symm
  · refine MulOpposite.unop_injective ?_
    have hright := congrArg (fun f : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] B ↦
      f (symmDiagRightIncl Φ n R (MulOpposite.op a))) hψ_eq
    let d : triZeroSubalgebra Φ n R := diagPhiInclTriZero Φ n R (diagPartZeroAlgHom a)
    let s : triZeroSubalgebra Φ n R := a - d
    have hd_eq : p₁ d = MulOpposite.unop (p₂ d) :=
      (hi d (diagPartZeroAlgHom a).2).1.symm.trans (hi d (diagPartZeroAlgHom a).2).2
    have hval : ψ (symmDiagRightIncl Φ n R (MulOpposite.op a)) = MulOpposite.unop (p₂ a) := by
      change p₁ d + MulOpposite.unop (p₂ s) = MulOpposite.unop (p₂ a)
      rw [hd_eq, ← MulOpposite.unop_add, ← map_add, add_sub_cancel]
    rw [hval] at hright
    rw [triZeroAntiHomPart_def, MulOpposite.unop_op]
    exact hright

/-- Uniqueness equality for the homomorphism component
`Papers.arxiv_2509_17090.triZeroHomPart`. -/
theorem eq_triZeroHomPart_of_decomposition
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {p₁ : triZeroSubalgebra Φ n R →ₙₐ[Φ] B} {p₂ : triZeroSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ}
    (hi : ∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
      φ a.1 = p₁ a ∧ φ a.1 = MulOpposite.unop (p₂ a))
    (hii : ∀ a b : triZeroSubalgebra Φ n R,
      a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
      p₁ a * MulOpposite.unop (p₂ b) = 0 ∧ MulOpposite.unop (p₂ b) * p₁ a = 0)
    (hiii : ∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
      φ a.1 = p₁ a + MulOpposite.unop (p₂ a)) :
    p₁ = triZeroHomPart φ :=
  congrArg Prod.fst ((jordanAlgHom_triZero_existsUnique_decomposition φ).unique
    (y₁ := (p₁, p₂)) (y₂ := (triZeroHomPart φ, triZeroAntiHomPart φ))
    ⟨hi, hii, hiii⟩ (triZeroHomPart_spec φ))

/-- Uniqueness equality for the antihomomorphism component
`Papers.arxiv_2509_17090.triZeroAntiHomPart`. -/
theorem eq_triZeroAntiHomPart_of_decomposition
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B)
    {p₁ : triZeroSubalgebra Φ n R →ₙₐ[Φ] B} {p₂ : triZeroSubalgebra Φ n R →ₙₐ[Φ] Bᵐᵒᵖ}
    (hi : ∀ a : triZeroSubalgebra Φ n R, a.1 ∈ diagPhiSubalgebra Φ n R →
      φ a.1 = p₁ a ∧ φ a.1 = MulOpposite.unop (p₂ a))
    (hii : ∀ a b : triZeroSubalgebra Φ n R,
      a.1 ∈ strictUpperIdeal Φ n R → b.1 ∈ strictUpperIdeal Φ n R →
      p₁ a * MulOpposite.unop (p₂ b) = 0 ∧ MulOpposite.unop (p₂ b) * p₁ a = 0)
    (hiii : ∀ a : triZeroSubalgebra Φ n R, a.1 ∈ strictUpperIdeal Φ n R →
      φ a.1 = p₁ a + MulOpposite.unop (p₂ a)) :
    p₂ = triZeroAntiHomPart φ :=
  congrArg Prod.snd ((jordanAlgHom_triZero_existsUnique_decomposition φ).unique
    (y₁ := (p₁, p₂)) (y₂ := (triZeroHomPart φ, triZeroAntiHomPart φ))
    ⟨hi, hii, hiii⟩ (triZeroHomPart_spec φ))

/-- Unital specialization: when `φ 1 = 1` into a unital `Φ`-algebra `B`, both `triZeroHomPart φ`
and `triZeroAntiHomPart φ` preserve the identity `1`. -/
theorem triZeroHomPart_one_and_antiHomPart_one {C : Type*} [Ring C] [Algebra Φ C]
    (φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) C) (h1 : φ 1 = 1) :
    triZeroHomPart φ 1 = 1 ∧ triZeroAntiHomPart φ 1 = 1 :=
  ⟨(triZeroHomPart_eq_of_mem_diagPhi φ (diagPhiSubalgebra Φ n R).one_mem).trans h1,
    MulOpposite.unop_injective
      ((unop_triZeroAntiHomPart_eq_of_mem_diagPhi φ (diagPhiSubalgebra Φ n R).one_mem).trans h1)⟩

end Theorem2

end Papers.arxiv_2509_17090
