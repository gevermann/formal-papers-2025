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

public import Papers.arxiv_2504_15092.PrePoissonBialgebras

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coboundary Pre-Poisson Bialgebras and the Pre-Poisson Yang-Baxter Equation

This module formalizes Section 4.3 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, covering coboundary pre-Poisson bialgebras (Definition 4.14), the coordinate-free algebraic
criteria for coboundary maps `Δ, δ` defined by Eqs. `\label{CB1}` and `\label{CB2}` to satisfy the
pre-Poisson coalgebra and bialgebra compatibility axioms (Proposition `\label{CNPB}`, Eqs.
`\label{CA1}`, `\label{CA2}`, `\label{CA4}`, `\label{CA3}`), the pre-Poisson Yang-Baxter equation
(PPYBE) and its symmetric coboundary theorem (Corollary `\label{PPYBE}`), concrete non-degenerate
2-dimensional witnesses, and explicit counterexamples to the literal source typos in Eqs.
`\label{ppba eq1.4}`, `\label{CA1}`, and `\label{CA2}`.

## Main declarations

- `eq_of_quad_on_tmul`: characteristic-free quadratic tensor induction for arbitrary `r ∈ A ⊗[k] A`.
- `IsCoboundaryPrePoissonBialgebra`: Definition 4.14 (`zls.tex`, lines 1702–1704).
- `ca1Tensor`, `ca2Tensor`, `ca4Tensor`, `ca3Tensor`: coordinate-free tensor operators for Eqs.
  `\label{CA1}`, `\label{CA2}`, `\label{CA4}`, and `\label{CA3}`.
- `coboundary_pc1_iff_ca1`, `coboundary_pc2_iff_ca2`, `coboundary_ppba_eq14_and_eq11`,
  `coboundary_ppba_eq13_iff_ca4`, `coboundary_ppba_eq12_iff_ca3`,
  `coboundary_prePoisson_conditions`: Proposition `\label{CNPB}` (`zls.tex`, lines 1706–1809).
- `IsPPYBESolution`, `isPrePoissonBialgebra_of_symm_ppybe`,
  `isCoboundaryPrePoissonBialgebra_of_symm_ppybe`: the PPYBE and Corollary `\label{PPYBE}`
  (`zls.tex`, lines 1811–1823).
- `nontrivial_coboundaryPrePoissonBialgebra`: concrete non-degenerate 2-dimensional coboundary
  pre-Poisson bialgebra and Manin-triple double over `ℚ`.
- `counterexample_literal_ppba_eq14`, `counterexample_literal_ca1_and_ca2`: explicit 2-dimensional
  counterexamples over `ℚ` refuting the literal printed sign/index typos in Eqs.
  `\label{ppba eq1.4}`, `\label{CA1}`, and `\label{CA2}`.

## Source correspondence

- `zls.tex`, Section 4.3 (lines 1697–1824):
  - Definition 4.14 (lines 1702–1704): `IsCoboundaryPrePoissonBialgebra`.
  - Proposition `\label{CNPB}` (lines 1706–1809): `ca1Tensor`, `ca2Tensor`, `ca4Tensor`,
    `ca3Tensor`, `coboundary_pc1_iff_ca1`, `coboundary_pc2_iff_ca2`,
    `coboundary_ppba_eq14_and_eq11`, `coboundary_ppba_eq13_iff_ca4`,
    `coboundary_ppba_eq12_iff_ca3`, `coboundary_prePoisson_conditions`.
  - Pre-Poisson Yang-Baxter equation (lines 1811–1816): `IsPPYBESolution`.
  - Corollary `\label{PPYBE}` (lines 1819–1823): `isPrePoissonBialgebra_of_symm_ppybe`,
    `isCoboundaryPrePoissonBialgebra_of_symm_ppybe`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap TensorProduct

section CoboundaryTheory

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-! ### 1. General Quadratic Tensor Induction and Pre-Poisson Helper Identities -/

/-- Two `k`-bilinear maps on `(A ⊗[k] A) × (A ⊗[k] A)` agree along the diagonal `(r, r)` for all
tensors `r ∈ A ⊗[k] A` (over any field `k`, without symmetry or finite-dimensionality assumptions)
if they agree on `(a ⊗ₜ b, a ⊗ₜ b)` and their symmetrizations agree on pure tensors. -/
theorem eq_of_quad_on_tmul {M : Type*} [AddCommGroup M] [Module k M]
    (B₁ B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] M)
    (hdiag : ∀ a b : A, B₁ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) = B₂ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b))
    (hpol : ∀ a₁ b₁ a₂ b₂ : A,
      B₁ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₁ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁) =
        B₂ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₂ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁))
    (r : A ⊗[k] A) : B₁ r r = B₂ r r := by
  have hpol_all : ∀ s t : A ⊗[k] A, B₁ s t + B₁ t s = B₂ s t + B₂ t s := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul a₁ b₁ =>
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a₂ b₂ => exact hpol a₁ b₁ a₂ b₂
      | add t₁ t₂ iht₁ iht₂ =>
        simp only [map_add, LinearMap.add_apply]
        calc B₁ (a₁ ⊗ₜ[k] b₁) t₁ + B₁ (a₁ ⊗ₜ[k] b₁) t₂ +
              (B₁ t₁ (a₁ ⊗ₜ[k] b₁) + B₁ t₂ (a₁ ⊗ₜ[k] b₁))
            = (B₁ (a₁ ⊗ₜ[k] b₁) t₁ + B₁ t₁ (a₁ ⊗ₜ[k] b₁)) +
                (B₁ (a₁ ⊗ₜ[k] b₁) t₂ + B₁ t₂ (a₁ ⊗ₜ[k] b₁)) := by abel
          _ = (B₂ (a₁ ⊗ₜ[k] b₁) t₁ + B₂ t₁ (a₁ ⊗ₜ[k] b₁)) +
                (B₂ (a₁ ⊗ₜ[k] b₁) t₂ + B₂ t₂ (a₁ ⊗ₜ[k] b₁)) := by rw [iht₁, iht₂]
          _ = _ := by abel
    | add s₁ s₂ ihs₁ ihs₂ =>
      intro t
      simp only [map_add, LinearMap.add_apply]
      calc B₁ s₁ t + B₁ s₂ t + (B₁ t s₁ + B₁ t s₂)
          = (B₁ s₁ t + B₁ t s₁) + (B₁ s₂ t + B₁ t s₂) := by abel
        _ = (B₂ s₁ t + B₂ t s₁) + (B₂ s₂ t + B₂ t s₂) := by rw [ihs₁ t, ihs₂ t]
        _ = _ := by abel
  induction r using TensorProduct.inductionOn with
  | tmul a b => exact hdiag a b
  | add r₁ r₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply]
    calc B₁ r₁ r₁ + B₁ r₂ r₁ + (B₁ r₁ r₂ + B₁ r₂ r₂)
        = B₁ r₁ r₁ + B₁ r₂ r₂ + (B₁ r₁ r₂ + B₁ r₂ r₁) := by abel
      _ = B₂ r₁ r₁ + B₂ r₂ r₂ + (B₂ r₁ r₂ + B₂ r₂ r₁) := by rw [ih₁, ih₂, hpol_all r₁ r₂]
      _ = _ := by abel

/-- In any pre-Poisson algebra `P`, `(x ★ u) ∘ v = x ∘ (u * v) + u ∘ (x * v)`. -/
theorem prePoisson_star_preLie_right (P : PrePoissonAlgebra k A) (x u v : A) :
    P.preLie (P.star x u) v = P.preLie x (P.mul u v) + P.preLie u (P.mul x v) := by
  have h1 := P.comm_zinbiel x u v
  have h2 := P.comm_zinbiel u x v
  have h3 := P.total_preLie x u v
  have hbr0 : P.mul (P.bracket x u) v + P.mul (P.bracket u x) v = 0 := by
    rw [← LinearMap.add_apply, ← map_add]
    have hs : P.bracket x u + P.bracket u x = 0 := by simp only [P.bracket_apply]; abel
    rw [hs, map_zero, LinearMap.zero_apply]
  calc P.preLie (P.star x u) v
      = P.mul x (P.preLie u v) + P.mul u (P.preLie x v) +
          (P.mul (P.bracket x u) v + P.mul (P.bracket u x) v) := by rw [h3, hbr0, add_zero]
    _ = P.preLie x (P.mul u v) + P.preLie u (P.mul x v) := by rw [h1, h2]; abel

/-- In any pre-Poisson algebra `P`, `u ∘ (x * v) + [x, u] * v = x * (u ∘ v)`. -/
theorem prePoisson_comm_zinbiel_swap (P : PrePoissonAlgebra k A) (x u v : A) :
    P.preLie u (P.mul x v) + P.mul (P.bracket x u) v = P.mul x (P.preLie u v) := by
  have h := P.comm_zinbiel u x v
  have hsk : P.bracket x u = -P.bracket u x := by simp only [P.bracket_apply]; abel
  rw [hsk, map_neg, LinearMap.neg_apply, h]
  abel

/-- In any pre-Poisson algebra `P`, `[x ★ v, u] = [x, u] ★ v - x ★ [u, v]`. -/
theorem prePoisson_bracket_star_skew (P : PrePoissonAlgebra k A) (x u v : A) :
    P.bracket (P.star x v) u = P.star (P.bracket x u) v - P.star x (P.bracket u v) := by
  have h := P.bracket_star x v u
  have hs1 : P.bracket (P.star x v) u = -P.bracket u (P.star x v) := by
    simp only [P.bracket_apply]; abel
  have hs2 : P.bracket x u = -P.bracket u x := by simp only [P.bracket_apply]; abel
  rw [hs1, h, hs2, map_neg, LinearMap.neg_apply]
  abel

/-- In any pre-Poisson algebra `P`, `[u, x ★ v] + [v, x ★ u] + [x, u ★ v] = 0`. -/
theorem prePoisson_bracket_star_triple (P : PrePoissonAlgebra k A) (x u v : A) :
    P.bracket u (P.star x v) + P.bracket v (P.star x u) + P.bracket x (P.star u v) = 0 := by
  rw [P.bracket_star x v u, P.bracket_star x u v, P.bracket_star u v x]
  have hs1 : P.bracket u x = -P.bracket x u := by simp only [P.bracket_apply]; abel
  have hs2 : P.bracket v x = -P.bracket x v := by simp only [P.bracket_apply]; abel
  have hs3 : P.bracket v u = -P.bracket u v := by simp only [P.bracket_apply]; abel
  have hc : P.star u (P.bracket x v) = P.star (P.bracket x v) u := P.zinbiel.totalMul_comm _ _
  rw [hs1, hs2, hs3, hc]
  simp only [map_neg, LinearMap.neg_apply]
  abel

/-! ### 2. Coboundary Pre-Poisson Bialgebras and Coordinate-Free Operators (`\label{CA1}`–`4`) -/

/-- Definition 4.14 (`zls.tex`, lines 1702–1704): A pre-Poisson bialgebra `(P, Δ, δ)` is coboundary
if there exists `r ∈ A ⊗[k] A` such that `Δ = zinbielCoboundary P.zinbiel r` (Eq. `\label{CB1}`)
and `δ = preLieCoboundary P.preLie r` (Eq. `\label{CB2}`). -/
def IsCoboundaryPrePoissonBialgebra (P : PrePoissonAlgebra k A)
    (Δ δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  IsPrePoissonBialgebra P Δ δ ∧
    ∃ r : A ⊗[k] A, Δ = zinbielCoboundary P.zinbiel r ∧ δ = preLieCoboundary P.preLie r

/-- Four-linear kernel representing the skew-part summands of repaired Eq. `\label{CA1}`
(`zls.tex`, lines 1716–1718) applied to `(u ⊗ₜ v)` (for `r - τ(r)`) and `(a ⊗ₜ b)` (for `r`). -/
def ca1SkewQuadMap (P : PrePoissonAlgebra k A) (x : A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun u v ↦ LinearMap.mk₂ k
      (fun a b ↦
        u ⊗ₜ[k] P.preLie a v ⊗ₜ[k] P.star x b +
          P.bracket a u ⊗ₜ[k] v ⊗ₜ[k] P.star x b -
          (P.bracket (P.mul x a) u ⊗ₜ[k] v ⊗ₜ[k] b +
            P.preLie (P.star x u) a ⊗ₜ[k] v ⊗ₜ[k] b) -
          (u ⊗ₜ[k] P.preLie (P.mul x a) v ⊗ₜ[k] b -
            P.preLie u a ⊗ₜ[k] P.mul x v ⊗ₜ[k] b))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
        tmul_smul, smul_sub, smul_add])
      (fun _ _ _ ↦ by simp only [map_add, tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, tmul_smul, smul_sub, smul_add]))
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, add_tmul]; abel)
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, tmul_add, add_tmul];
      abel)
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])

/-- Coordinate-free tensor expression for repaired Eq. `\label{CA1}` (`zls.tex`, lines 1714–1718):
`(I ⊗ L_*(x) ⊗ I - I ⊗ I ⊗ L_★(x)) S(r) + (L_∘(x) ⊗ I ⊗ I) D₂(r)` plus the skew `(r - τ(r)) ⊗ b_j`
summands (with repaired `- R_∘(a_j) ⊗ L_*(x) ⊗ I` inside `-(...)` on line 1718). -/
def ca1Tensor (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) : A ⊗[k] A ⊗[k] A :=
  TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id
      (preLieSTensor P.preLie r) -
    TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id) (leftMulLin P.star x)
      (preLieSTensor P.preLie r) +
    TensorProduct.map (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id) LinearMap.id
      (zinbielD2Tensor P.zinbiel r) +
    liftTensorPair (ca1SkewQuadMap P x) (r - tensorSwap k A r) r

/-- Four-linear kernel representing the skew-part summands of repaired Eq. `\label{CA2}`
(`zls.tex`, lines 1723–1726, with `R_∘(a_i)` repaired to `R_∘(a_j)`) applied to `(u ⊗ₜ v)` (for
`r - τ(r)`) and `(a ⊗ₜ b)` (for `r`). -/
def ca2SkewQuadMap (P : PrePoissonAlgebra k A) (x : A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun u v ↦ LinearMap.mk₂ k
      (fun a b ↦
        (u ⊗ₜ[k] P.mul a v ⊗ₜ[k] P.bracket x b -
            P.star a u ⊗ₜ[k] v ⊗ₜ[k] P.bracket x b) +
          (P.preLie (P.star x u) a ⊗ₜ[k] v ⊗ₜ[k] b -
            P.star (P.preLie x a) u ⊗ₜ[k] v ⊗ₜ[k] b) +
          (u ⊗ₜ[k] P.mul (P.preLie x a) v ⊗ₜ[k] b -
            P.preLie u a ⊗ₜ[k] P.mul x v ⊗ₜ[k] b))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
        tmul_smul, smul_sub, smul_add])
      (fun _ _ _ ↦ by simp only [map_add, tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, tmul_smul, smul_sub, smul_add]))
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, add_tmul]; abel)
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, tmul_add, add_tmul];
      abel)
    (fun _ _ _ ↦ by
      ext p q; simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])

/-- Coordinate-free tensor expression for repaired Eq. `\label{CA2}` (`zls.tex`, lines 1721–1727,
with `(L_*(x) ⊗ I ⊗ I - I ⊗ L_*(x) ⊗ I) S(r)` on line 1722 and `R_∘(a_j)` on line 1726). -/
def ca2Tensor (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) : A ⊗[k] A ⊗[k] A :=
  TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id) (leftMulLin P.bracket x)
      (zinbielD2Tensor P.zinbiel r) +
    TensorProduct.map (TensorProduct.map (leftMulLin P.mul x) LinearMap.id) LinearMap.id
      (preLieSTensor P.preLie r) -
    TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id
      (preLieSTensor P.preLie r) +
    liftTensorPair (ca2SkewQuadMap P x) (r - tensorSwap k A r) r

/-- Coordinate-free tensor expression for Eq. `\label{CA4}` (`zls.tex`, lines 1731–1735). -/
def ca4Tensor (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x y : A) : A ⊗[k] A :=
  let s := r - tensorSwap k A r
  TensorProduct.map LinearMap.id (leftMulLin P.preLie (P.mul x y)) s -
    TensorProduct.map LinearMap.id ((leftMulLin P.mul x).comp (leftMulLin P.preLie y)) s +
    TensorProduct.map (leftMulLin P.preLie (P.mul x y)) LinearMap.id s -
    TensorProduct.map ((leftMulLin P.preLie x).comp (leftMulLin P.mul y)) LinearMap.id s +
    TensorProduct.map (leftMulLin P.preLie x) (leftMulLin P.mul y) s -
    TensorProduct.map (leftMulLin P.preLie y) (leftMulLin P.mul x) s

/-- Coordinate-free tensor expression for Eq. `\label{CA3}` (`zls.tex`, lines 1738–1740). -/
def ca3Tensor (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x y : A) : A ⊗[k] A :=
  let s := r - tensorSwap k A r
  TensorProduct.map (leftMulLin P.preLie x) (leftMulLin P.mul y) s -
    TensorProduct.map (leftMulLin P.mul y) (leftMulLin P.preLie x) s +
    (tensorSwap k A + LinearMap.id : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A))
      (TensorProduct.map LinearMap.id ((leftMulLin P.preLie x).comp (leftMulLin P.mul y)) s -
        TensorProduct.map LinearMap.id (leftMulLin P.mul (P.preLie x y)) s)

/-! ### 3. Characterization of Coboundary Pre-Poisson Bialgebras (Proposition `\label{CNPB}`) -/

private theorem eq_sub_iff_sub_add_eq_zero {G : Type*} [AddCommGroup G] {a b c : G} :
    a = b - c ↔ a - b + c = 0 := by
  refine ⟨fun h ↦ by rw [h]; abel, fun h ↦ ?_⟩
  calc a = (a - b + c) + (b - c) := by abel
    _ = 0 + (b - c) := by rw [h]
    _ = b - c := zero_add _

private theorem eq_add_iff_sub_sub_eq_zero {G : Type*} [AddCommGroup G] {a b c : G} :
    a = b + c ↔ a - b - c = 0 := by
  refine ⟨fun h ↦ by rw [h]; abel, fun h ↦ ?_⟩
  calc a = (a - b - c) + (b + c) := by abel
    _ = 0 + (b + c) := by rw [h]
    _ = b + c := zero_add _

/-- Exact vector-valued identity underlying Proposition `\label{CNPB}`(1) (`zls.tex`, lines
1747–1785): the defect of Eq. `\label{Pc1.1}` equals `ca1Tensor P r x` for every `r ∈ A ⊗[k] A`. -/
theorem coboundary_pc1_sub_eq_ca1 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    TensorProduct.map ((LinearMap.id - tensorSwap k A).comp δ) LinearMap.id (Δ x) -
        assocLeft k A (TensorProduct.map LinearMap.id Δ (δ x)) +
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x))) =
      ca1Tensor P r x := by
  let cobrZ : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ zinbielCoboundary P.zinbiel s y)
      (fun _ _ _ ↦ by simp [zinbielCoboundary_apply]; abel)
      (fun _ _ _ ↦ by simp [zinbielCoboundary_apply, smul_sub])
      (fun s y₁ y₂ ↦ map_add (zinbielCoboundary P.zinbiel s) y₁ y₂)
      (fun c s y ↦ map_smul (zinbielCoboundary P.zinbiel s) c y)
  let cobrL : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ preLieCoboundary P.preLie s y)
      (fun _ _ _ ↦ by simp [preLieCoboundary_apply]; abel)
      (fun _ _ _ ↦ by simp [preLieCoboundary_apply, smul_add])
      (fun s y₁ y₂ ↦ map_add (preLieCoboundary P.preLie s) y₁ y₂)
      (fun c s y ↦ map_smul (preLieCoboundary P.preLie s) c y)
  let alt := LinearMap.id - tensorSwap k A
  let B₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦
        TensorProduct.map (alt.comp (cobrL r₂)) LinearMap.id (cobrZ r₁ x) -
          assocLeft k A (TensorProduct.map LinearMap.id (cobrZ r₂) (cobrL r₁ x)) +
          tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id (cobrL r₂)
            (cobrZ r₁ x))))
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_sub, smul_add])
      (fun r₁ s₁ s₂ ↦ by
        have hm₁ : TensorProduct.map (alt.comp (cobrL (s₁ + s₂))) (LinearMap.id : A →ₗ[k] A) =
            TensorProduct.map (alt.comp (cobrL s₁)) LinearMap.id +
              TensorProduct.map (alt.comp (cobrL s₂)) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [add_tmul]
        have hm₂ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrZ (s₁ + s₂)) =
            TensorProduct.map LinearMap.id (cobrZ s₁) +
              TensorProduct.map LinearMap.id (cobrZ s₂) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_add]
        have hm₃ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrL (s₁ + s₂)) =
            TensorProduct.map LinearMap.id (cobrL s₁) +
              TensorProduct.map LinearMap.id (cobrL s₂) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_add]
        rw [hm₁, hm₂, hm₃]; simp [map_add]; abel)
      (fun c r₁ s ↦ by
        have hm₁ : TensorProduct.map (alt.comp (cobrL (c • s))) (LinearMap.id : A →ₗ[k] A) =
            c • TensorProduct.map (alt.comp (cobrL s)) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [smul_tmul]
        have hm₂ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrZ (c • s)) =
            c • TensorProduct.map LinearMap.id (cobrZ s) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_smul]
        have hm₃ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrL (c • s)) =
            c • TensorProduct.map LinearMap.id (cobrL s) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_smul]
        rw [hm₁, hm₂, hm₃]; simp [map_smul, smul_sub, smul_add])
  let actS : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id -
      TensorProduct.map
        (TensorProduct.map (LinearMap.id : A →ₗ[k] A) (LinearMap.id : A →ₗ[k] A))
        (leftMulLin P.star x)
  let actD : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    TensorProduct.map (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id) LinearMap.id
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦
        actS (liftTensorPair (preLieSQuadMap P.preLie) r₁ r₂) +
          actD (liftTensorPair (zinbielD2QuadMap P.zinbiel) r₁ r₂) +
          liftTensorPair (ca1SkewQuadMap P x) (alt r₁) r₂)
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_add])
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_add])
  change B₁ r r = B₂ r r
  let G : A → A → A → A → (A ⊗[k] A ⊗[k] A) := fun a₁ b₁ a₂ b₂ ↦
    (P.preLie (P.star x a₁) a₂ - P.preLie x (P.mul a₁ a₂) - P.preLie a₁ (P.mul x a₂)) ⊗ₜ[k]
        b₁ ⊗ₜ[k] b₂ +
      a₁ ⊗ₜ[k] (P.preLie b₁ (P.mul x a₂) + P.mul (P.bracket x b₁) a₂ -
        P.mul x (P.preLie b₁ a₂)) ⊗ₜ[k] b₂ +
      a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] (P.bracket (P.star x b₂) b₁ - P.star (P.bracket x b₁) b₂ +
        P.star x (P.bracket b₁ b₂))
  have hG0 : ∀ a₁ b₁ a₂ b₂ : A, G a₁ b₁ a₂ b₂ = 0 := fun a₁ b₁ a₂ b₂ ↦ by
    dsimp only [G]
    have h1 : P.preLie (P.star x a₁) a₂ - P.preLie x (P.mul a₁ a₂) - P.preLie a₁ (P.mul x a₂) =
        0 := by rw [prePoisson_star_preLie_right P x a₁ a₂]; abel
    have h2 : P.preLie b₁ (P.mul x a₂) + P.mul (P.bracket x b₁) a₂ - P.mul x (P.preLie b₁ a₂) =
        0 := by rw [prePoisson_comm_zinbiel_swap P x b₁ a₂, sub_self]
    have h3 : P.bracket (P.star x b₂) b₁ - P.star (P.bracket x b₁) b₂ +
        P.star x (P.bracket b₁ b₂) = 0 := by rw [prePoisson_bracket_star_skew P x b₁ b₂]; abel
    rw [h1, h2, h3]
    simp
  refine eq_of_quad_on_tmul B₁ B₂ (fun a b ↦ ?_) (fun a₁ b₁ a₂ b₂ ↦ ?_) r
  · apply sub_eq_zero.mp
    have hdiff : B₁ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) - B₂ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) = G a b a b := by
      simp only [B₁, B₂, G, cobrZ, cobrL, alt, actS, actD, zinbielCoboundary_apply,
        preLieCoboundary_apply, preLieSQuadMap_apply, zinbielD2QuadMap_apply, ca1SkewQuadMap,
        liftTensorPair_tmul, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
        leftMulLin_apply, tensorSwap_tmul, assocLeft_tmul, tensorSwap12_tmul, ← P.mul_def,
        ← P.star_def, ← P.bracket_def, P.star_apply, P.bracket_apply, map_sub, map_add, map_neg,
        tmul_add, add_tmul, tmul_sub, sub_tmul]
      abel
    rw [hdiff, hG0]
  · apply sub_eq_zero.mp
    have hdiff : B₁ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₁ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁) -
        (B₂ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₂ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁)) =
        G a₁ b₁ a₂ b₂ + G a₂ b₂ a₁ b₁ := by
      simp only [B₁, B₂, G, cobrZ, cobrL, alt, actS, actD, zinbielCoboundary_apply,
        preLieCoboundary_apply, preLieSQuadMap_apply, zinbielD2QuadMap_apply, ca1SkewQuadMap,
        liftTensorPair_tmul, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
        leftMulLin_apply, tensorSwap_tmul, assocLeft_tmul, tensorSwap12_tmul, ← P.mul_def,
        ← P.star_def, ← P.bracket_def, P.star_apply, P.bracket_apply, map_sub, map_add, map_neg,
        tmul_add, add_tmul, tmul_sub, sub_tmul]
      abel
    rw [hdiff, hG0, hG0, add_zero]

/-- Proposition `\label{CNPB}`(1) (`\label{CNPB1}`, `zls.tex`, lines 1712–1719): For `Δ, δ` defined
by Eqs. `\label{CB1}` and `\label{CB2}`, Eq. `\label{Pc1.1}` holds at `x` if and only if
`ca1Tensor P r x = 0`. -/
theorem coboundary_pc1_iff_ca1 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    (TensorProduct.map ((LinearMap.id - tensorSwap k A).comp δ) LinearMap.id (Δ x) =
      assocLeft k A (TensorProduct.map LinearMap.id Δ (δ x)) -
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)))) ↔
      ca1Tensor P r x = 0 :=
  eq_sub_iff_sub_add_eq_zero.trans
    ⟨fun h ↦ (coboundary_pc1_sub_eq_ca1 P r x).symm.trans h,
     fun h ↦ (coboundary_pc1_sub_eq_ca1 P r x).trans h⟩

/-- Exact vector-valued identity underlying Proposition `\label{CNPB}`(2) (`zls.tex`, lines
1720–1727 and 1786): the defect of Eq. `\label{Pc1.2}` equals `ca2Tensor P r x` for every
`r ∈ A ⊗[k] A`. -/
theorem coboundary_pc2_sub_eq_ca2 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    TensorProduct.map ((LinearMap.id + tensorSwap k A).comp Δ) LinearMap.id (δ x) -
        assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)) -
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x))) =
      ca2Tensor P r x := by
  let cobrZ : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ zinbielCoboundary P.zinbiel s y)
      (fun _ _ _ ↦ by simp [zinbielCoboundary_apply]; abel)
      (fun _ _ _ ↦ by simp [zinbielCoboundary_apply, smul_sub])
      (fun s y₁ y₂ ↦ map_add (zinbielCoboundary P.zinbiel s) y₁ y₂)
      (fun c s y ↦ map_smul (zinbielCoboundary P.zinbiel s) c y)
  let cobrL : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ preLieCoboundary P.preLie s y)
      (fun _ _ _ ↦ by simp [preLieCoboundary_apply]; abel)
      (fun _ _ _ ↦ by simp [preLieCoboundary_apply, smul_add])
      (fun s y₁ y₂ ↦ map_add (preLieCoboundary P.preLie s) y₁ y₂)
      (fun c s y ↦ map_smul (preLieCoboundary P.preLie s) c y)
  let sym := LinearMap.id + tensorSwap k A
  let alt := LinearMap.id - tensorSwap k A
  let B₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦
        TensorProduct.map (sym.comp (cobrZ r₂)) LinearMap.id (cobrL r₁ x) -
          assocLeft k A (TensorProduct.map LinearMap.id (cobrL r₂) (cobrZ r₁ x)) -
          tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id (cobrL r₂)
            (cobrZ r₁ x))))
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_sub])
      (fun r₁ s₁ s₂ ↦ by
        have hm₁ : TensorProduct.map (sym.comp (cobrZ (s₁ + s₂))) (LinearMap.id : A →ₗ[k] A) =
            TensorProduct.map (sym.comp (cobrZ s₁)) LinearMap.id +
              TensorProduct.map (sym.comp (cobrZ s₂)) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [add_tmul]
        have hm₂ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrL (s₁ + s₂)) =
            TensorProduct.map LinearMap.id (cobrL s₁) +
              TensorProduct.map LinearMap.id (cobrL s₂) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_add]
        rw [hm₁, hm₂]; simp [map_add]; abel)
      (fun c r₁ s ↦ by
        have hm₁ : TensorProduct.map (sym.comp (cobrZ (c • s))) (LinearMap.id : A →ₗ[k] A) =
            c • TensorProduct.map (sym.comp (cobrZ s)) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [smul_tmul]
        have hm₂ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobrL (c • s)) =
            c • TensorProduct.map LinearMap.id (cobrL s) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_smul]
        rw [hm₁, hm₂]; simp [map_smul, smul_sub])
  let actD : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    TensorProduct.map
      (TensorProduct.map (LinearMap.id : A →ₗ[k] A) (LinearMap.id : A →ₗ[k] A))
      (leftMulLin P.bracket x)
  let actS : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    TensorProduct.map (TensorProduct.map (leftMulLin P.mul x) LinearMap.id) LinearMap.id -
      TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦
        actD (liftTensorPair (zinbielD2QuadMap P.zinbiel) r₁ r₂) +
          actS (liftTensorPair (preLieSQuadMap P.preLie) r₁ r₂) +
          liftTensorPair (ca2SkewQuadMap P x) (alt r₁) r₂)
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_add])
      (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_add])
  have hB₁ : B₁ r r =
      TensorProduct.map ((LinearMap.id + tensorSwap k A).comp (zinbielCoboundary P.zinbiel r))
          LinearMap.id (preLieCoboundary P.preLie r x) -
        assocLeft k A (TensorProduct.map LinearMap.id (preLieCoboundary P.preLie r)
          (zinbielCoboundary P.zinbiel r x)) -
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id
          (preLieCoboundary P.preLie r) (zinbielCoboundary P.zinbiel r x))) := rfl
  have hB₂ : B₂ r r = ca2Tensor P r x := by
    change TensorProduct.map
          (TensorProduct.map (LinearMap.id : A →ₗ[k] A) (LinearMap.id : A →ₗ[k] A))
          (leftMulLin P.bracket x) (zinbielD2Tensor P.zinbiel r) +
        (TensorProduct.map (TensorProduct.map (leftMulLin P.mul x) LinearMap.id) LinearMap.id
            (preLieSTensor P.preLie r) -
          TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id
            (preLieSTensor P.preLie r)) +
        liftTensorPair (ca2SkewQuadMap P x) (r - tensorSwap k A r) r = ca2Tensor P r x
    unfold ca2Tensor
    abel
  dsimp only
  rw [← hB₁, ← hB₂]
  let H : A → A → A → A → (A ⊗[k] A ⊗[k] A) := fun a₁ b₁ a₂ b₂ ↦
    (P.mul a₁ (P.preLie x a₂) + P.mul x (P.preLie a₁ a₂) - P.preLie (P.star x a₁) a₂) ⊗ₜ[k]
        b₁ ⊗ₜ[k] b₂ +
      a₁ ⊗ₜ[k] (P.mul b₁ (P.preLie x a₂) + P.mul x (P.preLie b₁ a₂) -
        P.preLie (P.star x b₁) a₂) ⊗ₜ[k] b₂ +
      a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] (P.bracket b₁ (P.star x b₂) + P.bracket b₂ (P.star x b₁) +
        P.bracket x (P.star b₁ b₂))
  have hH0 : ∀ a₁ b₁ a₂ b₂ : A, H a₁ b₁ a₂ b₂ = 0 := fun a₁ b₁ a₂ b₂ ↦ by
    dsimp only [H]
    have h1 : P.mul a₁ (P.preLie x a₂) + P.mul x (P.preLie a₁ a₂) -
        P.preLie (P.star x a₁) a₂ = 0 := by rw [P.total_preLie x a₁ a₂]; abel
    have h2 : P.mul b₁ (P.preLie x a₂) + P.mul x (P.preLie b₁ a₂) -
        P.preLie (P.star x b₁) a₂ = 0 := by rw [P.total_preLie x b₁ a₂]; abel
    have h3 := prePoisson_bracket_star_triple P x b₁ b₂
    rw [h1, h2, h3]
    simp
  refine eq_of_quad_on_tmul B₁ B₂ (fun a b ↦ ?_) (fun a₁ b₁ a₂ b₂ ↦ ?_) r
  · apply sub_eq_zero.mp
    have hdiff : B₁ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) - B₂ (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) = H a b a b := by
      simp only [B₁, B₂, H, cobrZ, cobrL, sym, alt, actD, actS, zinbielCoboundary_apply,
        preLieCoboundary_apply, preLieSQuadMap_apply, zinbielD2QuadMap_apply, ca2SkewQuadMap,
        liftTensorPair_tmul, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
        leftMulLin_apply, tensorSwap_tmul, assocLeft_tmul, tensorSwap12_tmul, ← P.mul_def,
        ← P.star_def, ← P.bracket_def, P.star_apply, P.bracket_apply, map_sub, map_add, map_neg,
        tmul_add, add_tmul, tmul_sub, sub_tmul]
      abel
    rw [hdiff, hH0]
  · apply sub_eq_zero.mp
    have hdiff : B₁ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₁ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁) -
        (B₂ (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) + B₂ (a₂ ⊗ₜ[k] b₂) (a₁ ⊗ₜ[k] b₁)) =
        H a₁ b₁ a₂ b₂ + H a₂ b₂ a₁ b₁ := by
      simp only [B₁, B₂, H, cobrZ, cobrL, sym, alt, actD, actS, zinbielCoboundary_apply,
        preLieCoboundary_apply, preLieSQuadMap_apply, zinbielD2QuadMap_apply, ca2SkewQuadMap,
        liftTensorPair_tmul, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
        leftMulLin_apply, tensorSwap_tmul, assocLeft_tmul, tensorSwap12_tmul, ← P.mul_def,
        ← P.star_def, ← P.bracket_def, P.star_apply, P.bracket_apply, map_sub, map_add, map_neg,
        tmul_add, add_tmul, tmul_sub, sub_tmul]
      abel
    rw [hdiff, hH0, hH0, add_zero]

/-- Proposition `\label{CNPB}`(2) (`\label{CNPB2}`, `zls.tex`, lines 1720–1727): For `Δ, δ` defined
by Eqs. `\label{CB1}` and `\label{CB2}`, Eq. `\label{Pc1.2}` holds at `x` if and only if
`ca2Tensor P r x = 0`. -/
theorem coboundary_pc2_iff_ca2 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    (TensorProduct.map ((LinearMap.id + tensorSwap k A).comp Δ) LinearMap.id (δ x) =
      assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)) +
        tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)))) ↔
      ca2Tensor P r x = 0 :=
  eq_add_iff_sub_sub_eq_zero.trans
    ⟨fun h ↦ (coboundary_pc2_sub_eq_ca2 P r x).symm.trans h,
     fun h ↦ (coboundary_pc2_sub_eq_ca2 P r x).trans h⟩

/-- Proposition `\label{CNPB}`(3) (`\label{CNPB6}`, `zls.tex`, line 1728): For `Δ, δ` defined by
Eqs. `\label{CB1}` and `\label{CB2}` and ANY `r ∈ A ⊗[k] A`, Eqs. `\label{ppba eq1.4}` (with
repaired sign) and `\label{ppba eq1.1}` hold identically for all `x, y ∈ A`. -/
theorem coboundary_ppba_eq14_and_eq11 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x y : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    (δ (P.star x y) =
      TensorProduct.map LinearMap.id (leftMulLin P.star x) (δ y) +
        TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) -
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        TensorProduct.map (leftMulLin P.preLie y) LinearMap.id (Δ x)) ∧
    (Δ (P.bracket x y) =
      TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) +
        TensorProduct.map (leftMulLin P.mul y) LinearMap.id (δ x) +
        TensorProduct.map LinearMap.id (leftMulLin P.bracket x) (Δ y)) := by
  let cobZ := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.star z) -
    TensorProduct.map (leftMulLin P.mul z) LinearMap.id
  let cobL := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.bracket z) +
    TensorProduct.map (leftMulLin P.preLie z) LinearMap.id
  constructor
  · let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) := cobL (P.star x y)
    let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
      (TensorProduct.map LinearMap.id (leftMulLin P.star x)).comp (cobL y) +
        (TensorProduct.map LinearMap.id (leftMulLin P.star y)).comp (cobL x) -
        (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id).comp (cobZ y) -
        (TensorProduct.map (leftMulLin P.preLie y) LinearMap.id).comp (cobZ x)
    change L₁ r = L₂ r
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      apply sub_eq_zero.mp
      let D₁ := (P.preLie (P.star x y) a - P.preLie x (P.mul y a) - P.preLie y (P.mul x a)) ⊗ₜ[k]
          b +
        a ⊗ₜ[k] (P.bracket (P.star x y) b - P.star x (P.bracket y b) -
          P.star y (P.bracket x b))
      have hD0 : D₁ = 0 := by
        dsimp only [D₁]
        have hbs : P.bracket (P.star x y) b =
            P.star x (P.bracket y b) + P.star y (P.bracket x b) := by
          have hb := P.bracket_star x y b
          have hs0 : P.bracket (P.star x y) b = -P.bracket b (P.star x y) := by
            simp only [P.bracket_apply]; abel
          have hs1 : P.bracket x b = -P.bracket b x := by simp only [P.bracket_apply]; abel
          have hs2 : P.bracket y b = -P.bracket b y := by simp only [P.bracket_apply]; abel
          have hc : P.star y (P.bracket x b) = P.star (P.bracket x b) y :=
            P.zinbiel.totalMul_comm _ _
          rw [hs0, hb, hc, hs1, hs2]
          simp only [map_neg, LinearMap.neg_apply]; abel
        rw [prePoisson_star_preLie_right P x y a, hbs]
        simp
      have hdiff : L₁ (a ⊗ₜ[k] b) - L₂ (a ⊗ₜ[k] b) = D₁ := by
        simp only [L₁, L₂, D₁, cobZ, cobL, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
          leftMulLin_apply, P.star_apply, P.bracket_apply, map_add, map_sub,
          tmul_add, add_tmul, tmul_sub, sub_tmul]
        abel
      rw [hdiff, hD0]
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  · let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) := cobZ (P.bracket x y)
    let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
      (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id).comp (cobZ y) -
        (TensorProduct.map LinearMap.id (leftMulLin P.star y)).comp (cobL x) +
        (TensorProduct.map (leftMulLin P.mul y) LinearMap.id).comp (cobL x) +
        (TensorProduct.map LinearMap.id (leftMulLin P.bracket x)).comp (cobZ y)
    change L₁ r = L₂ r
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      apply sub_eq_zero.mp
      let D₂ := (P.preLie x (P.mul y a) - P.mul y (P.preLie x a) - P.mul (P.bracket x y) a) ⊗ₜ[k]
          b +
        a ⊗ₜ[k] (P.star (P.bracket x y) b + P.star y (P.bracket x b) -
          P.bracket x (P.star y b))
      have hD0 : D₂ = 0 := by
        dsimp only [D₂]
        rw [P.comm_zinbiel x y a, P.bracket_star y b x]
        simp
      have hdiff : L₁ (a ⊗ₜ[k] b) - L₂ (a ⊗ₜ[k] b) = D₂ := by
        simp only [L₁, L₂, D₂, cobZ, cobL, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
          leftMulLin_apply, P.star_apply, P.bracket_apply, map_add, map_sub,
          tmul_add, tmul_sub, sub_tmul]
        abel
      rw [hdiff, hD0]
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Proposition `\label{CNPB}`(4) (`\label{CNPB4}`, `zls.tex`, lines 1730–1735 and 1788–1808):
For `Δ, δ` defined by Eqs. `\label{CB1}` and `\label{CB2}`, Eq. `\label{ppba eq1.3}` holds at
`(x, y)` if and only if `ca4Tensor P r x y = 0`. -/
theorem coboundary_ppba_eq13_iff_ca4 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x y : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    (δ (P.mul x y) - tensorSwap k A (δ (P.mul x y)) =
      TensorProduct.map LinearMap.id (leftMulLin P.mul x) (δ y) -
        tensorSwap k A (TensorProduct.map (leftMulLin P.mul x) LinearMap.id (δ y)) -
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) +
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) +
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.preLie y) (Δ x))) ↔
      ca4Tensor P r x y = 0 := by
  let cobZ := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.star z) -
    TensorProduct.map (leftMulLin P.mul z) LinearMap.id
  let cobL := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.bracket z) +
    TensorProduct.map (leftMulLin P.preLie z) LinearMap.id
  let alt := LinearMap.id - tensorSwap k A
  let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
    alt.comp (cobL (P.mul x y)) -
      (TensorProduct.map LinearMap.id (leftMulLin P.mul x)).comp (cobL y) +
      (tensorSwap k A).comp ((TensorProduct.map (leftMulLin P.mul x) LinearMap.id).comp (cobL y)) +
      (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id).comp (cobZ y) +
      (tensorSwap k A).comp
        ((TensorProduct.map LinearMap.id (leftMulLin P.preLie x)).comp (cobZ y)) -
      (TensorProduct.map LinearMap.id (rightMulLin P.mul y)).comp (cobL x) -
      (tensorSwap k A).comp
        ((TensorProduct.map LinearMap.id (rightMulLin P.preLie y)).comp (cobZ x))
  let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
    (TensorProduct.map LinearMap.id (leftMulLin P.preLie (P.mul x y)) -
      TensorProduct.map LinearMap.id ((leftMulLin P.mul x).comp (leftMulLin P.preLie y)) +
      TensorProduct.map (leftMulLin P.preLie (P.mul x y)) LinearMap.id -
      TensorProduct.map ((leftMulLin P.preLie x).comp (leftMulLin P.mul y)) LinearMap.id +
      TensorProduct.map (leftMulLin P.preLie x) (leftMulLin P.mul y) -
      TensorProduct.map (leftMulLin P.preLie y) (leftMulLin P.mul x)).comp alt
  have hEq : L₁ r = L₂ r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      apply sub_eq_zero.mp
      let D := a ⊗ₜ[k] (P.mul x (P.preLie b y) - P.mul (P.bracket x b) y -
            P.preLie b (P.mul x y)) +
          (P.preLie x (P.mul b y) + P.preLie b (P.mul x y) - P.preLie (P.star x b) y) ⊗ₜ[k] a
      have hD0 : D = 0 := by
        dsimp only [D]
        have hc : P.mul x (P.preLie b y) - P.mul (P.bracket x b) y - P.preLie b (P.mul x y) = 0 :=
          sub_eq_zero.mpr (by rw [← prePoisson_comm_zinbiel_swap P x b y]; abel)
        have hs : P.preLie x (P.mul b y) + P.preLie b (P.mul x y) - P.preLie (P.star x b) y = 0 :=
          sub_eq_zero.mpr (prePoisson_star_preLie_right P x b y).symm
        rw [hc, hs]
        simp
      have hdiff : L₁ (a ⊗ₜ[k] b) - L₂ (a ⊗ₜ[k] b) = D := by
        simp only [L₁, L₂, D, cobZ, cobL, alt, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul,
          leftMulLin_apply, rightMulLin_apply, tensorSwap_tmul, P.star_apply, P.bracket_apply,
          map_add, map_sub, tmul_add, add_tmul, tmul_sub, sub_tmul]
        abel
      rw [hdiff, hD0]
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hL₂ : L₂ r = ca4Tensor P r x y := rfl
  rw [← hL₂, ← hEq]
  let Δ := zinbielCoboundary P.zinbiel r
  let δ := preLieCoboundary P.preLie r
  change (δ (P.mul x y) - tensorSwap k A (δ (P.mul x y)) = _) ↔ L₁ r = 0
  have hL₁ : L₁ r = (δ (P.mul x y) - tensorSwap k A (δ (P.mul x y))) -
      (TensorProduct.map LinearMap.id (leftMulLin P.mul x) (δ y) -
        tensorSwap k A (TensorProduct.map (leftMulLin P.mul x) LinearMap.id (δ y)) -
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) +
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) +
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.preLie y) (Δ x))) := by
    simp only [L₁, Δ, δ, cobZ, cobL, alt, zinbielCoboundary_apply, preLieCoboundary_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, ← P.mul_def, ← P.star_def, ← P.bracket_def]
    abel
  rw [hL₁, sub_eq_zero]

/-- Proposition `\label{CNPB}`(5) (`\label{CNPB3}`, `zls.tex`, lines 1737–1740): For `Δ, δ` defined
by Eqs. `\label{CB1}` and `\label{CB2}`, Eq. `\label{ppba eq1.2}` holds at `(x, y)` if and only if
`ca3Tensor P r x y = 0`. -/
theorem coboundary_ppba_eq12_iff_ca3 (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) (x y : A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    (Δ (P.preLie x y) + tensorSwap k A (Δ (P.preLie x y)) =
      TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) +
        tensorSwap k A (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y)) +
        TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y) +
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) -
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) -
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x))) ↔
      ca3Tensor P r x y = 0 := by
  let cobZ := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.star z) -
    TensorProduct.map (leftMulLin P.mul z) LinearMap.id
  let cobL := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin P.bracket z) +
    TensorProduct.map (leftMulLin P.preLie z) LinearMap.id
  let sym := LinearMap.id + tensorSwap k A
  let alt := LinearMap.id - tensorSwap k A
  let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
    sym.comp (cobZ (P.preLie x y)) -
      sym.comp ((TensorProduct.map (leftMulLin P.preLie x) LinearMap.id).comp (cobZ y)) -
      sym.comp ((TensorProduct.map LinearMap.id (leftMulLin P.preLie x)).comp (cobZ y)) +
      sym.comp ((TensorProduct.map LinearMap.id (rightMulLin P.mul y)).comp (cobL x))
  let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
    -(TensorProduct.map (leftMulLin P.preLie x) (leftMulLin P.mul y) -
      TensorProduct.map (leftMulLin P.mul y) (leftMulLin P.preLie x) +
      (tensorSwap k A + LinearMap.id).comp
        (TensorProduct.map LinearMap.id ((leftMulLin P.preLie x).comp (leftMulLin P.mul y)) -
          TensorProduct.map LinearMap.id (leftMulLin P.mul (P.preLie x y)))).comp alt
  have hEq : L₁ r = L₂ r := by
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      apply sub_eq_zero.mp
      let d := P.mul b (P.preLie x y) + P.mul (P.bracket x b) y - P.preLie x (P.mul b y)
      have hd0 : d = 0 := by
        dsimp only [d]
        rw [P.comm_zinbiel x b y]
        abel
      have hdiff : L₁ (a ⊗ₜ[k] b) - L₂ (a ⊗ₜ[k] b) = a ⊗ₜ[k] d + d ⊗ₜ[k] a := by
        simp only [L₁, L₂, d, cobZ, cobL, sym, alt, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
          TensorProduct.map_tmul, leftMulLin_apply, rightMulLin_apply, tensorSwap_tmul,
          P.star_apply, P.bracket_apply, map_add, map_sub, tmul_add, add_tmul, tmul_sub, sub_tmul,
          neg_sub]
        abel
      rw [hdiff, hd0]
      simp
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hL₂ : L₂ r = -ca3Tensor P r x y := rfl
  let Δ := zinbielCoboundary P.zinbiel r
  let δ := preLieCoboundary P.preLie r
  have hL₁ : L₁ r = (Δ (P.preLie x y) + tensorSwap k A (Δ (P.preLie x y))) -
      (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) +
        tensorSwap k A (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y)) +
        TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y) +
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) -
        TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) -
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x))) := by
    simp only [L₁, Δ, δ, cobZ, cobL, sym, zinbielCoboundary_apply, preLieCoboundary_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.id_apply, ← P.mul_def, ← P.star_def, ← P.bracket_def, map_add, map_sub]
    abel
  change (Δ (P.preLie x y) + tensorSwap k A (Δ (P.preLie x y)) = _) ↔ ca3Tensor P r x y = 0
  rw [← sub_eq_zero, ← hL₁, hEq, hL₂, neg_eq_zero]

/-- Proposition `\label{CNPB}` (`zls.tex`, lines 1706–1742): Combined characterization of all five
cross-compatibility conditions `(1)`–`(5)` for coboundary linear maps `Δ = zinbielCoboundary
P.zinbiel r` and `δ = preLieCoboundary P.preLie r` on a pre-Poisson algebra `P`. -/
theorem coboundary_prePoisson_conditions (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) :
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    ((∀ x : A,
        TensorProduct.map ((LinearMap.id - tensorSwap k A).comp δ) LinearMap.id (Δ x) =
          assocLeft k A (TensorProduct.map LinearMap.id Δ (δ x)) -
            tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)))) ↔
      ∀ x : A, ca1Tensor P r x = 0) ∧
    ((∀ x : A,
        TensorProduct.map ((LinearMap.id + tensorSwap k A).comp Δ) LinearMap.id (δ x) =
          assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)) +
            tensorSwap12 k A (assocLeft k A (TensorProduct.map LinearMap.id δ (Δ x)))) ↔
      ∀ x : A, ca2Tensor P r x = 0) ∧
    (∀ x y : A,
      (δ (P.star x y) =
        TensorProduct.map LinearMap.id (leftMulLin P.star x) (δ y) +
          TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) -
          TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
          TensorProduct.map (leftMulLin P.preLie y) LinearMap.id (Δ x)) ∧
      (Δ (P.bracket x y) =
        TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
          TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) +
          TensorProduct.map (leftMulLin P.mul y) LinearMap.id (δ x) +
          TensorProduct.map LinearMap.id (leftMulLin P.bracket x) (Δ y))) ∧
    ((∀ x y : A,
        δ (P.mul x y) - tensorSwap k A (δ (P.mul x y)) =
          TensorProduct.map LinearMap.id (leftMulLin P.mul x) (δ y) -
            tensorSwap k A (TensorProduct.map (leftMulLin P.mul x) LinearMap.id (δ y)) -
            TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) -
            tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) +
            TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) +
            tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.preLie y) (Δ x))) ↔
      ∀ x y : A, ca4Tensor P r x y = 0) ∧
    ((∀ x y : A,
        Δ (P.preLie x y) + tensorSwap k A (Δ (P.preLie x y)) =
          TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) +
            tensorSwap k A (TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y)) +
            TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y) +
            tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin P.preLie x) (Δ y)) -
            TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x) -
            tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin P.mul y) (δ x))) ↔
      ∀ x y : A, ca3Tensor P r x y = 0) :=
  ⟨forall_congr' (coboundary_pc1_iff_ca1 P r),
   forall_congr' (coboundary_pc2_iff_ca2 P r),
   coboundary_ppba_eq14_and_eq11 P r,
   forall_congr' fun x ↦ forall_congr' (coboundary_ppba_eq13_iff_ca4 P r x),
   forall_congr' fun x ↦ forall_congr' (coboundary_ppba_eq12_iff_ca3 P r x)⟩

/-! ### 4. Pre-Poisson Yang-Baxter Equation and Corollary `\label{PPYBE}` -/

/-- Definition (`zls.tex`, lines 1811–1816): `r ∈ A ⊗[k] A` satisfies the pre-Poisson Yang-Baxter
equation (PPYBE) in `P` if it satisfies both the `D`-equation (`zinbielDTensor P.zinbiel r = 0`)
and the `S`-equation (`preLieSTensor P.preLie r = 0`). -/
def IsPPYBESolution (P : PrePoissonAlgebra k A) (r : A ⊗[k] A) : Prop :=
  zinbielDTensor P.zinbiel r = 0 ∧ preLieSTensor P.preLie r = 0

/-- Corollary `\label{PPYBE}` (`zls.tex`, lines 1819–1823): Every symmetric solution `r` of the
PPYBE in a pre-Poisson algebra `P` defines a pre-Poisson bialgebra structure on `P` via Eqs.
`\label{CB1}` and `\label{CB2}`. -/
theorem isPrePoissonBialgebra_of_symm_ppybe (P : PrePoissonAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) (hYBE : IsPPYBESolution P r) :
    IsPrePoissonBialgebra P (zinbielCoboundary P.zinbiel r) (preLieCoboundary P.preLie r) := by
  obtain ⟨hD, hS⟩ := hYBE
  have hD2 : zinbielD2Tensor P.zinbiel r = 0 := ((zinbiel_dEq_equiv_of_symm P.zinbiel hr).2).mpr hD
  have hskew : r - tensorSwap k A r = 0 := by rw [hr, sub_self]
  have hZ := isZinbielBialgebra_of_symm_dEq P.zinbiel hr hD
  have hL := isPreLieBialgebra_of_symm_sEq P.preLie_leftSymm hr hS
  have hcond := coboundary_prePoisson_conditions P r
  have hpc1 : ∀ x : A, ca1Tensor P r x = 0 := fun x ↦ by
    simp [ca1Tensor, hS, hD2, hskew]
  have hpc2 : ∀ x : A, ca2Tensor P r x = 0 := fun x ↦ by
    simp [ca2Tensor, hS, hD2, hskew]
  have hca4 : ∀ x y : A, ca4Tensor P r x y = 0 := fun x y ↦ by
    simp [ca4Tensor, hskew]
  have hca3 : ∀ x y : A, ca3Tensor P r x y = 0 := fun x y ↦ by
    simp [ca3Tensor, hskew]
  exact ⟨⟨hZ.1, hL.2.1, hcond.1.mpr hpc1, hcond.2.1.mpr hpc2⟩,
    hZ, hL,
    fun x y ↦ (hcond.2.2.1 x y).1,
    fun x y ↦ (hcond.2.2.1 x y).2,
    hcond.2.2.2.1.mpr hca4,
    hcond.2.2.2.2.mpr hca3⟩

/-- Corollary `\label{PPYBE}` (`zls.tex`, lines 1819–1823): Every symmetric solution `r` of the
PPYBE makes `(P, zinbielCoboundary P.zinbiel r, preLieCoboundary P.preLie r)` a coboundary
pre-Poisson bialgebra. -/
theorem isCoboundaryPrePoissonBialgebra_of_symm_ppybe (P : PrePoissonAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) (hYBE : IsPPYBESolution P r) :
    IsCoboundaryPrePoissonBialgebra P (zinbielCoboundary P.zinbiel r)
      (preLieCoboundary P.preLie r) :=
  ⟨isPrePoissonBialgebra_of_symm_ppybe P hr hYBE, r, rfl, rfl⟩

end CoboundaryTheory

/-! ### 5. Non-Degenerate 2D Witness and Counterexamples to Literal Source Typos -/

section ConcreteWitnessAndCounterexamples

private theorem twoDim_prec_apply {k : Type*} [Field k] (a b c : k) (y x : k × k) :
    (twoDimPrePoissonAlgebra a b c).zinbiel.prec y x = ((0 : k), a * (x.1 * y.1)) := rfl

private theorem twoDim_preLie_apply {k : Type*} [Field k] (a b c : k) (x y : k × k) :
    (twoDimPrePoissonAlgebra a b c).preLie x y =
      (b * (x.1 * y.1), c * (x.1 * y.1) + b * (x.1 * y.2 + x.2 * y.1)) := rfl

/-- Concrete non-degenerate 2-dimensional coboundary pre-Poisson bialgebra over `ℚ`: on
`P = twoDimPrePoissonAlgebra 1 1 0` with `r = (1, 0) ⊗ₜ (0, 1) + (0, 1) ⊗ₜ (1, 0)`, `r` is a
nonzero symmetric solution of the PPYBE such that `*`, `∘`, `Δ`, and `δ` are all nonzero, `(P, Δ,
δ)` is a coboundary pre-Poisson bialgebra, and the finite-dimensional Manin-triple double
`(ℚ × ℚ) × Dual ℚ (ℚ × ℚ)` carries a compatible quadratic pre-Poisson algebra structure. -/
theorem nontrivial_coboundaryPrePoissonBialgebra :
    let P := twoDimPrePoissonAlgebra (1 : ℚ) 1 0
    let e₀ : ℚ × ℚ := (1, 0)
    let e₁ : ℚ × ℚ := (0, 1)
    let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := e₀ ⊗ₜ[ℚ] e₁ + e₁ ⊗ₜ[ℚ] e₀
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    tensorSwap ℚ (ℚ × ℚ) r = r ∧
      r ≠ 0 ∧
      IsPPYBESolution P r ∧
      P.mul e₀ e₀ ≠ 0 ∧
      P.preLie e₀ e₀ ≠ 0 ∧
      Δ e₀ ≠ 0 ∧
      δ e₁ ≠ 0 ∧
      IsCoboundaryPrePoissonBialgebra P Δ δ ∧
      ∃ (P₂ : PrePoissonAlgebra ℚ (Module.Dual ℚ (ℚ × ℚ)))
        (P_D : PrePoissonAlgebra ℚ ((ℚ × ℚ) × Module.Dual ℚ (ℚ × ℚ))),
        P₂.mul = dualComul Δ ∧ P₂.preLie = dualComul δ ∧
        IsQuadraticPrePoisson P_D (stdSymplecticBilin ℚ (ℚ × ℚ)) := by
  intro P e₀ e₁ r Δ δ
  have hm00 : P.mul e₀ e₀ = e₁ := by simp [P, e₀, e₁, twoDim_prec_apply]
  have hm01 : P.mul e₀ e₁ = 0 := by simp [P, e₀, e₁, twoDim_prec_apply]
  have hm10 : P.mul e₁ e₀ = 0 := by simp [P, e₀, e₁, twoDim_prec_apply]
  have hm11 : P.mul e₁ e₁ = 0 := by simp [P, e₁, twoDim_prec_apply]
  have hst00 : P.star e₀ e₀ = e₁ + e₁ := by rw [P.star_apply, hm00]
  have hst01 : P.star e₀ e₁ = 0 := by rw [P.star_apply, hm01, hm10, add_zero]
  have hst10 : P.star e₁ e₀ = 0 := by rw [P.star_apply, hm10, hm01, add_zero]
  have hst11 : P.star e₁ e₁ = 0 := by rw [P.star_apply, hm11, add_zero]
  have hp00 : P.preLie e₀ e₀ = e₀ := by ext <;> simp [P, e₀, twoDim_preLie_apply]
  have hp01 : P.preLie e₀ e₁ = e₁ := by ext <;> simp [P, e₀, e₁, twoDim_preLie_apply]
  have hp10 : P.preLie e₁ e₀ = e₁ := by ext <;> simp [P, e₀, e₁, twoDim_preLie_apply]
  have hp11 : P.preLie e₁ e₁ = 0 := by ext <;> simp [P, e₁, twoDim_preLie_apply]
  have hbr : ∀ u v : ℚ × ℚ, P.bracket u v = 0 := fun u v ↦ by
    rw [P.bracket_apply]; ext <;> simp [P, twoDim_preLie_apply] <;> ring
  have hr_symm : tensorSwap ℚ (ℚ × ℚ) r = r := by
    simp [r, map_add, add_comm]
  have hr_ne : r ≠ 0 := by
    intro h0
    have hev : evalTensor2 (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) r = 1 := by
      simp [r, e₀, e₁, map_add]
    rw [h0, map_zero] at hev
    exact one_ne_zero hev.symm
  have hD : zinbielDTensor P.zinbiel r = 0 := by
    simp only [zinbielDTensor_def, r, map_add, LinearMap.add_apply, liftTensorPair_tmul,
      zinbielDQuadMap_apply, ← P.mul_def, ← P.star_def,
      hm00, hm01, hm10, hm11, hst00, hst01, hst10, hst11,
      tmul_zero, zero_tmul, add_zero, sub_zero, zero_add, add_tmul]
    abel
  have hS : preLieSTensor P.preLie r = 0 := by
    simp only [preLieSTensor_def, r, map_add, LinearMap.add_apply, liftTensorPair_tmul,
      preLieSQuadMap_apply, ← P.bracket_def, hbr,
      hp00, hp01, hp10, hp11, tmul_zero, zero_tmul, neg_zero, add_zero, zero_add]
    abel
  have hYBE : IsPPYBESolution P r := ⟨hD, hS⟩
  have hCob := isCoboundaryPrePoissonBialgebra_of_symm_ppybe P hr_symm hYBE
  have hΔe₀ : Δ e₀ = e₁ ⊗ₜ[ℚ] e₁ := by
    simp only [Δ, r, zinbielCoboundary_apply, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      leftMulLin_apply, ← P.mul_def, ← P.star_def, hm00, hm01, hst00, hst01,
      tmul_zero, zero_tmul, zero_add, add_zero, tmul_add]
    abel
  have hδe₁ : δ e₁ = e₁ ⊗ₜ[ℚ] e₁ := by
    simp only [δ, r, preLieCoboundary_apply, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      leftMulLin_apply, ← P.bracket_def, hbr, hp10, hp11, tmul_zero, zero_tmul, add_zero, zero_add]
  have h11_ne : (e₁ ⊗ₜ[ℚ] e₁ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) ≠ 0 := by
    intro h0
    have hev : evalTensor2 (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (e₁ ⊗ₜ[ℚ] e₁) = 1 := by
      simp [e₁]
    rw [h0, map_zero] at hev
    exact one_ne_zero hev.symm
  obtain ⟨P₂, hP₂Δ, hP₂δ⟩ := (isPrePoissonCoalgebra_iff_dual Δ δ).mp hCob.1.1
  have hEquiv := prePoissonBialgebra_equiv_quadratic_matched P Δ δ P₂ hP₂Δ hP₂δ
  obtain ⟨P_D, hQ, -, -, -, -⟩ := hEquiv.1.mpr (hEquiv.2.1.mpr (hEquiv.2.2.mpr hCob.1))
  exact ⟨hr_symm, hr_ne, hYBE,
    by rw [hm00]; exact fun h ↦ one_ne_zero (congrArg Prod.snd h),
    by rw [hp00]; exact fun h ↦ one_ne_zero (congrArg Prod.fst h),
    by rw [hΔe₀]; exact h11_ne,
    by rw [hδe₁]; exact h11_ne,
    hCob, P₂, P_D, hP₂Δ, hP₂δ, hQ⟩

/-- Counterexample to the literal printed sign in Definition 4.10, Eq. `\label{ppba eq1.4}`
(`zls.tex`, line 1527): on `P = twoDimPrePoissonAlgebra 1 1 0` over `ℚ` with symmetric PPYBE
solution `r = (1, 0) ⊗ₜ (0, 1) + (0, 1) ⊗ₜ (1, 0)`, `(P, Δ, δ)` is a coboundary pre-Poisson
bialgebra, yet the literal printed equation
`δ(x ★ y) = -(I ⊗ L_★(x)) δ(y) - (I ⊗ L_★(y)) δ(x) + (L_∘(x) ⊗ I) Δ(y) + (L_∘(y) ⊗ I) Δ(x)`
fails at `x = y = (1, 0)`. -/
theorem counterexample_literal_ppba_eq14 :
    let P := twoDimPrePoissonAlgebra (1 : ℚ) 1 0
    let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := (1, 0) ⊗ₜ[ℚ] (0, 1) + (0, 1) ⊗ₜ[ℚ] (1, 0)
    let Δ := zinbielCoboundary P.zinbiel r
    let δ := preLieCoboundary P.preLie r
    IsCoboundaryPrePoissonBialgebra P Δ δ ∧
      ¬ (∀ x y : ℚ × ℚ,
        δ (P.star x y) =
          -TensorProduct.map LinearMap.id (leftMulLin P.star x) (δ y) -
            TensorProduct.map LinearMap.id (leftMulLin P.star y) (δ x) +
            TensorProduct.map (leftMulLin P.preLie x) LinearMap.id (Δ y) +
            TensorProduct.map (leftMulLin P.preLie y) LinearMap.id (Δ x)) := by
  intro P r Δ δ
  obtain ⟨-, -, -, -, -, -, hδe₁_ne, hCob, -⟩ := nontrivial_coboundaryPrePoissonBialgebra
  let e₀ : ℚ × ℚ := (1, 0)
  let e₁ : ℚ × ℚ := (0, 1)
  refine ⟨hCob, fun hlit ↦ ?_⟩
  have htrue := hCob.1.2.2.2.1 e₀ e₀
  have hfalse := hlit e₀ e₀
  have hsum : δ (P.star e₀ e₀) + δ (P.star e₀ e₀) = 0 := by
    calc δ (P.star e₀ e₀) + δ (P.star e₀ e₀)
        = (TensorProduct.map LinearMap.id (leftMulLin P.star e₀) (δ e₀) +
            TensorProduct.map LinearMap.id (leftMulLin P.star e₀) (δ e₀) -
            TensorProduct.map (leftMulLin P.preLie e₀) LinearMap.id (Δ e₀) -
            TensorProduct.map (leftMulLin P.preLie e₀) LinearMap.id (Δ e₀)) +
          (-TensorProduct.map LinearMap.id (leftMulLin P.star e₀) (δ e₀) -
            TensorProduct.map LinearMap.id (leftMulLin P.star e₀) (δ e₀) +
            TensorProduct.map (leftMulLin P.preLie e₀) LinearMap.id (Δ e₀) +
            TensorProduct.map (leftMulLin P.preLie e₀) LinearMap.id (Δ e₀)) := by
            conv_lhs =>
              congr
              · rw [htrue]
              · rw [hfalse]
      _ = 0 := by abel
  have hm00 : P.mul e₀ e₀ = e₁ := by simp [P, e₀, e₁, twoDim_prec_apply]
  have hst00 : P.star e₀ e₀ = (2 : ℚ) • e₁ := by rw [P.star_apply, hm00, ← two_smul ℚ e₁]
  rw [hst00, map_smul, ← add_smul] at hsum
  have h4 : (2 : ℚ) + 2 ≠ 0 := by norm_num
  exact hδe₁_ne ((smul_eq_zero.mp hsum).resolve_left h4)

/-- Explicit 2-dimensional counterexamples over `ℚ` to the literal printed signs in Proposition
`\label{CNPB}`, Eqs. `\label{CA1}` (`zls.tex`, line 1718) and `\label{CA2}` (`zls.tex`, line 1722)
on `P = twoDimPrePoissonAlgebra 1 1 0`:
1. For `r₁ = 2 (e₀ ⊗ₜ e₁) + e₁ ⊗ₜ e₀`, Eq. `\label{Pc1.1}` holds for all `x`, whereas the literal
   `\label{CA1}` tensor (`ca1Tensor P r₁ x - 2 • ∑_j (R_∘(a_j) ⊗ L_*(x) ⊗ I)((r₁ - τ(r₁)) ⊗ b_j)`)
   is nonzero at `x = e₀`.
2. For symmetric `r₂ = e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁`, the literal `\label{CA2}` tensor (with `+ I ⊗ L_*(x)
   ⊗ I` on `S(r₂)`) vanishes for all `x`, whereas Eq. `\label{Pc1.2}` fails at `x = e₀`. -/
theorem counterexample_literal_ca1_and_ca2 :
    let P := twoDimPrePoissonAlgebra (1 : ℚ) 1 0
    let e₀ : ℚ × ℚ := (1, 0)
    let e₁ : ℚ × ℚ := (0, 1)
    let r₁ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := (2 : ℚ) • (e₀ ⊗ₜ[ℚ] e₁) + e₁ ⊗ₜ[ℚ] e₀
    let Δ₁ := zinbielCoboundary P.zinbiel r₁
    let δ₁ := preLieCoboundary P.preLie r₁
    let litSkewTerm : ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) → (ℚ × ℚ) → ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :=
      fun r x ↦ liftTensorPair
        (LinearMap.mk₂ ℚ
          (fun u v ↦ LinearMap.mk₂ ℚ
            (fun a b ↦ P.preLie u a ⊗ₜ[ℚ] P.mul x v ⊗ₜ[ℚ] b)
            (fun _ _ _ ↦ by simp [map_add, add_tmul])
            (fun _ _ _ ↦ by simp [map_smul, smul_tmul])
            (fun _ _ _ ↦ by simp [tmul_add])
            (fun _ _ _ ↦ by simp [tmul_smul]))
          (fun _ _ _ ↦ by
            apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
            simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, add_tmul])
          (fun _ _ _ ↦ by
            apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
            simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply,
              ← TensorProduct.smul_tmul'])
          (fun _ _ _ ↦ by
            apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
            simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, tmul_add, add_tmul])
          (fun _ _ _ ↦ by
            apply LinearMap.ext; intro p; apply LinearMap.ext; intro q
            simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
              ← TensorProduct.smul_tmul']))
        (r - tensorSwap ℚ (ℚ × ℚ) r) r
    let r₂ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := e₀ ⊗ₜ[ℚ] e₀ + e₁ ⊗ₜ[ℚ] e₁
    let Δ₂ := zinbielCoboundary P.zinbiel r₂
    let δ₂ := preLieCoboundary P.preLie r₂
    ((∀ x : ℚ × ℚ,
        TensorProduct.map ((LinearMap.id - tensorSwap ℚ (ℚ × ℚ)).comp δ₁) LinearMap.id (Δ₁ x) =
          assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id Δ₁ (δ₁ x)) -
            tensorSwap12 ℚ (ℚ × ℚ)
              (assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id δ₁ (Δ₁ x)))) ∧
      ca1Tensor P r₁ e₀ - (2 : ℚ) • litSkewTerm r₁ e₀ ≠ 0) ∧
    (tensorSwap ℚ (ℚ × ℚ) r₂ = r₂ ∧
      (∀ x : ℚ × ℚ,
        TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id) (leftMulLin P.bracket x)
            (zinbielD2Tensor P.zinbiel r₂) +
          TensorProduct.map (TensorProduct.map (leftMulLin P.mul x) LinearMap.id) LinearMap.id
            (preLieSTensor P.preLie r₂) +
          TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin P.mul x)) LinearMap.id
            (preLieSTensor P.preLie r₂) = 0) ∧
      ¬ (TensorProduct.map ((LinearMap.id + tensorSwap ℚ (ℚ × ℚ)).comp Δ₂) LinearMap.id
            (δ₂ e₀) =
          assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id δ₂ (Δ₂ e₀)) +
            tensorSwap12 ℚ (ℚ × ℚ)
              (assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id δ₂ (Δ₂ e₀))))) := by
  intro P e₀ e₁ r₁ Δ₁ δ₁ litSkewTerm r₂ Δ₂ δ₂
  have hm00 : P.mul e₀ e₀ = e₁ := by simp [P, e₀, e₁, twoDim_prec_apply]
  have hm_x0 : ∀ x : ℚ × ℚ, P.mul x e₀ = x.1 • e₁ := fun x ↦ by
    simp [P, e₀, e₁, twoDim_prec_apply]
  have hm_x1 : ∀ x : ℚ × ℚ, P.mul x e₁ = 0 := fun x ↦ by
    simp [P, e₁, twoDim_prec_apply]
  have hst_x0 : ∀ x : ℚ × ℚ, P.star x e₀ = (2 * x.1) • e₁ := fun x ↦ by
    rw [P.star_apply, hm_x0]
    have hm_0x : P.mul e₀ x = x.1 • e₁ := by simp [P, e₀, e₁, twoDim_prec_apply]
    rw [hm_0x, ← add_smul, two_mul]
  have hst_x1 : ∀ x : ℚ × ℚ, P.star x e₁ = 0 := fun x ↦ by
    rw [P.star_apply, hm_x1]
    have hm_1x : P.mul e₁ x = 0 := by simp [P, e₁, twoDim_prec_apply]
    rw [hm_1x, add_zero]
  have hp00 : P.preLie e₀ e₀ = e₀ := by ext <;> simp [P, e₀, twoDim_preLie_apply]
  have hp01 : P.preLie e₀ e₁ = e₁ := by ext <;> simp [P, e₀, e₁, twoDim_preLie_apply]
  have hp10 : P.preLie e₁ e₀ = e₁ := by ext <;> simp [P, e₀, e₁, twoDim_preLie_apply]
  have hp11 : P.preLie e₁ e₁ = 0 := by ext <;> simp [P, e₁, twoDim_preLie_apply]
  have hbr : ∀ u v : ℚ × ℚ, P.bracket u v = 0 := fun u v ↦ by
    rw [P.bracket_apply]; ext <;> simp [P, twoDim_preLie_apply] <;> ring
  have hΔ₁_zero : Δ₁ = 0 := by
    apply LinearMap.ext; intro x
    simp only [Δ₁, r₁, zinbielCoboundary_apply, LinearMap.zero_apply, map_add, map_smul,
      TensorProduct.map_tmul, LinearMap.id_apply, leftMulLin_apply, ← P.mul_def, ← P.star_def,
      hm_x0 x, hm_x1 x, hst_x0 x, hst_x1 x, tmul_zero, zero_tmul, smul_zero, zero_add, add_zero,
      smul_tmul, tmul_smul, smul_smul, sub_self]
  have hpc1_r₁ : ∀ x : ℚ × ℚ,
      TensorProduct.map ((LinearMap.id - tensorSwap ℚ (ℚ × ℚ)).comp δ₁) LinearMap.id (Δ₁ x) =
        assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id Δ₁ (δ₁ x)) -
          tensorSwap12 ℚ (ℚ × ℚ)
            (assocLeft ℚ (ℚ × ℚ) (TensorProduct.map LinearMap.id δ₁ (Δ₁ x))) := fun x ↦ by
    have hmap0 : TensorProduct.map (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))
        (0 : (ℚ × ℚ) →ₗ[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) = 0 := by
      apply TensorProduct.ext'; intro a b; simp
    rw [hΔ₁_zero, hmap0]; simp
  have hca1_r₁ : ca1Tensor P r₁ e₀ = 0 := (coboundary_pc1_iff_ca1 P r₁ e₀).mp (hpc1_r₁ e₀)
  have h111_ne : (e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) ≠ 0 := by
    intro h0
    have hev : evalTensor3 (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)
        (e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁) = 1 := by simp [e₁]
    rw [h0, map_zero] at hev
    exact one_ne_zero hev.symm
  refine ⟨⟨hpc1_r₁, ?_⟩, ?_⟩
  · rw [hca1_r₁, zero_sub, neg_ne_zero]
    have hskew₁ : r₁ - tensorSwap ℚ (ℚ × ℚ) r₁ = e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀ := by
      simp only [r₁, map_add, two_smul, tensorSwap_tmul]; abel
    intro h0
    dsimp only [litSkewTerm] at h0
    rw [hskew₁] at h0
    have heval : -((2 : ℚ) • ((2 : ℚ) • (e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁))) = 0 := by
      simpa only [r₁, map_sub, map_add, map_smul, LinearMap.sub_apply,
        liftTensorPair_tmul, LinearMap.mk₂_apply, hm00, hm_x1 e₀, hp00, hp01, hp10, hp11,
        tmul_zero, zero_tmul, smul_zero, neg_zero, add_zero, zero_sub, smul_neg] using h0
    rw [neg_eq_zero, smul_smul] at heval
    have h4 : (2 : ℚ) * 2 ≠ 0 := by norm_num
    exact h111_ne ((smul_eq_zero.mp heval).resolve_left h4)
  · have hr₂_symm : tensorSwap ℚ (ℚ × ℚ) r₂ = r₂ := by simp [r₂, map_add]
    have hS_r₂ : preLieSTensor P.preLie r₂ =
        e₀ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀ ⊗ₜ[ℚ] e₁ := by
      simp only [preLieSTensor_def, r₂, map_add, LinearMap.add_apply, liftTensorPair_tmul,
        preLieSQuadMap_apply, ← P.bracket_def, hbr, hp00, hp01, hp10, hp11,
        tmul_zero, zero_tmul, add_zero]
      abel
    have had0 : ∀ x : ℚ × ℚ, leftMulLin P.bracket x = 0 := fun x ↦ by
      apply LinearMap.ext; intro y; simp [hbr]
    refine ⟨hr₂_symm, fun x ↦ ?_, ?_⟩
    · have hm0 : TensorProduct.map
          (TensorProduct.map (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] _) (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] _))
          (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) = 0 := by
        apply TensorProduct.ext'; intro u c
        induction u using TensorProduct.inductionOn <;> simp [add_tmul]
      rw [had0 x, hm0, LinearMap.zero_apply, zero_add, hS_r₂]
      simp only [map_sub, TensorProduct.map_tmul, LinearMap.id_apply, leftMulLin_apply,
        hm_x0 x, hm_x1 x, zero_tmul, tmul_zero, sub_zero, zero_sub, smul_tmul, tmul_smul]
      abel
    · intro hpc2
      have h0 : ca2Tensor P r₂ e₀ = 0 := (coboundary_pc2_iff_ca2 P r₂ e₀).mp hpc2
      have hskew₂ : r₂ - tensorSwap ℚ (ℚ × ℚ) r₂ = 0 := by rw [hr₂_symm, sub_self]
      have hm0 : TensorProduct.map
          (TensorProduct.map (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] _) (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] _))
          (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) = 0 := by
        apply TensorProduct.ext'; intro u c
        induction u using TensorProduct.inductionOn <;> simp [add_tmul]
      have hca2 : ca2Tensor P r₂ e₀ = e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁ + e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁ := by
        simp only [ca2Tensor, had0 e₀, hm0, LinearMap.zero_apply, zero_add, hskew₂, map_zero,
          add_zero, hS_r₂, map_sub, TensorProduct.map_tmul, LinearMap.id_apply, leftMulLin_apply,
          hm00, hm_x1 e₀, zero_tmul, tmul_zero, sub_zero, zero_sub]
        abel
      rw [hca2, ← two_smul ℚ (e₁ ⊗ₜ[ℚ] e₁ ⊗ₜ[ℚ] e₁)] at h0
      have h2 : (2 : ℚ) ≠ 0 := by norm_num
      exact h111_ne ((smul_eq_zero.mp h0).resolve_left h2)

end ConcreteWitnessAndCounterexamples

end Papers.arxiv_2504_15092
