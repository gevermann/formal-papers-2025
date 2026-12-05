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

public import Papers.arxiv_2504_15092.ZinbielBialgebras

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pre-Lie Coalgebras, Pre-Lie Bialgebras, Matched Pairs of Lie Algebras, and the S-Equation

This module formalizes the pre-Lie half of Section 4.1 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`)
under standard Lean axioms, covering pre-Lie coalgebras, pre-Lie bialgebras, quadratic pre-Lie
algebras (Eq. `\label{ef2}`), matched pairs of Lie algebras (Eq. `\label{eq:140}`), the four-way
equivalence of Theorem 4.5, the `S`-equation, and coboundary pre-Lie bialgebras (Theorem 4.6, Eq.
`\label{CB2}`).

## Main declarations

- `commBracket_jacobi_of_isLeftSymmetric`: Jacobi identity of the commutator Lie bracket of any
  left-symmetric (pre-Lie) multiplication.
- `IsPreLieCoalgebra`, `isPreLieCoalgebra_iff_dual`, `IsPreLieBialgebra`: Definition 4.4.
- `IsQuadraticPreLie`, `IsQuadraticPreLie.isSymplecticLie`: quadratic pre-Lie algebras
  (Eq. `\label{ef2}`) and their sub-adjacent symplectic Lie structure.
- `IsLieMatchedPair`, `lieDoubleBracket`, `isLieMatchedPair_iff_jacobi`: matched pairs of Lie
  algebras and their unified bracket (Eq. `\label{eq:140}`).
- `preLieBialgebra_equiv_quadratic_matched`: Theorem 4.5 (`(1) ↔ (3) ↔ (2) ↔ (4)`).
- `preLieSTensor`, `preLieCoboundary`, `preLieCoboundary_coassoc_eq_s_of_symm`,
  `isPreLieBialgebra_of_symm_sEq`: the `S`-equation and Theorem 4.6 (`\label{CB2}`).

## Source correspondence

- `zls.tex`, Section 4.1 (lines 1427–1486):
  - Definition 4.4 (lines 1427–1444): `IsPreLieCoalgebra`, `IsPreLieBialgebra`.
  - Quadratic pre-Lie algebra `\label{ef2}` (lines 1446–1449): `IsQuadraticPreLie`.
  - Theorem 4.5 (lines 1451–1467): `IsLieMatchedPair`, `preLieBialgebra_equiv_quadratic_matched`.
  - `S(r)` and Theorem 4.6, `\label{CB2}` (lines 1470–1486): `preLieSTensor`, `preLieCoboundary`,
    `isPreLieBialgebra_of_symm_sEq`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap TensorProduct

section PreLieBialgebras

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

theorem eq_of_expr_zero_pos {G : Type*} [AddCommGroup G] {a b c : G}
    (hc : c = 0) (h : a - b = c) : a = b :=
  sub_eq_zero.mp (h.trans hc)

theorem eq_of_expr_zero_neg {G : Type*} [AddCommGroup G] {a b c : G}
    (hc : c = 0) (h : b - a = c) : a = b :=
  (sub_eq_zero.mp (h.trans hc)).symm

/-- The commutator `[x, y] = x ∘ y - y ∘ x` of any left-symmetric multiplication satisfies the
Jacobi identity. -/
theorem commBracket_jacobi_of_isLeftSymmetric {circ : A →ₗ[k] A →ₗ[k] A}
    (hcirc : IsLeftSymmetric circ) (x y z : A) :
    commBracket circ x (commBracket circ y z) +
        commBracket circ y (commBracket circ z x) +
        commBracket circ z (commBracket circ x y) = 0 := by
  calc commBracket circ x (commBracket circ y z) +
          commBracket circ y (commBracket circ z x) +
          commBracket circ z (commBracket circ x y)
      = -mulAssociator circ x y z + mulAssociator circ y x z -
          mulAssociator circ y z x + mulAssociator circ z y x -
          mulAssociator circ z x y + mulAssociator circ x z y := by
        simp only [commBracket_apply, mulAssociator_apply, map_sub]
        abel
    _ = 0 := by rw [hcirc x y z, hcirc y z x, hcirc z x y]; abel

/-! ### 1. Pre-Lie Coalgebras and Pre-Lie Bialgebras -/

/-- Definition 4.4(1) (`zls.tex`, lines 1429–1433): `(A, δ)` is a pre-Lie coalgebra if
`(δ ⊗ I) δ - (I ⊗ δ) δ = τ₁₂ ((δ ⊗ I) δ - (I ⊗ δ) δ)`. -/
def IsPreLieCoalgebra (δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  ∀ x : A,
    TensorProduct.map δ LinearMap.id (δ x) -
        assocLeft k A (TensorProduct.map LinearMap.id δ (δ x)) =
      tensorSwap12 k A
        (TensorProduct.map δ LinearMap.id (δ x) -
          assocLeft k A (TensorProduct.map LinearMap.id δ (δ x)))

/-- On a finite-dimensional space `A`, `(A, δ)` is a pre-Lie coalgebra if and only if `dualComul δ`
is left-symmetric (a pre-Lie algebra) on `A*`. -/
theorem isPreLieCoalgebra_iff_dual [FiniteDimensional k A] (δ : A →ₗ[k] A ⊗[k] A) :
    IsPreLieCoalgebra δ ↔ IsLeftSymmetric (dualComul δ) := by
  constructor
  · intro h a b c
    ext x
    have hx := congrArg (evalTensor3 a b c) (h x)
    simp only [map_sub, evalTensor3_tensorSwap12, evalTensor3_map_left,
      evalTensor3_map_right] at hx
    simpa [mulAssociator_apply] using hx
  · intro h x
    apply eq_of_forall_evalTensor3_eq
    intro a b c
    have hx := DFunLike.congr_fun (h a b c) x
    simp only [mulAssociator_apply, LinearMap.sub_apply, dualComul_apply] at hx
    simp only [map_sub, evalTensor3_tensorSwap12, evalTensor3_map_left, evalTensor3_map_right]
    exact hx

/-- Definition 4.4(2) (`zls.tex`, lines 1434–1444): `(A, ∘, δ)` is a pre-Lie bialgebra if `(A, ∘)`
is a pre-Lie algebra, `(A, δ)` is a pre-Lie coalgebra, and the compatibility identities on lines
1439–1440 hold with `ad(x) = L_∘(x) - R_∘(x)`. -/
def IsPreLieBialgebra (circ : A →ₗ[k] A →ₗ[k] A) (δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  IsLeftSymmetric circ ∧
  IsPreLieCoalgebra δ ∧
  (∀ x y : A,
    δ (commBracket circ x y) =
      TensorProduct.map (leftMulLin circ x) LinearMap.id (δ y) +
        TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) x) (δ y) -
        TensorProduct.map (leftMulLin circ y) LinearMap.id (δ x) -
        TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) y) (δ x)) ∧
  (∀ x y : A,
    δ (circ x y) - tensorSwap k A (δ (circ x y)) =
      (LinearMap.id - tensorSwap k A : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A))
        (TensorProduct.map LinearMap.id (rightMulLin circ y) (δ x) +
          TensorProduct.map (leftMulLin circ x) LinearMap.id (δ y) +
          TensorProduct.map LinearMap.id (leftMulLin circ x) (δ y)))

/-- Quadratic pre-Lie algebra (`zls.tex`, lines 1446–1449, Eq. `\label{ef2}`): `(A, ∘)` is a
pre-Lie algebra equipped with a nondegenerate antisymmetric bilinear form `ω` satisfying
`ω(x ∘ y, z) = -ω(y, [x, z])`. -/
def IsQuadraticPreLie (circ : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A) : Prop :=
  IsLeftSymmetric circ ∧ ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
  ∀ x y z : A, ω (circ x y) z = -ω y (commBracket circ x z)

/-- The sub-adjacent Lie algebra `(A, [·,·])` of a quadratic pre-Lie algebra `(A, ∘, ω)` is a
symplectic Lie algebra with respect to `ω`. -/
theorem IsQuadraticPreLie.isSymplecticLie {circ : A →ₗ[k] A →ₗ[k] A}
    {ω : LinearMap.BilinForm k A} (h : IsQuadraticPreLie circ ω) :
    IsSymplecticLie (commBracket circ) ω := by
  rcases h with ⟨hcirc, hnd, hskew, hcompat⟩
  refine ⟨commBracket_self circ, commBracket_jacobi_of_isLeftSymmetric hcirc, hnd, hskew,
    fun x y z ↦ ?_⟩
  have h1 := hcompat x y z
  have h2 := hcompat y x z
  have hzx : commBracket circ x z = -commBracket circ z x := by
    simp only [commBracket_apply]; abel
  have hy1 : ω y (commBracket circ x z) = ω (commBracket circ z x) y := by
    rw [hzx, map_neg, hskew y (commBracket circ z x), neg_neg]
  have hx1 : ω x (commBracket circ y z) = -ω (commBracket circ y z) x :=
    hskew x (commBracket circ y z)
  have hbr : ω (commBracket circ x y) z = ω (circ x y) z - ω (circ y x) z := by
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
  linear_combination hbr + h1 - h2 - hy1 + hx1

/-! ### 2. Matched Pairs of Lie Algebras and Theorem 4.5 -/

/-- A matched pair of Lie algebras `(br₁, br₂, ρ₁, ρ₂)` (`zls.tex`, lines 1462–1463 and 1566–1567).
-/
def IsLieMatchedPair {B : Type*} [AddCommGroup B] [Module k B]
    (br₁ : A →ₗ[k] A →ₗ[k] A) (br₂ : B →ₗ[k] B →ₗ[k] B)
    (ρ₁ : A →ₗ[k] Module.End k B) (ρ₂ : B →ₗ[k] Module.End k A) : Prop :=
  (∀ x y : A, ρ₁ (br₁ x y) = ρ₁ x * ρ₁ y - ρ₁ y * ρ₁ x) ∧
  (∀ a b : B, ρ₂ (br₂ a b) = ρ₂ a * ρ₂ b - ρ₂ b * ρ₂ a) ∧
  (∀ (x y : A) (a : B),
    ρ₂ a (br₁ x y) =
      br₁ (ρ₂ a x) y + br₁ x (ρ₂ a y) + ρ₂ (ρ₁ y a) x - ρ₂ (ρ₁ x a) y) ∧
  (∀ (x : A) (a b : B),
    ρ₁ x (br₂ a b) =
      br₂ (ρ₁ x a) b + br₂ a (ρ₁ x b) + ρ₁ (ρ₂ b x) a - ρ₁ (ρ₂ a x) b)

/-- Unified Lie bracket `[(x, a), (y, b)]` (`\label{eq:140}`, `zls.tex`, line 1558) on `A × B`. -/
def lieDoubleBracket {B : Type*} [AddCommGroup B] [Module k B]
    (br₁ : A →ₗ[k] A →ₗ[k] A) (br₂ : B →ₗ[k] B →ₗ[k] B)
    (ρ₁ : A →ₗ[k] Module.End k B) (ρ₂ : B →ₗ[k] Module.End k A) :
    (A × B) →ₗ[k] (A × B) →ₗ[k] (A × B) :=
  LinearMap.mk₂ k
    (fun p q ↦
      (br₁ p.1 q.1 + ρ₂ p.2 q.1 - ρ₂ q.2 p.1,
       br₂ p.2 q.2 + ρ₁ p.1 q.2 - ρ₁ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add, smul_sub])
    (fun p q₁ q₂ ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add, smul_sub])

@[simp] theorem lieDoubleBracket_apply {B : Type*} [AddCommGroup B] [Module k B]
    (br₁ : A →ₗ[k] A →ₗ[k] A) (br₂ : B →ₗ[k] B →ₗ[k] B)
    (ρ₁ : A →ₗ[k] Module.End k B) (ρ₂ : B →ₗ[k] Module.End k A) (p q : A × B) :
    lieDoubleBracket br₁ br₂ ρ₁ ρ₂ p q =
      (br₁ p.1 q.1 + ρ₂ p.2 q.1 - ρ₂ q.2 p.1,
       br₂ p.2 q.2 + ρ₁ p.1 q.2 - ρ₁ q.1 p.2) := rfl

/-- Characterization of `IsLieMatchedPair` via the Jacobi identity of `lieDoubleBracket`. -/
theorem isLieMatchedPair_iff_jacobi {B : Type*} [AddCommGroup B] [Module k B]
    {br₁ : A →ₗ[k] A →ₗ[k] A} {br₂ : B →ₗ[k] B →ₗ[k] B}
    (hself₁ : ∀ x : A, br₁ x x = 0)
    (hjac₁ : ∀ x y z : A, br₁ x (br₁ y z) + br₁ y (br₁ z x) + br₁ z (br₁ x y) = 0)
    (hself₂ : ∀ a : B, br₂ a a = 0)
    (hjac₂ : ∀ a b c : B, br₂ a (br₂ b c) + br₂ b (br₂ c a) + br₂ c (br₂ a b) = 0)
    (ρ₁ : A →ₗ[k] Module.End k B) (ρ₂ : B →ₗ[k] Module.End k A) :
    IsLieMatchedPair br₁ br₂ ρ₁ ρ₂ ↔
      ∀ u v w : A × B,
        lieDoubleBracket br₁ br₂ ρ₁ ρ₂ u (lieDoubleBracket br₁ br₂ ρ₁ ρ₂ v w) +
          lieDoubleBracket br₁ br₂ ρ₁ ρ₂ v (lieDoubleBracket br₁ br₂ ρ₁ ρ₂ w u) +
          lieDoubleBracket br₁ br₂ ρ₁ ρ₂ w (lieDoubleBracket br₁ br₂ ρ₁ ρ₂ u v) = 0 := by
  have hskew₁ : ∀ x y : A, br₁ y x = -br₁ x y := fun x y ↦ by
    have h0 := hself₁ (x + y)
    simp only [map_add, LinearMap.add_apply, hself₁ x, hself₁ y, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hskew₂ : ∀ a b : B, br₂ b a = -br₂ a b := fun a b ↦ by
    have h0 := hself₂ (a + b)
    simp only [map_add, LinearMap.add_apply, hself₂ a, hself₂ b, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  let L := lieDoubleBracket br₁ br₂ ρ₁ ρ₂
  let J : A × B → A × B → A × B → A × B := fun u v w ↦ L u (L v w) + L v (L w u) + L w (L u v)
  have hJ_add₁ : ∀ u₁ u₂ v w, J (u₁ + u₂) v w = J u₁ v w + J u₂ v w := fun _ _ _ _ ↦ by
    simp only [J, map_add, LinearMap.add_apply]; abel
  have hJ_add₂ : ∀ u v₁ v₂ w, J u (v₁ + v₂) w = J u v₁ w + J u v₂ w := fun _ _ _ _ ↦ by
    simp only [J, map_add, LinearMap.add_apply]; abel
  have hJ_add₃ : ∀ u v w₁ w₂, J u v (w₁ + w₂) = J u v w₁ + J u v w₂ := fun _ _ _ _ ↦ by
    simp only [J, map_add, LinearMap.add_apply]; abel
  have hL_skew : ∀ u v, L v u = -L u v := fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
    apply Prod.ext <;>
      simp only [L, lieDoubleBracket_apply, Prod.fst_neg, Prod.snd_neg, hskew₁ y x, hskew₂ b a] <;>
      abel
  have hJ_cyc : ∀ u v w, J v w u = J u v w := fun u v w ↦ by simp only [J]; abel
  have hJ_swap : ∀ u v w, J v u w = -J u v w := fun u v w ↦ by
    simp only [J, hL_skew v u, hL_skew w v, hL_skew u w, map_neg]
    abel
  constructor
  · rintro ⟨r₁, r₂, c₁, c₂⟩ u v w
    have hu : u = (u.1, 0) + (0, u.2) := by apply Prod.ext <;> simp
    have hv : v = (v.1, 0) + (0, v.2) := by apply Prod.ext <;> simp
    have hw : w = (w.1, 0) + (0, w.2) := by apply Prod.ext <;> simp
    have j_aaa : ∀ x y z : A, J (x, 0) (y, 0) (z, 0) = 0 := fun x y z ↦ by
      apply Prod.ext
      · simp only [J, L, lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero]
        exact hjac₁ x y z
      · simp only [J, L, lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero]
    have j_bbb : ∀ a b c : B, J (0, a) (0, b) (0, c) = 0 := fun a b c ↦ by
      apply Prod.ext
      · simp only [J, L, lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero]
      · simp only [J, L, lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero]
        exact hjac₂ a b c
    have j_aab : ∀ (x y : A) (a : B), J (x, 0) (y, 0) (0, a) = 0 := fun x y a ↦ by
      apply Prod.ext
      · simp only [J, L, lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
          LinearMap.neg_apply]
        rw [hskew₁ (ρ₂ a x) y, c₁ x y a]
        abel
      · have hr := DFunLike.congr_fun (r₁ x y) a
        simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hr
        simp only [J, L, lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero, hr]
        abel
    have j_abb : ∀ (x : A) (a b : B), J (x, 0) (0, a) (0, b) = 0 := fun x a b ↦ by
      apply Prod.ext
      · have hr := DFunLike.congr_fun (r₂ a b) x
        simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hr
        simp only [J, L, lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero, hr]
        abel
      · simp only [J, L, lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
          LinearMap.neg_apply]
        rw [hskew₂ (ρ₁ x a) b, c₂ x a b]
        abel
    change J u v w = 0
    rw [hu, hv, hw]
    simp only [hJ_add₁, hJ_add₂, hJ_add₃]
    have j_aba : ∀ (x z : A) (a : B), J (x, 0) (0, a) (z, 0) = 0 := fun x z a ↦ by
      rw [hJ_cyc (z, 0) (x, 0) (0, a), j_aab]
    have j_baa : ∀ (y z : A) (a : B), J (0, a) (y, 0) (z, 0) = 0 := fun y z a ↦ by
      rw [← hJ_cyc (0, a) (y, 0) (z, 0), j_aab]
    have j_bab : ∀ (y : A) (a c : B), J (0, a) (y, 0) (0, c) = 0 := fun y a c ↦ by
      rw [hJ_swap (y, 0) (0, a) (0, c), j_abb, neg_zero]
    have j_bba : ∀ (z : A) (a b : B), J (0, a) (0, b) (z, 0) = 0 := fun z a b ↦ by
      rw [hJ_cyc (z, 0) (0, a) (0, b), j_abb]
    simp only [j_aaa, j_aab, j_aba, j_baa, j_abb, j_bab, j_bba, j_bbb, add_zero]
  · intro hJ
    refine ⟨fun x y ↦ ?_, fun a b ↦ ?_, fun x y a ↦ ?_, fun x a b ↦ ?_⟩
    · ext a
      have e := congrArg Prod.snd (hJ (x, 0) (y, 0) (0, a))
      simp only [lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
        LinearMap.sub_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · ext x
      have e := congrArg Prod.fst (hJ (x, 0) (0, a) (0, b))
      simp only [lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
        LinearMap.sub_apply, mul_apply_eq_comp] at e ⊢
      exact eq_of_expr_zero_neg e (by abel)
    · have e := congrArg Prod.fst (hJ (x, 0) (y, 0) (0, a))
      simp only [lieDoubleBracket_apply, Prod.fst_add, Prod.fst_zero, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
        LinearMap.neg_apply] at e
      rw [hskew₁ (ρ₂ a x) y] at e
      exact eq_of_expr_zero_pos e (by abel)
    · have e := congrArg Prod.snd (hJ (x, 0) (0, a) (0, b))
      simp only [lieDoubleBracket_apply, Prod.snd_add, Prod.snd_zero, map_zero,
        LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_sub, map_neg, neg_zero,
        LinearMap.neg_apply] at e
      rw [hskew₂ (ρ₁ x a) b] at e
      exact eq_of_expr_zero_pos e (by abel)

/-- Theorem 4.5 (`zls.tex`, lines 1451–1467): For a finite-dimensional pre-Lie algebra `(A, ∘₁)`
and comultiplication `δ : A →ₗ[k] A ⊗[k] A` inducing a pre-Lie algebra `(A*, ∘₂)` (`∘₂ = δ*`),
conditions (1) quadratic pre-Lie double on `A × A*`, (2) matched pair of Lie algebras
`(g(A), g(A*), L_{∘₁}*, L_{∘₂}*)`, (3) matched pair of pre-Lie algebras
`((A, ∘₁), (A*, ∘₂), ad₁*, -R_{∘₁}*, ad₂*, -R_{∘₂}*)`, and (4) pre-Lie bialgebra `(A, ∘₁, δ)` are
mutually equivalent. -/
theorem preLieBialgebra_equiv_quadratic_matched [FiniteDimensional k A]
    {circ₁ : A →ₗ[k] A →ₗ[k] A} (hcirc₁ : IsLeftSymmetric circ₁)
    (δ : A →ₗ[k] A ⊗[k] A)
    {circ₂ : Module.Dual k A →ₗ[k] Module.Dual k A →ₗ[k] Module.Dual k A}
    (hcirc₂ : IsLeftSymmetric circ₂) (hδ : circ₂ = dualComul δ) :
    let ρ_L₁ := dualEnd (leftMulLin circ₁)
    let ρ_L₂ := coadjDualEnd (leftMulLin circ₂)
    let ρ₁ := dualEnd (leftMulLin (commBracket circ₁))
    let μ₁ := -dualEnd (rightMulLin circ₁)
    let ρ₂ := coadjDualEnd (leftMulLin (commBracket circ₂))
    let μ₂ := -coadjDualEnd (rightMulLin circ₂)
    ((∃ circ_D : (A × Module.Dual k A) →ₗ[k] (A × Module.Dual k A) →ₗ[k] (A × Module.Dual k A),
        IsQuadraticPreLie circ_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, circ_D (x, 0) (y, 0) = (circ₁ x y, 0)) ∧
        (∀ a b : Module.Dual k A, circ_D (0, a) (0, b) = (0, circ₂ a b))) ↔
      IsPreLieMatchedPair circ₁ circ₂ ρ₁ μ₁ ρ₂ μ₂) ∧
    (IsPreLieMatchedPair circ₁ circ₂ ρ₁ μ₁ ρ₂ μ₂ ↔
      IsLieMatchedPair (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂) ∧
    (IsLieMatchedPair (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂ ↔
      IsPreLieBialgebra circ₁ δ) := by
  intro ρ_L₁ ρ_L₂ ρ₁ μ₁ ρ₂ μ₂
  have hcoal : IsPreLieCoalgebra δ := (isPreLieCoalgebra_iff_dual δ).mpr (hδ ▸ hcirc₂)
  have hsub₁_diff : ρ₁ - μ₁ = ρ_L₁ := by
    ext x a y
    simp [ρ₁, μ₁, ρ_L₁, commBracket_apply]; ring
  have hsub₂_diff : ρ₂ - μ₂ = ρ_L₂ := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    apply eq_of_forall_dual_apply_eq k; intro b
    simp only [LinearMap.sub_apply, map_sub, ρ₂, μ₂, ρ_L₂, LinearMap.neg_apply, map_neg,
      apply_coadjDualEnd, leftMulLin_apply, rightMulLin_apply, commBracket_apply]
    ring
  have h13 : (∃ circ_D : (A × Module.Dual k A) →ₗ[k] (A × Module.Dual k A) →ₗ[k]
          (A × Module.Dual k A),
        IsQuadraticPreLie circ_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, circ_D (x, 0) (y, 0) = (circ₁ x y, 0)) ∧
        (∀ a b : Module.Dual k A, circ_D (0, a) (0, b) = (0, circ₂ a b))) ↔
      IsPreLieMatchedPair circ₁ circ₂ ρ₁ μ₁ ρ₂ μ₂ := by
    constructor
    · rintro ⟨circ_D, ⟨hLS, _, _, hcompat⟩, hs₁, hs₂⟩
      have hbr₁ : ∀ x y : A, commBracket circ_D (x, 0) (y, 0) = (commBracket circ₁ x y, 0) :=
        fun x y ↦ by apply Prod.ext <;> simp [commBracket_apply, hs₁]
      have hbr₂ : ∀ a b : Module.Dual k A,
          commBracket circ_D (0, a) (0, b) = (0, commBracket circ₂ a b) :=
        fun a b ↦ by apply Prod.ext <;> simp [commBracket_apply, hs₂]
      have hax_fst : ∀ (x : A) (a : Module.Dual k A),
          (circ_D (0, a) (x, 0)).1 = ρ₂ a x := fun x a ↦ by
        apply eq_of_forall_dual_apply_eq k; intro b
        have e := hcompat (0, a) (x, 0) (0, b)
        rw [hbr₂] at e
        simp only [stdSymplecticBilin_apply, map_zero, sub_zero, ρ₂,
          apply_coadjDualEnd, leftMulLin_apply] at e ⊢
        exact e
      have hxa_snd : ∀ (x : A) (a : Module.Dual k A),
          (circ_D (x, 0) (0, a)).2 = ρ₁ x a := fun x a ↦ by
        ext z
        have e := hcompat (x, 0) (0, a) (z, 0)
        rw [hbr₁] at e
        simp only [stdSymplecticBilin_apply, map_zero, LinearMap.zero_apply, zero_sub, neg_neg,
          ρ₁, dualEnd_apply, leftMulLin_apply] at e ⊢
        linear_combination -e
      have hxa_fst : ∀ (x : A) (a : Module.Dual k A),
          (circ_D (x, 0) (0, a)).1 = μ₂ a x := fun x a ↦ by
        apply eq_of_forall_dual_apply_eq k; intro c
        have e := hcompat (0, a) (0, c) (x, 0)
        rw [hs₂] at e
        simp only [stdSymplecticBilin_apply, commBracket_apply, map_sub, map_zero,
          zero_sub, hax_fst, ρ₂, μ₂, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.sub_apply,
          apply_coadjDualEnd, leftMulLin_apply, rightMulLin_apply] at e ⊢
        linear_combination e
      have hax_snd : ∀ (x : A) (a : Module.Dual k A),
          (circ_D (0, a) (x, 0)).2 = μ₁ x a := fun x a ↦ by
        ext z
        have e := hcompat (x, 0) (z, 0) (0, a)
        rw [hs₁] at e
        simp only [stdSymplecticBilin_apply, commBracket_apply,
          map_sub, map_zero, sub_zero, hxa_snd, ρ₁, μ₁, LinearMap.neg_apply, neg_neg, dualEnd_apply,
          leftMulLin_apply, rightMulLin_apply] at e ⊢
        linear_combination -e
      have hxa : ∀ (x : A) (a : Module.Dual k A),
          circ_D (x, 0) (0, a) = (μ₂ a x, ρ₁ x a) :=
        fun x a ↦ Prod.ext (hxa_fst x a) (hxa_snd x a)
      have hax : ∀ (x : A) (a : Module.Dual k A),
          circ_D (0, a) (x, 0) = (ρ₂ a x, μ₁ x a) :=
        fun x a ↦ Prod.ext (hax_fst x a) (hax_snd x a)
      rw [isPreLieMatchedPair_iff_extendingStruct circ₁ hcirc₁]
      have hmul_eq : preLieUnifiedMul circ₁
          { ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := circ₂ } = circ_D := by
        apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
        have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
          apply Prod.ext <;> simp
        have hq : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
          apply Prod.ext <;> simp
        conv_rhs => rw [hp, hq]
        simp only [map_add, LinearMap.add_apply, hs₁, hs₂, hxa, hax]
        apply Prod.ext <;> simp; abel
      rw [isPreLieExtendingStruct_iff_leftSymm, hmul_eq]
      exact hLS
    · intro hmp
      have hExt := (isPreLieMatchedPair_iff_extendingStruct circ₁ hcirc₁ circ₂ ρ₁ μ₁ ρ₂ μ₂).mp hmp
      let circ_D := preLieUnifiedMul circ₁
        { ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := circ₂ }
      refine ⟨circ_D, ⟨hExt, stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
        fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩, fun x y ↦ ?_, fun a b ↦ ?_⟩
      · simp [circ_D, ρ₁, μ₁, ρ₂, μ₂, commBracket_apply]; ring
      · apply Prod.ext <;> simp [circ_D]
      · apply Prod.ext <;> simp [circ_D]
  have h32 : IsPreLieMatchedPair circ₁ circ₂ ρ₁ μ₁ ρ₂ μ₂ ↔
      IsLieMatchedPair (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂ := by
    have hj₁ := commBracket_jacobi_of_isLeftSymmetric hcirc₁
    have hj₂ := commBracket_jacobi_of_isLeftSymmetric hcirc₂
    constructor
    · intro hmp
      have hExt := (isPreLieMatchedPair_iff_extendingStruct circ₁ hcirc₁ circ₂ ρ₁ μ₁ ρ₂ μ₂).mp hmp
      let circ_D := preLieUnifiedMul circ₁
        { ρ₁ := ρ₁, μ₁ := μ₁, ρ₂ := ρ₂, μ₂ := μ₂, g := 0, preLie₂ := circ₂ }
      have hbr_eq : commBracket circ_D =
          lieDoubleBracket (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂ := by
        apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
        rw [← hsub₁_diff, ← hsub₂_diff]
        apply Prod.ext <;> simp [circ_D, commBracket_apply] <;> abel
      rw [isLieMatchedPair_iff_jacobi (commBracket_self circ₁) hj₁ (commBracket_self circ₂) hj₂,
        ← hbr_eq]
      exact commBracket_jacobi_of_isLeftSymmetric hExt
    · intro hlie
      have hjac := (isLieMatchedPair_iff_jacobi (commBracket_self circ₁) hj₁
        (commBracket_self circ₂) hj₂ ρ_L₁ ρ_L₂).mp hlie
      let br_D := lieDoubleBracket (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂
      have hself_D : ∀ u, br_D u u = 0 := fun ⟨x, a⟩ ↦ by
        apply Prod.ext <;> simp [br_D, commBracket_self]
      have hsymp : IsSymplecticLie br_D (stdSymplecticBilin k A) := by
        refine ⟨hself_D, hjac, stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
          fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
        simp [br_D, ρ_L₁, ρ_L₂, commBracket_apply]; ring
      obtain ⟨circ_D, ⟨hcompat, hLS, _⟩, -⟩ := existsUnique_preLieOfSymplecticLie hsymp
      refine h13.mp ⟨circ_D, ⟨hLS, stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
        fun u v w ↦ ?_⟩, fun x y ↦ ?_, fun a b ↦ ?_⟩
      · obtain ⟨_, hbr⟩ := preLieOfSymplecticLie hsymp circ_D hcompat
        rw [hbr]; exact hcompat u v w
      · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
        rw [hcompat]
        simp [br_D, ρ_L₁]
      · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
        rw [hcompat]
        simp [br_D, ρ_L₂]
  have h24 : IsLieMatchedPair (commBracket circ₁) (commBracket circ₂) ρ_L₁ ρ_L₂ ↔
      IsPreLieBialgebra circ₁ δ := by
    have hrep₁ : ∀ x y : A,
        ρ_L₁ (commBracket circ₁ x y) = ρ_L₁ x * ρ_L₁ y - ρ_L₁ y * ρ_L₁ x := fun x y ↦ by
      ext a z
      have hs := congrArg a (hcirc₁ y x z)
      simp only [mulAssociator_apply, map_sub] at hs
      simp only [ρ_L₁, commBracket_apply, LinearMap.sub_apply, mul_apply_eq_comp, dualEnd_apply,
        leftMulLin_apply, neg_neg, map_sub]
      linear_combination hs
    have hrep₂ : ∀ a b : Module.Dual k A,
        ρ_L₂ (commBracket circ₂ a b) = ρ_L₂ a * ρ_L₂ b - ρ_L₂ b * ρ_L₂ a := fun a b ↦ by
      apply LinearMap.ext; intro x
      apply eq_of_forall_dual_apply_eq k; intro c
      have hs := DFunLike.congr_fun (hcirc₂ b a c) x
      simp only [mulAssociator_apply, LinearMap.sub_apply] at hs
      simp only [ρ_L₂, commBracket_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
        apply_coadjDualEnd, leftMulLin_apply, neg_neg]
      linear_combination hs
    constructor
    · rintro ⟨_, _, c₁, c₂⟩
      refine ⟨hcirc₁, hcoal, fun x y ↦ ?_, fun x y ↦ ?_⟩
      · apply eq_of_forall_evalTensor2_eq; intro a b
        have e := congrArg b (c₁ x y a)
        simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id, LinearMap.id_apply]
        rw [commBracket_apply circ₁ (ρ_L₂ a x) y, commBracket_apply circ₁ x (ρ_L₂ a y)] at e
        simp only [ρ_L₁, ρ_L₂, map_add, map_sub, apply_coadjDualEnd,
          leftMulLin_apply, hδ, dualComul_apply] at e
        have hd1 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) -
            b (circ₁ y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
            evalTensor2 a ((leftMulLin (commBracket circ₁) y).dualMap b) (δ x) := by
          have h1 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
              ((rightMulLin circ₁ y).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a x) := rfl
          have h2 : b (circ₁ y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
              ((leftMulLin circ₁ y).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a x) := rfl
          rw [h1, h2]
          simp only [apply_coadjDualEnd, leftMulLin_apply, dualComul_apply]
          have hm : (leftMulLin circ₁ y).dualMap b - (rightMulLin circ₁ y).dualMap b =
              (leftMulLin (commBracket circ₁) y).dualMap b := by
            ext w; simp [commBracket_apply]
          have hsub : evalTensor2 a ((leftMulLin circ₁ y).dualMap b) (δ x) -
              evalTensor2 a ((rightMulLin circ₁ y).dualMap b) (δ x) =
              evalTensor2 a ((leftMulLin (commBracket circ₁) y).dualMap b) (δ x) := by
            rw [← hm]; simp
          linear_combination hsub
        have hd2 : b (circ₁ x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) -
            b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a y) x) =
            -evalTensor2 a ((leftMulLin (commBracket circ₁) x).dualMap b) (δ y) := by
          have h1 : b (circ₁ x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) =
              ((leftMulLin circ₁ x).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a y) := rfl
          have h2 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a y) x) =
              ((rightMulLin circ₁ x).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a y) := rfl
          rw [h1, h2]
          simp only [apply_coadjDualEnd, leftMulLin_apply, dualComul_apply]
          have hm : (leftMulLin circ₁ x).dualMap b - (rightMulLin circ₁ x).dualMap b =
              (leftMulLin (commBracket circ₁) x).dualMap b := by
            ext w; simp [commBracket_apply]
          have hsub : evalTensor2 a ((leftMulLin circ₁ x).dualMap b) (δ y) -
              evalTensor2 a ((rightMulLin circ₁ x).dualMap b) (δ y) =
              evalTensor2 a ((leftMulLin (commBracket circ₁) x).dualMap b) (δ y) := by
            rw [← hm]; simp
          linear_combination -hsub
        have hl1 : evalTensor2 (dualEnd (leftMulLin circ₁) y a) b (δ x) =
            -evalTensor2 ((leftMulLin circ₁ y).dualMap a) b (δ x) := by
          have hm : dualEnd (leftMulLin circ₁) y a = -(leftMulLin circ₁ y).dualMap a := rfl
          rw [hm]; simp
        have hl2 : evalTensor2 (dualEnd (leftMulLin circ₁) x a) b (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap a) b (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        linear_combination -e - hd1 - hd2 + hl1 - hl2
      · apply eq_of_forall_evalTensor2_eq; intro a b
        have e := DFunLike.congr_fun (c₂ x a b) y
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
          evalTensor2_tensorSwap, evalTensor2_map, LinearMap.dualMap_id]
        simp only [ρ_L₁, ρ_L₂, commBracket_apply, LinearMap.add_apply, LinearMap.sub_apply,
          dualEnd_apply, leftMulLin_apply, hδ, dualComul_apply] at e
        have hr1 : -a (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) b x) y) =
            evalTensor2 b ((rightMulLin circ₁ y).dualMap a) (δ x) := by
          change -(((rightMulLin circ₁ y).dualMap a)
            (coadjDualEnd (leftMulLin (dualComul δ)) b x)) = _
          simp
        have hr2 : -b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
            evalTensor2 a ((rightMulLin circ₁ y).dualMap b) (δ x) := by
          change -(((rightMulLin circ₁ y).dualMap b)
            (coadjDualEnd (leftMulLin (dualComul δ)) a x)) = _
          simp
        have hl1 : evalTensor2 (dualEnd (leftMulLin circ₁) x a) b (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap a) b (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        have hl2 : evalTensor2 b (dualEnd (leftMulLin circ₁) x a) (δ y) =
            -evalTensor2 b ((leftMulLin circ₁ x).dualMap a) (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        have hl3 : evalTensor2 a (dualEnd (leftMulLin circ₁) x b) (δ y) =
            -evalTensor2 a ((leftMulLin circ₁ x).dualMap b) (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x b = -(leftMulLin circ₁ x).dualMap b := rfl
          rw [hm]; simp
        have hl4 : evalTensor2 (dualEnd (leftMulLin circ₁) x b) a (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap b) a (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x b = -(leftMulLin circ₁ x).dualMap b := rfl
          rw [hm]; simp
        linear_combination -e - hl1 + hl2 - hl3 + hl4 - hr1 + hr2
    · rintro ⟨_, _, hb1, hb2⟩
      refine ⟨hrep₁, hrep₂, fun x y a ↦ ?_, fun x a b ↦ ?_⟩
      · apply eq_of_forall_dual_apply_eq k; intro b
        have e := congrArg (evalTensor2 a b) (hb1 x y)
        simp only [map_add, map_sub, evalTensor2_map, LinearMap.dualMap_id,
          LinearMap.id_apply] at e
        rw [commBracket_apply circ₁ (ρ_L₂ a x) y, commBracket_apply circ₁ x (ρ_L₂ a y)]
        simp only [ρ_L₁, ρ_L₂, map_add, map_sub, apply_coadjDualEnd,
          leftMulLin_apply, hδ, dualComul_apply]
        have hd1 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) -
            b (circ₁ y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
            evalTensor2 a ((leftMulLin (commBracket circ₁) y).dualMap b) (δ x) := by
          have h1 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
              ((rightMulLin circ₁ y).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a x) := rfl
          have h2 : b (circ₁ y (coadjDualEnd (leftMulLin (dualComul δ)) a x)) =
              ((leftMulLin circ₁ y).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a x) := rfl
          rw [h1, h2]
          simp only [apply_coadjDualEnd, leftMulLin_apply, dualComul_apply]
          have hm : (leftMulLin circ₁ y).dualMap b - (rightMulLin circ₁ y).dualMap b =
              (leftMulLin (commBracket circ₁) y).dualMap b := by
            ext w; simp [commBracket_apply]
          have hsub : evalTensor2 a ((leftMulLin circ₁ y).dualMap b) (δ x) -
              evalTensor2 a ((rightMulLin circ₁ y).dualMap b) (δ x) =
              evalTensor2 a ((leftMulLin (commBracket circ₁) y).dualMap b) (δ x) := by
            rw [← hm]; simp
          linear_combination hsub
        have hd2 : b (circ₁ x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) -
            b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a y) x) =
            -evalTensor2 a ((leftMulLin (commBracket circ₁) x).dualMap b) (δ y) := by
          have h1 : b (circ₁ x (coadjDualEnd (leftMulLin (dualComul δ)) a y)) =
              ((leftMulLin circ₁ x).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a y) := rfl
          have h2 : b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a y) x) =
              ((rightMulLin circ₁ x).dualMap b) (coadjDualEnd (leftMulLin (dualComul δ)) a y) := rfl
          rw [h1, h2]
          simp only [apply_coadjDualEnd, leftMulLin_apply, dualComul_apply]
          have hm : (leftMulLin circ₁ x).dualMap b - (rightMulLin circ₁ x).dualMap b =
              (leftMulLin (commBracket circ₁) x).dualMap b := by
            ext w; simp [commBracket_apply]
          have hsub : evalTensor2 a ((leftMulLin circ₁ x).dualMap b) (δ y) -
              evalTensor2 a ((rightMulLin circ₁ x).dualMap b) (δ y) =
              evalTensor2 a ((leftMulLin (commBracket circ₁) x).dualMap b) (δ y) := by
            rw [← hm]; simp
          linear_combination -hsub
        have hl1 : evalTensor2 (dualEnd (leftMulLin circ₁) y a) b (δ x) =
            -evalTensor2 ((leftMulLin circ₁ y).dualMap a) b (δ x) := by
          have hm : dualEnd (leftMulLin circ₁) y a = -(leftMulLin circ₁ y).dualMap a := rfl
          rw [hm]; simp
        have hl2 : evalTensor2 (dualEnd (leftMulLin circ₁) x a) b (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap a) b (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        linear_combination -e - hd1 - hd2 + hl1 - hl2
      · ext y
        have e := congrArg (evalTensor2 a b) (hb2 x y)
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
          evalTensor2_tensorSwap, evalTensor2_map, LinearMap.dualMap_id] at e
        simp only [ρ_L₁, ρ_L₂, commBracket_apply, LinearMap.add_apply, LinearMap.sub_apply,
          dualEnd_apply, leftMulLin_apply, hδ, dualComul_apply]
        have hr1 : -a (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) b x) y) =
            evalTensor2 b ((rightMulLin circ₁ y).dualMap a) (δ x) := by
          change -(((rightMulLin circ₁ y).dualMap a)
            (coadjDualEnd (leftMulLin (dualComul δ)) b x)) = _
          simp
        have hr2 : -b (circ₁ (coadjDualEnd (leftMulLin (dualComul δ)) a x) y) =
            evalTensor2 a ((rightMulLin circ₁ y).dualMap b) (δ x) := by
          change -(((rightMulLin circ₁ y).dualMap b)
            (coadjDualEnd (leftMulLin (dualComul δ)) a x)) = _
          simp
        have hl1 : evalTensor2 (dualEnd (leftMulLin circ₁) x a) b (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap a) b (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        have hl2 : evalTensor2 b (dualEnd (leftMulLin circ₁) x a) (δ y) =
            -evalTensor2 b ((leftMulLin circ₁ x).dualMap a) (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x a = -(leftMulLin circ₁ x).dualMap a := rfl
          rw [hm]; simp
        have hl3 : evalTensor2 a (dualEnd (leftMulLin circ₁) x b) (δ y) =
            -evalTensor2 a ((leftMulLin circ₁ x).dualMap b) (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x b = -(leftMulLin circ₁ x).dualMap b := rfl
          rw [hm]; simp
        have hl4 : evalTensor2 (dualEnd (leftMulLin circ₁) x b) a (δ y) =
            -evalTensor2 ((leftMulLin circ₁ x).dualMap b) a (δ y) := by
          have hm : dualEnd (leftMulLin circ₁) x b = -(leftMulLin circ₁ x).dualMap b := rfl
          rw [hm]; simp
        linear_combination -e - hl1 + hl2 - hl3 + hl4 - hr1 + hr2
  exact ⟨h13, h32, h24⟩

/-! ### 3. The `S`-Equation and Coboundary Pre-Lie Bialgebras (Theorem 4.6) -/

/-- Four-linear kernel lifting to the bilinear form associated with `S(r)`. -/
def preLieSQuadMap (circ : A →ₗ[k] A →ₗ[k] A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun a₁ b₁ ↦ LinearMap.mk₂ k
      (fun a₂ b₂ ↦
        -(circ a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂) +
          a₁ ⊗ₜ[k] circ b₁ a₂ ⊗ₜ[k] b₂ +
          a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] commBracket circ b₁ b₂)
      (fun _ _ _ ↦ by simp [add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by simp [smul_tmul, tmul_smul, smul_add])
      (fun _ _ _ ↦ by simp [tmul_add]; abel)
      (fun _ _ _ ↦ by simp [tmul_smul, smul_add]))
    (fun _ _ _ ↦ by ext p q; simp [add_tmul]; abel)
    (fun _ _ _ ↦ by ext p q; simp [smul_tmul, tmul_smul, smul_add])
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by ext p q; simp [smul_tmul, tmul_smul, smul_add])

@[simp] theorem preLieSQuadMap_apply (circ : A →ₗ[k] A →ₗ[k] A) (a₁ b₁ a₂ b₂ : A) :
    preLieSQuadMap circ a₁ b₁ a₂ b₂ =
      -(circ a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂) +
        a₁ ⊗ₜ[k] circ b₁ a₂ ⊗ₜ[k] b₂ +
        a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] commBracket circ b₁ b₂ := rfl

/-- `S(r) = -r₁₂ ∘ r₁₃ + r₁₂ ∘ r₂₃ + [r₁₃, r₂₃]` (`zls.tex`, line 1476). -/
def preLieSTensor (circ : A →ₗ[k] A →ₗ[k] A) (r : A ⊗[k] A) : A ⊗[k] A ⊗[k] A :=
  liftTensorPair (preLieSQuadMap circ) r r

theorem preLieSTensor_def (circ : A →ₗ[k] A →ₗ[k] A) (r : A ⊗[k] A) :
    preLieSTensor circ r = liftTensorPair (preLieSQuadMap circ) r r := rfl

/-- Coboundary pre-Lie linear map `δ(x) = (I ⊗ ad(x) + L_∘(x) ⊗ I) r` (`\label{CB2}`,
`zls.tex`, line 1484). -/
def preLieCoboundary (circ : A →ₗ[k] A →ₗ[k] A) (r : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A where
  toFun x :=
    TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) x) r +
      TensorProduct.map (leftMulLin circ x) LinearMap.id r
  map_add' x y := by
    have h1 : TensorProduct.map (LinearMap.id : A →ₗ[k] A)
          (leftMulLin (commBracket circ) (x + y)) =
        TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) x) +
          TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) y) := by
      apply TensorProduct.ext'; intro a b; simp [tmul_add]
    have h2 : TensorProduct.map (leftMulLin circ (x + y)) (LinearMap.id : A →ₗ[k] A) =
        TensorProduct.map (leftMulLin circ x) LinearMap.id +
          TensorProduct.map (leftMulLin circ y) LinearMap.id := by
      apply TensorProduct.ext'; intro a b; simp [add_tmul]
    rw [h1, h2]; simp; abel
  map_smul' c x := by
    have h1 : TensorProduct.map (LinearMap.id : A →ₗ[k] A)
          (leftMulLin (commBracket circ) (c • x)) =
        c • TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) x) := by
      apply TensorProduct.ext'; intro a b; simp [tmul_smul]
    have h2 : TensorProduct.map (leftMulLin circ (c • x)) (LinearMap.id : A →ₗ[k] A) =
        c • TensorProduct.map (leftMulLin circ x) LinearMap.id := by
      apply TensorProduct.ext'; intro a b; simp [smul_tmul]
    rw [h1, h2]; simp [smul_add]

@[simp] theorem preLieCoboundary_apply (circ : A →ₗ[k] A →ₗ[k] A) (r : A ⊗[k] A) (x : A) :
    preLieCoboundary circ r x =
      TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) x) r +
        TensorProduct.map (leftMulLin circ x) LinearMap.id r := rfl

/-- Key coboundary pre-Lie coassociator identity for symmetric `r`:
`(I - τ₁₂)((δ ⊗ I) δ(x) - (I ⊗ δ) δ(x)) = -(L_∘(x) ⊗ I ⊗ I + I ⊗ L_∘(x) ⊗ I + I ⊗ I ⊗ ad(x)) S(r)`.
-/
theorem preLieCoboundary_coassoc_eq_s_of_symm {circ : A →ₗ[k] A →ₗ[k] A}
    (hcirc : IsLeftSymmetric circ) {r : A ⊗[k] A} (hr : tensorSwap k A r = r) (x : A) :
    let δ := preLieCoboundary circ r
    let C := TensorProduct.map δ LinearMap.id (δ x) -
      assocLeft k A (TensorProduct.map LinearMap.id δ (δ x))
    C - tensorSwap12 k A C =
      -(TensorProduct.map (TensorProduct.map (leftMulLin circ x) LinearMap.id)
            LinearMap.id (preLieSTensor circ r) +
          TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin circ x))
            LinearMap.id (preLieSTensor circ r) +
          TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id)
            (leftMulLin (commBracket circ) x) (preLieSTensor circ r)) := by
  let cobr : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ preLieCoboundary circ s y)
      (fun s₁ s₂ y ↦ by simp [preLieCoboundary_apply]; abel)
      (fun c s y ↦ by simp [preLieCoboundary_apply, smul_add])
      (fun s y₁ y₂ ↦ map_add (preLieCoboundary circ s) y₁ y₂)
      (fun c s y ↦ map_smul (preLieCoboundary circ s) c y)
  let alt12 := LinearMap.id - tensorSwap12 k A
  let B₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦ alt12
        (TensorProduct.map (cobr r₂) LinearMap.id (cobr r₁ x) -
          assocLeft k A (TensorProduct.map LinearMap.id (cobr r₂) (cobr r₁ x))))
      (fun _ _ _ ↦ by simp [map_add, map_sub]; abel)
      (fun _ _ _ ↦ by simp [map_smul, smul_sub])
      (fun r₁ s₁ s₂ ↦ by
        have hm₁ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobr (s₁ + s₂)) =
            TensorProduct.map LinearMap.id (cobr s₁) +
              TensorProduct.map LinearMap.id (cobr s₂) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_add]
        have hm₂ : TensorProduct.map (cobr (s₁ + s₂)) (LinearMap.id : A →ₗ[k] A) =
            TensorProduct.map (cobr s₁) LinearMap.id +
              TensorProduct.map (cobr s₂) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [add_tmul]
        rw [hm₁, hm₂]; simp [map_add, map_sub]; abel)
      (fun c r₁ s ↦ by
        have hm₁ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobr (c • s)) =
            c • TensorProduct.map LinearMap.id (cobr s) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_smul]
        have hm₂ : TensorProduct.map (cobr (c • s)) (LinearMap.id : A →ₗ[k] A) =
            c • TensorProduct.map (cobr s) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [smul_tmul]
        rw [hm₁, hm₂]; simp [map_smul, smul_sub])
  let actS : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    -(TensorProduct.map (TensorProduct.map (leftMulLin circ x) LinearMap.id) LinearMap.id +
        TensorProduct.map (TensorProduct.map LinearMap.id (leftMulLin circ x)) LinearMap.id +
        TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id)
          (leftMulLin (commBracket circ) x))
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k (fun r₁ r₂ ↦ actS (liftTensorPair (preLieSQuadMap circ) r₁ r₂))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change B₁ r r = B₂ r r
  have hls : ∀ p q w : A, circ (circ p q) w =
      circ p (circ q w) + circ (circ q p) w - circ q (circ p w) := fun p q w ↦ by
    have h := hcirc p q w
    simp only [mulAssociator_apply] at h
    calc circ (circ p q) w
        = (circ (circ p q) w - circ p (circ q w)) + circ p (circ q w) := by abel
      _ = (circ (circ q p) w - circ q (circ p w)) + circ p (circ q w) := by rw [h]
      _ = circ p (circ q w) + circ (circ q p) w - circ q (circ p w) := by abel
  refine eq_of_sym_quad_on_diag B₁ B₂ (fun v ↦ ?_) (fun u v ↦ ?_) hr
  · simp only [B₁, B₂, cobr, alt12, actS, LinearMap.mk₂_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.add_apply, LinearMap.id_apply, preLieCoboundary_apply,
      liftTensorPair_tmul, preLieSQuadMap, TensorProduct.map_tmul, leftMulLin_apply, map_sub,
      map_add, map_neg, tmul_add, add_tmul, assocLeft_tmul, tensorSwap12_tmul]
    simp only [commBracket_self, tmul_zero, zero_tmul, map_zero, add_zero, zero_add]
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    rw [hls x v v]
    simp only [tmul_add, add_tmul, tmul_sub, sub_tmul]
    abel
  · simp only [B₁, B₂, cobr, alt12, actS, LinearMap.mk₂_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.add_apply, LinearMap.id_apply, preLieCoboundary_apply,
      liftTensorPair_tmul, preLieSQuadMap, TensorProduct.map_tmul, leftMulLin_apply, map_sub,
      map_add, map_neg, tmul_add, add_tmul, assocLeft_tmul, tensorSwap12_tmul]
    have hjac : commBracket circ (commBracket circ x u) v =
        commBracket circ (commBracket circ x v) u +
          commBracket circ x (commBracket circ u v) := by
      have hj := commBracket_jacobi_of_isLeftSymmetric hcirc x u v
      have hs1 : commBracket circ v x = -commBracket circ x v := by
        simp only [commBracket_apply]; abel
      have hs2 : commBracket circ u (commBracket circ x v) =
          -commBracket circ (commBracket circ x v) u := by
        simp only [commBracket_apply]; abel
      have hs3 : commBracket circ v (commBracket circ x u) =
          -commBracket circ (commBracket circ x u) v := by
        simp only [commBracket_apply]; abel
      rw [hs1, map_neg, hs2, hs3] at hj
      exact eq_of_expr_zero_neg hj (by abel)
    rw [hjac]
    simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
    rw [hls x u v, hls x v u]
    simp only [tmul_add, add_tmul, tmul_sub, sub_tmul]
    abel

/-- Theorem 4.6 (`zls.tex`, lines 1480–1486): If `r ∈ A ⊗[k] A` is a symmetric solution of the
`S`-equation (`preLieSTensor circ r = 0`) in a pre-Lie algebra `(A, ∘)`, then
`(A, ∘, preLieCoboundary circ r)` is a pre-Lie bialgebra. -/
theorem isPreLieBialgebra_of_symm_sEq {circ : A →ₗ[k] A →ₗ[k] A} (hcirc : IsLeftSymmetric circ)
    {r : A ⊗[k] A} (hr : tensorSwap k A r = r) (hS : preLieSTensor circ r = 0) :
    IsPreLieBialgebra circ (preLieCoboundary circ r) := by
  have hls : ∀ p q w : A, circ (circ p q) w =
      circ p (circ q w) + circ (circ q p) w - circ q (circ p w) := fun p q w ↦ by
    have h := hcirc p q w
    simp only [mulAssociator_apply] at h
    calc circ (circ p q) w
        = (circ (circ p q) w - circ p (circ q w)) + circ p (circ q w) := by abel
      _ = (circ (circ q p) w - circ q (circ p w)) + circ p (circ q w) := by rw [h]
      _ = circ p (circ q w) + circ (circ q p) w - circ q (circ p w) := by abel
  refine ⟨hcirc, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hc := preLieCoboundary_coassoc_eq_s_of_symm hcirc hr x
    rw [hS, map_zero, map_zero, map_zero, add_zero, add_zero, neg_zero] at hc
    exact sub_eq_zero.mp hc
  · clear hr hS
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      have hj : commBracket circ (commBracket circ x y) b =
          commBracket circ x (commBracket circ y b) -
            commBracket circ y (commBracket circ x b) := by
        have h := commBracket_jacobi_of_isLeftSymmetric hcirc x y b
        have hs1 : commBracket circ b x = -commBracket circ x b := by
          simp only [commBracket_apply]; abel
        have hs2 : commBracket circ b (commBracket circ x y) =
            -commBracket circ (commBracket circ x y) b := by
          simp only [commBracket_apply]; abel
        rw [hs1, map_neg, hs2] at h
        exact eq_of_expr_zero_neg h (by abel)
      have hl : circ (commBracket circ x y) a = circ x (circ y a) - circ y (circ x a) := by
        simp only [commBracket_apply, map_sub, LinearMap.sub_apply]
        rw [hls x y a]
        abel
      simp only [preLieCoboundary_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        leftMulLin_apply, map_add]
      rw [hj, hl]
      simp only [tmul_sub, sub_tmul]
      abel
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [preLieCoboundary_apply, map_add] at ih₁ ih₂ ⊢
      let f₁ := TensorProduct.map (LinearMap.id : A →ₗ[k] A)
        (leftMulLin (commBracket circ) (commBracket circ x y))
      let f₂ := TensorProduct.map (leftMulLin circ (commBracket circ x y))
        (LinearMap.id : A →ₗ[k] A)
      calc f₁ r₁ + f₁ r₂ + (f₂ r₁ + f₂ r₂)
          = (f₁ r₁ + f₂ r₁) + (f₁ r₂ + f₂ r₂) := by abel
        _ = _ := by rw [ih₁, ih₂]; abel
  · let alt := LinearMap.id - tensorSwap k A
    let cob := fun z : A ↦ TensorProduct.map LinearMap.id (leftMulLin (commBracket circ) z) +
      TensorProduct.map (leftMulLin circ z) LinearMap.id
    let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) := alt.comp (cob (circ x y))
    let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
      alt.comp
        ((TensorProduct.map LinearMap.id (rightMulLin circ y)).comp (cob x) +
          (TensorProduct.map (leftMulLin circ x) LinearMap.id).comp (cob y) +
          (TensorProduct.map LinearMap.id (leftMulLin circ x)).comp (cob y))
    change L₁ r = L₂ r
    refine eq_of_sym_linear_on_diag L₁ L₂ (fun v ↦ ?_) hr
    simp only [L₁, L₂, alt, cob, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, TensorProduct.map_tmul, leftMulLin_apply,
      rightMulLin_apply, map_add, tensorSwap_tmul, commBracket_apply, map_sub]
    rw [hls x v y]
    simp only [tmul_add, add_tmul, tmul_sub, sub_tmul]
    abel

end PreLieBialgebras

end Papers.arxiv_2504_15092
