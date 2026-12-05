module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.GenJordanDer
public import Papers.arxiv_2501_19078.QuasiJordanCent
public import Papers.arxiv_2501_19078.JordanDerSemiprime
import Mathlib.Tactic.NoncommRing

/-!
# Generalized and Quasi Jordan Derivations on Semiprime and Operator Algebras

Formalization of the semiprime and operator algebra results of Dominik Benkovič and
Mateja Grašič, *Generalized Jordan derivations of unital algebras* (`arXiv:2501.19078`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Corollary 4.6 (`quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing`):
  `QJDer(A) = Cent(A) ⊔ Der(A)` on unital semiprime algebras over a field of characteristic `≠ 2`,
  together with applications to standard operator algebras, `B(E)` (including `B(H)`), and von
  Neumann algebras.
- Brešar's (2016) characterization of Jordan `{f, g}`-derivations on unital semiprime algebras
  (`isPairDer_and_map_eq_of_isJordanPairDer_of_isSemiprimeRing`).
- Theorem 2.3 (`\label{Prop_PraQ}`, `genJordanDer_eq_cent_sup_der_of_isSemiprimeRing`):
  `GJDer(A) = Cent(A) ⊔ Der(A)` on unital semiprime algebras.

## Main declarations

- `Papers.arxiv_2501_19078.quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing`
- `Papers.arxiv_2501_19078.quasiJordanDer_standardOperatorAlgebra_eq_cent_sup_der`
- `Papers.arxiv_2501_19078.quasiJordanDer_continuousLinearMap_eq_cent_sup_der`
- `Papers.arxiv_2501_19078.quasiJordanDer_vonNeumannAlgebra_eq_cent_sup_der`
- `Papers.arxiv_2501_19078.isPairDer_and_map_eq_of_isJordanPairDer_of_isSemiprimeRing`
- `Papers.arxiv_2501_19078.genJordanDer_eq_cent_sup_der_of_isSemiprimeRing`

## Source correspondence

- `main.tex` lines 210–247 and
  lines 692–696 (Corollary 4.6 and `B(H)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Cancellation and Centralizer Helpers -/

section Helpers

private lemma two_smul_eq_nsmul_sp {F M : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    (x : M) : (2 : F) • x = (2 : ℕ) • x := by
  rw [← Nat.cast_ofNat (R := F), Nat.cast_smul_eq_nsmul]

private lemma smul_two_cancel_sp {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : F) • x = (2 : F) • y) : x = y := by
  have h' := congr_arg (fun z : M ↦ (2 : F)⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ hchar, one_smul] using h'

private lemma nsmul_two_cancel_sp {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  apply smul_two_cancel_sp hchar
  simpa only [two_smul_eq_nsmul_sp] using h

private lemma nsmul_two_eq_zero_cancel {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x : M} (h : (2 : ℕ) • x = 0) : x = 0 :=
  nsmul_two_cancel_sp hchar (h.trans (nsmul_zero 2).symm)

private lemma jordanMul_mem_centSubmodule_of_mem_center {F R : Type*} [Field F] [Ring R]
    [Algebra F R] {a : R} (ha : a ∈ Subalgebra.center F R) :
    LinearMap.mulLeft F a + LinearMap.mulRight F a ∈ centSubmodule F R := by
  rw [mem_centSubmodule_iff]
  refine ⟨(2 : F) • a, Subalgebra.smul_mem _ ha (2 : F), fun x ↦ ?_⟩
  have hcomm : x * a = a * x := Subalgebra.mem_center_iff.mp ha x
  calc (LinearMap.mulLeft F a + LinearMap.mulRight F a) x = a * x + x * a := rfl
    _ = (2 : F) • (a * x) := by rw [hcomm, ← two_smul F (a * x)]
    _ = ((2 : F) • a) * x := (smul_mul_assoc (2 : F) a x).symm

private lemma jordanMul_sub_sp {A : Type*} [NonUnitalRing A] (x y z : A) :
    x ∘ⱼ (y - z) = x ∘ⱼ y - x ∘ⱼ z := by
  simp only [jordanMul_def, mul_sub, sub_mul]; abel

private lemma sub_jordanMul_sp {A : Type*} [NonUnitalRing A] (x y z : A) :
    (x - y) ∘ⱼ z = x ∘ⱼ z - y ∘ⱼ z := by
  simp only [jordanMul_def, mul_sub, sub_mul]; abel

end Helpers

/-! ### 2. Semiprime Algebras (Corollary 4.6, Operator Algebras, Brešar 2016, Theorem 2.3) -/

section SemiprimeAlgebras

private lemma semiprime_triple_lie_and_sq_eq_zero {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] [IsSemiprimeRing A] (α : A)
    (hI : ∀ x y : A, ⁅⁅⁅⁅α, x⁆, x⁆, x⁆, y⁆ - ⁅⁅⁅α, x⁆, ⁅x, y⁆⁆, x⁆ = 0) (x : A) :
    ⁅⁅⁅α, x⁆, x⁆, x⁆ = 0 ∧ ⁅⁅α, x⁆, x⁆ * ⁅⁅α, x⁆, x⁆ = 0 := by
  let δ : A → A := fun w ↦ ⁅α, w⁆
  let u : A := δ x
  let p : A := ⁅u, x⁆
  let K : A := ⁅p, x⁆
  have hI' : ∀ y : A, ⁅K, y⁆ - ⁅⁅u, ⁅x, y⁆⁆, x⁆ = 0 := hI x
  have hKx : ⁅K, x⁆ = 0 := by
    have h0 := hI' x
    simpa [Ring.lie_def] using h0
  have hKα : ⁅K, α⁆ = 0 := by
    have h0 := hI' α
    have hxα : ⁅x, α⁆ = -u := by simp only [u, δ, Ring.lie_def]; noncomm_ring
    have huu : ⁅u, -u⁆ = 0 := by simp only [Ring.lie_def]; noncomm_ring
    simp only [hxα, huu, Ring.lie_def, zero_mul, mul_zero, sub_self, sub_zero] at h0
    exact h0
  have hP_left : ∀ z : A, K * ⁅x, z⁆ + p * ⁅⁅x, z⁆, x⁆ = 0 := fun z ↦ by
    have h0 : (⁅K, x * z⁆ - ⁅⁅u, ⁅x, x * z⁆⁆, x⁆) -
        x * (⁅K, z⁆ - ⁅⁅u, ⁅x, z⁆⁆, x⁆) - ⁅K, x⁆ * z =
        -(K * ⁅x, z⁆ + p * ⁅⁅x, z⁆, x⁆) := by
      simp only [K, p, u, δ, Ring.lie_def]; noncomm_ring
    rw [hI' (x * z), hI' z, hKx, mul_zero, sub_zero, zero_mul, sub_zero] at h0
    exact neg_eq_zero.mp h0.symm
  have hP_right : ∀ z : A, ⁅x, z⁆ * K + ⁅⁅x, z⁆, x⁆ * p = 0 := fun z ↦ by
    have h0 : (⁅K, z * x⁆ - ⁅⁅u, ⁅x, z * x⁆⁆, x⁆) -
        (⁅K, z⁆ - ⁅⁅u, ⁅x, z⁆⁆, x⁆) * x - z * ⁅K, x⁆ =
        -(⁅x, z⁆ * K + ⁅⁅x, z⁆, x⁆ * p) := by
      simp only [K, p, u, δ, Ring.lie_def]; noncomm_ring
    rw [hI' (z * x), hI' z, hKx, zero_mul, sub_zero, mul_zero, sub_zero] at h0
    exact neg_eq_zero.mp h0.symm
  have hK_comm2 : ∀ z : A, K * ⁅⁅x, z⁆, x⁆ = 0 := fun z ↦ by
    have h0 := congrArg₂ (· - ·) (hP_left (x * z)) (congrArg (x * ·) (hP_left z))
    rw [mul_zero, sub_self] at h0
    have hid : (K * ⁅x, x * z⁆ + p * ⁅⁅x, x * z⁆, x⁆) -
        x * (K * ⁅x, z⁆ + p * ⁅⁅x, z⁆, x⁆) =
        ⁅K, x⁆ * ⁅x, z⁆ + K * ⁅⁅x, z⁆, x⁆ := by
      simp only [K, p, Ring.lie_def]; noncomm_ring
    rw [hid, hKx, zero_mul, zero_add] at h0
    exact h0
  have hKp : K * p = 0 := by
    have h0 := hK_comm2 α
    have hxa : ⁅⁅x, α⁆, x⁆ = -p := by simp only [p, u, δ, Ring.lie_def]; noncomm_ring
    rwa [hxa, mul_neg, neg_eq_zero] at h0
  have hK2 : K * K = 0 := by
    have h0 := hP_left p
    have hxp : ⁅x, p⁆ = -K := by simp only [K, Ring.lie_def]; noncomm_ring
    have hxpx : ⁅-K, x⁆ = 0 := by
      calc ⁅-K, x⁆ = -⁅K, x⁆ := by simp only [Ring.lie_def]; noncomm_ring
        _ = 0 := by rw [hKx, neg_zero]
    rwa [hxp, hxpx, mul_zero, add_zero, mul_neg, neg_eq_zero] at h0
  have hKu_p2 : K * u + p * p = 0 := by
    have h0 := hP_left α
    have hxα : ⁅x, α⁆ = -u := by simp only [u, δ, Ring.lie_def]; noncomm_ring
    have hxαx : ⁅-u, x⁆ = -p := by simp only [p, Ring.lie_def]; noncomm_ring
    rw [hxα, hxαx, mul_neg, mul_neg, ← neg_add, neg_eq_zero] at h0
    exact h0
  have hp2_comm : ∀ r : A, p * p * ⁅x, r⁆ = 0 := fun r ↦ by
    have hid : K * ⁅⁅x, α * r⁆, x⁆ =
        -(K * p) * r + (2 : ℕ) • (K * u * ⁅x, r⁆) +
          ⁅K, α⁆ * ⁅⁅x, r⁆, x⁆ + α * (K * ⁅⁅x, r⁆, x⁆) := by
      simp only [p, u, δ, Ring.lie_def, two_nsmul]; noncomm_ring
    rw [hK_comm2 (α * r), hKp, hKα, hK_comm2 r] at hid
    simp only [neg_zero, zero_mul, zero_add, mul_zero, add_zero] at hid
    have hKu_xr : K * u * ⁅x, r⁆ = 0 := nsmul_two_eq_zero_cancel hchar hid.symm
    have hKu_eq : K * u = -(p * p) := eq_neg_of_add_eq_zero_left hKu_p2
    rwa [hKu_eq, neg_mul, neg_eq_zero] at hKu_xr
  have hp2 : p * p = 0 := by
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance (p * p) fun r ↦ ?_
    have hmul : p * p * r * ⁅x, u⁆ = 0 := by
      have hid : p * p * ⁅x, r * u⁆ = p * p * ⁅x, r⁆ * u + p * p * r * ⁅x, u⁆ := by
        simp only [Ring.lie_def]; noncomm_ring
      rw [hp2_comm (r * u), hp2_comm r, zero_mul, zero_add] at hid
      exact hid.symm
    have hxu : ⁅x, u⁆ = -p := by simp only [p, Ring.lie_def]; noncomm_ring
    rw [hxu, mul_neg, neg_eq_zero] at hmul
    calc (p * p) * r * (p * p) = (p * p * r * p) * p := by noncomm_ring
      _ = 0 := by rw [hmul, zero_mul]
  have hKu : K * u = 0 := by rwa [hp2, add_zero] at hKu_p2
  have hKrK₁ : ∀ r : A, K * r * K = K * ⁅x, r⁆ * p := fun r ↦ by
    have h1 : K * ⁅K, r⁆ = -(K * r * K) := by
      calc K * ⁅K, r⁆ = (K * K) * r - K * r * K := by simp only [Ring.lie_def]; noncomm_ring
        _ = -(K * r * K) := by rw [hK2, zero_mul, zero_sub]
    have h2 : K * ⁅⁅u, ⁅x, r⁆⁆, x⁆ + K * ⁅x, r⁆ * p = 0 := by
      have hid : ⁅⁅u, ⁅x, r⁆⁆, x⁆ + ⁅x, r⁆ * p =
          u * (⁅x, r⁆ * x) - ⁅⁅x, r⁆, x⁆ * u - x * (u * ⁅x, r⁆) := by
        simp only [p, Ring.lie_def]; noncomm_ring
      calc K * ⁅⁅u, ⁅x, r⁆⁆, x⁆ + K * ⁅x, r⁆ * p
          = K * (⁅⁅u, ⁅x, r⁆⁆, x⁆ + ⁅x, r⁆ * p) := by noncomm_ring
        _ = (K * u) * (⁅x, r⁆ * x) - (K * ⁅⁅x, r⁆, x⁆) * u -
              (⁅K, x⁆ + x * K) * (u * ⁅x, r⁆) := by
            rw [hid]; simp only [Ring.lie_def]; noncomm_ring
        _ = 0 := by
            rw [hKu, hK_comm2 r, hKx, zero_add, zero_mul, zero_mul, sub_zero, zero_sub,
              show x * K * (u * ⁅x, r⁆) = x * (K * u) * ⁅x, r⁆ by noncomm_ring,
              hKu, mul_zero, zero_mul, neg_zero]
    have h3 := congrArg (K * ·) (hI' r)
    rw [mul_zero, mul_sub, h1] at h3
    have h2' : K * ⁅⁅u, ⁅x, r⁆⁆, x⁆ = -(K * ⁅x, r⁆ * p) := eq_neg_of_add_eq_zero_left h2
    rw [h2', sub_neg_eq_add] at h3
    exact eq_of_neg_add_eq_zero h3
  have hKrK₂ : ∀ r : A, K * r * K = (2 : ℕ) • (K * ⁅x, r⁆ * p) := fun r ↦ by
    have h0 := congrArg₂ (· - ·) (hP_right (p * r)) (congrArg (p * ·) (hP_right r))
    rw [mul_zero, sub_self] at h0
    have hid : (⁅x, p * r⁆ * K + ⁅⁅x, p * r⁆, x⁆ * p) -
        p * (⁅x, r⁆ * K + ⁅⁅x, r⁆, x⁆ * p) =
        -(K * r * K) + (2 : ℕ) • (K * ⁅x, r⁆ * p) - ⁅K, x⁆ * r * p := by
      simp only [K, Ring.lie_def, two_nsmul]; noncomm_ring
    rw [hid, hKx, zero_mul, zero_mul, sub_zero] at h0
    exact eq_of_neg_add_eq_zero h0
  refine ⟨(isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance K fun r ↦ ?_,
    hp2⟩
  have hKrp : K * ⁅x, r⁆ * p = 0 := by
    have h := (hKrK₁ r).symm.trans (hKrK₂ r)
    rw [two_nsmul] at h
    exact left_eq_add.mp h
  rw [hKrK₁ r, hKrp]

/-- On a unital semiprime algebra `A` over a field `F` with `2 ≠ 0`, every quasi Jordan derivation
is the sum of a centralizer and a derivation: `QJDer(A) = Cent(A) ⊔ Der(A)`. -/
theorem quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] [IsSemiprimeRing A] :
    quasiJordanDerSubmodule F A = centSubmodule F A ⊔ derSubmodule F A := by
  refine le_antisymm ?_ (sup_le
    ((centSubmodule_le_jordanCentSubmodule.trans le_sup_left).trans
      sup_jordanCent_jordanDer_le_quasiJordanDer)
    ((derSubmodule_le_jordanDerSubmodule.trans le_sup_right).trans
      sup_jordanCent_jordanDer_le_quasiJordanDer))
  intro f hf
  let α : A := (2 : F)⁻¹ • f 1
  let cMap : A →ₗ[F] A := LinearMap.mulLeft F α + LinearMap.mulRight F α
  let d : A →ₗ[F] A := f - cMap
  let δ : A → A := fun x ↦ ⁅α, x⁆
  let D : A → A → A := fun a b ↦ ⁅δ a, b⁆ + ⁅δ b, a⁆
  have hd_rel : ∀ x y : A, d (x ∘ⱼ y) = d x ∘ⱼ y + x ∘ⱼ d y - D x y := fun x y ↦ by
    have hxy := quasiJordanDer_identity hchar hf x y
    change f x ∘ⱼ y + x ∘ⱼ f y = f (x ∘ⱼ y) + cMap (x ∘ⱼ y) at hxy
    have hfx : f (x ∘ⱼ y) = f x ∘ⱼ y + x ∘ⱼ f y - cMap (x ∘ⱼ y) := eq_sub_of_add_eq hxy.symm
    simp only [d, cMap, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hfx ⊢
    rw [hfx]
    simp only [D, δ, jordanMul_def, Ring.lie_def]
    noncomm_ring
  have hI : ∀ x y : A, ⁅⁅⁅δ x, x⁆, x⁆, y⁆ - ⁅⁅δ x, ⁅x, y⁆⁆, x⁆ = 0 := fun x y ↦ by
    have hJord : (x ∘ⱼ y) ∘ⱼ (x ∘ⱼ x) = x ∘ⱼ (y ∘ⱼ (x ∘ⱼ x)) := by
      simp only [jordanMul_def]; noncomm_ring
    have hcomp := congr_arg d hJord
    rw [hd_rel (x ∘ⱼ y) (x ∘ⱼ x), hd_rel x y, hd_rel x x,
      hd_rel x (y ∘ⱼ (x ∘ⱼ x)), hd_rel y (x ∘ⱼ x), hd_rel x x] at hcomp
    simp only [sub_jordanMul_sp, jordanMul_sub_sp, add_jordanMul, jordanMul_add] at hcomp
    have hd_cancel :
        (d x ∘ⱼ y) ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ d y) ∘ⱼ (x ∘ⱼ x) +
            ((x ∘ⱼ y) ∘ⱼ (d x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ (x ∘ⱼ d x)) =
          d x ∘ⱼ (y ∘ⱼ (x ∘ⱼ x)) +
            (x ∘ⱼ (d y ∘ⱼ (x ∘ⱼ x)) +
              (x ∘ⱼ (y ∘ⱼ (d x ∘ⱼ x)) + x ∘ⱼ (y ∘ⱼ (x ∘ⱼ d x)))) := by
      simp only [jordanMul_def]; noncomm_ring
    have hD_eq :
        D x y ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ D x x + D (x ∘ⱼ y) (x ∘ⱼ x) =
          x ∘ⱼ (y ∘ⱼ D x x) + x ∘ⱼ D y (x ∘ⱼ x) + D x (y ∘ⱼ (x ∘ⱼ x)) := by
      apply sub_eq_zero.mp
      calc (D x y ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ D x x + D (x ∘ⱼ y) (x ∘ⱼ x)) -
            (x ∘ⱼ (y ∘ⱼ D x x) + x ∘ⱼ D y (x ∘ⱼ x) + D x (y ∘ⱼ (x ∘ⱼ x)))
          = (((d x ∘ⱼ y) ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ d y) ∘ⱼ (x ∘ⱼ x) +
                ((x ∘ⱼ y) ∘ⱼ (d x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ (x ∘ⱼ d x))) -
              (d x ∘ⱼ (y ∘ⱼ (x ∘ⱼ x)) +
                (x ∘ⱼ (d y ∘ⱼ (x ∘ⱼ x)) +
                  (x ∘ⱼ (y ∘ⱼ (d x ∘ⱼ x)) + x ∘ⱼ (y ∘ⱼ (x ∘ⱼ d x)))))) -
            ((((d x ∘ⱼ y) ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ d y) ∘ⱼ (x ∘ⱼ x) - D x y ∘ⱼ (x ∘ⱼ x)) +
                ((x ∘ⱼ y) ∘ⱼ (d x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ (x ∘ⱼ d x) - (x ∘ⱼ y) ∘ⱼ D x x) -
                D (x ∘ⱼ y) (x ∘ⱼ x)) -
              (d x ∘ⱼ (y ∘ⱼ (x ∘ⱼ x)) +
                (x ∘ⱼ (d y ∘ⱼ (x ∘ⱼ x)) +
                  (x ∘ⱼ (y ∘ⱼ (d x ∘ⱼ x)) + x ∘ⱼ (y ∘ⱼ (x ∘ⱼ d x)) - x ∘ⱼ (y ∘ⱼ D x x)) -
                  x ∘ⱼ D y (x ∘ⱼ x)) - D x (y ∘ⱼ (x ∘ⱼ x)))) := by abel
        _ = 0 := by simp only [hd_cancel, hcomp, sub_self]
    have h2 : (2 : ℕ) • (⁅⁅⁅δ x, x⁆, x⁆, y⁆ - ⁅⁅δ x, ⁅x, y⁆⁆, x⁆) = 0 := by
      calc (2 : ℕ) • (⁅⁅⁅δ x, x⁆, x⁆, y⁆ - ⁅⁅δ x, ⁅x, y⁆⁆, x⁆)
          = (D x y ∘ⱼ (x ∘ⱼ x) + (x ∘ⱼ y) ∘ⱼ D x x + D (x ∘ⱼ y) (x ∘ⱼ x)) -
              (x ∘ⱼ (y ∘ⱼ D x x) + x ∘ⱼ D y (x ∘ⱼ x) + D x (y ∘ⱼ (x ∘ⱼ x))) := by
            simp only [D, δ, jordanMul_def, Ring.lie_def, two_nsmul]; noncomm_ring
        _ = 0 := by rw [hD_eq, sub_self]
    exact nsmul_two_eq_zero_cancel hchar h2
  have hK_zero : ∀ x : A, ⁅⁅δ x, x⁆, x⁆ = 0 :=
    fun x ↦ (semiprime_triple_lie_and_sq_eq_zero hchar α hI x).1
  have hp_sq : ∀ x : A, ⁅δ x, x⁆ * ⁅δ x, x⁆ = 0 :=
    fun x ↦ (semiprime_triple_lie_and_sq_eq_zero hchar α hI x).2
  have hδ_comm_self : ∀ x : A, ⁅δ x, x⁆ = 0 := fun x ↦ by
    let u : A := δ x
    let p : A := ⁅u, x⁆
    have hKx0 : ⁅p, x⁆ = 0 := hK_zero x
    have hp2 : p * p = 0 := hp_sq x
    have hL1 : ∀ y : A, ⁅p, y⁆ + ⁅⁅u, y⁆, x⁆ + ⁅⁅δ y, x⁆, x⁆ = 0 := fun y ↦ by
      apply nsmul_two_eq_zero_cancel hchar
      have h1 := hK_zero (x + y)
      have h2 := hK_zero (x - y)
      have h3 := hK_zero y
      calc (2 : ℕ) • (⁅p, y⁆ + ⁅⁅u, y⁆, x⁆ + ⁅⁅δ y, x⁆, x⁆)
          = ⁅⁅δ (x + y), x + y⁆, x + y⁆ - ⁅⁅δ (x - y), x - y⁆, x - y⁆ -
              (2 : ℕ) • ⁅⁅δ y, y⁆, y⁆ := by
            simp only [p, u, δ, Ring.lie_def, two_nsmul]; noncomm_ring
        _ = 0 := by rw [h1, h2, h3, nsmul_zero, sub_zero, sub_self]
    have hF : ∀ y : A, (3 : ℕ) • (p * ⁅x, y⁆) + u * ⁅⁅x, y⁆, x⁆ = 0 := fun y ↦ by
      have h0 := congrArg₂ (· - ·) (hL1 (x * y)) (congrArg (x * ·) (hL1 y))
      rw [mul_zero, sub_self] at h0
      have hid : (⁅p, x * y⁆ + ⁅⁅u, x * y⁆, x⁆ + ⁅⁅δ (x * y), x⁆, x⁆) -
          x * (⁅p, y⁆ + ⁅⁅u, y⁆, x⁆ + ⁅⁅δ y, x⁆, x⁆) =
          (3 : ℕ) • (⁅p, x⁆ * y) - ((3 : ℕ) • (p * ⁅x, y⁆) + u * ⁅⁅x, y⁆, x⁆) := by
        simp only [p, u, δ, Ring.lie_def, succ_nsmul, zero_nsmul]; noncomm_ring
      rw [hid, hKx0, zero_mul, nsmul_zero, zero_sub, neg_eq_zero] at h0
      exact h0
    have hG : ∀ y : A, (3 : ℕ) • (⁅x, y⁆ * p) + ⁅⁅x, y⁆, x⁆ * u = 0 := fun y ↦ by
      have h0 := congrArg₂ (· - ·) (hL1 (y * x)) (congrArg (· * x) (hL1 y))
      rw [zero_mul, sub_self] at h0
      have hid : (⁅p, y * x⁆ + ⁅⁅u, y * x⁆, x⁆ + ⁅⁅δ (y * x), x⁆, x⁆) -
          (⁅p, y⁆ + ⁅⁅u, y⁆, x⁆ + ⁅⁅δ y, x⁆, x⁆) * x =
          (3 : ℕ) • (y * ⁅p, x⁆) - ((3 : ℕ) • (⁅x, y⁆ * p) + ⁅⁅x, y⁆, x⁆ * u) := by
        simp only [p, u, δ, Ring.lie_def, succ_nsmul, zero_nsmul]; noncomm_ring
      rw [hid, hKx0, mul_zero, nsmul_zero, zero_sub, neg_eq_zero] at h0
      exact h0
    have hFα : (3 : ℕ) • (p * u) + u * p = 0 := by
      have h0 := hF α
      have hxα : ⁅x, α⁆ = -u := by simp only [u, δ, Ring.lie_def]; noncomm_ring
      have hxαx : ⁅-u, x⁆ = -p := by simp only [p, Ring.lie_def]; noncomm_ring
      rw [hxα, hxαx, mul_neg, smul_neg, mul_neg, ← neg_add, neg_eq_zero] at h0
      exact h0
    have hGα : (3 : ℕ) • (u * p) + p * u = 0 := by
      have h0 := hG α
      have hxα : ⁅x, α⁆ = -u := by simp only [u, δ, Ring.lie_def]; noncomm_ring
      have hxαx : ⁅-u, x⁆ = -p := by simp only [p, Ring.lie_def]; noncomm_ring
      rw [hxα, hxαx, neg_mul, smul_neg, neg_mul, ← neg_add, neg_eq_zero] at h0
      exact h0
    have hpu_add : p * u + u * p = 0 := by
      apply nsmul_two_eq_zero_cancel hchar
      apply nsmul_two_eq_zero_cancel hchar
      calc (2 : ℕ) • ((2 : ℕ) • (p * u + u * p))
          = ((3 : ℕ) • (p * u) + u * p) + ((3 : ℕ) • (u * p) + p * u) := by
            simp only [succ_nsmul, zero_nsmul]; abel
        _ = 0 := by rw [hFα, hGα, add_zero]
    have hpu : p * u = 0 := by
      apply nsmul_two_eq_zero_cancel hchar
      have hup_eq : u * p = -(p * u) := eq_neg_of_add_eq_zero_right hpu_add
      calc (2 : ℕ) • (p * u) = (3 : ℕ) • (p * u) + -(p * u) := by
            simp only [succ_nsmul, zero_nsmul]; abel
        _ = (3 : ℕ) • (p * u) + u * p := by rw [hup_eq]
        _ = 0 := hFα
    have hup : u * p = 0 := by rwa [hpu, zero_add] at hpu_add
    have hPr_p : ∀ y : A, ⁅⁅x, y⁆, x⁆ * p = 0 := fun y ↦ by
      have hKx2 : ⁅⁅p, x⁆, x⁆ = 0 := by simp [hKx0, Ring.lie_def]
      have hid : (⁅⁅⁅δ x, x⁆, x⁆, y * x⁆ - ⁅⁅u, ⁅x, y * x⁆⁆, x⁆) -
          (⁅⁅⁅δ x, x⁆, x⁆, y⁆ - ⁅⁅u, ⁅x, y⁆⁆, x⁆) * x - y * ⁅⁅p, x⁆, x⁆ =
          -(⁅x, y⁆ * ⁅p, x⁆ + ⁅⁅x, y⁆, x⁆ * p) := by
        simp only [p, u, δ, Ring.lie_def]; noncomm_ring
      rw [hI x (y * x), hI x y, hKx2, zero_mul, sub_zero, mul_zero, sub_zero] at hid
      have h0 := neg_eq_zero.mp hid.symm
      simpa only [hKx0, mul_zero, zero_add] using h0
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance p fun r ↦ ?_
    have heq1 : (2 : ℕ) • (p * r * p) - u * ⁅x, r⁆ * p = 0 := by
      have hL1p := congrArg (· * p) (hL1 r)
      rw [zero_mul, add_mul, add_mul] at hL1p
      have hid : ⁅p, r⁆ * p + ⁅⁅u, r⁆, x⁆ * p =
          (2 : ℕ) • (p * r * p) - u * ⁅x, r⁆ * p -
            (2 : ℕ) • (r * (p * p)) - r * x * (u * p) + x * r * (u * p) := by
        simp only [p, Ring.lie_def, two_nsmul]; noncomm_ring
      have hδr_p : ⁅⁅δ r, x⁆, x⁆ * p = 0 := by
        have hanti : ⁅⁅δ r, x⁆, x⁆ = -⁅⁅x, δ r⁆, x⁆ := by
          simp only [Ring.lie_def]; noncomm_ring
        rw [hanti, neg_mul, hPr_p (δ r), neg_zero]
      rw [hid, hp2, hup, hδr_p, mul_zero, nsmul_zero, mul_zero, mul_zero,
        sub_zero, sub_zero, add_zero, add_zero] at hL1p
      exact hL1p
    have heq2 : (2 : ℕ) • (u * ⁅x, r⁆ * p) - (3 : ℕ) • (p * r * p) = 0 := by
      have h0 := congrArg₂ (· - ·) (hF (r * u)) (congrArg (· * u) (hF r))
      rw [zero_mul, sub_self] at h0
      have hid : ((3 : ℕ) • (p * ⁅x, r * u⁆) + u * ⁅⁅x, r * u⁆, x⁆) -
          ((3 : ℕ) • (p * ⁅x, r⁆) + u * ⁅⁅x, r⁆, x⁆) * u =
          ((2 : ℕ) • (u * ⁅x, r⁆ * p) - (3 : ℕ) • (p * r * p)) - u * r * ⁅p, x⁆ := by
        simp only [p, Ring.lie_def, succ_nsmul, zero_nsmul]; noncomm_ring
      rw [hid, hKx0, mul_zero, sub_zero] at h0
      exact h0
    calc p * r * p
        = (2 : ℕ) • ((2 : ℕ) • (p * r * p) - u * ⁅x, r⁆ * p) +
            ((2 : ℕ) • (u * ⁅x, r⁆ * p) - (3 : ℕ) • (p * r * p)) := by
          simp only [succ_nsmul, zero_nsmul]; abel
      _ = 0 := by rw [heq1, heq2, nsmul_zero, add_zero]
  have hδ_skew : ∀ x y : A, ⁅δ x, y⁆ + ⁅δ y, x⁆ = 0 := fun x y ↦ by
    have h0 := hδ_comm_self (x + y)
    rw [show δ (x + y) = δ x + δ y by simp only [δ, Ring.lie_def]; noncomm_ring] at h0
    calc ⁅δ x, y⁆ + ⁅δ y, x⁆
        = ⁅δ x + δ y, x + y⁆ - ⁅δ x, x⁆ - ⁅δ y, y⁆ := by simp only [Ring.lie_def]; noncomm_ring
      _ = 0 := by rw [h0, hδ_comm_self x, hδ_comm_self y, sub_zero, sub_zero]
  have hlie_δ : ∀ x y : A, ⁅y, x⁆ * δ x = 0 := fun x y ↦ by
    have h0 := hδ_skew x (y * x)
    rw [show δ (y * x) = δ y * x + y * δ x by simp only [δ, Ring.lie_def]; noncomm_ring] at h0
    calc ⁅y, x⁆ * δ x
        = (⁅δ x, y * x⁆ + ⁅δ y * x + y * δ x, x⁆) -
            (⁅δ x, y⁆ + ⁅δ y, x⁆) * x - (2 : ℕ) • (y * ⁅δ x, x⁆) := by
            simp only [Ring.lie_def, two_nsmul]; noncomm_ring
      _ = 0 := by rw [h0, hδ_skew x y, hδ_comm_self x]; noncomm_ring
  have hα_center : α ∈ Subalgebra.center F A := by
    rw [Subalgebra.mem_center_iff]
    intro x
    have hδx : δ x = 0 := by
      refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance (δ x) fun r ↦ ?_
      calc δ x * r * δ x = ⁅α * r, x⁆ * δ x - α * (⁅r, x⁆ * δ x) := by
            simp only [δ, Ring.lie_def]; noncomm_ring
        _ = 0 := by rw [hlie_δ x (α * r), hlie_δ x r, mul_zero, sub_zero]
    simp only [δ, Ring.lie_def, sub_eq_zero] at hδx
    exact hδx.symm
  have hd_der : d ∈ derSubmodule F A := by
    rw [← jordanDerSubmodule_eq_derSubmodule_of_isSemiprimeRing hchar, mem_jordanDerSubmodule]
    intro x y
    have hα_comm : ∀ z : A, z * α = α * z := Subalgebra.mem_center_iff.mp hα_center
    calc d (x ∘ⱼ y) = d x ∘ⱼ y + x ∘ⱼ d y - D x y := hd_rel x y
      _ = d x ∘ⱼ y + x ∘ⱼ d y := by
          have hD0 : D x y = 0 := by
            simp only [D, δ, Ring.lie_def, hα_comm]
            noncomm_ring
          rw [hD0, sub_zero]
  rw [show f = cMap + d by simp [d]]
  exact Submodule.add_mem_sup (jordanMul_mem_centSubmodule_of_mem_center hα_center) hd_der

/-- Every standard operator algebra `S ≤ B(E)` containing all finite-rank operators on a
nontrivial normed space `E` with separating dual over a nontrivially normed field `𝕜` with
`2 ≠ 0` satisfies `QJDer(S) = Cent(S) ⊔ Der(S)`. -/
theorem quasiJordanDer_standardOperatorAlgebra_eq_cent_sup_der
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] (hchar : (2 : 𝕜) ≠ 0)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E))) :
    quasiJordanDerSubmodule 𝕜 S = centSubmodule 𝕜 S ⊔ derSubmodule 𝕜 S := by
  have : IsPrimeRing S := S.isPrimeRing_of_finiteRankTwoSidedIdeal_le hS
  exact quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing hchar

/-- The algebra `E →L[𝕜] E` (`B(E)`) on a nontrivial normed space `E` with separating dual over a
nontrivially normed field `𝕜` with `2 ≠ 0` satisfies `QJDer(B(E)) = Cent(B(E)) ⊔ Der(B(E))`. -/
theorem quasiJordanDer_continuousLinearMap_eq_cent_sup_der
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] (hchar : (2 : 𝕜) ≠ 0)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E] :
    quasiJordanDerSubmodule 𝕜 (E →L[𝕜] E) =
      centSubmodule 𝕜 (E →L[𝕜] E) ⊔ derSubmodule 𝕜 (E →L[𝕜] E) :=
  quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing hchar

/-- Every von Neumann algebra `M` on a complex Hilbert space `H` satisfies
`QJDer(M) = Cent(M) ⊔ Der(M)`. -/
theorem quasiJordanDer_vonNeumannAlgebra_eq_cent_sup_der
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    quasiJordanDerSubmodule ℂ M.toStarSubalgebra =
      centSubmodule ℂ M.toStarSubalgebra ⊔ derSubmodule ℂ M.toStarSubalgebra := by
  have hsp : IsSemiprimeRing M.toStarSubalgebra := by
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro a ha
    have h0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
      (isSemiprimeRing_vonNeumannAlgebra M)) ⟨a.1, a.2⟩
      (fun r ↦ Subtype.ext (congrArg Subtype.val (ha ⟨r.1, r.2⟩)))
    exact Subtype.ext (congrArg Subtype.val h0)
  exact quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing two_ne_zero

/-- Brešar's theorem (2016): on a unital semiprime algebra `A` over a field `F` with `2 ≠ 0`,
every Jordan `{f, g}`-derivation `h` is an associative `{f, g}`-derivation and satisfies
`h x = h 1 * x + d x` with `h 1 ∈ Z(A)` and `d ∈ Der(A)`. -/
theorem isPairDer_and_map_eq_of_isJordanPairDer_of_isSemiprimeRing {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] [IsSemiprimeRing A] {f g h : A →ₗ[F] A}
    (hfg : IsJordanPairDer F A f g h) :
    (∀ x y : A, h (x * y) = f x * y + x * g y) ∧
      (∀ x y : A, h (x * y) = g x * y + x * f y) ∧
      h 1 ∈ Subalgebra.center F A ∧
      ∃ d ∈ derSubmodule F A, ∀ x : A, h x = h 1 * x + d x := by
  have hfg' : ∀ x y : A, f x ∘ⱼ y + x ∘ⱼ g y = h (x ∘ⱼ y) := isJordanPairDer_iff.mp hfg
  let φ₁ : A →ₗ[F] A := (2 : F)⁻¹ • (f + g)
  let φ₂ : A →ₗ[F] A := (2 : F)⁻¹ • (f - g)
  have hsymm : ∀ x y : A, g x ∘ⱼ y + x ∘ⱼ f y = h (x ∘ⱼ y) := fun x y ↦ by
    calc g x ∘ⱼ y + x ∘ⱼ f y = f y ∘ⱼ x + y ∘ⱼ g x := by
          rw [jordanMul_comm (g x) y, jordanMul_comm x (f y), add_comm]
      _ = h (y ∘ⱼ x) := hfg' y x
      _ = h (x ∘ⱼ y) := by rw [jordanMul_comm]
  have hφ₁_mem : φ₁ ∈ quasiJordanDerSubmodule F A := by
    rw [mem_quasiJordanDerSubmodule]
    refine ⟨h, fun x y ↦ ?_⟩
    have hsum : (f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y) = (2 : F) • h (x ∘ⱼ y) := by
      calc (f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y)
          = (f x ∘ⱼ y + x ∘ⱼ g y) + (g x ∘ⱼ y + x ∘ⱼ f y) := by
            simp only [add_jordanMul, jordanMul_add]; abel
        _ = (2 : F) • h (x ∘ⱼ y) := by rw [hfg' x y, hsymm x y, two_smul]
    calc φ₁ x ∘ⱼ y + x ∘ⱼ φ₁ y
        = (2 : F)⁻¹ • ((f x + g x) ∘ⱼ y + x ∘ⱼ (f y + g y)) := by
            simp only [φ₁, LinearMap.smul_apply, LinearMap.add_apply]
            rw [smul_jordanMul, jordanMul_smul, smul_add]
      _ = h (x ∘ⱼ y) := by rw [hsum, smul_smul, inv_mul_cancel₀ hchar, one_smul]
  have hφ₂_mem : φ₂ ∈ quasiJordanCentSubmodule F A := by
    rw [mem_quasiJordanCentSubmodule]
    intro x y
    apply sub_eq_zero.mp
    have hdiff : (f x ∘ⱼ y + x ∘ⱼ g y) - (g x ∘ⱼ y + x ∘ⱼ f y) = 0 := by
      rw [hfg' x y, hsymm x y, sub_self]
    calc φ₂ x ∘ⱼ y - x ∘ⱼ φ₂ y
        = (2 : F)⁻¹ • ((f x ∘ⱼ y + x ∘ⱼ g y) - (g x ∘ⱼ y + x ∘ⱼ f y)) := by
            simp only [φ₂, LinearMap.smul_apply, sub_eq_add_neg, LinearMap.add_apply,
              LinearMap.neg_apply, smul_jordanMul, jordanMul_smul, add_jordanMul, neg_jordanMul,
              jordanMul_add, jordanMul_neg, ← smul_neg, ← smul_add]
            congr 1; abel
      _ = 0 := by rw [hdiff, smul_zero]
  rw [quasiJordanCent_eq_cent_of_isSemiprimeRing hchar] at hφ₂_mem
  obtain ⟨b, hb_cent, hφ₂_eq⟩ := mem_centSubmodule_iff.mp hφ₂_mem
  rw [quasiJordanDer_eq_cent_sup_der_of_isSemiprimeRing hchar] at hφ₁_mem
  obtain ⟨cMap, hcMap, d, hd_der, hφ₁_sum⟩ := Submodule.mem_sup.mp hφ₁_mem
  obtain ⟨c, hc_cent, hcMap_eq⟩ := mem_centSubmodule_iff.mp hcMap
  have hφ₁_eq : ∀ x : A, φ₁ x = c * x + d x := fun x ↦ by
    have := congr_arg (fun T : A →ₗ[F] A ↦ T x) hφ₁_sum
    simpa [hcMap_eq x] using this.symm
  have hf_eq : ∀ x : A, f x = (c + b) * x + d x := fun x ↦ by
    have hf_split : f x = φ₁ x + φ₂ x := by
      simp only [φ₁, φ₂, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
      rw [← smul_add, add_add_sub_cancel, ← two_smul F (f x), smul_smul,
        inv_mul_cancel₀ hchar, one_smul]
    rw [hf_split, hφ₁_eq x, hφ₂_eq x]; noncomm_ring
  have hg_eq : ∀ x : A, g x = (c - b) * x + d x := fun x ↦ by
    have hg_split : g x = φ₁ x - φ₂ x := by
      simp only [φ₁, φ₂, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul F (g x), smul_smul,
        inv_mul_cancel₀ hchar, one_smul]
    rw [hg_split, hφ₁_eq x, hφ₂_eq x]; noncomm_ring
  have hd1 : d 1 = 0 := jordanDer_map_one hchar (derSubmodule_le_jordanDerSubmodule hd_der)
  have hh_eq : ∀ x : A, h x = ((2 : ℕ) • c) * x + d x := fun x ↦ by
    apply nsmul_two_cancel_sp hchar
    have h1 := hfg' x 1
    simp only [jordanMul_one, map_nsmul] at h1
    have hc_comm : x * c = c * x := Subalgebra.mem_center_iff.mp hc_cent x
    have hb_comm : x * b = b * x := Subalgebra.mem_center_iff.mp hb_cent x
    calc (2 : ℕ) • h x = (2 : ℕ) • f x + x ∘ⱼ g 1 := h1.symm
      _ = (2 : ℕ) • ((c + b) * x + d x) + x ∘ⱼ ((c - b) * 1 + d 1) := by rw [hf_eq x, hg_eq 1]
      _ = (2 : ℕ) • (((2 : ℕ) • c) * x + d x) := by
          simp only [jordanMul_def, hd1, mul_one, add_zero, two_nsmul]
          rw [mul_sub, hc_comm, hb_comm]; noncomm_ring
  have hh1_eq : h 1 = (2 : ℕ) • c := by simp [hh_eq 1, hd1]
  have hc_comm : ∀ x : A, x * c = c * x := Subalgebra.mem_center_iff.mp hc_cent
  have hb_comm : ∀ x : A, x * b = b * x := Subalgebra.mem_center_iff.mp hb_cent
  have hd_mul := mem_derSubmodule.mp hd_der
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, by rw [hh1_eq]; exact nsmul_mem hc_cent 2, d, hd_der,
    fun x ↦ by rw [hh_eq x, hh1_eq]⟩
  · calc h (x * y) = ((2 : ℕ) • c) * (x * y) + (d x * y + x * d y) := by rw [hh_eq, hd_mul]
      _ = ((c + b) * x + d x) * y + x * ((c - b) * y + d y) := by
          have hc_xy : x * (c * y) = c * x * y := by rw [← mul_assoc, hc_comm x]
          have hb_xy : x * (b * y) = b * x * y := by rw [← mul_assoc, hb_comm x]
          simp only [mul_sub, mul_add, add_mul, sub_mul, hc_xy, hb_xy, two_nsmul]; noncomm_ring
      _ = f x * y + x * g y := by rw [hf_eq x, hg_eq y]
  · calc h (x * y) = ((2 : ℕ) • c) * (x * y) + (d x * y + x * d y) := by rw [hh_eq, hd_mul]
      _ = ((c - b) * x + d x) * y + x * ((c + b) * y + d y) := by
          have hc_xy : x * (c * y) = c * x * y := by rw [← mul_assoc, hc_comm x]
          have hb_xy : x * (b * y) = b * x * y := by rw [← mul_assoc, hb_comm x]
          simp only [mul_add, add_mul, sub_mul, hc_xy, hb_xy, two_nsmul]; noncomm_ring
      _ = g x * y + x * f y := by rw [hg_eq x, hf_eq y]

/-- On a unital semiprime algebra `A` over a field `F` with `2 ≠ 0`, every generalized Jordan
derivation is the sum of a centralizer and a derivation: `GJDer(A) = Cent(A) ⊔ Der(A)`. -/
theorem genJordanDer_eq_cent_sup_der_of_isSemiprimeRing {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] [IsSemiprimeRing A] :
    genJordanDerSubmodule F A = centSubmodule F A ⊔ derSubmodule F A := by
  refine le_antisymm ?_ (sup_le
    (centSubmodule_le_jordanCentSubmodule.trans
      (jordanCentSubmodule_le_quasiJordanCentSubmodule.trans
        quasiJordanCentSubmodule_le_genJordanDerSubmodule))
    ((derSubmodule_le_jordanDerSubmodule.trans le_sup_right).trans
      (sup_jordanCent_jordanDer_le_quasiJordanDer.trans
        quasiJordanDerSubmodule_le_genJordanDerSubmodule)))
  intro f hf
  obtain ⟨g, h, hfg⟩ := mem_genJordanDerSubmodule.mp hf
  obtain ⟨hp1, hp2, hh1_cent, d, hd_der, hh_eq⟩ :=
    isPairDer_and_map_eq_of_isJordanPairDer_of_isSemiprimeRing hchar (isJordanPairDer_iff.mpr hfg)
  have hh1_fg : h 1 = f 1 + g 1 := by simpa using hp1 1 1
  have hx_r : ∀ x : A, h x = f x + x * g 1 := fun x ↦ by simpa using hp1 x 1
  have hx_l : ∀ x : A, h x = g 1 * x + f x := fun x ↦ by simpa using hp2 1 x
  have hg1_cent : g 1 ∈ Subalgebra.center F A := by
    rw [Subalgebra.mem_center_iff]
    intro x
    have heq : f x + x * g 1 = g 1 * x + f x := (hx_r x).symm.trans (hx_l x)
    rw [add_comm (g 1 * x) (f x)] at heq
    exact add_left_cancel heq
  have hf1_eq : f 1 = h 1 - g 1 := eq_sub_of_add_eq hh1_fg.symm
  have hf_eq : f = LinearMap.mulLeft F (f 1) + d := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.mulLeft_apply]
    have hfx : f x = h x - g 1 * x := eq_sub_of_add_eq' (hx_l x).symm
    rw [hfx, hh_eq x, hf1_eq]
    noncomm_ring
  rw [hf_eq]
  exact Submodule.add_mem_sup
    (mem_centSubmodule_iff.mpr ⟨f 1, by rw [hf1_eq]; exact sub_mem hh1_cent hg1_cent, fun _ ↦ rfl⟩)
    hd_der

end SemiprimeAlgebras

end Papers.arxiv_2501_19078
