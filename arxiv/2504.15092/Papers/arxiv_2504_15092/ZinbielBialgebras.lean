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

public import Papers.arxiv_2504_15092.PrePoissonFlags
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tensor Duality, Zinbiel Coalgebras, Zinbiel Bialgebras, and the D-Equation

This module formalizes tensor-product duality and the Zinbiel half of Section 4.1 of Zhu, Liu, and
Sun (`arXiv:2504.15092v1`) under standard Lean axioms, covering Zinbiel coalgebras (Eq.
`\label{zca eq1.1}`), Zinbiel bialgebras (Eqs. `\label{zba eq1.1}`–`\label{zba eq1.2}`), quadratic
Zinbiel algebras (Eq. `\label{ef1}`), the four-way equivalence of Theorem `\label{Zba}`, the
`D`-equation (`D`, `D₁`, `D₂` and their equivalence for symmetric `r`), and coboundary Zinbiel
bialgebras (Theorem 4.3, Eq. `\label{CB1}`).

## Main declarations

- `tensorSwap`, `tensorSwap12`, `tensorSwap23`, `assocLeft`,
  `mem_span_diag_tmul_of_tensorSwap_eq`, `eq_of_sym_linear_on_diag`, `eq_of_sym_quad_on_diag`,
  `liftTensorPair`, `evalTensor2`, `evalTensor3`, `dualComul`, `coadjDualEnd`,
  `stdSymplecticBilin`: tensor-product operators, characteristic-free symmetric-tensor induction,
  and finite-dimensional duality infrastructure.
- `IsZinbielCoalgebra`, `isZinbielCoalgebra_iff_dual`, `IsZinbielBialgebra`,
  `IsQuadraticZinbiel`, `IsCommAssocMatchedPair`: Definition 4.1 and Eq. `\label{ef1}`.
- `zinbielBialgebra_equiv_quadratic_matched`: Theorem `\label{Zba}` (`(1) ↔ (2) ↔ (3) ↔ (4)`).
- `zinbielDTensor`, `zinbielD1Tensor`, `zinbielD2Tensor`, `zinbiel_dEq_equiv_of_symm`,
  `zinbielCoboundary`, `isZinbielBialgebra_of_symm_dEq`: the `D`-equation and Theorem 4.3.
- `counterexample_literal_zba_eq11`: explicit 3-dimensional counterexample over `ℚ` showing that
  the first line of Eq. `\label{zba eq1.1}` (`zls.tex`, line 1350) omitted `+ τ(I ⊗ R_*(z)) Δ(y)`.

## Source correspondence

- `zls.tex`, Section 4.1 (lines 1339–1423):
  - Definition 4.1 (lines 1339–1360): `IsZinbielCoalgebra`, `IsZinbielBialgebra`.
  - Quadratic Zinbiel algebra `\label{ef1}` (lines 1362–1366): `IsQuadraticZinbiel`.
  - Theorem `\label{Zba}` (lines 1368–1385): `IsCommAssocMatchedPair`,
    `zinbielBialgebra_equiv_quadratic_matched`.
  - `D(r)`, `D₁(r)`, `D₂(r)` and symmetric equivalence (lines 1387–1416): `zinbielDTensor`,
    `zinbielD1Tensor`, `zinbielD2Tensor`, `zinbiel_dEq_equiv_of_symm`.
  - Theorem 4.3, `\label{CB1}` (lines 1417–1422): `zinbielCoboundary`,
    `isZinbielBialgebra_of_symm_dEq`.

## Formalization notes

- In Definition 4.1(2), Eq. `\label{zba eq1.1}` (`zls.tex`, line 1350), the first right-hand side is
  printed `(I ⊗ L_*(y)) Δ(z) + τ(L_*(y) ⊗ I) Δ(z)`, omitting `+ τ(I ⊗ R_*(z)) Δ(y)` (which equals
  `τ` applied to the exact second right-hand side on lines 1351–1353); see
  `counterexample_literal_zba_eq11`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap TensorProduct Module

/-! ### 1. Tensor Operators, Symmetric-Tensor Induction, and Finite-Dimensional Duality -/

section TensorDuality

variable (k A : Type*) [Field k] [AddCommGroup A] [Module k A]

/-- Tensor flip `τ : A ⊗[k] A →ₗ[k] A ⊗[k] A` sending `x ⊗ₜ y ↦ y ⊗ₜ x`. -/
def tensorSwap : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
  (TensorProduct.comm k A A).toLinearMap

/-- Flip `τ ⊗ I` on `(A ⊗[k] A) ⊗[k] A` sending `(x ⊗ₜ y) ⊗ₜ z ↦ (y ⊗ₜ x) ⊗ₜ z`. -/
def tensorSwap12 : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  TensorProduct.map (tensorSwap k A) LinearMap.id

/-- Flip `I ⊗ τ` on `(A ⊗[k] A) ⊗[k] A` sending `(x ⊗ₜ y) ⊗ₜ z ↦ (x ⊗ₜ z) ⊗ₜ y`. -/
def tensorSwap23 : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  (TensorProduct.assoc k A A A).symm.toLinearMap.comp
    ((TensorProduct.map LinearMap.id (tensorSwap k A)).comp
      (TensorProduct.assoc k A A A).toLinearMap)

/-- Reassociation `A ⊗[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) ⊗[k] A` sending
`x ⊗ₜ (y ⊗ₜ z) ↦ (x ⊗ₜ y) ⊗ₜ z`. -/
def assocLeft : (A ⊗[k] (A ⊗[k] A)) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  (TensorProduct.assoc k A A A).symm.toLinearMap

variable {k A}

@[simp] theorem tensorSwap_tmul (x y : A) : tensorSwap k A (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := rfl

@[simp] theorem tensorSwap_tensorSwap (t : A ⊗[k] A) :
    tensorSwap k A (tensorSwap k A t) = t :=
  (TensorProduct.comm k A A).symm_apply_apply t

@[simp] theorem tensorSwap12_tmul (x y z : A) :
    tensorSwap12 k A (x ⊗ₜ[k] y ⊗ₜ[k] z) = y ⊗ₜ[k] x ⊗ₜ[k] z := rfl

@[simp] theorem tensorSwap12_tensorSwap12 (t : A ⊗[k] A ⊗[k] A) :
    tensorSwap12 k A (tensorSwap12 k A t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add u₁ u₂ ih₁ ih₂ => simp [add_tmul, map_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

@[simp] theorem tensorSwap23_tmul (x y z : A) :
    tensorSwap23 k A (x ⊗ₜ[k] y ⊗ₜ[k] z) = x ⊗ₜ[k] z ⊗ₜ[k] y := rfl

@[simp] theorem tensorSwap23_tensorSwap23 (t : A ⊗[k] A ⊗[k] A) :
    tensorSwap23 k A (tensorSwap23 k A t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add u₁ u₂ ih₁ ih₂ => simp [add_tmul, map_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

@[simp] theorem assocLeft_tmul (x y z : A) :
    assocLeft k A (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = x ⊗ₜ[k] y ⊗ₜ[k] z := rfl

/-- Over any field `k` (including characteristic `2`) and any `k`-vector space `A`, every symmetric
tensor `r ∈ A ⊗[k] A` (`tensorSwap k A r = r`) belongs to the `k`-span of `{v ⊗ₜ v | v : A}`. -/
theorem mem_span_diag_tmul_of_tensorSwap_eq {r : A ⊗[k] A} (hr : tensorSwap k A r = r) :
    r ∈ Submodule.span k (Set.range fun v : A ↦ v ⊗ₜ[k] v) := by
  classical
  let S : Submodule k (A ⊗[k] A) := Submodule.span k (Set.range fun v : A ↦ v ⊗ₜ[k] v)
  have hdiag : ∀ v : A, v ⊗ₜ[k] v ∈ S := fun v ↦ Submodule.subset_span ⟨v, rfl⟩
  have hsym : ∀ u v : A, u ⊗ₜ[k] v + v ⊗ₜ[k] u ∈ S := fun u v ↦ by
    have hpol : u ⊗ₜ[k] v + v ⊗ₜ[k] u =
        (u + v) ⊗ₜ[k] (u + v) - u ⊗ₜ[k] u - v ⊗ₜ[k] v := by
      simp [tmul_add, add_tmul]; abel
    rw [hpol]
    exact S.sub_mem (S.sub_mem (hdiag (u + v)) (hdiag u)) (hdiag v)
  let b := Module.Basis.ofVectorSpace k A
  let bb := b.tensorProduct b
  have hbb_swap : ∀ (t : A ⊗[k] A) (i j),
      bb.repr (tensorSwap k A t) (i, j) = bb.repr t (j, i) := by
    intro t i j
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [tensorSwap_tmul, bb, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
        mul_comm]
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  suffices ∀ n : ℕ, ∀ t : A ⊗[k] A, (bb.repr t).support.card = n →
      tensorSwap k A t = t → t ∈ S by
    exact this (bb.repr r).support.card r rfl hr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hcard hts
    by_cases hemp : (bb.repr t).support = ∅
    · have ht0 : t = 0 := bb.repr.injective (by simpa using Finsupp.support_eq_empty.mp hemp)
      rw [ht0]; exact S.zero_mem
    · obtain ⟨⟨i, j⟩, hij⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let c := bb.repr t (i, j)
      have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp hij
      have hsym_c : ∀ p q, bb.repr t (p, q) = bb.repr t (q, p) := fun p q ↦ by
        have e := hbb_swap t q p
        rw [hts] at e
        exact e.symm
      by_cases hij_eq : i = j
      · subst hij_eq
        let t' := t - c • (b i ⊗ₜ[k] b i)
        have ht'_swap : tensorSwap k A t' = t' := by simp [t', map_sub, map_smul, hts]
        have hrepr' : bb.repr t' = bb.repr t - Finsupp.single (i, i) c := by
          simp [t', ← Module.Basis.tensorProduct_apply, bb]
        have hsub : (bb.repr t').support ⊆ (bb.repr t).support.erase (i, i) := by
          intro p hp
          rw [Finset.mem_erase]
          have hp0 : bb.repr t' p ≠ 0 := Finsupp.mem_support_iff.mp hp
          rw [hrepr'] at hp0
          refine ⟨fun hpi ↦ hp0 (by subst hpi; simp [c]), ?_⟩
          rw [Finsupp.mem_support_iff]
          intro htp
          apply hp0
          simp only [Finsupp.coe_sub, Pi.sub_apply, htp, zero_sub, neg_eq_zero,
            Finsupp.single_apply_eq_zero]
          intro hpi
          subst hpi
          exact False.elim (hc0 htp)
        have hlt : (bb.repr t').support.card < n := by
          calc (bb.repr t').support.card
              ≤ ((bb.repr t).support.erase (i, i)).card := Finset.card_le_card hsub
            _ < (bb.repr t).support.card := Finset.card_erase_lt_of_mem hij
            _ = n := hcard
        have ht'_mem := ih _ hlt t' rfl ht'_swap
        have hsum : t = t' + c • (b i ⊗ₜ[k] b i) := by simp [t']
        rw [hsum]
        exact S.add_mem ht'_mem (S.smul_mem c (hdiag (b i)))
      · let t' := t - c • (b i ⊗ₜ[k] b j + b j ⊗ₜ[k] b i)
        have ht'_swap : tensorSwap k A t' = t' := by
          simp [t', map_sub, map_smul, map_add, hts, add_comm]
        have hrepr' : bb.repr t' =
            bb.repr t - (Finsupp.single (i, j) c + Finsupp.single (j, i) c) := by
          simp [t', ← Module.Basis.tensorProduct_apply, bb, smul_add]
        have hji_ne : (j, i) ≠ (i, j) := fun h ↦ hij_eq (Prod.mk.inj h).2
        have hsub : (bb.repr t').support ⊆ (bb.repr t).support.erase (i, j) := by
          intro p hp
          rw [Finset.mem_erase]
          have hp0 : bb.repr t' p ≠ 0 := Finsupp.mem_support_iff.mp hp
          rw [hrepr'] at hp0
          refine ⟨fun hpi ↦ hp0 (by
            subst hpi
            simp [c, Finsupp.single_eq_of_ne hji_ne.symm]), ?_⟩
          rw [Finsupp.mem_support_iff]
          intro htp
          apply hp0
          simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, htp, zero_sub,
            neg_eq_zero]
          have h1 : Finsupp.single (i, j) c p = 0 := by
            rw [Finsupp.single_apply_eq_zero]
            intro hpi; subst hpi; exact False.elim (hc0 htp)
          have h2 : Finsupp.single (j, i) c p = 0 := by
            rw [Finsupp.single_apply_eq_zero]
            intro hpj; subst hpj
            exact False.elim (hc0 ((hsym_c i j).trans htp))
          rw [h1, h2, add_zero]
        have hlt : (bb.repr t').support.card < n := by
          calc (bb.repr t').support.card
              ≤ ((bb.repr t).support.erase (i, j)).card := Finset.card_le_card hsub
            _ < (bb.repr t).support.card := Finset.card_erase_lt_of_mem hij
            _ = n := hcard
        have ht'_mem := ih _ hlt t' rfl ht'_swap
        have hsum : t = t' + c • (b i ⊗ₜ[k] b j + b j ⊗ₜ[k] b i) := by simp [t']
        rw [hsum]
        exact S.add_mem ht'_mem (S.smul_mem c (hsym (b i) (b j)))

/-- Two `k`-linear maps out of `A ⊗[k] A` agree on all symmetric tensors `r` if they agree on all
diagonal tensors `v ⊗ₜ v`. -/
theorem eq_of_sym_linear_on_diag {M : Type*} [AddCommGroup M] [Module k M]
    (L₁ L₂ : (A ⊗[k] A) →ₗ[k] M) (hdiag : ∀ v : A, L₁ (v ⊗ₜ[k] v) = L₂ (v ⊗ₜ[k] v))
    {r : A ⊗[k] A} (hr : tensorSwap k A r = r) : L₁ r = L₂ r := by
  refine Submodule.span_induction (p := fun t _ ↦ L₁ t = L₂ t)
    (by rintro _ ⟨v, rfl⟩; exact hdiag v) (by simp)
    (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
    (fun c x _ hx ↦ by simp [map_smul, hx])
    (mem_span_diag_tmul_of_tensorSwap_eq hr)

/-- Two `k`-bilinear maps on `(A ⊗[k] A) × (A ⊗[k] A)` agree along `(r, r)` for all symmetric `r`
if they agree on `(v ⊗ₜ v, v ⊗ₜ v)` and their symmetrizations agree on `(u ⊗ₜ u, v ⊗ₜ v)`. -/
theorem eq_of_sym_quad_on_diag {M : Type*} [AddCommGroup M] [Module k M]
    (B₁ B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] M)
    (hdiag : ∀ v : A, B₁ (v ⊗ₜ[k] v) (v ⊗ₜ[k] v) = B₂ (v ⊗ₜ[k] v) (v ⊗ₜ[k] v))
    (hpol : ∀ u v : A,
      B₁ (u ⊗ₜ[k] u) (v ⊗ₜ[k] v) + B₁ (v ⊗ₜ[k] v) (u ⊗ₜ[k] u) =
        B₂ (u ⊗ₜ[k] u) (v ⊗ₜ[k] v) + B₂ (v ⊗ₜ[k] v) (u ⊗ₜ[k] u))
    {r : A ⊗[k] A} (hr : tensorSwap k A r = r) : B₁ r r = B₂ r r := by
  have hmem := mem_span_diag_tmul_of_tensorSwap_eq hr
  have hpol_span : ∀ s ∈ Submodule.span k (Set.range fun v : A ↦ v ⊗ₜ[k] v),
      ∀ t ∈ Submodule.span k (Set.range fun v : A ↦ v ⊗ₜ[k] v),
        B₁ s t + B₁ t s = B₂ s t + B₂ t s := by
    intro s hs
    refine Submodule.span_induction (p := fun s _ ↦
        ∀ t ∈ Submodule.span k (Set.range fun v : A ↦ v ⊗ₜ[k] v),
          B₁ s t + B₁ t s = B₂ s t + B₂ t s)
      (by
        rintro _ ⟨u, rfl⟩ t ht
        refine Submodule.span_induction (p := fun t _ ↦
            B₁ (u ⊗ₜ[k] u) t + B₁ t (u ⊗ₜ[k] u) = B₂ (u ⊗ₜ[k] u) t + B₂ t (u ⊗ₜ[k] u))
          (by rintro _ ⟨v, rfl⟩; exact hpol u v) (by simp)
          (fun x y _ _ hx hy ↦ by
            simp only [map_add, LinearMap.add_apply]
            calc B₁ (u ⊗ₜ[k] u) x + B₁ (u ⊗ₜ[k] u) y + (B₁ x (u ⊗ₜ[k] u) + B₁ y (u ⊗ₜ[k] u))
                = (B₁ (u ⊗ₜ[k] u) x + B₁ x (u ⊗ₜ[k] u)) +
                    (B₁ (u ⊗ₜ[k] u) y + B₁ y (u ⊗ₜ[k] u)) := by abel
              _ = (B₂ (u ⊗ₜ[k] u) x + B₂ x (u ⊗ₜ[k] u)) +
                    (B₂ (u ⊗ₜ[k] u) y + B₂ y (u ⊗ₜ[k] u)) := by rw [hx, hy]
              _ = _ := by abel)
          (fun c x _ hx ↦ by
            simp only [map_smul, LinearMap.smul_apply, ← smul_add, hx]) ht)
      (fun _ _ ↦ by simp)
      (fun x y _ _ hx hy t ht ↦ by
        simp only [map_add, LinearMap.add_apply]
        calc B₁ x t + B₁ y t + (B₁ t x + B₁ t y)
            = (B₁ x t + B₁ t x) + (B₁ y t + B₁ t y) := by abel
          _ = (B₂ x t + B₂ t x) + (B₂ y t + B₂ t y) := by rw [hx t ht, hy t ht]
          _ = _ := by abel)
      (fun c x _ hx t ht ↦ by
        simp only [map_smul, LinearMap.smul_apply, ← smul_add, hx t ht]) hs
  refine Submodule.span_induction (p := fun t ht ↦ B₁ t t = B₂ t t)
    (by rintro _ ⟨v, rfl⟩; exact hdiag v) (by simp)
    (fun x y hx_m hy_m hx hy ↦ by
      simp only [map_add, LinearMap.add_apply]
      calc B₁ x x + B₁ y x + (B₁ x y + B₁ y y)
          = B₁ x x + B₁ y y + (B₁ x y + B₁ y x) := by abel
        _ = B₂ x x + B₂ y y + (B₂ x y + B₂ y x) := by rw [hx, hy, hpol_span x hx_m y hy_m]
        _ = _ := by abel)
    (fun c x _ hx ↦ by simp [map_smul, smul_smul, hx]) hmem

/-- Lift a 4-linear map `A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] M` to a bilinear map on `A ⊗[k] A`. -/
def liftTensorPair {M : Type*} [AddCommGroup M] [Module k M]
    (F : A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] M) :
    (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] M :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun a₁ b₁ ↦ TensorProduct.lift (F a₁ b₁))
      (fun a₁ a₂ b₁ ↦ by apply TensorProduct.ext'; intro p q; simp)
      (fun c a₁ b₁ ↦ by apply TensorProduct.ext'; intro p q; simp)
      (fun a₁ b₁ b₂ ↦ by apply TensorProduct.ext'; intro p q; simp)
      (fun c a₁ b₁ ↦ by apply TensorProduct.ext'; intro p q; simp))

@[simp] theorem liftTensorPair_tmul {M : Type*} [AddCommGroup M] [Module k M]
    (F : A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] M) (a₁ b₁ a₂ b₂ : A) :
    liftTensorPair F (a₁ ⊗ₜ[k] b₁) (a₂ ⊗ₜ[k] b₂) = F a₁ b₁ a₂ b₂ := rfl

/-- Evaluation pairing `⟨a ⊗ b, t⟩` on `A ⊗[k] A`. -/
def evalTensor2 (a b : Module.Dual k A) : (A ⊗[k] A) →ₗ[k] k :=
  TensorProduct.dualDistrib k A A (a ⊗ₜ[k] b)

/-- Evaluation pairing `⟨a ⊗ b ⊗ c, t⟩` on `A ⊗[k] A ⊗[k] A`. -/
def evalTensor3 (a b c : Module.Dual k A) : (A ⊗[k] A ⊗[k] A) →ₗ[k] k :=
  TensorProduct.dualDistrib k (A ⊗[k] A) A (evalTensor2 a b ⊗ₜ[k] c)

@[simp] theorem evalTensor2_tmul (a b : Module.Dual k A) (x y : A) :
    evalTensor2 a b (x ⊗ₜ[k] y) = a x * b y := rfl

@[simp] theorem evalTensor2_add_left (a₁ a₂ b : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 (a₁ + a₂) b t = evalTensor2 a₁ b t + evalTensor2 a₂ b t := by
  simp [evalTensor2, add_tmul, map_add]

@[simp] theorem evalTensor2_add_right (a b₁ b₂ : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 a (b₁ + b₂) t = evalTensor2 a b₁ t + evalTensor2 a b₂ t := by
  simp [evalTensor2, tmul_add, map_add]

@[simp] theorem evalTensor2_neg_left (a b : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 (-a) b t = -evalTensor2 a b t := by
  simp [evalTensor2, neg_tmul, map_neg]

@[simp] theorem evalTensor2_neg_right (a b : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 a (-b) t = -evalTensor2 a b t := by
  simp [evalTensor2, tmul_neg, map_neg]

@[simp] theorem evalTensor2_sub_left (a₁ a₂ b : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 (a₁ - a₂) b t = evalTensor2 a₁ b t - evalTensor2 a₂ b t := by
  simp [evalTensor2, sub_tmul, map_sub]

@[simp] theorem evalTensor2_sub_right (a b₁ b₂ : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 a (b₁ - b₂) t = evalTensor2 a b₁ t - evalTensor2 a b₂ t := by
  simp [evalTensor2, tmul_sub, map_sub]

@[simp] theorem evalTensor3_tmul (a b c : Module.Dual k A) (x y z : A) :
    evalTensor3 a b c (x ⊗ₜ[k] y ⊗ₜ[k] z) = a x * b y * c z := rfl

theorem evalTensor2_tensorSwap (a b : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor2 a b (tensorSwap k A t) = evalTensor2 b a t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

theorem evalTensor2_map (a b : Module.Dual k A) (f g : A →ₗ[k] A) (t : A ⊗[k] A) :
    evalTensor2 a b (TensorProduct.map f g t) = evalTensor2 (f.dualMap a) (g.dualMap b) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Dual multiplication `Δ* : A* →ₗ[k] A* →ₗ[k] A*` induced by `Δ : A →ₗ[k] A ⊗[k] A`, defined by
`⟨Δ*(a, b), x⟩ = ⟨a ⊗ b, Δ(x)⟩`. -/
def dualComul (Δ : A →ₗ[k] A ⊗[k] A) :
    Module.Dual k A →ₗ[k] Module.Dual k A →ₗ[k] Module.Dual k A :=
  LinearMap.mk₂ k (fun a b ↦ (evalTensor2 a b).comp Δ)
    (fun a₁ a₂ b ↦ by
      ext x; simp only [evalTensor2, add_tmul, map_add, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.add_apply])
    (fun c a b ↦ by
      ext x; simp only [evalTensor2, smul_tmul, tmul_smul, map_smul, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.smul_apply])
    (fun a b₁ b₂ ↦ by
      ext x; simp only [evalTensor2, tmul_add, map_add, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.add_apply])
    (fun c a b ↦ by
      ext x; simp only [evalTensor2, tmul_smul, map_smul, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.smul_apply])

@[simp] theorem dualComul_apply (Δ : A →ₗ[k] A ⊗[k] A) (a b : Module.Dual k A) (x : A) :
    dualComul Δ a b x = evalTensor2 a b (Δ x) := rfl

theorem evalTensor3_map_left (Δ : A →ₗ[k] A ⊗[k] A) (a b c : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor3 a b c (TensorProduct.map Δ LinearMap.id t) =
      evalTensor2 (dualComul Δ a b) c t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

theorem evalTensor3_map_right (Δ : A →ₗ[k] A ⊗[k] A) (a b c : Module.Dual k A) (t : A ⊗[k] A) :
    evalTensor3 a b c (assocLeft k A (TensorProduct.map LinearMap.id Δ t)) =
      evalTensor2 a (dualComul Δ b c) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have h : ∀ u : A ⊗[k] A, evalTensor3 a b c (assocLeft k A (x ⊗ₜ[k] u)) =
        a x * evalTensor2 b c u := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul y₁ y₂ => simp [mul_assoc]
      | add u₁ u₂ ihu₁ ihu₂ => simp [tmul_add, map_add, ihu₁, ihu₂, mul_add]
    exact h (Δ y)
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

theorem evalTensor3_tensorSwap12 (a b c : Module.Dual k A) (t : A ⊗[k] A ⊗[k] A) :
    evalTensor3 a b c (tensorSwap12 k A t) = evalTensor3 b a c t := by
  induction t using TensorProduct.inductionOn with
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorSwap12_tmul, evalTensor3_tmul]; ring
    | add u₁ u₂ ih₁ ih₂ => simp [add_tmul, map_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

variable (k) in
/-- Separation of vectors in a vector space over a field `k` by dual functionals. -/
theorem eq_of_forall_dual_apply_eq {V : Type*} [AddCommGroup V] [Module k V] {v₁ v₂ : V}
    (h : ∀ φ : Module.Dual k V, φ v₁ = φ v₂) : v₁ = v₂ :=
  sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff k (v₁ - v₂)).mp fun φ ↦
    by rw [map_sub, h φ, sub_self])

/-- Separation of 2-tensors on a finite-dimensional space `A` by `evalTensor2`. -/
theorem eq_of_forall_evalTensor2_eq [FiniteDimensional k A] {t₁ t₂ : A ⊗[k] A}
    (h : ∀ a b : Module.Dual k A, evalTensor2 a b t₁ = evalTensor2 a b t₂) : t₁ = t₂ := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k (t₁ - t₂)).mp
  intro φ
  obtain ⟨u, rfl⟩ : ∃ u, TensorProduct.dualDistrib k A A u = φ := by
    refine ⟨(TensorProduct.dualDistribEquiv k A A).symm φ, ?_⟩
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    exact (TensorProduct.dualDistribEquiv k A A).apply_symm_apply φ
  induction u using TensorProduct.inductionOn with
  | tmul a b => rw [map_sub]; exact sub_eq_zero.mpr (h a b)
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Separation of 3-tensors on a finite-dimensional space `A` by `evalTensor3`. -/
theorem eq_of_forall_evalTensor3_eq [FiniteDimensional k A] {t₁ t₂ : A ⊗[k] A ⊗[k] A}
    (h : ∀ a b c : Module.Dual k A, evalTensor3 a b c t₁ = evalTensor3 a b c t₂) : t₁ = t₂ := by
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff k (t₁ - t₂)).mp
  intro φ
  obtain ⟨u, rfl⟩ : ∃ u, TensorProduct.dualDistrib k (A ⊗[k] A) A u = φ := by
    refine ⟨(TensorProduct.dualDistribEquiv k (A ⊗[k] A) A).symm φ, ?_⟩
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    exact (TensorProduct.dualDistribEquiv k (A ⊗[k] A) A).apply_symm_apply φ
  induction u using TensorProduct.inductionOn with
  | tmul ψ c =>
    obtain ⟨v, rfl⟩ : ∃ v, TensorProduct.dualDistrib k A A v = ψ := by
      refine ⟨(TensorProduct.dualDistribEquiv k A A).symm ψ, ?_⟩
      rw [← TensorProduct.toLinearMap_dualDistribEquiv]
      exact (TensorProduct.dualDistribEquiv k A A).apply_symm_apply ψ
    induction v using TensorProduct.inductionOn with
    | tmul a b => rw [map_sub]; exact sub_eq_zero.mpr (h a b c)
    | add v₁ v₂ ih₁ ih₂ => simp [add_tmul, map_add, LinearMap.add_apply, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Coadjoint operator map `f* : A* →ₗ[k] Module.End k A` on a finite-dimensional space `A`,
characterized by `⟨b, f*(a) x⟩ = -⟨f(a) b, x⟩` via `Module.evalEquiv k A`. -/
noncomputable def coadjDualEnd [FiniteDimensional k A]
    (f : Module.Dual k A →ₗ[k] Module.End k (Module.Dual k A)) :
    Module.Dual k A →ₗ[k] Module.End k A :=
  LinearMap.mk₂ k
    (fun a x ↦ (Module.evalEquiv k A).symm (dualEnd f a (Module.evalEquiv k A x)))
    (fun a₁ a₂ x ↦ by simp [map_add])
    (fun c a x ↦ by simp [map_smul])
    (fun a x₁ x₂ ↦ by simp [map_add])
    (fun c a x ↦ by simp [map_smul])

@[simp] theorem apply_coadjDualEnd [FiniteDimensional k A]
    (f : Module.Dual k A →ₗ[k] Module.End k (Module.Dual k A))
    (a b : Module.Dual k A) (x : A) :
    b (coadjDualEnd f a x) = -(f a b) x := by
  change Module.evalEquiv k A (coadjDualEnd f a x) b = -(f a b) x
  simp [coadjDualEnd]

theorem coadjDualEnd_apply [FiniteDimensional k A]
    (f : Module.Dual k A →ₗ[k] Module.End k (Module.Dual k A))
    (a : Module.Dual k A) (x : A) :
    coadjDualEnd f a x = (Module.evalEquiv k A).symm (dualEnd f a (Module.evalEquiv k A x)) :=
  rfl

theorem evalEquiv_coadjDualEnd [FiniteDimensional k A]
    (f : Module.Dual k A →ₗ[k] Module.End k (Module.Dual k A))
    (a : Module.Dual k A) (x : A) :
    Module.evalEquiv k A (coadjDualEnd f a x) = dualEnd f a (Module.evalEquiv k A x) := by
  simp [coadjDualEnd]

variable (k A) in
/-- Standard antisymmetric nondegenerate bilinear form `ω((x, a), (y, b)) = ⟨x, b⟩ - ⟨a, y⟩` on
`A × A*` (`zls.tex`, lines 1377, 1460, 1630). -/
def stdSymplecticBilin : LinearMap.BilinForm k (A × Module.Dual k A) :=
  LinearMap.mk₂ k (fun p q ↦ q.2 p.1 - p.2 q.1)
    (fun p₁ p₂ q ↦ by simp; ring)
    (fun c p q ↦ by simp; ring)
    (fun p q₁ q₂ ↦ by simp; ring)
    (fun c p q ↦ by simp; ring)

@[simp] theorem stdSymplecticBilin_apply (p q : A × Module.Dual k A) :
    stdSymplecticBilin k A p q = q.2 p.1 - p.2 q.1 := rfl

theorem stdSymplecticBilin_skew (p q : A × Module.Dual k A) :
    stdSymplecticBilin k A p q = -stdSymplecticBilin k A q p := by
  simp

variable (k A) in
theorem stdSymplecticBilin_nondegenerate : (stdSymplecticBilin k A).Nondegenerate := by
  refine ⟨fun ⟨x, a⟩ h ↦ ?_, fun ⟨y, b⟩ h ↦ ?_⟩
  · apply Prod.ext
    · apply (forall_dual_apply_eq_zero_iff k x).mp
      intro b
      simpa using h (0, b)
    · ext y
      simpa using h (y, 0)
  · apply Prod.ext
    · apply (forall_dual_apply_eq_zero_iff k y).mp
      intro a
      simpa using h (0, a)
    · ext x
      simpa using h (x, 0)

theorem eq_of_forall_stdSymplecticBilin_eq {u₁ u₂ : A × Module.Dual k A}
    (h : ∀ w : A × Module.Dual k A,
      stdSymplecticBilin k A u₁ w = stdSymplecticBilin k A u₂ w) : u₁ = u₂ :=
  sub_eq_zero.mp ((stdSymplecticBilin_nondegenerate k A).1 _ fun w ↦ by
    rw [map_sub, LinearMap.sub_apply, h w, sub_self])

end TensorDuality

/-! ### 2. Zinbiel Coalgebras, Zinbiel Bialgebras, and Theorem `\label{Zba}` -/

section ZinbielBialgebras

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Definition 4.1(1) (`zls.tex`, lines 1341–1344, Eq. `\label{zca eq1.1}`): `(A, Δ)` is a Zinbiel
coalgebra if `(Δ ⊗ I) Δ + (τ ⊗ I)(Δ ⊗ I) Δ = (I ⊗ Δ) Δ`. -/
def IsZinbielCoalgebra (Δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  ∀ x : A,
    TensorProduct.map Δ LinearMap.id (Δ x) +
        tensorSwap12 k A (TensorProduct.map Δ LinearMap.id (Δ x)) =
      assocLeft k A (TensorProduct.map LinearMap.id Δ (Δ x))

/-- On a finite-dimensional space `A`, `(A, Δ)` is a Zinbiel coalgebra if and only if `dualComul Δ`
satisfies the Zinbiel identity `a * (b * c) = (b * a) * c + (a * b) * c` on `A*`. -/
theorem isZinbielCoalgebra_iff_dual [FiniteDimensional k A] (Δ : A →ₗ[k] A ⊗[k] A) :
    IsZinbielCoalgebra Δ ↔
      ∀ a b c : Module.Dual k A,
        dualComul Δ a (dualComul Δ b c) =
          dualComul Δ (dualComul Δ b a) c + dualComul Δ (dualComul Δ a b) c := by
  constructor
  · intro h a b c
    ext x
    have hx := congrArg (evalTensor3 a b c) (h x)
    simp only [map_add, evalTensor3_map_left, evalTensor3_tensorSwap12,
      evalTensor3_map_right] at hx
    change dualComul Δ a (dualComul Δ b c) x =
      dualComul Δ (dualComul Δ b a) c x + dualComul Δ (dualComul Δ a b) c x
    simp only [dualComul_apply]
    linear_combination -hx
  · intro h x
    apply eq_of_forall_evalTensor3_eq
    intro a b c
    have hx := DFunLike.congr_fun (h a b c) x
    simp only [LinearMap.add_apply, dualComul_apply] at hx
    simp only [map_add, evalTensor3_map_left, evalTensor3_tensorSwap12, evalTensor3_map_right,
      hx, add_comm]

/-- Definition 4.1(2) (`zls.tex`, lines 1345–1359, Eqs. `\label{zba eq1.1}`–`\label{zba eq1.2}`,
with `+ τ(I ⊗ R_*(z)) Δ(y)` restored on line 1350): `(A, *, Δ)` is a Zinbiel bialgebra. -/
def IsZinbielBialgebra (Z : ZinbielAlgebra k A) (Δ : A →ₗ[k] A ⊗[k] A) : Prop :=
  IsZinbielCoalgebra Δ ∧
  (∀ y z : A,
    Δ (zinbielMul Z y z) + tensorSwap k A (Δ (zinbielMul Z y z)) =
      TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) y) (Δ z) +
        tensorSwap k A (TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id (Δ z)) +
        tensorSwap k A (TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) z) (Δ y))) ∧
  (∀ y z : A,
    Δ (zinbielMul Z y z) + tensorSwap k A (Δ (zinbielMul Z y z)) =
      TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) z) (Δ y) +
        TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id (Δ z) +
        tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) y) (Δ z))) ∧
  (∀ x y : A,
    Δ (Z.totalMul x y) =
      TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id (Δ y) +
        TensorProduct.map LinearMap.id (leftMulLin Z.totalMul y) (Δ x))

/-- Quadratic Zinbiel algebra (`zls.tex`, lines 1362–1366, Eq. `\label{ef1}`): `ω` is
nondegenerate, antisymmetric, and satisfies `ω(x * y, z) = ω(y, x ★ z)`. -/
def IsQuadraticZinbiel (Z : ZinbielAlgebra k A) (ω : LinearMap.BilinForm k A) : Prop :=
  ω.Nondegenerate ∧ (∀ x y : A, ω x y = -ω y x) ∧
  ∀ x y z : A, ω (zinbielMul Z x y) z = ω y (Z.totalMul x z)

/-- A matched pair of commutative associative algebras `(star₁, star₂, μ₁, μ₂)`
(`zls.tex`, lines 1379–1380 and 1564–1565). -/
def IsCommAssocMatchedPair {B : Type*} [AddCommGroup B] [Module k B]
    (star₁ : A →ₗ[k] A →ₗ[k] A) (star₂ : B →ₗ[k] B →ₗ[k] B)
    (μ₁ : A →ₗ[k] Module.End k B) (μ₂ : B →ₗ[k] Module.End k A) : Prop :=
  (∀ x y : A, μ₁ (star₁ x y) = μ₁ x * μ₁ y) ∧
  (∀ a b : B, μ₂ (star₂ a b) = μ₂ a * μ₂ b) ∧
  (∀ (x y : A) (a : B), μ₂ a (star₁ x y) = star₁ (μ₂ a x) y + μ₂ (μ₁ x a) y) ∧
  (∀ (x : A) (a b : B), μ₁ x (star₂ a b) = star₂ (μ₁ x a) b + μ₁ (μ₂ a x) b)

/-- Unified commutative associative product `(x, a) ★ (y, b)` (`\label{eq:141}`) on `A × B`. -/
def commAssocDoubleMul {B : Type*} [AddCommGroup B] [Module k B]
    (star₁ : A →ₗ[k] A →ₗ[k] A) (star₂ : B →ₗ[k] B →ₗ[k] B)
    (μ₁ : A →ₗ[k] Module.End k B) (μ₂ : B →ₗ[k] Module.End k A) :
    (A × B) →ₗ[k] (A × B) →ₗ[k] (A × B) :=
  LinearMap.mk₂ k
    (fun p q ↦
      (star₁ p.1 q.1 + μ₂ p.2 q.1 + μ₂ q.2 p.1,
       star₂ p.2 q.2 + μ₁ p.1 q.2 + μ₁ q.1 p.2))
    (fun p₁ p₂ q ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])
    (fun p q₁ q₂ ↦ by ext <;> simp <;> abel)
    (fun c p q ↦ by ext <;> simp [smul_add])

@[simp] theorem commAssocDoubleMul_apply {B : Type*} [AddCommGroup B] [Module k B]
    (star₁ : A →ₗ[k] A →ₗ[k] A) (star₂ : B →ₗ[k] B →ₗ[k] B)
    (μ₁ : A →ₗ[k] Module.End k B) (μ₂ : B →ₗ[k] Module.End k A) (p q : A × B) :
    commAssocDoubleMul star₁ star₂ μ₁ μ₂ p q =
      (star₁ p.1 q.1 + μ₂ p.2 q.1 + μ₂ q.2 p.1,
       star₂ p.2 q.2 + μ₁ p.1 q.2 + μ₁ q.1 p.2) := rfl

theorem isCommAssocMatchedPair_iff_assoc {B : Type*} [AddCommGroup B] [Module k B]
    {star₁ : A →ₗ[k] A →ₗ[k] A} {star₂ : B →ₗ[k] B →ₗ[k] B}
    (hc₁ : ∀ x y : A, star₁ x y = star₁ y x)
    (ha₁ : ∀ x y z : A, star₁ (star₁ x y) z = star₁ x (star₁ y z))
    (hc₂ : ∀ a b : B, star₂ a b = star₂ b a)
    (ha₂ : ∀ a b c : B, star₂ (star₂ a b) c = star₂ a (star₂ b c))
    (μ₁ : A →ₗ[k] Module.End k B) (μ₂ : B →ₗ[k] Module.End k A) :
    IsCommAssocMatchedPair star₁ star₂ μ₁ μ₂ ↔
      ∀ u v w : A × B,
        commAssocDoubleMul star₁ star₂ μ₁ μ₂ (commAssocDoubleMul star₁ star₂ μ₁ μ₂ u v) w =
          commAssocDoubleMul star₁ star₂ μ₁ μ₂ u (commAssocDoubleMul star₁ star₂ μ₁ μ₂ v w) := by
  constructor
  · rintro ⟨r₁, r₂, m₁, m₂⟩ ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    have hr₁ : ∀ p q : A, ∀ d : B, μ₁ p (μ₁ q d) = μ₁ (star₁ p q) d :=
      fun p q d ↦ (DFunLike.congr_fun (r₁ p q) d).symm
    have hr₂ : ∀ d e : B, ∀ p : A, μ₂ d (μ₂ e p) = μ₂ (star₂ d e) p :=
      fun d e p ↦ (DFunLike.congr_fun (r₂ d e) p).symm
    have hm₁' : ∀ (p q : A) (d : B), star₁ p (μ₂ d q) = μ₂ d (star₁ p q) - μ₂ (μ₁ q d) p :=
      fun p q d ↦ by rw [hc₁ p (μ₂ d q), hc₁ p q, m₁ q p d]; abel
    have hm₂' : ∀ (p : A) (d e : B), star₂ d (μ₁ p e) = μ₁ p (star₂ d e) - μ₁ (μ₂ e p) d :=
      fun p d e ↦ by rw [hc₂ d (μ₁ p e), hc₂ d e, m₂ p e d]; abel
    apply Prod.ext
    · simp only [commAssocDoubleMul_apply, map_add, LinearMap.add_apply, ha₁, hr₂, m₁, hm₁']
      rw [hc₂ c b, hc₂ c a]
      abel
    · simp only [commAssocDoubleMul_apply, map_add, LinearMap.add_apply, ha₂, hr₁, m₂, hm₂']
      rw [hc₁ z y, hc₁ z x]
      abel
  · intro hassoc
    refine ⟨fun x y ↦ ?_, fun a b ↦ ?_, fun x y a ↦ ?_, fun x a b ↦ ?_⟩
    · ext a
      have e' := congrArg Prod.snd (hassoc (x, 0) (y, 0) (0, a))
      simp only [commAssocDoubleMul_apply, map_zero, LinearMap.zero_apply, add_zero,
        zero_add, mul_apply_eq_comp] at e' ⊢
      exact e'
    · ext x
      have e := congrArg Prod.fst (hassoc (0, a) (0, b) (x, 0))
      simp only [commAssocDoubleMul_apply, map_zero, LinearMap.zero_apply, add_zero,
        zero_add, mul_apply_eq_comp] at e ⊢
      exact e
    · have e := congrArg Prod.fst (hassoc (0, a) (x, 0) (y, 0))
      simp only [commAssocDoubleMul_apply, map_zero, LinearMap.zero_apply, add_zero,
        zero_add] at e
      exact e.symm
    · have e := congrArg Prod.snd (hassoc (x, 0) (0, a) (0, b))
      simp only [commAssocDoubleMul_apply, map_zero, LinearMap.zero_apply, add_zero,
        zero_add] at e
      exact e.symm

/-- Theorem `\label{Zba}` (`zls.tex`, lines 1368–1385): For a finite-dimensional Zinbiel algebra
`Z₁` on `A` and comultiplication `Δ : A →ₗ[k] A ⊗[k] A` inducing a Zinbiel algebra `Z₂` on `A*`
(`zinbielMul Z₂ = dualComul Δ`), conditions (1) quadratic Zinbiel double on `A × A*`, (2) matched
pair of `(C(A), C(A*))`, (3) matched pair of Zinbiel algebras `(Z₁, Z₂)`, and (4) Zinbiel bialgebra
`(Z₁, Δ)` are mutually equivalent. -/
theorem zinbielBialgebra_equiv_quadratic_matched [FiniteDimensional k A]
    (Z₁ : ZinbielAlgebra k A) (Δ : A →ₗ[k] A ⊗[k] A)
    (Z₂ : ZinbielAlgebra k (Module.Dual k A)) (hZ₂ : zinbielMul Z₂ = dualComul Δ) :
    let μ₁ := -dualEnd (leftMulLin (zinbielMul Z₁))
    let μ₂ := -coadjDualEnd (leftMulLin (zinbielMul Z₂))
    let l₁ := -dualEnd (leftMulLin Z₁.totalMul)
    let r₁ := dualEnd (rightMulLin (zinbielMul Z₁))
    let l₂ := -coadjDualEnd (leftMulLin Z₂.totalMul)
    let r₂ := coadjDualEnd (rightMulLin (zinbielMul Z₂))
    ((∃ Z_D : ZinbielAlgebra k (A × Module.Dual k A),
        IsQuadraticZinbiel Z_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, zinbielMul Z_D (x, 0) (y, 0) = (zinbielMul Z₁ x y, 0)) ∧
        (∀ a b : Module.Dual k A, zinbielMul Z_D (0, a) (0, b) = (0, zinbielMul Z₂ a b))) ↔
      IsZinbielMatchedPair Z₁ Z₂ l₁ r₁ l₂ r₂) ∧
    (IsZinbielMatchedPair Z₁ Z₂ l₁ r₁ l₂ r₂ ↔
      IsCommAssocMatchedPair Z₁.totalMul Z₂.totalMul μ₁ μ₂) ∧
    (IsCommAssocMatchedPair Z₁.totalMul Z₂.totalMul μ₁ μ₂ ↔ IsZinbielBialgebra Z₁ Δ) := by
  intro μ₁ μ₂ l₁ r₁ l₂ r₂
  have hcoal : IsZinbielCoalgebra Δ := (isZinbielCoalgebra_iff_dual Δ).mpr fun a b c ↦ by
    rw [← hZ₂]; exact zinbiel_mul_assoc_law Z₂ a b c
  have hl₁_add : l₁ + r₁ = μ₁ := by
    ext x a y
    simp [l₁, r₁, μ₁]
  have hl₂_add : l₂ + r₂ = μ₂ := by
    apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    apply eq_of_forall_dual_apply_eq k
    intro b
    simp only [LinearMap.add_apply, map_add, l₂, r₂, μ₂, LinearMap.neg_apply, map_neg,
      apply_coadjDualEnd, leftMulLin_apply, rightMulLin_apply, neg_neg,
      zinbiel_totalMul_eq_add_flip]
    ring
  have h13 : (∃ Z_D : ZinbielAlgebra k (A × Module.Dual k A),
        IsQuadraticZinbiel Z_D (stdSymplecticBilin k A) ∧
        (∀ x y : A, zinbielMul Z_D (x, 0) (y, 0) = (zinbielMul Z₁ x y, 0)) ∧
        (∀ a b : Module.Dual k A, zinbielMul Z_D (0, a) (0, b) = (0, zinbielMul Z₂ a b))) ↔
      IsZinbielMatchedPair Z₁ Z₂ l₁ r₁ l₂ r₂ := by
    constructor
    · rintro ⟨Z_D, hq, hsub₁, hsub₂⟩
      have hstar_aa : ∀ x y : A, Z_D.totalMul (x, 0) (y, 0) = (Z₁.totalMul x y, 0) :=
        fun x y ↦ by
          rw [zinbiel_totalMul_eq_add_flip, zinbiel_totalMul_eq_add_flip, hsub₁, hsub₁]
          apply Prod.ext <;> simp
      have hstar_bb : ∀ a b : Module.Dual k A,
          Z_D.totalMul (0, a) (0, b) = (0, Z₂.totalMul a b) :=
        fun a b ↦ by
          rw [zinbiel_totalMul_eq_add_flip, zinbiel_totalMul_eq_add_flip, hsub₂, hsub₂]
          apply Prod.ext <;> simp
      have hxa : ∀ (x : A) (a : Module.Dual k A),
          zinbielMul Z_D (x, 0) (0, a) = (r₂ a x, l₁ x a) := fun x a ↦ by
        apply eq_of_forall_stdSymplecticBilin_eq
        rintro ⟨y, b⟩
        have e1 := hq.2.2 (x, 0) (0, a) (y, 0)
        rw [hstar_aa] at e1
        have e2 : stdSymplecticBilin k A (zinbielMul Z_D (x, 0) (0, a)) (0, b) =
            stdSymplecticBilin k A (r₂ a x, l₁ x a) (0, b) := by
          have ec := hq.2.2 (0, a) (x, 0) (0, b)
          rw [hstar_bb, zinbiel_totalMul_eq_add_flip] at ec
          have e := hq.2.2 (0, a) (0, b) (x, 0)
          rw [hsub₂, zinbiel_totalMul_eq_add_flip] at e
          have hr2 : b (r₂ a x) = -(zinbielMul Z₂ b a) x := by simp [r₂]
          simp only [stdSymplecticBilin_apply, map_add, LinearMap.add_apply,
            map_zero, sub_zero, zero_sub] at ec e ⊢
          linear_combination e - ec - hr2
        have e1' : stdSymplecticBilin k A (zinbielMul Z_D (x, 0) (0, a)) (y, 0) =
            stdSymplecticBilin k A (r₂ a x, l₁ x a) (y, 0) := by
          simp only [stdSymplecticBilin_apply, LinearMap.zero_apply, zero_sub, l₁,
            LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply, neg_neg] at e1 ⊢
          exact e1
        have hsplit : ((y, b) : A × Module.Dual k A) = (y, 0) + (0, b) := by
          apply Prod.ext <;> simp
        rw [hsplit, map_add, map_add, e1', e2]
      have hax : ∀ (x : A) (a : Module.Dual k A),
          zinbielMul Z_D (0, a) (x, 0) = (l₂ a x, r₁ x a) := fun x a ↦ by
        apply eq_of_forall_stdSymplecticBilin_eq
        rintro ⟨y, b⟩
        have eb' : stdSymplecticBilin k A (zinbielMul Z_D (0, a) (x, 0)) (0, b) =
            stdSymplecticBilin k A (l₂ a x, r₁ x a) (0, b) := by
          have e_b := hq.2.2 (0, a) (x, 0) (0, b)
          rw [hstar_bb] at e_b
          simp only [stdSymplecticBilin_apply, map_zero, sub_zero, l₂, LinearMap.neg_apply,
            map_neg, apply_coadjDualEnd, leftMulLin_apply, neg_neg] at e_b ⊢
          exact e_b
        have ey' : stdSymplecticBilin k A (zinbielMul Z_D (0, a) (x, 0)) (y, 0) =
            stdSymplecticBilin k A (l₂ a x, r₁ x a) (y, 0) := by
          have e_y := hq.2.2 (x, 0) (y, 0) (0, a)
          rw [hsub₁, zinbiel_totalMul_eq_add_flip, hxa] at e_y
          simp only [map_add, stdSymplecticBilin_apply, LinearMap.zero_apply,
            sub_zero, zero_sub, l₁, r₁, LinearMap.neg_apply, dualEnd_apply, leftMulLin_apply,
            rightMulLin_apply, neg_neg, zinbiel_totalMul_eq_add_flip] at e_y ⊢
          linear_combination e_y
        have hsplit : ((y, b) : A × Module.Dual k A) = (y, 0) + (0, b) := by
          apply Prod.ext <;> simp
        rw [hsplit, map_add, map_add, ey', eb']
      rw [isZinbielMatchedPair_iff_extendingStruct]
      intro u v w
      have hmul_eq : zinbielUnifiedMul Z₁
          { l₁ := l₁, r₁ := r₁, l₂ := l₂, r₂ := r₂, f := 0, mul₂ := zinbielMul Z₂ } =
          zinbielMul Z_D := by
        apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
        have hp : ((x₁, a₁) : A × Module.Dual k A) = (x₁, 0) + (0, a₁) := by
          apply Prod.ext <;> simp
        have hq' : ((x₂, a₂) : A × Module.Dual k A) = (x₂, 0) + (0, a₂) := by
          apply Prod.ext <;> simp
        conv_rhs => rw [hp, hq']
        simp only [map_add, LinearMap.add_apply, hsub₁, hsub₂, hxa, hax]
        apply Prod.ext <;> simp; abel
      rw [hmul_eq]
      exact zinbiel_mul_assoc_law Z_D u v w
    · intro hmp
      let hExt := (isZinbielMatchedPair_iff_extendingStruct Z₁ Z₂ l₁ r₁ l₂ r₂).mp hmp
      refine ⟨hExt.zinbielAlgebra, ⟨stdSymplecticBilin_nondegenerate k A,
        stdSymplecticBilin_skew, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩,
        fun x y ↦ ?_, fun a b ↦ ?_⟩
      · rw [zinbiel_totalMul_eq_add_flip, hExt.zinbielMul_zinbielAlgebra]
        simp [l₁, r₁, l₂, r₂]; ring
      · rw [hExt.zinbielMul_zinbielAlgebra]; apply Prod.ext <;> simp
      · rw [hExt.zinbielMul_zinbielAlgebra]; apply Prod.ext <;> simp
  have h24 : IsCommAssocMatchedPair Z₁.totalMul Z₂.totalMul μ₁ μ₂ ↔ IsZinbielBialgebra Z₁ Δ := by
    have hrep₁ : ∀ x y : A, μ₁ (Z₁.totalMul x y) = μ₁ x * μ₁ y := fun x y ↦ by
      ext a z
      simp only [μ₁, LinearMap.neg_apply, mul_apply_eq_comp, dualEnd_apply, leftMulLin_apply,
        neg_neg, zinbiel_totalMul_eq_add_flip, map_add, LinearMap.add_apply]
      rw [zinbiel_mul_assoc_law Z₁ y x z, map_add]
    have hrep₂ : ∀ a b : Module.Dual k A, μ₂ (Z₂.totalMul a b) = μ₂ a * μ₂ b := fun a b ↦ by
      apply LinearMap.ext; intro x
      apply eq_of_forall_dual_apply_eq k; intro c
      simp only [μ₂, LinearMap.neg_apply, mul_apply_eq_comp, map_neg, apply_coadjDualEnd,
        leftMulLin_apply, neg_neg, zinbiel_totalMul_eq_add_flip, map_add, LinearMap.add_apply]
      rw [zinbiel_mul_assoc_law Z₂ b a, LinearMap.add_apply]
    have hμ₁_eq : ∀ x (c : Module.Dual k A),
        μ₁ x c = (leftMulLin (zinbielMul Z₁) x).dualMap c := fun x c ↦ by
      ext w; simp [μ₁]
    have hμ₂_eval : ∀ (c d : Module.Dual k A) w,
        d (μ₂ c w) = evalTensor2 c d (Δ w) := fun c d w ↦ by
      simp only [μ₂, hZ₂, LinearMap.neg_apply, map_neg, apply_coadjDualEnd,
        leftMulLin_apply, dualComul_apply, neg_neg]
    constructor
    · rintro ⟨_, _, m₁, m₂⟩
      have heq12 : ∀ y z : A,
          Δ (zinbielMul Z₁ y z) + tensorSwap k A (Δ (zinbielMul Z₁ y z)) =
            TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z₁) z) (Δ y) +
              TensorProduct.map (leftMulLin (zinbielMul Z₁) y) LinearMap.id (Δ z) +
              tensorSwap k A
                (TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z₁) y) (Δ z)) := by
        intro y z
        apply eq_of_forall_evalTensor2_eq
        intro a b
        have e := DFunLike.congr_fun (m₂ y a b) z
        rw [hμ₁_eq y (Z₂.totalMul a b), hμ₁_eq y a, hμ₁_eq (μ₂ a y) b] at e
        simp only [zinbiel_totalMul_eq_add_flip, LinearMap.add_apply, dualMap_apply,
          leftMulLin_apply, hZ₂, dualComul_apply] at e
        have hd1 : b (zinbielMul Z₁ (μ₂ a y) z) =
            evalTensor2 a ((rightMulLin (zinbielMul Z₁) z).dualMap b) (Δ y) :=
          hμ₂_eval a ((rightMulLin (zinbielMul Z₁) z).dualMap b) y
        simp only [map_add, evalTensor2_tensorSwap, evalTensor2_map, LinearMap.dualMap_id,
          LinearMap.id_apply]
        linear_combination e + hd1
      refine ⟨hcoal, fun y z ↦ ?_, heq12, fun x y ↦ ?_⟩
      · have h := congrArg (tensorSwap k A) (heq12 y z)
        simp only [map_add, tensorSwap_tensorSwap] at h
        rw [add_comm (tensorSwap k A (Δ _))] at h
        rw [h]; abel
      · apply eq_of_forall_evalTensor2_eq
        intro a b
        have e := congrArg b (m₁ x y a)
        rw [map_add, Z₁.totalMul_comm (μ₂ a x) y, hμ₂_eval a b (Z₁.totalMul x y),
          hμ₂_eval (μ₁ x a) b y, hμ₁_eq x a] at e
        have hd1 : b (Z₁.totalMul y (μ₂ a x)) =
            evalTensor2 a ((leftMulLin Z₁.totalMul y).dualMap b) (Δ x) :=
          hμ₂_eval a ((leftMulLin Z₁.totalMul y).dualMap b) x
        simp only [map_add, evalTensor2_map, LinearMap.dualMap_id, LinearMap.id_apply]
        linear_combination e + hd1
    · rintro ⟨_, _, heq12, heq2⟩
      refine ⟨hrep₁, hrep₂, fun x y a ↦ ?_, fun y a b ↦ ?_⟩
      · apply eq_of_forall_dual_apply_eq k; intro b
        have e := congrArg (evalTensor2 a b) (heq2 x y)
        simp only [map_add, evalTensor2_map, LinearMap.dualMap_id, LinearMap.id_apply] at e
        rw [map_add, Z₁.totalMul_comm (μ₂ a x) y, hμ₂_eval a b (Z₁.totalMul x y),
          hμ₂_eval (μ₁ x a) b y, hμ₁_eq x a]
        have hd1 : b (Z₁.totalMul y (μ₂ a x)) =
            evalTensor2 a ((leftMulLin Z₁.totalMul y).dualMap b) (Δ x) :=
          hμ₂_eval a ((leftMulLin Z₁.totalMul y).dualMap b) x
        linear_combination e - hd1
      · ext z
        have e := congrArg (evalTensor2 a b) (heq12 y z)
        simp only [map_add, evalTensor2_tensorSwap, evalTensor2_map, LinearMap.dualMap_id,
          LinearMap.id_apply] at e
        rw [LinearMap.add_apply, hμ₁_eq y (Z₂.totalMul a b), hμ₁_eq y a, hμ₁_eq (μ₂ a y) b]
        simp only [zinbiel_totalMul_eq_add_flip, LinearMap.add_apply, dualMap_apply,
          leftMulLin_apply, hZ₂, dualComul_apply]
        have hd1 : b (zinbielMul Z₁ (μ₂ a y) z) =
            evalTensor2 a ((rightMulLin (zinbielMul Z₁) z).dualMap b) (Δ y) :=
          hμ₂_eval a ((rightMulLin (zinbielMul Z₁) z).dualMap b) y
        linear_combination e - hd1
  have h32 : IsZinbielMatchedPair Z₁ Z₂ l₁ r₁ l₂ r₂ ↔
      IsCommAssocMatchedPair Z₁.totalMul Z₂.totalMul μ₁ μ₂ := by
    constructor
    · intro hmp
      let Z_D := ((isZinbielMatchedPair_iff_extendingStruct Z₁ Z₂ l₁ r₁ l₂ r₂).mp
        hmp).zinbielAlgebra
      have htot_eq : Z_D.totalMul = commAssocDoubleMul Z₁.totalMul Z₂.totalMul μ₁ μ₂ := by
        apply LinearMap.ext; rintro ⟨x₁, a₁⟩; apply LinearMap.ext; rintro ⟨x₂, a₂⟩
        have hm := ((isZinbielMatchedPair_iff_extendingStruct Z₁ Z₂ l₁ r₁ l₂ r₂).mp
          hmp).zinbielMul_zinbielAlgebra
        rw [zinbiel_totalMul_eq_add_flip, hm]
        rw [← hl₁_add, ← hl₂_add]
        apply Prod.ext <;> simp <;> abel
      rw [isCommAssocMatchedPair_iff_assoc Z₁.totalMul_comm Z₁.totalMul_assoc
        Z₂.totalMul_comm Z₂.totalMul_assoc, ← htot_eq]
      exact Z_D.totalMul_assoc
    · intro hca
      have h_assoc := (isCommAssocMatchedPair_iff_assoc Z₁.totalMul_comm Z₁.totalMul_assoc
        Z₂.totalMul_comm Z₂.totalMul_assoc μ₁ μ₂).mp hca
      let star_D := commAssocDoubleMul Z₁.totalMul Z₂.totalMul μ₁ μ₂
      have h_comm : ∀ u v, star_D u v = star_D v u := fun u v ↦ by
        apply Prod.ext <;> simp [star_D, Z₁.totalMul_comm u.1 v.1, Z₂.totalMul_comm u.2 v.2] <;>
          abel
      have hconnes : IsConnesCocycle star_D (stdSymplecticBilin k A) := by
        refine ⟨stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
          fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
        simp [star_D, μ₁, μ₂]; ring
      obtain ⟨Z_D, ⟨hcompat, htot⟩, -⟩ := existsUnique_zinbielOfConnesCocycle h_comm h_assoc hconnes
      refine h13.mp ⟨Z_D, ⟨stdSymplecticBilin_nondegenerate k A, stdSymplecticBilin_skew,
        fun u v w ↦ by rw [htot]; exact hcompat u v w⟩, fun x y ↦ ?_, fun a b ↦ ?_⟩
      · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
        rw [hcompat]
        simp [star_D, μ₁, μ₂]
      · apply eq_of_forall_stdSymplecticBilin_eq; rintro ⟨z, c⟩
        rw [hcompat]
        simp [star_D, μ₁, μ₂]
  exact ⟨h13, h32, h24⟩

/-! ### 3. The `D`-Equation and Coboundary Zinbiel Bialgebras (Theorem 4.3) -/

/-- Four-linear kernel lifting to the bilinear form associated with `D(r)`. -/
def zinbielDQuadMap (Z : ZinbielAlgebra k A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun a₁ b₁ ↦ LinearMap.mk₂ k
      (fun a₂ b₂ ↦
        a₂ ⊗ₜ[k] zinbielMul Z a₁ b₂ ⊗ₜ[k] b₁ +
          a₂ ⊗ₜ[k] a₁ ⊗ₜ[k] zinbielMul Z b₁ b₂ -
          Z.totalMul a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂)
      (fun _ _ _ ↦ by simp [add_tmul]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add])
      (fun _ _ _ ↦ by simp [add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add]))
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])

/-- Four-linear kernel lifting to the bilinear form associated with `D₁(r)`. -/
def zinbielD1QuadMap (Z : ZinbielAlgebra k A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun a₁ b₁ ↦ LinearMap.mk₂ k
      (fun a₂ b₂ ↦
        zinbielMul Z a₁ a₂ ⊗ₜ[k] b₂ ⊗ₜ[k] b₁ +
          a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] zinbielMul Z b₁ b₂ -
          a₂ ⊗ₜ[k] Z.totalMul a₁ b₂ ⊗ₜ[k] b₁)
      (fun _ _ _ ↦ by simp [add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add])
      (fun _ _ _ ↦ by simp [add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add]))
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul, smul_sub,
        smul_add])

/-- Four-linear kernel lifting to the bilinear form associated with `D₂(r)`. -/
def zinbielD2QuadMap (Z : ZinbielAlgebra k A) :
    A →ₗ[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
  LinearMap.mk₂ k
    (fun a₁ b₁ ↦ LinearMap.mk₂ k
      (fun a₂ b₂ ↦
        a₁ ⊗ₜ[k] zinbielMul Z b₁ a₂ ⊗ₜ[k] b₂ +
          zinbielMul Z a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂ -
          a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] Z.totalMul b₁ b₂)
      (fun _ _ _ ↦ by simp [add_tmul, tmul_add]; abel)
      (fun _ _ _ ↦ by
        simp only [map_smul, tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add])
      (fun _ _ _ ↦ by simp [tmul_add]; abel)
      (fun _ _ _ ↦ by simp only [map_smul, tmul_smul, smul_sub, smul_add]))
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
        smul_sub, smul_add])
    (fun _ _ _ ↦ by ext p q; simp [add_tmul, tmul_add]; abel)
    (fun _ _ _ ↦ by
      ext p q
      simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, tmul_smul,
        ← TensorProduct.smul_tmul', smul_sub, smul_add])

@[simp] theorem zinbielDQuadMap_apply (Z : ZinbielAlgebra k A) (a₁ b₁ a₂ b₂ : A) :
    zinbielDQuadMap Z a₁ b₁ a₂ b₂ =
      a₂ ⊗ₜ[k] zinbielMul Z a₁ b₂ ⊗ₜ[k] b₁ +
        a₂ ⊗ₜ[k] a₁ ⊗ₜ[k] zinbielMul Z b₁ b₂ -
        Z.totalMul a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂ := rfl

@[simp] theorem zinbielD1QuadMap_apply (Z : ZinbielAlgebra k A) (a₁ b₁ a₂ b₂ : A) :
    zinbielD1QuadMap Z a₁ b₁ a₂ b₂ =
      zinbielMul Z a₁ a₂ ⊗ₜ[k] b₂ ⊗ₜ[k] b₁ +
        a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] zinbielMul Z b₁ b₂ -
        a₂ ⊗ₜ[k] Z.totalMul a₁ b₂ ⊗ₜ[k] b₁ := rfl

@[simp] theorem zinbielD2QuadMap_apply (Z : ZinbielAlgebra k A) (a₁ b₁ a₂ b₂ : A) :
    zinbielD2QuadMap Z a₁ b₁ a₂ b₂ =
      a₁ ⊗ₜ[k] zinbielMul Z b₁ a₂ ⊗ₜ[k] b₂ +
        zinbielMul Z a₁ a₂ ⊗ₜ[k] b₁ ⊗ₜ[k] b₂ -
        a₁ ⊗ₜ[k] a₂ ⊗ₜ[k] Z.totalMul b₁ b₂ := rfl

/-- `D(r) = r₂₃ * r₁₂ + r₂₃ * r₁₃ - r₁₂ ★ r₁₃` (`zls.tex`, line 1403). -/
def zinbielDTensor (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) : A ⊗[k] A ⊗[k] A :=
  liftTensorPair (zinbielDQuadMap Z) r r

theorem zinbielDTensor_def (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) :
    zinbielDTensor Z r = liftTensorPair (zinbielDQuadMap Z) r r := rfl

/-- `D₁(r) = r₁₃ * r₁₂ + r₁₃ * r₂₃ - r₂₃ ★ r₁₂` (`zls.tex`, line 1404). -/
def zinbielD1Tensor (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) : A ⊗[k] A ⊗[k] A :=
  liftTensorPair (zinbielD1QuadMap Z) r r

theorem zinbielD1Tensor_def (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) :
    zinbielD1Tensor Z r = liftTensorPair (zinbielD1QuadMap Z) r r := rfl

/-- `D₂(r) = r₁₂ * r₂₃ + r₁₂ * r₁₃ - r₁₃ ★ r₂₃` (`zls.tex`, line 1406). -/
def zinbielD2Tensor (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) : A ⊗[k] A ⊗[k] A :=
  liftTensorPair (zinbielD2QuadMap Z) r r

theorem zinbielD2Tensor_def (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) :
    zinbielD2Tensor Z r = liftTensorPair (zinbielD2QuadMap Z) r r := rfl

theorem zinbiel_d1_eq_swap23_d2_of_symm (Z : ZinbielAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) :
    zinbielD1Tensor Z r = tensorSwap23 k A (zinbielD2Tensor Z r) := by
  let B₁ := liftTensorPair (zinbielD1QuadMap Z)
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k (fun r₁ r₂ ↦ tensorSwap23 k A (liftTensorPair (zinbielD2QuadMap Z) r₁ r₂))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change B₁ r r = B₂ r r
  refine eq_of_sym_quad_on_diag B₁ B₂ (fun v ↦ ?_) (fun u v ↦ ?_) hr
  · simp [B₁, B₂, zinbielD1QuadMap, zinbielD2QuadMap]; abel
  · simp only [B₁, B₂, LinearMap.mk₂_apply, liftTensorPair_tmul, zinbielD1QuadMap,
      zinbielD2QuadMap, map_sub, map_add, tensorSwap23_tmul, Z.totalMul_comm v u]
    abel

theorem zinbiel_d_eq_swap12_d1_of_symm (Z : ZinbielAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) :
    zinbielDTensor Z r = tensorSwap12 k A (zinbielD1Tensor Z r) := by
  let B₁ := liftTensorPair (zinbielDQuadMap Z)
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k (fun r₁ r₂ ↦ tensorSwap12 k A (liftTensorPair (zinbielD1QuadMap Z) r₁ r₂))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change B₁ r r = B₂ r r
  refine eq_of_sym_quad_on_diag B₁ B₂ (fun v ↦ ?_) (fun u v ↦ ?_) hr
  · simp [B₁, B₂, zinbielDQuadMap, zinbielD1QuadMap]
  · simp only [B₁, B₂, LinearMap.mk₂_apply, liftTensorPair_tmul, zinbielDQuadMap,
      zinbielD1QuadMap, map_sub, map_add, tensorSwap12_tmul, Z.totalMul_comm v u]
    abel

/-- Equivalence `(i) D₁(r) = 0 ↔ (ii) D₂(r) = 0 ↔ (iii) D(r) = 0` for symmetric `r`
(`zls.tex`, lines 1408–1416). -/
theorem zinbiel_dEq_equiv_of_symm (Z : ZinbielAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) :
    (zinbielD1Tensor Z r = 0 ↔ zinbielD2Tensor Z r = 0) ∧
      (zinbielD2Tensor Z r = 0 ↔ zinbielDTensor Z r = 0) := by
  have h12 := zinbiel_d1_eq_swap23_d2_of_symm Z hr
  have h01 := zinbiel_d_eq_swap12_d1_of_symm Z hr
  have hd10 : zinbielD1Tensor Z r = 0 ↔ zinbielD2Tensor Z r = 0 := by
    rw [h12]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
    have h' := congrArg (tensorSwap23 k A) h
    simpa using h'
  have hd20 : zinbielD2Tensor Z r = 0 ↔ zinbielDTensor Z r = 0 := by
    rw [← hd10, h01]
    refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
    have h' := congrArg (tensorSwap12 k A) h
    simpa using h'
  exact ⟨hd10, hd20⟩

/-- Coboundary Zinbiel linear map `Δ(x) = (I ⊗ L_★(x) - L_*(x) ⊗ I) r` (`\label{CB1}`,
`zls.tex`, line 1420). -/
def zinbielCoboundary (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A where
  toFun x :=
    TensorProduct.map LinearMap.id (leftMulLin Z.totalMul x) r -
      TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id r
  map_add' x y := by
    have h1 : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (leftMulLin Z.totalMul (x + y)) =
        TensorProduct.map LinearMap.id (leftMulLin Z.totalMul x) +
          TensorProduct.map LinearMap.id (leftMulLin Z.totalMul y) := by
      apply TensorProduct.ext'; intro a b; simp [tmul_add]
    have h2 : TensorProduct.map (leftMulLin (zinbielMul Z) (x + y)) (LinearMap.id : A →ₗ[k] A) =
        TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id +
          TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id := by
      apply TensorProduct.ext'; intro a b; simp [add_tmul]
    rw [h1, h2]; simp; abel
  map_smul' c x := by
    have h1 : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (leftMulLin Z.totalMul (c • x)) =
        c • TensorProduct.map LinearMap.id (leftMulLin Z.totalMul x) := by
      apply TensorProduct.ext'; intro a b
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, leftMulLin_apply, map_smul,
        LinearMap.smul_apply, tmul_smul]
    have h2 : TensorProduct.map (leftMulLin (zinbielMul Z) (c • x)) (LinearMap.id : A →ₗ[k] A) =
        c • TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id := by
      apply TensorProduct.ext'; intro a b; simp [smul_tmul]
    rw [h1, h2]; simp [smul_sub]

@[simp] theorem zinbielCoboundary_apply (Z : ZinbielAlgebra k A) (r : A ⊗[k] A) (x : A) :
    zinbielCoboundary Z r x =
      TensorProduct.map LinearMap.id (leftMulLin Z.totalMul x) r -
        TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id r := rfl

/-- Key coboundary coassociativity identity for symmetric `r`:
`(I ⊗ Δ) Δ(x) - (Δ ⊗ I) Δ(x) - (τ ⊗ I)(Δ ⊗ I) Δ(x) = (L_*(x) ⊗ I ⊗ I - I ⊗ I ⊗ L_★(x)) D₂(r)`. -/
theorem zinbielCoboundary_coassoc_eq_d2_of_symm (Z : ZinbielAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) (x : A) :
    let Δ := zinbielCoboundary Z r
    assocLeft k A (TensorProduct.map LinearMap.id Δ (Δ x)) -
        TensorProduct.map Δ LinearMap.id (Δ x) -
        tensorSwap12 k A (TensorProduct.map Δ LinearMap.id (Δ x)) =
      TensorProduct.map (TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id)
          LinearMap.id (zinbielD2Tensor Z r) -
        TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id)
          (leftMulLin Z.totalMul x) (zinbielD2Tensor Z r) := by
  let cobr : (A ⊗[k] A) →ₗ[k] A →ₗ[k] (A ⊗[k] A) :=
    LinearMap.mk₂ k (fun s y ↦ zinbielCoboundary Z s y)
      (fun s₁ s₂ y ↦ by simp [zinbielCoboundary_apply]; abel)
      (fun c s y ↦ by simp [zinbielCoboundary_apply, smul_sub])
      (fun s y₁ y₂ ↦ map_add (zinbielCoboundary Z s) y₁ y₂)
      (fun c s y ↦ map_smul (zinbielCoboundary Z s) c y)
  let B₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k
      (fun r₁ r₂ ↦
        assocLeft k A (TensorProduct.map LinearMap.id (cobr r₂) (cobr r₁ x)) -
          TensorProduct.map (cobr r₂) LinearMap.id (cobr r₁ x) -
          tensorSwap12 k A (TensorProduct.map (cobr r₂) LinearMap.id (cobr r₁ x)))
      (fun _ _ _ ↦ by simp [map_add]; abel)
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
        rw [hm₁, hm₂]; simp [map_add]; abel)
      (fun c r₁ s ↦ by
        have hm₁ : TensorProduct.map (LinearMap.id : A →ₗ[k] A) (cobr (c • s)) =
            c • TensorProduct.map LinearMap.id (cobr s) := by
          apply TensorProduct.ext'; intro a b; simp [tmul_smul]
        have hm₂ : TensorProduct.map (cobr (c • s)) (LinearMap.id : A →ₗ[k] A) =
            c • TensorProduct.map (cobr s) LinearMap.id := by
          apply TensorProduct.ext'; intro a b; simp [smul_tmul]
        rw [hm₁, hm₂]; simp [map_smul, smul_sub])
  let actD2 : (A ⊗[k] A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    TensorProduct.map (TensorProduct.map (leftMulLin (zinbielMul Z) x) LinearMap.id) LinearMap.id -
      TensorProduct.map (TensorProduct.map LinearMap.id LinearMap.id) (leftMulLin Z.totalMul x)
  let B₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] (A ⊗[k] A ⊗[k] A) :=
    LinearMap.mk₂ k (fun r₁ r₂ ↦ actD2 (liftTensorPair (zinbielD2QuadMap Z) r₁ r₂))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change B₁ r r = B₂ r r
  refine eq_of_sym_quad_on_diag B₁ B₂ (fun v ↦ ?_) (fun u v ↦ ?_) hr
  · simp only [B₁, B₂, cobr, actD2, LinearMap.mk₂_apply, LinearMap.sub_apply,
      zinbielCoboundary_apply, liftTensorPair_tmul, zinbielD2QuadMap, TensorProduct.map_tmul,
      LinearMap.id_apply, leftMulLin_apply, zinbiel_totalMul_eq_add_flip, zinbiel_mul_assoc_law,
      map_sub, map_add, tmul_add, add_tmul, tmul_sub, sub_tmul,
      assocLeft_tmul, tensorSwap12_tmul]
    abel
  · simp only [B₁, B₂, cobr, actD2, LinearMap.mk₂_apply, LinearMap.sub_apply,
      zinbielCoboundary_apply, liftTensorPair_tmul, zinbielD2QuadMap, TensorProduct.map_tmul,
      LinearMap.id_apply, leftMulLin_apply, zinbiel_totalMul_eq_add_flip, zinbiel_mul_assoc_law,
      map_sub, map_add, tmul_add, add_tmul, tmul_sub, sub_tmul,
      assocLeft_tmul, tensorSwap12_tmul]
    abel

/-- Theorem 4.3 (`zls.tex`, lines 1417–1422): If `r ∈ A ⊗[k] A` is a symmetric solution of the
`D`-equation (`zinbielDTensor Z r = 0`), then `(Z, zinbielCoboundary Z r)` is a Zinbiel
bialgebra. -/
theorem isZinbielBialgebra_of_symm_dEq (Z : ZinbielAlgebra k A) {r : A ⊗[k] A}
    (hr : tensorSwap k A r = r) (hD : zinbielDTensor Z r = 0) :
    IsZinbielBialgebra Z (zinbielCoboundary Z r) := by
  have hD2 : zinbielD2Tensor Z r = 0 := ((zinbiel_dEq_equiv_of_symm Z hr).2).mpr hD
  have hleft_assoc : ∀ p q w : A,
      zinbielMul Z p (zinbielMul Z q w) = zinbielMul Z (Z.totalMul p q) w := fun p q w ↦ by
    rw [zinbiel_mul_assoc_law Z p q w, zinbiel_totalMul_eq_add_flip, map_add, LinearMap.add_apply,
      add_comm]
  have heq12 : ∀ y z : A,
      let Δ := zinbielCoboundary Z r
      Δ (zinbielMul Z y z) + tensorSwap k A (Δ (zinbielMul Z y z)) =
        TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) z) (Δ y) +
          TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id (Δ z) +
          tensorSwap k A (TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) y) (Δ z)) := by
    intro y z
    let L₁ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
      (LinearMap.id + tensorSwap k A).comp
        (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul (zinbielMul Z y z)) -
          TensorProduct.map (leftMulLin (zinbielMul Z) (zinbielMul Z y z)) LinearMap.id)
    let L₂ : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) :=
      (TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) z)).comp
          (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul y) -
            TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id) +
        (TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id).comp
          (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul z) -
            TensorProduct.map (leftMulLin (zinbielMul Z) z) LinearMap.id) +
        (tensorSwap k A).comp
          ((TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) y)).comp
            (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul z) -
              TensorProduct.map (leftMulLin (zinbielMul Z) z) LinearMap.id))
    change L₁ r = L₂ r
    refine eq_of_sym_linear_on_diag L₁ L₂ (fun v ↦ ?_) hr
    simp only [L₁, L₂, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, TensorProduct.map_tmul, leftMulLin_apply,
      rightMulLin_apply, zinbiel_totalMul_eq_add_flip, zinbiel_mul_assoc_law, map_add, map_sub,
      tmul_add, add_tmul, tensorSwap_tmul]
    abel
  refine ⟨fun x ↦ ?_, fun y z ↦ ?_, heq12, fun x y ↦ ?_⟩
  · have hc := zinbielCoboundary_coassoc_eq_d2_of_symm Z hr x
    rw [hD2, map_zero, map_zero, sub_zero] at hc
    exact (sub_eq_zero.mp (by rw [← hc]; abel)).symm
  · have h := congrArg (tensorSwap k A) (heq12 y z)
    simp only [map_add, tensorSwap_tensorSwap] at h
    rw [add_comm (tensorSwap k A (zinbielCoboundary Z r _))] at h
    rw [h]; abel
  · clear hr hD hD2 heq12
    induction r using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [zinbielCoboundary_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        leftMulLin_apply, map_sub]
      rw [hleft_assoc x y a, Z.totalMul_comm x y, Z.totalMul_assoc y x b]
      abel
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [zinbielCoboundary_apply, map_add] at ih₁ ih₂ ⊢
      calc TensorProduct.map LinearMap.id (leftMulLin Z.totalMul (Z.totalMul x y)) r₁ +
            TensorProduct.map LinearMap.id (leftMulLin Z.totalMul (Z.totalMul x y)) r₂ -
            (TensorProduct.map (leftMulLin (zinbielMul Z) (Z.totalMul x y)) LinearMap.id r₁ +
              TensorProduct.map (leftMulLin (zinbielMul Z) (Z.totalMul x y)) LinearMap.id r₂)
          = (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul (Z.totalMul x y)) r₁ -
              TensorProduct.map (leftMulLin (zinbielMul Z) (Z.totalMul x y)) LinearMap.id r₁) +
            (TensorProduct.map LinearMap.id (leftMulLin Z.totalMul (Z.totalMul x y)) r₂ -
              TensorProduct.map (leftMulLin (zinbielMul Z) (Z.totalMul x y)) LinearMap.id r₂) := by
            abel
        _ = _ := by rw [ih₁, ih₂]; simp only [map_sub, map_add]; abel

/-- Explicit 3-dimensional counterexample over `ℚ` to the literal first line of Eq.
`\label{zba eq1.1}` (`zls.tex`, line 1350): `Z` on `Fin 3 → ℚ` (`e₀ * e₀ = e₁`, `e₀ * e₁ = 2 e₂`,
`e₁ * e₀ = e₂`) with symmetric `D`-equation solution `r = e₀ ⊗ e₂ + e₂ ⊗ e₀ + (1/2) e₁ ⊗ e₁` gives
a genuine Zinbiel bialgebra `(Z, Δ)` whose coproduct violates `(I + τ) Δ(y * z) =
(I ⊗ L_*(y)) Δ(z) + τ(L_*(y) ⊗ I) Δ(z)` at `y = z = e₀`. -/
theorem counterexample_literal_zba_eq11 :
    ∃ (Z : ZinbielAlgebra ℚ (Fin 3 → ℚ)) (Δ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)),
      IsZinbielBialgebra Z Δ ∧
      ¬ (∀ y z : Fin 3 → ℚ,
        Δ (zinbielMul Z y z) + tensorSwap ℚ (Fin 3 → ℚ) (Δ (zinbielMul Z y z)) =
          TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) y) (Δ z) +
            tensorSwap ℚ (Fin 3 → ℚ)
              (TensorProduct.map (leftMulLin (zinbielMul Z) y) LinearMap.id (Δ z))) := by
  let zMul : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    LinearMap.mk₂ ℚ
      (fun u v ↦ ![0, u 0 * v 0, 2 * (u 0 * v 1) + u 1 * v 0])
      (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c u v ↦ by ext i; fin_cases i <;> simp <;> ring)
  let Z : ZinbielAlgebra ℚ (Fin 3 → ℚ) :=
    zinbielAlgebraOfMul zMul fun u v w ↦ by ext i; fin_cases i <;> simp [zMul]; ring
  let e₀ : Fin 3 → ℚ := ![1, 0, 0]
  let e₁ : Fin 3 → ℚ := ![0, 1, 0]
  let e₂ : Fin 3 → ℚ := ![0, 0, 1]
  let r : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
    e₀ ⊗ₜ[ℚ] e₂ + e₂ ⊗ₜ[ℚ] e₀ + (1 / 2 : ℚ) • (e₁ ⊗ₜ[ℚ] e₁)
  have hr : tensorSwap ℚ (Fin 3 → ℚ) r = r := by
    simp only [r, map_add, map_smul, tensorSwap_tmul]
    abel
  have hz00 : zinbielMul Z e₀ e₀ = e₁ := by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₀, e₁]
  have hz01 : zinbielMul Z e₀ e₁ = (2 : ℚ) • e₂ := by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₀, e₁, e₂]
  have hz10 : zinbielMul Z e₁ e₀ = e₂ := by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₀, e₁, e₂]
  have hz11 : zinbielMul Z e₁ e₁ = 0 := by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₁]
  have hz2_l : ∀ v, zinbielMul Z e₂ v = 0 := fun v ↦ by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₂]
  have hz2_r : ∀ v, zinbielMul Z v e₂ = 0 := fun v ↦ by
    rw [zinbielMul_zinbielAlgebraOfMul]; ext i; fin_cases i <;> simp [zMul, e₂]
  have hs00 : Z.totalMul e₀ e₀ = (2 : ℚ) • e₁ := by
    rw [zinbiel_totalMul_eq_add_flip, hz00, two_smul]
  have hs01 : Z.totalMul e₀ e₁ = (3 : ℚ) • e₂ := by
    rw [zinbiel_totalMul_eq_add_flip, hz01, hz10]; ext i; fin_cases i <;> simp [e₂]; norm_num
  have hs10 : Z.totalMul e₁ e₀ = (3 : ℚ) • e₂ := by rw [Z.totalMul_comm, hs01]
  have hs11 : Z.totalMul e₁ e₁ = 0 := by rw [zinbiel_totalMul_eq_add_flip, hz11, add_zero]
  have hs2_l : ∀ v, Z.totalMul e₂ v = 0 := fun v ↦ by
    rw [zinbiel_totalMul_eq_add_flip, hz2_l, hz2_r, add_zero]
  have hs2_r : ∀ v, Z.totalMul v e₂ = 0 := fun v ↦ by
    rw [zinbiel_totalMul_eq_add_flip, hz2_r, hz2_l, add_zero]
  have hD2 : zinbielD2Tensor Z r = 0 := by
    apply eq_of_forall_evalTensor3_eq
    intro a b c
    simp only [zinbielD2Tensor, r, map_add, map_sub, map_smul, map_zero,
      LinearMap.add_apply, LinearMap.smul_apply, liftTensorPair_tmul, zinbielD2QuadMap,
      LinearMap.mk₂_apply, hz00, hz01, hz10, hz11, hz2_l, hz2_r, hs00, hs01, hs10, hs11, hs2_l,
      hs2_r, zero_tmul, tmul_zero, smul_tmul, tmul_smul, evalTensor3_tmul, smul_eq_mul]
    ring
  have hD : zinbielDTensor Z r = 0 := ((zinbiel_dEq_equiv_of_symm Z hr).2).mp hD2
  have hbi := isZinbielBialgebra_of_symm_dEq Z hr hD
  refine ⟨Z, zinbielCoboundary Z r, hbi, fun hlit ↦ ?_⟩
  have h1 := hbi.2.1 e₀ e₀
  rw [hlit e₀ e₀] at h1
  have hrem : tensorSwap ℚ (Fin 3 → ℚ)
      (TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) e₀)
        (zinbielCoboundary Z r e₀)) = 0 := by
    calc _ = (TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) e₀)
              (zinbielCoboundary Z r e₀) +
            tensorSwap ℚ (Fin 3 → ℚ)
              (TensorProduct.map (leftMulLin (zinbielMul Z) e₀) LinearMap.id
                (zinbielCoboundary Z r e₀)) +
            tensorSwap ℚ (Fin 3 → ℚ)
              (TensorProduct.map LinearMap.id (rightMulLin (zinbielMul Z) e₀)
                (zinbielCoboundary Z r e₀))) -
          (TensorProduct.map LinearMap.id (leftMulLin (zinbielMul Z) e₀)
              (zinbielCoboundary Z r e₀) +
            tensorSwap ℚ (Fin 3 → ℚ)
              (TensorProduct.map (leftMulLin (zinbielMul Z) e₀) LinearMap.id
                (zinbielCoboundary Z r e₀))) := by abel
      _ = 0 := sub_eq_zero.mpr h1.symm
  let c₂ : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 2
  have heval := congrArg (evalTensor2 c₂ c₂) hrem
  simp only [zinbielCoboundary_apply, r, map_add, map_sub, map_smul, TensorProduct.map_tmul,
    LinearMap.id_apply, leftMulLin_apply, rightMulLin_apply, tensorSwap_tmul, evalTensor2_tmul,
    map_zero, hz00, hz01, hz10, hz2_l, hz2_r, hs00, hs01, hs2_r, zero_tmul, tmul_zero,
    smul_tmul, tmul_smul, c₂, LinearMap.proj_apply, e₀, e₁, e₂] at heval
  norm_num [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero] at heval

end ZinbielBialgebras

end Papers.arxiv_2504_15092
