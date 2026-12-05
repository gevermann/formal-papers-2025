module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2504_03427.HodgeDecomposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Wedge Product and Empirical Alternating Forms

This module formalizes the discrete wedge product, multiplication by $0$-forms, the Leibniz rule
for $0$-form wedges, empirical $(\ell - 1)$-forms, determinant representations, and the empirical
up-Hodge Dirichlet form identity from Section 3 of `arXiv:2504.03427v2`.

## Main declarations

- `discreteWedge`, `discreteWedgeBilin`, `zeroWedge`, `zeroWedge_apply`.
- `wedgeCoboundary`, `empiricalForm`, `coboundary_zeroWedge`, `coboundary_empiricalForm`,
  `wedgeCoboundary_apply`, `discreteInner_empiricalForm_upHodgeLaplacian`,
  `discreteInner_zeroForm_upHodgeLaplacian`, `empiricalForm_nonvacuity_example`.

## Source correspondence

- Section 3 (`\label{section:empiricalForms}`): wedge product `\eqref{eq:def:wedgeProduct}`,
  `zeroWedge_apply`, `\label{lemma:derivative:empirical:l:form}`,
  `\label{lemma:derivative:empirical:l:form:det}`,
  `\label{lemma:representation:Dirichlet:form:empirical:l:form}`,
  and `\eqref{eq:GL:BF}`.
-/

public section

namespace Papers.arxiv_2504_03427

open Finset

private lemma perm_sign_mul_self_real {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]


private lemma sum_perm_apply_zero {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), g (σ 0) = (m.factorial : ℝ) * ∑ a : Fin (m + 1), g a := by
  rw [Fintype.sum_equiv Equiv.Perm.decomposeFin (fun σ ↦ g (σ 0)) (fun p ↦ g p.1)
    (fun σ ↦ by
      have h1 : Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ) = σ :=
        Equiv.Perm.decomposeFin.symm_apply_apply σ
      have h2 := Equiv.Perm.decomposeFin_symm_apply_zero
        (Equiv.Perm.decomposeFin σ).1 (Equiv.Perm.decomposeFin σ).2
      rw [show σ 0 = (Equiv.Perm.decomposeFin σ).1 from
        (calc σ 0 = (Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ)) 0 := by rw [h1]
          _ = (Equiv.Perm.decomposeFin σ).1 := h2)])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]


/-! ### Section 3: Discrete wedge product and empirical `ℓ`-forms -/

/-- Pointwise formula for the discrete wedge product `\omega \wedge \eta`. -/
private noncomputable def discreteWedgeFun {n ℓ m : ℕ}
    (ω : (Fin (ℓ + 1) → Fin n) → ℝ) (η : (Fin (m + 1) → Fin n) → ℝ) :
    (Fin (ℓ + m + 1) → Fin n) → ℝ :=
  fun idx ↦ (((ℓ + m + 1).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (ℓ + m + 1)),
    (Equiv.Perm.sign σ : ℝ) * ω (fun a : Fin (ℓ + 1) ↦ idx (σ (Fin.castLE (by omega) a))) *
      η (fun b : Fin (m + 1) ↦ idx (σ ⟨ℓ + b.1, by omega⟩))

/-- The discrete wedge product of two functions is always an alternating form. -/
private lemma isAlternatingForm_discreteWedgeFun {n ℓ m : ℕ}
    (ω : (Fin (ℓ + 1) → Fin n) → ℝ) (η : (Fin (m + 1) → Fin n) → ℝ) :
    IsAlternatingForm (discreteWedgeFun ω η) := by
  rw [isAlternatingForm_iff]
  intro τ idx; simp only [discreteWedgeFun, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.mulLeft τ) _
    (fun σ ↦ (Equiv.Perm.sign τ : ℝ) * ((((ℓ + m + 1).factorial : ℝ)⁻¹) *
      ((Equiv.Perm.sign σ : ℝ) * ω (fun a ↦ idx (σ (Fin.castLE (by omega) a))) *
        η (fun b ↦ idx (σ ⟨ℓ + b.1, by omega⟩))))) (fun σ ↦ ?_)]
  have hsign : (Equiv.Perm.sign (τ * σ) : ℝ) =
      (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ) := by simp [map_mul]
  simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Function.comp_apply, hsign]
  calc (((ℓ + m + 1).factorial : ℝ)⁻¹) * ((Equiv.Perm.sign σ : ℝ) *
        ω (fun a ↦ idx (τ (σ (Fin.castLE (by omega) a)))) *
        η (fun b ↦ idx (τ (σ ⟨ℓ + b.1, by omega⟩))))
      = (((ℓ + m + 1).factorial : ℝ)⁻¹) * (((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ((Equiv.Perm.sign σ : ℝ) * ω (fun a ↦ idx (τ (σ (Fin.castLE (by omega) a)))) *
            η (fun b ↦ idx (τ (σ ⟨ℓ + b.1, by omega⟩))))) := by
          rw [perm_sign_mul_self_real τ, one_mul]
    _ = (Equiv.Perm.sign τ : ℝ) * ((((ℓ + m + 1).factorial : ℝ)⁻¹) *
          ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign σ : ℝ) *
            ω (fun a ↦ idx (τ (σ (Fin.castLE (by omega) a)))) *
            η (fun b ↦ idx (τ (σ ⟨ℓ + b.1, by omega⟩))))) := by ring

/-- The discrete wedge product `\wedge : L^2_\wedge(V^{\ell+1}) \times L^2_\wedge(V^{m+1}) \to
L^2_\wedge(V^{\ell+m+1})`. -/
noncomputable def discreteWedge {n ℓ m : ℕ} (ω : DiscreteForm n ℓ) (η : DiscreteForm n m) :
    DiscreteForm n (ℓ + m) :=
  ⟨discreteWedgeFun ω.1 η.1,
    (mem_discreteFormSubmodule_iff _).mpr (isAlternatingForm_discreteWedgeFun ω.1 η.1)⟩

@[simp] lemma discreteWedge_apply {n ℓ m : ℕ} (ω : DiscreteForm n ℓ) (η : DiscreteForm n m)
    (idx : Fin (ℓ + m + 1) → Fin n) :
    (discreteWedge ω η).1 idx = (((ℓ + m + 1).factorial : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (ℓ + m + 1)), (Equiv.Perm.sign σ : ℝ) *
        ω.1 (fun a : Fin (ℓ + 1) ↦ idx (σ (Fin.castLE (by omega) a))) *
        η.1 (fun b : Fin (m + 1) ↦ idx (σ ⟨ℓ + b.1, by omega⟩)) := by rfl

/-- Left additivity of `discreteWedge`. -/
theorem discreteWedge_add_left {n ℓ m : ℕ} (ω₁ ω₂ : DiscreteForm n ℓ) (η : DiscreteForm n m) :
    discreteWedge (ω₁ + ω₂) η = discreteWedge ω₁ η + discreteWedge ω₂ η := by
  ext idx
  simp only [discreteWedge_apply, DiscreteForm.coe_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Right additivity of `discreteWedge`. -/
theorem discreteWedge_add_right {n ℓ m : ℕ} (ω : DiscreteForm n ℓ) (η₁ η₂ : DiscreteForm n m) :
    discreteWedge ω (η₁ + η₂) = discreteWedge ω η₁ + discreteWedge ω η₂ := by
  ext idx
  simp only [discreteWedge_apply, DiscreteForm.coe_add, ← mul_add, ← Finset.sum_add_distrib]

/-- Left scalar linearity of `discreteWedge`. -/
theorem discreteWedge_smul_left {n ℓ m : ℕ} (c : ℝ) (ω : DiscreteForm n ℓ) (η : DiscreteForm n m) :
    discreteWedge (c • ω) η = c • discreteWedge ω η := by
  ext idx; simp only [discreteWedge_apply, DiscreteForm.coe_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Right scalar linearity of `discreteWedge`. -/
theorem discreteWedge_smul_right {n ℓ m : ℕ} (c : ℝ) (ω : DiscreteForm n ℓ) (η : DiscreteForm n m) :
    discreteWedge ω (c • η) = c • discreteWedge ω η := by
  ext idx; simp only [discreteWedge_apply, DiscreteForm.coe_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Bundled bilinear map for the discrete wedge product. -/
noncomputable def discreteWedgeBilin {n ℓ m : ℕ} :
    DiscreteForm n ℓ →ₗ[ℝ] DiscreteForm n m →ₗ[ℝ] DiscreteForm n (ℓ + m) :=
  LinearMap.mk₂ ℝ discreteWedge discreteWedge_add_left discreteWedge_smul_left
    discreteWedge_add_right discreteWedge_smul_right

@[simp] lemma discreteWedgeBilin_apply {n ℓ m : ℕ} (ω : DiscreteForm n ℓ) (η : DiscreteForm n m) :
    discreteWedgeBilin ω η = discreteWedge ω η := by rfl

/-- Multiplication of an `ℓ`-form `ω` by a `0`-form `f` via `f ∧ ω`, cast along `0 + ℓ = ℓ`. -/
noncomputable def zeroWedge {n ℓ : ℕ} (f : Fin n → ℝ) (ω : DiscreteForm n ℓ) : DiscreteForm n ℓ :=
  castForm (Nat.zero_add ℓ) (discreteWedge (ofZeroForm f) ω)

private lemma cast_permCongr_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (σ : Equiv.Perm (Fin m₁)) (i : Fin m₁) (j : Fin m₂) (hij : i = (finCongr h).symm j) :
    Fin.cast h (σ i) = Equiv.permCongr (finCongr h) σ j := by
  apply Fin.ext; rw [hij]; simp

private lemma decomposeFin'_eval_term {n ℓ : ℕ} (η : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 2) → Fin n) (σ : Equiv.Perm (Fin (ℓ + 2))) :
    (Equiv.Perm.sign σ : ℝ) * η.1 (fun b : Fin (ℓ + 1) ↦ idx (σ b.succ)) =
      (-1 : ℝ) ^ ((Equiv.Perm.decomposeFin' σ).1 : ℕ) *
        η.1 (idx ∘ (Equiv.Perm.decomposeFin' σ).1.succAbove) := by
  set j := (Equiv.Perm.decomposeFin' σ).1; set τ := (Equiv.Perm.decomposeFin' σ).2
  have hσ : σ = Equiv.Perm.decomposeFin'Symm j τ :=
    (Equiv.Perm.decomposeFin'.symm_apply_apply σ).symm
  have hfun : (fun b : Fin (ℓ + 1) ↦ idx (Equiv.Perm.decomposeFin'Symm j τ b.succ)) =
      (idx ∘ j.succAbove) ∘ τ := by funext b; simp
  conv_lhs => rw [hσ, hfun, discreteForm_apply_comp_perm η τ (idx ∘ j.succAbove)]
  simp only [Equiv.Perm.sign_decomposeFin'Symm, Units.val_mul, Int.cast_mul,
    Units.val_pow_eq_pow_val, Int.cast_pow]
  have hneg : ((((-1 : ℤˣ) : ℤ) : ℝ) : ℝ) = (-1 : ℝ) := by norm_num
  calc ((((-1 : ℤˣ) : ℤ) : ℝ) ^ (j : ℕ) * (Equiv.Perm.sign τ : ℝ)) *
        ((Equiv.Perm.sign τ : ℝ) * η.1 (idx ∘ j.succAbove))
      = ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          (((-1 : ℝ) ^ (j : ℕ)) * η.1 (idx ∘ j.succAbove)) := by rw [hneg]; ring
    _ = (-1 : ℝ) ^ (j : ℕ) * η.1 (idx ∘ j.succAbove) := by rw [perm_sign_mul_self_real τ, one_mul]

/-- Explicit formula for `f ∧ ω` where `f` is a `0`-form and `ω` is an `ℓ`-form:
`(f ∧ ω)(i_0, …, i_ℓ) = ((ℓ + 1)⁻¹ ∑_a f(i_a)) ω(i_0, …, i_ℓ)`. -/
theorem zeroWedge_apply {n ℓ : ℕ} (f : Fin n → ℝ) (ω : DiscreteForm n ℓ)
    (idx : Fin (ℓ + 1) → Fin n) :
    (zeroWedge f ω).1 idx = (((ℓ + 1 : ℝ)⁻¹) * ∑ a : Fin (ℓ + 1), f (idx a)) * ω.1 idx := by
  have h0 : (zeroWedge f ω).1 idx =
      (((ℓ + 1).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (ℓ + 1)), f (idx (σ 0)) * ω.1 idx := by
    have hcast : (zeroWedge f ω).1 idx = (((0 + ℓ + 1).factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (0 + ℓ + 1)), (Equiv.Perm.sign σ : ℝ) *
          (ofZeroForm f).1 (fun a : Fin 1 ↦ (idx ∘ Fin.cast (congrArg (· + 1) (Nat.zero_add ℓ)))
            (σ (Fin.castLE (by omega) a))) *
          ω.1 (fun b : Fin (ℓ + 1) ↦ (idx ∘ Fin.cast (congrArg (· + 1) (Nat.zero_add ℓ)))
            (σ ⟨0 + b.1, by omega⟩)) := by
      simp only [zeroWedge, castForm_apply, discreteWedge_apply]
    rw [hcast]; have hfin : (0 + ℓ + 1 : ℕ) = ℓ + 1 := by omega
    refine congrArg₂ (· * ·) (by simp) ?_
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hfin)) _ _ fun σ ↦ ?_
    let τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.permCongr (finCongr hfin) σ
    have hτ_apply : ∀ x : Fin (ℓ + 1),
        Fin.cast (congrArg (· + 1) (Nat.zero_add ℓ)) (σ ⟨0 + x.1, by omega⟩) = τ x := fun x ↦
      cast_permCongr_finCongr hfin σ ⟨0 + x.1, by omega⟩ x (Fin.ext (by simp))
    have hτ0 : Fin.cast (congrArg (· + 1) (Nat.zero_add ℓ))
        (σ (Fin.castLE (by omega) (0 : Fin 1))) = τ 0 :=
      cast_permCongr_finCongr hfin σ _ 0 (Fin.ext (by simp))
    have hfun : (fun b : Fin (ℓ + 1) ↦
        (idx ∘ Fin.cast (congrArg (· + 1) (Nat.zero_add ℓ))) (σ ⟨0 + b.1, by omega⟩)) =
        idx ∘ τ := by funext b; exact congrArg idx (hτ_apply b)
    rw [ofZeroForm_apply, Function.comp_apply, hτ0, hfun, discreteForm_apply_comp_perm ω τ idx,
      show (Equiv.Perm.sign σ : ℝ) = (Equiv.Perm.sign τ : ℝ) by simp [τ, Equiv.Perm.sign_permCongr]]
    calc (Equiv.Perm.sign τ : ℝ) * f (idx (τ 0)) * ((Equiv.Perm.sign τ : ℝ) * ω.1 idx)
        = ((Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ)) * (f (idx (τ 0)) * ω.1 idx) := by
          ring
      _ = f (idx (τ 0)) * ω.1 idx := by rw [perm_sign_mul_self_real τ, one_mul]
  rw [h0, ← Finset.sum_mul, sum_perm_apply_zero (fun a ↦ f (idx a))]
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have h1 : ((ℓ + 1 : ℝ)) ≠ 0 := by positivity
  rw [show (((ℓ + 1).factorial : ℕ) : ℝ) = (ℓ + 1 : ℝ) * (ℓ.factorial : ℝ) by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]]
  field_simp [hfac, h1]

private lemma castForm_discreteWedge_coboundary_apply {n ℓ : ℕ}
    (f : Fin n → ℝ) (η : DiscreteForm n ℓ) (idx : Fin (ℓ + 2) → Fin n) :
    (castForm (by omega : 1 + ℓ = ℓ + 1) (discreteWedge (coboundary (ofZeroForm f)) η)).1 idx =
      (((ℓ + 2).factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin (ℓ + 2)),
        (Equiv.Perm.sign σ : ℝ) * (f (idx (σ 1)) - f (idx (σ 0))) *
          η.1 (fun b : Fin (ℓ + 1) ↦ idx (σ b.succ)) := by
  have hfin : (1 + ℓ + 1 : ℕ) = ℓ + 2 := by omega
  simp only [castForm_apply, discreteWedge_apply]
  rw [show (((1 + ℓ + 1).factorial : ℝ)⁻¹) = (((ℓ + 2).factorial : ℝ)⁻¹) by rw [hfin]]
  congr 1; refine Fintype.sum_equiv (Equiv.permCongr (finCongr hfin)) _ _ fun σ ↦ ?_
  let τ : Equiv.Perm (Fin (ℓ + 2)) := Equiv.permCongr (finCongr hfin) σ
  have hsign_eq : (Equiv.Perm.sign σ : ℝ) = (Equiv.Perm.sign τ : ℝ) := by
    simp [τ, Equiv.Perm.sign_permCongr]
  have h0 : Fin.cast (congrArg (· + 1) (by omega : 1 + ℓ = ℓ + 1))
      (σ (Fin.castLE (by omega) (0 : Fin 2))) = τ 0 :=
    cast_permCongr_finCongr hfin σ _ 0 (Fin.ext (by simp))
  have h1 : Fin.cast (congrArg (· + 1) (by omega : 1 + ℓ = ℓ + 1))
      (σ (Fin.castLE (by omega) (1 : Fin 2))) = τ 1 :=
    cast_permCongr_finCongr hfin σ _ 1 (Fin.ext (by simp))
  have hpair : (fun a : Fin 2 ↦
      (idx ∘ Fin.cast (congrArg (· + 1) (by omega : 1 + ℓ = ℓ + 1)))
        (σ (Fin.castLE (by omega) a))) = ![idx (τ 0), idx (τ 1)] := by
    funext a; fin_cases a <;> [exact congrArg idx h0; exact congrArg idx h1]
  have htail : (fun b : Fin (ℓ + 1) ↦
      (idx ∘ Fin.cast (congrArg (· + 1) (by omega : 1 + ℓ = ℓ + 1)))
        (σ ⟨1 + b.1, by omega⟩)) = fun b : Fin (ℓ + 1) ↦ idx (τ b.succ) := by
    funext b
    exact congrArg idx (cast_permCongr_finCongr hfin σ _ b.succ (Fin.ext (by simp [Nat.add_comm])))
  rw [hsign_eq, hpair, coboundary_ofZeroForm_apply, htail]

/-- Iterated wedge product `\delta_0 f_0 \wedge \dots \wedge \delta_0 f_{\ell-1}` of coboundaries
of `0`-forms (with the empty product for `\ell = 0` equal to the constant `0`-form `1`). -/
noncomputable def wedgeCoboundary {n : ℕ} : (ℓ : ℕ) → (Fin ℓ → Fin n → ℝ) → DiscreteForm n ℓ
  | 0, _ => ofZeroForm (fun _ ↦ 1)
  | ℓ + 1, f => castForm (by omega)
      (discreteWedge (coboundary (ofZeroForm (f 0))) (wedgeCoboundary ℓ (fun i ↦ f i.succ)))

/-- An empirical `m`-form `f_0 (\delta_0 f_1 \wedge \dots \wedge \delta_0 f_m)`. -/
noncomputable def empiricalForm {n m : ℕ} (f : Fin (m + 1) → Fin n → ℝ) : DiscreteForm n m :=
  zeroWedge (f 0) (wedgeCoboundary m (fun i ↦ f i.succ))

/-- Unfolding lemma for `empiricalForm`. -/
lemma empiricalForm_def {n m : ℕ} (f : Fin (m + 1) → Fin n → ℝ) :
    empiricalForm f = zeroWedge (f 0) (wedgeCoboundary m (fun i ↦ f i.succ)) := (rfl)

/-- Leibniz rule for a `0`-form wedged with an `ℓ`-form:
`\delta_\ell(f \wedge \eta) = \delta_0 f \wedge \eta + f \wedge \delta_\ell \eta`. -/
theorem coboundary_zeroWedge {n ℓ : ℕ} (f : Fin n → ℝ) (η : DiscreteForm n ℓ) :
    coboundary (zeroWedge f η) =
      castForm (by omega : 1 + ℓ = ℓ + 1) (discreteWedge (coboundary (ofZeroForm f)) η) +
        zeroWedge f (coboundary η) := by
  ext idx
  have hlhs : (coboundary (zeroWedge f η)).1 idx = (((ℓ + 1 : ℝ)⁻¹)) *
      ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) *
        ((∑ a : Fin (ℓ + 1), f (idx (j.succAbove a))) * η.1 (idx ∘ j.succAbove)) := by
    simp only [coboundary_apply, zeroWedge_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, ← Finset.mul_sum]; ring
  have hsum_zero : ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) * f (idx (σ 0)) *
        η.1 (fun b : Fin (ℓ + 1) ↦ idx (σ b.succ)) =
      ((ℓ + 1).factorial : ℝ) *
        ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * f (idx j) * η.1 (idx ∘ j.succAbove) := by
    rw [Fintype.sum_equiv Equiv.Perm.decomposeFin' _
      (fun p ↦ (-1 : ℝ) ^ (p.1 : ℕ) * f (idx p.1) * η.1 (idx ∘ p.1.succAbove)) (fun σ ↦ ?_)]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    · set j := (Equiv.Perm.decomposeFin' σ).1; set τ := (Equiv.Perm.decomposeFin' σ).2
      have hσ : σ = Equiv.Perm.decomposeFin'Symm j τ :=
        (Equiv.Perm.decomposeFin'.symm_apply_apply σ).symm
      have h0 : σ 0 = j := by rw [hσ]; rfl
      rw [show (Equiv.Perm.sign σ : ℝ) * f (idx (σ 0)) * η.1 (fun b ↦ idx (σ b.succ)) =
          f (idx (σ 0)) * ((Equiv.Perm.sign σ : ℝ) * η.1 (fun b ↦ idx (σ b.succ))) by ring,
        h0, decomposeFin'_eval_term η idx σ]; ring
  have hsum_one : ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) * f (idx (σ 1)) *
        η.1 (fun b : Fin (ℓ + 1) ↦ idx (σ b.succ)) =
      (ℓ.factorial : ℝ) * ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) *
        ((∑ a : Fin (ℓ + 1), f (idx (j.succAbove a))) * η.1 (idx ∘ j.succAbove)) := by
    rw [Fintype.sum_equiv Equiv.Perm.decomposeFin' _
      (fun p ↦ (-1 : ℝ) ^ (p.1 : ℕ) * f (idx (p.1.succAbove (p.2 0))) *
        η.1 (idx ∘ p.1.succAbove)) (fun σ ↦ ?_)]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ∑ τ : Equiv.Perm (Fin (ℓ + 1)), (-1 : ℝ) ^ (j : ℕ) *
            f (idx (j.succAbove (τ 0))) * η.1 (idx ∘ j.succAbove)
          = (-1 : ℝ) ^ (j : ℕ) * (∑ τ : Equiv.Perm (Fin (ℓ + 1)), f (idx (j.succAbove (τ 0)))) *
              η.1 (idx ∘ j.succAbove) := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = (ℓ.factorial : ℝ) * ((-1 : ℝ) ^ (j : ℕ) *
              ((∑ a : Fin (ℓ + 1), f (idx (j.succAbove a))) * η.1 (idx ∘ j.succAbove))) := by
            rw [sum_perm_apply_zero (fun a ↦ f (idx (j.succAbove a)))]; ring
    · set j := (Equiv.Perm.decomposeFin' σ).1; set τ := (Equiv.Perm.decomposeFin' σ).2
      have hσ : σ = Equiv.Perm.decomposeFin'Symm j τ :=
        (Equiv.Perm.decomposeFin'.symm_apply_apply σ).symm
      have h1 : σ 1 = j.succAbove (τ 0) := by rw [hσ]; rfl
      rw [show (Equiv.Perm.sign σ : ℝ) * f (idx (σ 1)) * η.1 (fun b ↦ idx (σ b.succ)) =
          f (idx (σ 1)) * ((Equiv.Perm.sign σ : ℝ) * η.1 (fun b ↦ idx (σ b.succ))) by ring,
        h1, decomposeFin'_eval_term η idx σ]; ring
  have hrhs2 : (zeroWedge f (coboundary η)).1 idx = (((ℓ + 2 : ℝ)⁻¹)) *
      (∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * f (idx j) * η.1 (idx ∘ j.succAbove) +
        ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) *
          ((∑ a : Fin (ℓ + 1), f (idx (j.succAbove a))) * η.1 (idx ∘ j.succAbove))) := by
    rw [zeroWedge_apply, coboundary_apply]
    rw [show ((ℓ + 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) + 2 by push_cast; ring, mul_assoc,
      ← Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_succAbove (fun a ↦ f (idx a)) j]; ring
  have hrhs1' : (castForm (by omega : 1 + ℓ = ℓ + 1)
      (discreteWedge (coboundary (ofZeroForm f)) η)).1 idx = (((ℓ + 2).factorial : ℝ)⁻¹) *
        ((ℓ.factorial : ℝ) * ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) *
          ((∑ a : Fin (ℓ + 1), f (idx (j.succAbove a))) * η.1 (idx ∘ j.succAbove)) -
        ((ℓ + 1).factorial : ℝ) *
          ∑ j : Fin (ℓ + 2), (-1 : ℝ) ^ (j : ℕ) * f (idx j) * η.1 (idx ∘ j.succAbove)) := by
    rw [castForm_discreteWedge_coboundary_apply, ← hsum_one, ← hsum_zero, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by ring)
  rw [DiscreteForm.coe_add, hlhs, hrhs1', hrhs2]
  have hfac0 : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (ℓ + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (ℓ + 2 : ℝ) ≠ 0 := by positivity
  have hfac1 : (((ℓ + 1).factorial : ℕ) : ℝ) = (ℓ + 1 : ℝ) * (ℓ.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac2 : (((ℓ + 2).factorial : ℕ) : ℝ) = (ℓ + 2 : ℝ) * ((ℓ + 1 : ℝ) * (ℓ.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfac1]; push_cast; ring
  rw [hfac2, hfac1]; field_simp [hfac0, h1, h2]; ring

/-- The coboundary of an empirical `m`-form `f_0 (\delta_0 f_1 \wedge \dots \wedge \delta_0 f_m)`
equals `\delta_0 f_0 \wedge \delta_0 f_1 \wedge \dots \wedge \delta_0 f_m`. -/
theorem coboundary_empiricalForm {n m : ℕ} (f : Fin (m + 1) → Fin n → ℝ) :
    coboundary (empiricalForm f) = wedgeCoboundary (m + 1) f := by
  induction m with
  | zero =>
    rw [empiricalForm, coboundary_zeroWedge]
    have hconst : coboundary (wedgeCoboundary (n := n) 0 (fun i ↦ f i.succ)) = 0 := by
      ext j; have hpair : j = ![j 0, j 1] := by ext a; fin_cases a <;> rfl
      rw [hpair, wedgeCoboundary, coboundary_ofZeroForm_apply]; simp
    have hzero : zeroWedge (f 0) (0 : DiscreteForm n 1) = 0 := by
      ext j; rw [zeroWedge_apply]; simp
    rw [hconst, hzero, add_zero]; rfl
  | succ m ih =>
    rw [empiricalForm, coboundary_zeroWedge]
    have hclosed : coboundary (wedgeCoboundary (m + 1) (fun i ↦ f i.succ)) = 0 := by
      rw [← ih (fun i ↦ f i.succ), coboundary_coboundary]
    have hzero : zeroWedge (f 0) (0 : DiscreteForm n (m + 2)) = 0 := by
      ext j; rw [zeroWedge_apply]; simp
    rw [hclosed, hzero, add_zero]; rfl

private lemma isAlternatingForm_detMatrix {n ℓ : ℕ} (f : Fin ℓ → Fin n → ℝ) :
    IsAlternatingForm (fun idx : Fin (ℓ + 1) → Fin n ↦
      (Matrix.of fun a b : Fin ℓ ↦ f a (idx b.succ) - f a (idx 0)).det) := by
  let M : (Fin (ℓ + 1) → Fin n) → Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ := fun idx ↦
    Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun a ↦ f a (idx j)) i
  have hdet_eq : ∀ idx : Fin (ℓ + 1) → Fin n,
      (Matrix.of fun a b : Fin ℓ ↦ f a (idx b.succ) - f a (idx 0)).det = (M idx).det := by
    intro idx
    let U : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j ≠ 0 then -1 else 0
    have hUdet : U.det = 1 := by
      have htri : Matrix.IsUpperTriangular U := fun i j hij ↦ by
        have hne : i ≠ j := ne_of_gt hij
        have h0 : i ≠ 0 := fun h ↦ by subst h; exact Fin.not_lt_zero j hij
        simp [U, hne, h0]
      rw [Matrix.det_of_isUpperTriangular htri]; simp [U]
    rw [← (by rw [Matrix.det_mul, hUdet, mul_one] : (M idx * U).det = (M idx).det),
      Matrix.det_succ_row_zero]
    have hrow0 : ∀ j : Fin (ℓ + 1), (M idx * U) 0 j = if j = 0 then 1 else 0 := by
      intro j; rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj; rw [Finset.sum_eq_single (0 : Fin (ℓ + 1))]
        · simp [M, U]
        · intro k _ hk; simp [U, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fin.sum_univ_succ]; obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
        have hrest : ∑ k : Fin ℓ, M idx 0 k.succ * U k.succ j'.succ = M idx 0 j'.succ := by
          rw [Finset.sum_eq_single j']
          · simp [U]
          · intro k _ hk; simp [U, Fin.succ_inj.ne.mpr hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrest]; simp [M, U, Fin.succ_ne_zero, (Fin.succ_ne_zero j').symm]
    rw [Finset.sum_eq_single (0 : Fin (ℓ + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hrow0, ↓reduceIte]
      congr 1; ext a b
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.of_apply, Fin.zero_succAbove]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ k : Fin ℓ, M idx a.succ k.succ * U k.succ b.succ = f a (idx b.succ) := by
        rw [Finset.sum_eq_single b]
        · simp [M, U]
        · intro k _ hk; simp [U, Fin.succ_inj.ne.mpr hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrest]; simp [M, U, (Fin.succ_ne_zero b).symm, Fin.succ_ne_zero b]; ring
    · intro j _ hj; simp [hrow0 j, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [isAlternatingForm_iff]
  intro σ idx; rw [hdet_eq (idx ∘ σ), hdet_eq idx]
  have hsub : M (idx ∘ σ) = (M idx).submatrix id σ := by
    ext i j; refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp [M]
  rw [hsub, Matrix.det_permute']

/-- Determinant formula for the iterated wedge of coboundaries of `0`-forms:
`(\delta_0 f_0 \wedge \dots \wedge \delta_0 f_{\ell-1})(i_0, \dots, i_\ell) =
(\ell!)⁻¹ \det (f_a(i_{b+1}) - f_a(i_0))_{a,b}`. -/
theorem wedgeCoboundary_apply {n ℓ : ℕ} (f : Fin ℓ → Fin n → ℝ)
    (idx : Fin (ℓ + 1) → Fin n) :
    (wedgeCoboundary ℓ f).1 idx =
      ((ℓ.factorial : ℝ)⁻¹) *
        (Matrix.of fun a b : Fin ℓ ↦ f a (idx b.succ) - f a (idx 0)).det := by
  induction ℓ with
  | zero => simp [wedgeCoboundary]
  | succ ℓ ih =>
    let D : (Fin (ℓ + 2) → Fin n) → ℝ := fun x ↦
      (Matrix.of fun a b : Fin (ℓ + 1) ↦ f a (x b.succ) - f a (x 0)).det
    have hD_alt : IsAlternatingForm D := isAlternatingForm_detMatrix f
    have hD_avg : D idx = (((ℓ + 2).factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) * D (idx ∘ σ) := by
      have hconst : ∀ σ : Equiv.Perm (Fin (ℓ + 2)),
          (Equiv.Perm.sign σ : ℝ) * D (idx ∘ σ) = D idx := fun σ ↦ by
        rw [(isAlternatingForm_iff D).mp hD_alt σ idx]
        calc (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) * D idx)
            = ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) * D idx := by ring
          _ = D idx := by rw [perm_sign_mul_self_real σ, one_mul]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      have hfac : (((ℓ + 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfac]
    let η := wedgeCoboundary ℓ (fun i ↦ f i.succ)
    have hlaplace : ∀ σ : Equiv.Perm (Fin (ℓ + 2)), D (idx ∘ σ) = (ℓ.factorial : ℝ) *
        ∑ b : Fin (ℓ + 1), (-1 : ℝ) ^ (b : ℕ) * (f 0 (idx (σ b.succ)) - f 0 (idx (σ 0))) *
          η.1 (idx ∘ σ ∘ b.succ.succAbove) := by
      intro σ; dsimp only [D]; rw [Matrix.det_succ_row_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub : ((Matrix.of fun a c : Fin (ℓ + 1) ↦
          f a ((idx ∘ σ) c.succ) - f a ((idx ∘ σ) 0)).submatrix Fin.succ b.succAbove) =
          Matrix.of fun a c : Fin ℓ ↦ f a.succ ((idx ∘ σ ∘ b.succ.succAbove) c.succ) -
            f a.succ ((idx ∘ σ ∘ b.succ.succAbove) 0) := by
        ext a c; simp [Function.comp_apply, Fin.succ_succAbove_succ]
      rw [hsub]
      have hih := ih (fun i ↦ f i.succ) (idx ∘ σ ∘ b.succ.succAbove)
      have hfac : (ℓ.factorial : ℝ) ≠ 0 := by positivity
      have hdet : (Matrix.of fun a c : Fin ℓ ↦ f a.succ ((idx ∘ σ ∘ b.succ.succAbove) c.succ) -
            f a.succ ((idx ∘ σ ∘ b.succ.succAbove) 0)).det =
          (ℓ.factorial : ℝ) * η.1 (idx ∘ σ ∘ b.succ.succAbove) := by
        rw [show η.1 (idx ∘ σ ∘ b.succ.succAbove) = _ from hih]; field_simp [hfac]
      rw [hdet]; simp only [Matrix.of_apply, Function.comp_apply]; ring
    have hwedge_eq : (wedgeCoboundary (ℓ + 1) f).1 idx = (((ℓ + 2).factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) *
          (f 0 (idx (σ 1)) - f 0 (idx (σ 0))) * η.1 (fun c : Fin (ℓ + 1) ↦ idx (σ c.succ)) :=
      castForm_discreteWedge_coboundary_apply (f 0) η idx
    have hshift : ∀ b : Fin (ℓ + 1),
        ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) * ((-1 : ℝ) ^ (b : ℕ) *
            (f 0 (idx (σ b.succ)) - f 0 (idx (σ 0))) * η.1 (idx ∘ σ ∘ b.succ.succAbove)) =
          ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) *
            (f 0 (idx (σ 1)) - f 0 (idx (σ 0))) * η.1 (fun c : Fin (ℓ + 1) ↦ idx (σ c.succ)) := by
      intro b; let π : Equiv.Perm (Fin (ℓ + 2)) := b.succ.cycleRange.symm
      refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ ↦ ?_
      have hπsucc : ∀ c : Fin (ℓ + 1), π c.succ = b.succ.succAbove c :=
        Fin.cycleRange_symm_succ b.succ
      have hsignπ : (Equiv.Perm.sign π : ℝ) = -((-1 : ℝ) ^ (b : ℕ)) := by
        simp [π, Fin.sign_cycleRange, pow_succ]
      have hsignmul : (Equiv.Perm.sign (σ * π) : ℝ) =
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign π : ℝ) := by simp [map_mul]
      have htail : (fun c : Fin (ℓ + 1) ↦ idx (σ (π c.succ))) = idx ∘ σ ∘ b.succ.succAbove := by
        funext c; simp [hπsucc]
      have hπ0 : π 0 = b.succ := Fin.cycleRange_symm_zero b.succ
      have hπ1 : π 1 = 0 := by
        change b.succ.cycleRange.symm (0 : Fin (ℓ + 1)).succ = 0
        rw [Fin.cycleRange_symm_succ, Fin.succ_succAbove_zero]
      simp only [Equiv.coe_mulRight, hsignmul, hsignπ, Equiv.Perm.mul_apply, hπ0, hπ1, htail]; ring
    have hD_rel : D idx = ((ℓ + 1).factorial : ℝ) * (wedgeCoboundary (ℓ + 1) f).1 idx := by
      rw [hD_avg]
      have hstep : ∑ σ : Equiv.Perm (Fin (ℓ + 2)), (Equiv.Perm.sign σ : ℝ) * D (idx ∘ σ) =
          (ℓ.factorial : ℝ) * ∑ b : Fin (ℓ + 1), ∑ σ : Equiv.Perm (Fin (ℓ + 2)),
            (Equiv.Perm.sign σ : ℝ) * ((-1 : ℝ) ^ (b : ℕ) *
              (f 0 (idx (σ b.succ)) - f 0 (idx (σ 0))) * η.1 (idx ∘ σ ∘ b.succ.succAbove)) := by
        simp_rw [hlaplace, mul_left_comm (Equiv.Perm.sign _ : ℝ) (ℓ.factorial : ℝ)]
        rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hstep]; simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rw [hwedge_eq]
      have hfac1 : (((ℓ + 1).factorial : ℕ) : ℝ) = (ℓ + 1 : ℝ) * (ℓ.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac2 : (((ℓ + 2).factorial : ℕ) : ℝ) =
          (ℓ + 2 : ℝ) * ((ℓ + 1 : ℝ) * (ℓ.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, hfac1]; push_cast; ring
      rw [hfac2, hfac1]
      field_simp [(by positivity : (ℓ.factorial : ℝ) ≠ 0),
        (by positivity : (ℓ + 1 : ℝ) ≠ 0), (by positivity : (ℓ + 2 : ℝ) ≠ 0)]
      push_cast; ring
    change (wedgeCoboundary (ℓ + 1) f).1 idx = (((ℓ + 1).factorial : ℝ)⁻¹) * D idx
    rw [hD_rel]; field_simp [(by positivity : (((ℓ + 1).factorial : ℕ) : ℝ) ≠ 0)]

/-- Representation of the up-Hodge Dirichlet form of an empirical `m`-form as a sum of squared
`(m + 1) × (m + 1)` determinants over strictly increasing `(m + 2)`-tuples. -/
theorem discreteInner_empiricalForm_upHodgeLaplacian {n m : ℕ}
    {k : (Fin (m + 1) → Fin n) → ℝ} {k' : (Fin (m + 2) → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hk_pos : ∀ idx, 0 < k idx) (f : Fin (m + 1) → Fin n → ℝ) :
    discreteInner k (empiricalForm f) (upHodgeLaplacian k k' hk hk' (empiricalForm f)) =
      (((m + 1).factorial : ℝ) ^ 2)⁻¹ * ∑ e : Fin (m + 2) ↪o Fin n,
        k' e * ((Matrix.of fun a b : Fin (m + 1) ↦ f a (e b.succ) - f a (e 0)).det) ^ 2 := by
  rw [discreteInner_upHodgeLaplacian_right hk hk' hk_pos,
    coboundary_empiricalForm, discreteInner_eq_sum_orderEmbedding hk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [wedgeCoboundary_apply]; ring

/-- For a single function `g : Fin n → ℝ` (a `0`-form), the Dirichlet form of `\mathscr{L}_0`
equals `(1 / 2) ∑_{i, j} k'(i, j) (g j - g i)^2`. -/
theorem discreteInner_zeroForm_upHodgeLaplacian {n : ℕ}
    {k : (Fin 1 → Fin n) → ℝ} {k' : (Fin 2 → Fin n) → ℝ}
    (hk : IsSymmetricWeight k) (hk' : IsSymmetricWeight k')
    (hk_pos : ∀ idx, 0 < k idx) (g : Fin n → ℝ) :
    discreteInner k (ofZeroForm g) (upHodgeLaplacian k k' hk hk' (ofZeroForm g)) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, k' ![i, j] * (g j - g i) ^ 2 := by
  rw [discreteInner_upHodgeLaplacian_right hk hk' hk_pos, discreteInner_def,
    show ((2 : ℕ).factorial : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  congr 1
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun := fun idx ↦ (idx 0, idx 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun idx ↦ by ext a; fin_cases a <;> rfl
      right_inv := fun p ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ k' ![p.1, p.2] * (g p.2 - g p.1) ^ 2) (fun idx ↦ ?_),
    Fintype.sum_prod_type]
  have hidx : idx = ![idx 0, idx 1] := by ext a; fin_cases a <;> rfl
  change k' idx * (coboundary (ofZeroForm g)).1 idx * (coboundary (ofZeroForm g)).1 idx =
    k' ![idx 0, idx 1] * (g (idx 1) - g (idx 0)) ^ 2
  conv_lhs => rw [hidx]
  rw [coboundary_ofZeroForm_apply]
  ring

/-! ### Concrete non-vacuity witness -/

/-- Non-vacuity witness on `n = 3` vertices and degree `m = 1` with explicit functions and
strictly positive symmetric weights: the Dirichlet form of the empirical `1`-form evaluates to `1`,
verifying joint consistency and non-degeneracy of the discrete Hodge definitions. -/
theorem empiricalForm_nonvacuity_example :
    let k : (Fin 2 → Fin 3) → ℝ := fun _ ↦ 1
    let k' : (Fin 3 → Fin 3) → ℝ := fun _ ↦ 1
    let f : Fin 2 → Fin 3 → ℝ := ![fun i ↦ (i : ℝ), fun i ↦ ((i : ℝ)) ^ 2]
    discreteInner k (empiricalForm f)
      (upHodgeLaplacian k k' (isSymmetricWeight_iff _ |>.mpr fun _ _ ↦ rfl)
        (isSymmetricWeight_iff _ |>.mpr fun _ _ ↦ rfl) (empiricalForm f)) = 1 := by
  intro k k' f
  rw [discreteInner_empiricalForm_upHodgeLaplacian _ _ (fun _ ↦ by norm_num)]
  let idEmb : Fin 3 ↪o Fin 3 := RelEmbedding.refl (· ≤ ·)
  have huniq : ∀ e : Fin 3 ↪o Fin 3, e = idEmb := fun e ↦ by
    ext i; have h01 := e.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 := e.strictMono (by decide : (1 : Fin 3) < 2); fin_cases i <;> simp [idEmb] <;> omega
  rw [Finset.sum_eq_single idEmb]
  · simp only [k', f, idEmb, RelEmbedding.refl_apply]; rw [Matrix.det_fin_two]; norm_num
  · exact fun e _ he ↦ absurd (huniq e) he
  · exact fun h ↦ absurd (Finset.mem_univ _) h


end Papers.arxiv_2504_03427
