module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2507_18796.QuantumDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric subspace projector and complex Gaussian Wick formula

This module defines the symmetric subspace projector `symProj t ι` on `(ℂ^ι)^{⊗ t}`, computes its
trace `C(|ι| + t - 1, t)`, and proves the standard complex Gaussian Wick formula
`∫_{ℂ^ι} (∏_{j : Fin t} z_{a j} \overline{z_{b j}}) dγ_ι(z) = t! · (symProj t ι)_{a, b}` under
standard Lean axioms, together with the integrability and unitary-transitivity helpers needed to
derive exact Haar-random pure-state moments in `HaarMoments.lean`.

## Main definitions

* `Papers.arxiv_2507_18796.symProj`: orthogonal projector onto the symmetric subspace
  `Π_sym^{(t, ι)} = (t!)⁻¹ ∑_{σ ∈ S_t} P_σ`.
* `Papers.arxiv_2507_18796.complexRealEquiv`: real-linear isometry `ℂ^ι ≃ₗᵢ[ℝ] ℝ^{ι × Bool}`.
* `Papers.arxiv_2507_18796.realUnitaryEquiv`: unitary matrix action as a real-linear isometry on
  `ℝ^{ι × Bool}`.
* `Papers.arxiv_2507_18796.stdGaussDensity`: standard complex Gaussian density
  `π^{-|ι|} exp(-‖x‖²)`.

## Main results

* `Papers.arxiv_2507_18796.isHermitian_symProj`, `Papers.arxiv_2507_18796.symProj_mul_self`,
  `Papers.arxiv_2507_18796.trace_symProj`: projector properties and trace of `symProj t ι`.
* `Papers.arxiv_2507_18796.complexGauss_wick`: complex Gaussian Wick formula.
* `Papers.arxiv_2507_18796.integrable_stdGauss_monomial`,
  `Papers.arxiv_2507_18796.integrable_stdGauss_norm_pow`: integrability bounds for Gaussian
  monomials and even powers of the Euclidean norm.
* `Papers.arxiv_2507_18796.exists_unitary_apply_ketZero`: transitivity of `U(2^n)` on unit
  vectors in `Qubits n`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder ENNReal

/-! ### Symmetric subspace projector `Π_sym^{(t, ι)}` -/

/-- Orthogonal projector onto the symmetric subspace of `(ℂ^ι)^{⊗ t}`:
`symProj t ι = (t!)⁻¹ • ∑_{σ ∈ S_t} P_σ`, where `(P_σ)_{x, y} = 1_{y ∘ σ = x}`. -/
noncomputable def symProj (t : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  (t.factorial : ℂ)⁻¹ •
    Matrix.of fun x y => (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => y ∘ σ = x) : ℂ)

/-- Entrywise formula for `symProj`. -/
theorem symProj_apply (t : ℕ) (ι : Type*) [DecidableEq ι] (x y : Fin t → ι) :
    symProj t ι x y =
      (t.factorial : ℂ)⁻¹ *
        (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => y ∘ σ = x) : ℂ) := by
  rfl

/-- `symProj t ι` is Hermitian. -/
theorem isHermitian_symProj (t : ℕ) (ι : Type*) [DecidableEq ι] :
    (symProj t ι).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, symProj_apply, star_mul', star_inv₀, star_natCast]
  congr 1
  norm_cast
  refine Finset.card_bij (fun (σ : Equiv.Perm (Fin t)) _ => σ⁻¹) (fun σ hσ => ?_)
    (fun _ _ _ _ h => inv_injective h) (fun σ hσ => ⟨σ⁻¹, ?_, inv_inv σ⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext i; rw [← hσ]; simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext i; rw [← hσ]; simp

/-- `symProj t ι` is idempotent: `symProj t ι * symProj t ι = symProj t ι`. -/
theorem symProj_mul_self (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    symProj t ι * symProj t ι = symProj t ι := by
  have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  ext x y
  simp only [Matrix.mul_apply, symProj_apply]
  have hsum : ∑ z : Fin t → ι,
      ((t.factorial : ℂ)⁻¹ *
          (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x) : ℂ)) *
        ((t.factorial : ℂ)⁻¹ *
          (#(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => y ∘ τ = z) : ℂ)) =
      (t.factorial : ℂ)⁻¹ * (t.factorial : ℂ)⁻¹ *
        ∑ z : Fin t → ι,
          (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x) : ℂ) *
            (#(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => y ∘ τ = z) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hsum]
  have hcount : ∑ z : Fin t → ι,
      #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x) *
        #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => y ∘ τ = z) =
      t.factorial * #(Finset.univ.filter fun ρ : Equiv.Perm (Fin t) => y ∘ ρ = x) := by
    have h1 : ∀ z : Fin t → ι,
        #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x) *
          #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => y ∘ τ = z) =
        ∑ τ : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t),
          if y ∘ τ = z ∧ z ∘ σ = x then 1 else 0 := fun z => by
      simp_rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      trans (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin t) => y ∘ τ = z),
          #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x))
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : y ∘ τ = z
        · simp [hτ]
        · simp [hτ]
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans (∑ τ : Equiv.Perm (Fin t), ∑ σ : Equiv.Perm (Fin t),
        if y ∘ (τ * σ) = x then 1 else 0)
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (y ∘ τ)]
      · refine if_congr ?_ rfl rfl
        simp [Function.comp_assoc, Equiv.Perm.coe_mul]
      · intro z _ hz; simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hinner : ∀ τ : Equiv.Perm (Fin t),
          ∑ σ : Equiv.Perm (Fin t), (if y ∘ (τ * σ) = x then 1 else 0) =
            #(Finset.univ.filter fun ρ : Equiv.Perm (Fin t) => y ∘ ρ = x) := fun τ => by
        have hcomp := Equiv.sum_comp (Equiv.mulLeft τ) (fun ρ : Equiv.Perm (Fin t) =>
          if y ∘ ρ = x then (1 : ℕ) else 0)
        rw [Finset.card_filter]
        exact hcomp
      simp_rw [hinner]
      simp [Fintype.card_perm]
  have hcountC : (∑ z : Fin t → ι,
      (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => z ∘ σ = x) : ℂ) *
        (#(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => y ∘ τ = z) : ℂ)) =
      (t.factorial : ℂ) *
        (#(Finset.univ.filter fun ρ : Equiv.Perm (Fin t) => y ∘ ρ = x) : ℂ) := by
    exact_mod_cast hcount
  rw [hcountC]
  field_simp [hfac]

private def tupleToSym {t : ℕ} {ι : Type*} (x : Fin t → ι) : Sym ι t :=
  ⟨Multiset.ofList (List.ofFn x), by simp⟩

private theorem list_ofFn_count_eq_card_filter {t : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin t → ι) (a : ι) :
    (List.ofFn f).count a = #(Finset.univ.filter fun i : Fin t => f i = a) := by
  rw [List.count_eq_countP, List.countP_ofFn, Finset.card_filter]
  simp [beq_iff_eq]

private theorem tupleToSym_eq_iff {t : ℕ} {ι : Type*} (x y : Fin t → ι) :
    tupleToSym x = tupleToSym y ↔ ∃ σ : Equiv.Perm (Fin t), y ∘ σ = x := by
  classical
  constructor
  · intro h
    have hval : Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) :=
      congrArg Subtype.val h
    have hcount : ∀ a : ι, #(Finset.univ.filter fun i : Fin t => x i = a) =
        #(Finset.univ.filter fun i : Fin t => y i = a) := fun a => by
      have hc := congrArg (Multiset.count a) hval
      simpa only [Multiset.coe_count, list_ofFn_count_eq_card_filter] using hc
    let eFiber (a : ι) : {i : Fin t // x i = a} ≃ {j : Fin t // y j = a} :=
      Fintype.equivOfCardEq (by
        simp only [Fintype.card_subtype]
        exact hcount a)
    let σ : Equiv.Perm (Fin t) :=
      (Equiv.sigmaFiberEquiv x).symm.trans
        ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv y))
    refine ⟨σ, funext fun i => ?_⟩
    exact (eFiber (x i) ⟨i, rfl⟩).2
  · rintro ⟨σ, rfl⟩
    apply Subtype.ext
    change Multiset.ofList (List.ofFn (y ∘ σ)) = Multiset.ofList (List.ofFn y)
    rw [Multiset.ext]
    intro a
    simp only [Multiset.coe_count, list_ofFn_count_eq_card_filter]
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)

private theorem tupleToSym_surjective {t : ℕ} {ι : Type*} (s : Sym ι t) :
    ∃ x : Fin t → ι, tupleToSym x = s := by
  let l : List ι := s.1.toList
  have hl : l.length = t := by
    rw [Multiset.length_toList, s.2]
  refine ⟨fun i => l[i.val]'(hl.symm ▸ i.isLt), ?_⟩
  apply Subtype.ext
  change Multiset.ofList (List.ofFn fun i : Fin t => l[i.val]'(hl.symm ▸ i.isLt)) = s.1
  have hof : List.ofFn (fun i : Fin t => l[i.val]'(hl.symm ▸ i.isLt)) = l := by
    apply List.ext_getElem (by simp [hl])
    intro n h1 h2
    simp
  rw [hof]
  exact Multiset.coe_toList s.1

/-- The trace of `symProj t ι` equals `Nat.choose (|ι| + t - 1) t`. -/
theorem trace_symProj (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (symProj t ι).trace = (Nat.choose (Fintype.card ι + t - 1) t : ℂ) := by
  have hfac : (t.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  simp only [Matrix.trace, diag_apply, symProj_apply, ← Finset.mul_sum]
  have hcount : ∑ x : Fin t → ι, #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x ∘ σ = x) =
      t.factorial * Nat.choose (Fintype.card ι + t - 1) t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToSym)
      (fun _ _ => Finset.mem_univ _)]
    have hfiber : ∀ s : Sym ι t,
        ∑ x ∈ Finset.univ.filter (fun x : Fin t → ι => tupleToSym x = s),
          #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => x ∘ τ = x) = t.factorial := by
      intro s
      obtain ⟨x₀, hx₀⟩ := tupleToSym_surjective s
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin t → ι => tupleToSym x = s),
          #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => x ∘ τ = x) =
          #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x₀ ∘ σ = x) := by
        intro x hx
        have hsym : tupleToSym x = tupleToSym x₀ :=
          (Finset.mem_filter.mp hx).2.trans hx₀.symm
        obtain ⟨σ₀, hσ₀⟩ := (tupleToSym_eq_iff x x₀).mp hsym
        refine Finset.card_bij (fun τ _ => σ₀ * τ) (fun τ hτ => ?_)
          (fun _ _ _ _ h => mul_left_cancel h) (fun σ hσ => ⟨σ₀⁻¹ * σ, ?_, by simp⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          funext i; change x₀ (σ₀ (τ i)) = x i
          have h1 := congrFun hσ₀ (τ i)
          have h2 := congrFun hτ i
          exact h1.trans h2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          funext i; change x (σ₀⁻¹ (σ i)) = x i
          have h1 := congrFun hσ₀ (σ₀⁻¹ (σ i))
          simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
          exact h1.symm.trans (congrFun hσ i)
      rw [Finset.sum_congr rfl hterm]
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Equiv.Perm (Fin t))))
        (t := Finset.univ.filter fun x : Fin t → ι => tupleToSym x = s)
        (g := fun σ : Equiv.Perm (Fin t) => x₀ ∘ σ)
        (f := fun _ => 1)
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((tupleToSym_eq_iff (x₀ ∘ σ) x₀).mpr ⟨σ, rfl⟩).trans hx₀⟩)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin] at hpart
      exact hpart
    rw [Finset.sum_congr rfl fun s _ => hfiber s, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Sym.card_sym_eq_choose, mul_comm]
  have hcountC : (∑ x : Fin t → ι,
      (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => x ∘ σ = x) : ℂ)) =
      (t.factorial : ℂ) * (Nat.choose (Fintype.card ι + t - 1) t : ℂ) := by
    exact_mod_cast hcount
  rw [hcountC]
  field_simp [hfac]

private theorem card_perm_comp_eq_prod_factorial {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : Fin t → ι) :
    (#(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => y ∘ σ = x) : ℂ) =
      ∏ a : ι,
        if #(Finset.univ.filter fun j : Fin t => x j = a) =
            #(Finset.univ.filter fun j : Fin t => y j = a)
        then ((#(Finset.univ.filter fun j : Fin t => x j = a)).factorial : ℂ)
        else 0 := by
  by_cases hmatch : ∀ a : ι,
      #(Finset.univ.filter fun j : Fin t => x j = a) =
        #(Finset.univ.filter fun j : Fin t => y j = a)
  · have hsym : tupleToSym x = tupleToSym y := by
      apply Subtype.ext
      change Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y)
      rw [Multiset.ext]
      intro a
      simp only [Multiset.coe_count, list_ofFn_count_eq_card_filter]
      exact hmatch a
    obtain ⟨σ₀, hσ₀⟩ := (tupleToSym_eq_iff x y).mp hsym
    have hcard_eq : #(Finset.univ.filter fun σ : Equiv.Perm (Fin t) => y ∘ σ = x) =
        #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => x ∘ τ = x) := by
      refine Finset.card_bij (fun σ _ => σ₀⁻¹ * σ) (fun σ hσ => ?_)
        (fun _ _ _ _ h => mul_left_cancel h) (fun τ hτ => ⟨σ₀ * τ, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i; change x (σ₀⁻¹ (σ i)) = x i
        have h1 := congrFun hσ₀ (σ₀⁻¹ (σ i))
        simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
        exact h1.symm.trans (congrFun hσ i)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        funext i; change y (σ₀ (τ i)) = x i
        exact (congrFun hσ₀ (τ i)).trans (congrFun hτ i)
    let eStab : {τ : Equiv.Perm (Fin t) // x ∘ τ = x} ≃
        ∀ a : ι, Equiv.Perm {j : Fin t // x j = a} :=
      { toFun := fun ⟨τ, hτ⟩ a =>
          { toFun := fun ⟨j, hj⟩ => ⟨τ j, (congrFun hτ j).trans hj⟩
            invFun := fun ⟨j, hj⟩ => ⟨τ⁻¹ j, by
              have h1 := congrFun hτ (τ⁻¹ j)
              simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hj⟩
            left_inv := fun ⟨j, _⟩ => by ext; simp
            right_inv := fun ⟨j, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨(Equiv.sigmaFiberEquiv x).symm.trans
            ((Equiv.sigmaCongrRight fun a => f a).trans (Equiv.sigmaFiberEquiv x)),
            funext fun j => (f (x j) ⟨j, rfl⟩).2⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          ext j; rfl
        right_inv := fun f => by
          funext a; ext ⟨j, hj⟩; subst hj; rfl }
    have hnat : #(Finset.univ.filter fun τ : Equiv.Perm (Fin t) => x ∘ τ = x) =
        ∏ a : ι, (#(Finset.univ.filter fun j : Fin t => x j = a)).factorial := by
      have hc := Fintype.card_congr eStab
      simp only [Fintype.card_subtype, Fintype.card_pi, Fintype.card_perm] at hc
      exact hc
    rw [hcard_eq, hnat]
    simp only [hmatch, ↓reduceIte, Nat.cast_prod]
  · push Not at hmatch
    obtain ⟨a₀, ha₀⟩ := hmatch
    have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin t) => y ∘ σ = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      have hsym : tupleToSym x = tupleToSym y := (tupleToSym_eq_iff x y).mpr ⟨σ, hσ⟩
      have hval : Multiset.ofList (List.ofFn x) = Multiset.ofList (List.ofFn y) :=
        congrArg Subtype.val hsym
      have hcnt := congrArg (Multiset.count a₀) hval
      simp only [Multiset.coe_count, list_ofFn_count_eq_card_filter] at hcnt
      exact ha₀ hcnt
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])

/-! ### Standard complex Gaussian measure and Wick's formula -/

private theorem integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2)) volume := by
  have hbase : Integrable (fun x : ℝ =>
      (1 + (2 : ℝ) ^ k * (k.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hbase.mono' ((continuous_pow k).mul (Real.continuous_exp.comp
    (continuous_pow 2).neg)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-x ^ 2) =
      Real.exp (-(x ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbound_pow : (x ^ 2 / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpow2k : |x| ^ (2 * k) * Real.exp (-(x ^ 2 / 2)) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    have h1 : |x| ^ (2 * k) = (x ^ 2) ^ k := by rw [pow_mul, sq_abs]
    rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h2 : (x ^ 2) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ Real.exp (x ^ 2 / 2) := by
      simpa [div_pow, div_div] using hbound_pow
    have h3 : (x ^ 2) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) := by positivity
      exact (div_le_iff₀ hpos).mp h2 |>.trans_eq (by ring)
    linarith
  have hle_1_add : |x| ^ k ≤ 1 + |x| ^ (2 * k) := by
    by_cases hx1 : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      linarith [pow_nonneg (abs_nonneg x) (2 * k)]
    · push Not at hx1
      have : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx1.le (by omega)
      linarith
  have hexp_le1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc
    |x| ^ k * Real.exp (-(x ^ 2 / 2))
        ≤ (1 + |x| ^ (2 * k)) * Real.exp (-(x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_right hle_1_add (Real.exp_pos _).le
    _ = Real.exp (-(x ^ 2 / 2)) + |x| ^ (2 * k) * Real.exp (-(x ^ 2 / 2)) := by ring
    _ ≤ 1 + (2 : ℝ) ^ k * (k.factorial : ℝ) := add_le_add hexp_le1 hpow2k

/-- 1D complex Gaussian monomial integral `π⁻¹ ∫_{ℝ²} e^{-(u²+v²)} (u + iv)^p (u - iv)^q du dv`. -/
private noncomputable def complexGauss1D (p q : ℕ) : ℂ :=
  ∫ u : ℝ, ∫ v : ℝ,
    ((Real.pi)⁻¹ * Real.exp (-(u ^ 2 + v ^ 2))) •
      (((u : ℂ) + (v : ℂ) * Complex.I) ^ p * ((u : ℂ) - (v : ℂ) * Complex.I) ^ q)

private theorem integrable_poly_exp_2d (p q : ℕ) :
    Integrable (fun z : ℝ × ℝ =>
      ((Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) •
        (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ p *
          ((z.1 : ℂ) - (z.2 : ℂ) * Complex.I) ^ q))
      (volume.prod volume) := by
  have hpow : ∀ z : ℝ × ℝ,
      (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ p * ((z.1 : ℂ) - (z.2 : ℂ) * Complex.I) ^ q) =
        ∑ r ∈ Finset.range (p + 1), ∑ s ∈ Finset.range (q + 1),
          ((Nat.choose p r : ℂ) * (Nat.choose q s : ℂ) *
            Complex.I ^ (p - r) * (-Complex.I) ^ (q - s)) *
            (((z.1 ^ (r + s) : ℝ) : ℂ) * ((z.2 ^ ((p - r) + (q - s)) : ℝ) : ℂ)) := fun z => by
    rw [add_pow, sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_pow, ← mul_neg, pow_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hrew : (fun z : ℝ × ℝ =>
      ((Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) •
        (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ p *
          ((z.1 : ℂ) - (z.2 : ℂ) * Complex.I) ^ q)) =
      fun z : ℝ × ℝ =>
        ∑ r ∈ Finset.range (p + 1), ∑ s ∈ Finset.range (q + 1),
          ((Real.pi⁻¹ : ℂ) * (Nat.choose p r : ℂ) * (Nat.choose q s : ℂ) *
            Complex.I ^ (p - r) * (-Complex.I) ^ (q - s)) *
            (((z.1 ^ (r + s) * Real.exp (-z.1 ^ 2) : ℝ) : ℂ) *
              ((z.2 ^ ((p - r) + (q - s)) * Real.exp (-z.2 ^ 2) : ℝ) : ℂ)) := by
    funext z
    rw [hpow z, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [neg_add, Real.exp_add, Complex.real_smul]
    push_cast
    ring
  rw [hrew]
  refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => ?_
  refine Integrable.const_mul ?_ _
  have h1 : Integrable (fun u : ℝ => ((u ^ (r + s) * Real.exp (-u ^ 2) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq (r + s))
  have h2 : Integrable
      (fun v : ℝ => ((v ^ ((p - r) + (q - s)) * Real.exp (-v ^ 2) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq ((p - r) + (q - s)))
  exact h1.mul_prod h2

private theorem realGauss2D_self_rec (k : ℕ) :
    (∫ u : ℝ, ∫ v : ℝ, (u ^ 2 + v ^ 2) ^ k * Real.exp (-(u ^ 2 + v ^ 2))) =
      Real.pi * (k.factorial : ℝ) := by
  have hint_poly : ∀ a b : ℕ, Integrable (fun z : ℝ × ℝ =>
      (z.1 ^ a * Real.exp (-z.1 ^ 2)) * (z.2 ^ b * Real.exp (-z.2 ^ 2)))
      (volume.prod volume) := fun a b =>
    (integrable_pow_mul_exp_neg_sq a).mul_prod (integrable_pow_mul_exp_neg_sq b)
  have hint_sum : ∀ (m : ℕ) (v : ℝ),
      Integrable (fun u : ℝ => (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) volume := fun m v => by
    have hexp : (fun u : ℝ => (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) =
        fun u : ℝ => ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (v ^ 2) ^ (m - j)) * (u ^ (2 * j) * Real.exp (-u ^ 2)) := by
      funext u; rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_mul]; ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ => (integrable_pow_mul_exp_neg_sq (2 * j)).const_mul _
  have hint_u_sum : ∀ (m : ℕ) (v : ℝ),
      Integrable (fun u : ℝ => u * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) volume := fun m v => by
    have hexp : (fun u : ℝ => u * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) =
        fun u : ℝ => ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) * (v ^ 2) ^ (m - j)) * (u ^ (2 * j + 1) * Real.exp (-u ^ 2)) := by
      funext u; rw [add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by
        rw [pow_succ (a := u) (n := 2 * j), pow_mul]; ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ => (integrable_pow_mul_exp_neg_sq (2 * j + 1)).const_mul _
  have hint_u2_sum : ∀ (m : ℕ) (v : ℝ),
      Integrable (fun u : ℝ => u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) volume :=
    fun m v => by
      have hexp : (fun u : ℝ => u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) =
          fun u : ℝ => ∑ j ∈ Finset.range (m + 1),
            ((Nat.choose m j : ℝ) * (v ^ 2) ^ (m - j)) *
              (u ^ (2 * j + 2) * Real.exp (-u ^ 2)) := by
        funext u; rw [add_pow, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_mul]; ring
      rw [hexp]
      exact integrable_finsetSum _ fun j _ =>
        (integrable_pow_mul_exp_neg_sq (2 * j + 2)).const_mul _
  have hint_2d : ∀ (m : ℕ), Integrable (fun z : ℝ × ℝ =>
      (z.1 ^ 2 + z.2 ^ 2) ^ m * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) (volume.prod volume) := fun m => by
    have hexp : (fun z : ℝ × ℝ =>
        (z.1 ^ 2 + z.2 ^ 2) ^ m * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) =
        fun z : ℝ × ℝ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
          ((z.1 ^ (2 * j) * Real.exp (-z.1 ^ 2)) *
            (z.2 ^ (2 * (m - j)) * Real.exp (-z.2 ^ 2))) := by
      funext z
      rw [add_pow, neg_add, Real.exp_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_mul, pow_mul]; ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ => (hint_poly (2 * j) (2 * (m - j))).const_mul _
  have hint_u2_2d : ∀ (m : ℕ), Integrable (fun z : ℝ × ℝ =>
      z.1 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ^ m * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)))
      (volume.prod volume) := fun m => by
    have hexp : (fun z : ℝ × ℝ =>
        z.1 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ^ m * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) =
        fun z : ℝ × ℝ => ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) *
          ((z.1 ^ (2 * j + 2) * Real.exp (-z.1 ^ 2)) *
            (z.2 ^ (2 * (m - j)) * Real.exp (-z.2 ^ 2))) := by
      funext z
      rw [add_pow, neg_add, Real.exp_add, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_mul, pow_mul]; ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ => (hint_poly (2 * j + 2) (2 * (m - j))).const_mul _
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hsplit : ∀ u v : ℝ, Real.exp (-(u ^ 2 + v ^ 2)) =
        Real.exp (-u ^ 2) * Real.exp (-v ^ 2) := fun u v => by rw [neg_add, Real.exp_add]
    simp_rw [hsplit, integral_const_mul, integral_mul_const]
    have h1 : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [h1, Real.mul_self_sqrt Real.pi_pos.le]
  | succ m ih =>
    have hibp : ∀ v : ℝ,
        2 * ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2) =
          (∫ u : ℝ, (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) +
          (if m = 0 then 0 else
            2 * (m : ℝ) * ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2)) := by
      intro v
      let f : ℝ → ℝ := fun u => u * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)
      let f' : ℝ → ℝ := fun u =>
        ((u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) +
        (if m = 0 then 0 else
          2 * (m : ℝ) * (u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2))) -
        2 * (u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2))
      have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2) (2 * u) u := by
          simpa using ((hasDerivAt_pow 2 u).add_const (v ^ 2))
        have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 + v ^ 2) ^ m)
            ((m : ℝ) * (u ^ 2 + v ^ 2) ^ (m - 1) * (2 * u)) u :=
          h1.pow m
        have h3 : HasDerivAt (fun x : ℝ => x * (x ^ 2 + v ^ 2) ^ m)
            (1 * (u ^ 2 + v ^ 2) ^ m + u * ((m : ℝ) * (u ^ 2 + v ^ 2) ^ (m - 1) * (2 * u))) u :=
          (hasDerivAt_id u).mul h2
        have h4 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2))
            (Real.exp (-u ^ 2) * (-(2 * u))) u := by
          simpa using ((hasDerivAt_pow 2 u).neg).exp
        have h5 := h3.mul h4
        convert h5 using 1
        dsimp only [f']
        cases m with
        | zero => simp; ring
        | succ m' => simp; ring
      have hf'_int : Integrable f' volume := by
        refine ((hint_sum m v).add ?_).sub ((hint_u2_sum m v).const_mul 2)
        by_cases hm : m = 0
        · simp [hm]
        · simp only [hm, ↓reduceIte]
          exact (hint_u2_sum (m - 1) v).const_mul _
      have hzero : ∫ u : ℝ, f' u = 0 :=
        MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int (hint_u_sum m v)
      have hadd : ∫ u : ℝ, f' u =
          ((∫ u : ℝ, (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) +
            (if m = 0 then 0 else
              2 * (m : ℝ) * ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2))) -
          2 * ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2) := by
        dsimp only [f']
        by_cases hm : m = 0
        · simp only [hm, ↓reduceIte, add_zero]
          rw [integral_sub (hint_sum 0 v) ((hint_u2_sum 0 v).const_mul 2), integral_const_mul]
        · simp only [hm, ↓reduceIte]
          have hfg : Integrable (fun u : ℝ =>
              (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2) +
                2 * (m : ℝ) * (u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2))) volume :=
            (hint_sum m v).add ((hint_u2_sum (m - 1) v).const_mul _)
          rw [integral_sub hfg ((hint_u2_sum m v).const_mul 2),
            integral_add (hint_sum m v) ((hint_u2_sum (m - 1) v).const_mul _),
            integral_const_mul, integral_const_mul]
      linarith
    have hsymm : ∀ k' : ℕ,
        2 * (∫ u : ℝ, ∫ v : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ k' * Real.exp (-(u ^ 2 + v ^ 2))) =
          ∫ u : ℝ, ∫ v : ℝ, (u ^ 2 + v ^ 2) ^ (k' + 1) * Real.exp (-(u ^ 2 + v ^ 2)) := by
      intro k'
      have hswap : (∫ u : ℝ, ∫ v : ℝ,
            u ^ 2 * (u ^ 2 + v ^ 2) ^ k' * Real.exp (-(u ^ 2 + v ^ 2))) =
          (∫ u : ℝ, ∫ v : ℝ,
            v ^ 2 * (u ^ 2 + v ^ 2) ^ k' * Real.exp (-(u ^ 2 + v ^ 2))) := by
        rw [integral_integral_swap (hint_u2_2d k')]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        ring_nf
      have hhint_v2 : Integrable (fun z : ℝ × ℝ =>
          z.2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ^ k' * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)))
          (volume.prod volume) := by
        have hEq : (fun z : ℝ × ℝ =>
            z.2 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ^ k' * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) =
            fun z : ℝ × ℝ =>
              (z.1 ^ 2 + z.2 ^ 2) ^ (k' + 1) * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) -
              z.1 ^ 2 * (z.1 ^ 2 + z.2 ^ 2) ^ k' * Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) := by
          funext z; rw [pow_succ]; ring
        rw [hEq]
        exact (hint_2d (k' + 1)).sub (hint_u2_2d k')
      have hadd2 : (∫ u : ℝ, ∫ v : ℝ,
            u ^ 2 * (u ^ 2 + v ^ 2) ^ k' * Real.exp (-(u ^ 2 + v ^ 2))) +
          (∫ u : ℝ, ∫ v : ℝ,
            v ^ 2 * (u ^ 2 + v ^ 2) ^ k' * Real.exp (-(u ^ 2 + v ^ 2))) =
          ∫ u : ℝ, ∫ v : ℝ, (u ^ 2 + v ^ 2) ^ (k' + 1) * Real.exp (-(u ^ 2 + v ^ 2)) := by
        rw [← integral_prod _ (hint_u2_2d k'), ← integral_prod _ hhint_v2,
          ← integral_prod _ (hint_2d (k' + 1)), ← integral_add (hint_u2_2d k') hhint_v2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [pow_succ]; ring
      linarith
    have hstep : 2 * (∫ u : ℝ, ∫ v : ℝ,
          u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-(u ^ 2 + v ^ 2))) =
        (∫ u : ℝ, ∫ v : ℝ, (u ^ 2 + v ^ 2) ^ m * Real.exp (-(u ^ 2 + v ^ 2))) +
        (if m = 0 then 0 else
          2 * (m : ℝ) * ∫ u : ℝ, ∫ v : ℝ,
            u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-(u ^ 2 + v ^ 2))) := by
      have hswap1 : ∫ u : ℝ, ∫ v : ℝ,
            u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-(u ^ 2 + v ^ 2)) =
          ∫ v : ℝ, Real.exp (-v ^ 2) *
            ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2) := by
        rw [integral_integral_swap (hint_u2_2d m)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [neg_add, Real.exp_add]; ring
      have hswap2 : ∫ u : ℝ, ∫ v : ℝ,
            (u ^ 2 + v ^ 2) ^ m * Real.exp (-(u ^ 2 + v ^ 2)) =
          ∫ v : ℝ, Real.exp (-v ^ 2) *
            ∫ u : ℝ, (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2) := by
        rw [integral_integral_swap (hint_2d m)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [neg_add, Real.exp_add]; ring
      have hswap3 : ∀ _hm : m ≠ 0,
          ∫ u : ℝ, ∫ v : ℝ,
              u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-(u ^ 2 + v ^ 2)) =
            ∫ v : ℝ, Real.exp (-v ^ 2) *
              ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2) := fun _ => by
        rw [integral_integral_swap (hint_u2_2d (m - 1))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [neg_add, Real.exp_add]; ring
      have hint_v1 : Integrable (fun v : ℝ => Real.exp (-v ^ 2) *
          ∫ u : ℝ, (u ^ 2 + v ^ 2) ^ m * Real.exp (-u ^ 2)) volume := by
        have h := (hint_2d m).swap.integral_prod_left
        refine h.congr (Filter.Eventually.of_forall fun v => ?_)
        dsimp only [Function.comp_apply, Prod.swap]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        rw [neg_add, Real.exp_add]; ring
      rw [hswap1, hswap2, ← integral_const_mul]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte, add_zero]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        have h0 := hibp v
        simp only [↓reduceIte, add_zero] at h0
        linear_combination Real.exp (-v ^ 2) * h0
      · simp only [hm, ↓reduceIte, hswap3 hm]
        rw [← integral_const_mul]
        have hint_v2 : Integrable (fun v : ℝ => 2 * (m : ℝ) * (Real.exp (-v ^ 2) *
            ∫ u : ℝ, u ^ 2 * (u ^ 2 + v ^ 2) ^ (m - 1) * Real.exp (-u ^ 2))) volume := by
          have h := (hint_u2_2d (m - 1)).swap.integral_prod_left
          refine (h.congr (Filter.Eventually.of_forall fun v => ?_)).const_mul _
          dsimp only [Function.comp_apply, Prod.swap]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [neg_add, Real.exp_add]; ring
        rw [← integral_add hint_v1 hint_v2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        have h0 := hibp v
        simp only [hm, ↓reduceIte] at h0
        linear_combination Real.exp (-v ^ 2) * h0
    rw [← hsymm m, hstep, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hprev := hsymm m'
      have hhalf : 2 * ((m' + 1 : ℕ) : ℝ) *
          (∫ u : ℝ, ∫ v : ℝ,
            u ^ 2 * (u ^ 2 + v ^ 2) ^ m' * Real.exp (-(u ^ 2 + v ^ 2))) =
          ((m' + 1 : ℕ) : ℝ) * (Real.pi * ((m' + 1).factorial : ℝ)) := by
        nlinarith [ih, hprev]
      rw [hhalf]
      conv_rhs =>
        rw [show m' + 1 + 1 = (m' + 1).succ from rfl, Nat.factorial_succ]
      push_cast
      ring

private theorem complexGauss1D_eq (p q : ℕ) :
    complexGauss1D p q = if p = q then (p.factorial : ℂ) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, complexGauss1D]
    have hreal : ∀ u v : ℝ,
        ((Real.pi)⁻¹ * Real.exp (-(u ^ 2 + v ^ 2))) •
          (((u : ℂ) + (v : ℂ) * Complex.I) ^ p * ((u : ℂ) - (v : ℂ) * Complex.I) ^ p) =
        (((Real.pi)⁻¹ * ((u ^ 2 + v ^ 2) ^ p * Real.exp (-(u ^ 2 + v ^ 2))) : ℝ) : ℂ) := by
      intro u v
      rw [← mul_pow, Complex.real_smul]
      have hmul : ((u : ℂ) + (v : ℂ) * Complex.I) * ((u : ℂ) - (v : ℂ) * Complex.I) =
          ((u ^ 2 + v ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(v : ℂ) ^ 2 * Complex.I_sq
      rw [hmul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1; ring
    simp_rw [hreal, integral_complex_ofReal, integral_const_mul]
    rw [realGauss2D_self_rec p]
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have hval : (Real.pi)⁻¹ * (Real.pi * (p.factorial : ℝ)) = (p.factorial : ℝ) := by
      field_simp [hpi]
    rw [hval, Complex.ofReal_natCast]
  · simp only [hpq, ↓reduceIte]
    let θ : ℝ := Real.pi / ((p : ℝ) - (q : ℝ))
    let rot : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun z => WithLp.toLp 2 ![Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1,
          Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1]
        invFun := fun z => WithLp.toLp 2 ![Real.cos θ * z.ofLp 0 + Real.sin θ * z.ofLp 1,
          -Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1]
        map_add' := fun a b => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c a => by
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun z => by
          ext i
          fin_cases i
          · change Real.cos θ * (Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1) +
                Real.sin θ * (Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1) = z.ofLp 0
            linear_combination z.ofLp 0 * Real.cos_sq_add_sin_sq θ
          · change -Real.sin θ * (Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1) +
                Real.cos θ * (Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1) = z.ofLp 1
            linear_combination z.ofLp 1 * Real.cos_sq_add_sin_sq θ
        right_inv := fun z => by
          ext i
          fin_cases i
          · change Real.cos θ * (Real.cos θ * z.ofLp 0 + Real.sin θ * z.ofLp 1) -
                Real.sin θ * (-Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1) = z.ofLp 0
            linear_combination z.ofLp 0 * Real.cos_sq_add_sin_sq θ
          · change Real.sin θ * (Real.cos θ * z.ofLp 0 + Real.sin θ * z.ofLp 1) +
                Real.cos θ * (-Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1) = z.ofLp 1
            linear_combination z.ofLp 1 * Real.cos_sq_add_sin_sq θ
        norm_map' := fun z => by
          change ‖WithLp.toLp 2 ![Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1,
              Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1]‖ = ‖z‖
          have hsq : ‖WithLp.toLp 2 ![Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1,
              Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1]‖ ^ 2 = ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
              Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) * Real.cos_sq_add_sin_sq θ
          nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 ![
            Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1,
            Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1])] }
    have hrot0 : ∀ z : EuclideanSpace ℝ (Fin 2),
        (rot z).ofLp 0 = Real.cos θ * z.ofLp 0 - Real.sin θ * z.ofLp 1 := fun _ => rfl
    have hrot1 : ∀ z : EuclideanSpace ℝ (Fin 2),
        (rot z).ofLp 1 = Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1 := fun _ => rfl
    let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ => ℝ)
    have hmp_e2 : MeasurePreserving e2 volume (volume.prod volume) :=
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
    let G : ℝ × ℝ → ℂ := fun z =>
      ((Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) •
        (((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ p * ((z.1 : ℂ) - (z.2 : ℂ) * Complex.I) ^ q)
    have hG_eq : complexGauss1D p q = ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z) := by
      unfold complexGauss1D
      rw [← integral_prod G (integrable_poly_exp_2d p q), ← hmp_e2.integral_comp' G]
    have hrot_eq : ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 (rot z)) =
        ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z) :=
      (rot.measurePreserving).integral_comp (rot.toHomeomorph.measurableEmbedding)
        (fun z => G (e2 z))
    have hneg : ∀ z : EuclideanSpace ℝ (Fin 2), G (e2 (rot z)) = -G (e2 z) := fun z => by
      have hphase : Complex.exp ((θ : ℂ) * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
        simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)
      have hphase_neg : Complex.exp (-(θ : ℂ) * Complex.I) =
          Real.cos θ - Real.sin θ * Complex.I := by
        have h := Complex.exp_mul_I ((-θ : ℝ) : ℂ)
        simpa [Complex.ofReal_neg, Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg,
          Real.sin_neg, sub_eq_add_neg] using h
      have he2_1 : ∀ w : EuclideanSpace ℝ (Fin 2), (e2 w).1 = w.ofLp 0 := fun _ => rfl
      have he2_2 : ∀ w : EuclideanSpace ℝ (Fin 2), (e2 w).2 = w.ofLp 1 := fun _ => rfl
      have hz1 : ((e2 (rot z)).1 : ℂ) + ((e2 (rot z)).2 : ℂ) * Complex.I =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((e2 z).1 : ℂ) + ((e2 z).2 : ℂ) * Complex.I) := by
        rw [he2_1, he2_2, he2_1, he2_2, hrot0, hrot1, hphase]
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
        linear_combination -(Real.sin θ : ℂ) * (z.ofLp 1 : ℂ) * Complex.I_sq
      have hz2 : ((e2 (rot z)).1 : ℂ) - ((e2 (rot z)).2 : ℂ) * Complex.I =
          Complex.exp (-(θ : ℂ) * Complex.I) *
            (((e2 z).1 : ℂ) - ((e2 z).2 : ℂ) * Complex.I) := by
        rw [he2_1, he2_2, he2_1, he2_2, hrot0, hrot1, hphase_neg]
        simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
        linear_combination -(Real.sin θ : ℂ) * (z.ofLp 1 : ℂ) * Complex.I_sq
      have hnorm : (e2 (rot z)).1 ^ 2 + (e2 (rot z)).2 ^ 2 = (e2 z).1 ^ 2 + (e2 z).2 ^ 2 := by
        rw [he2_1, he2_2, he2_1, he2_2, hrot0, hrot1]
        linear_combination ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) * Real.cos_sq_add_sin_sq θ
      have hsign : Complex.exp ((θ : ℂ) * Complex.I) ^ p *
          Complex.exp (-(θ : ℂ) * Complex.I) ^ q = -1 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        have hne : ((p : ℝ) - (q : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
        have harg : (p : ℂ) * ((θ : ℂ) * Complex.I) + (q : ℂ) * (-(θ : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I := by
          have hreal : ((p : ℝ) - (q : ℝ)) * θ = Real.pi := by
            dsimp only [θ]; field_simp [hne]
          have hc : (((p : ℂ) - (q : ℂ)) * (θ : ℂ)) = (Real.pi : ℂ) := by exact_mod_cast hreal
          linear_combination hc * Complex.I
        rw [harg, Complex.exp_pi_mul_I]
      dsimp only [G]
      rw [hnorm, hz1, hz2, mul_pow, mul_pow]
      rw [show Complex.exp ((θ : ℂ) * Complex.I) ^ p *
            (((e2 z).1 : ℂ) + ((e2 z).2 : ℂ) * Complex.I) ^ p *
            (Complex.exp (-(θ : ℂ) * Complex.I) ^ q *
              (((e2 z).1 : ℂ) - ((e2 z).2 : ℂ) * Complex.I) ^ q) =
          (Complex.exp ((θ : ℂ) * Complex.I) ^ p * Complex.exp (-(θ : ℂ) * Complex.I) ^ q) *
            ((((e2 z).1 : ℂ) + ((e2 z).2 : ℂ) * Complex.I) ^ p *
              (((e2 z).1 : ℂ) - ((e2 z).2 : ℂ) * Complex.I) ^ q) by ring]
      rw [hsign, neg_one_mul, smul_neg]
    rw [hG_eq]
    have hflip : ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z) =
        -(∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z)) := by
      calc
        ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z)
            = ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 (rot z)) := hrot_eq.symm
        _ = ∫ z : EuclideanSpace ℝ (Fin 2), -G (e2 z) :=
          integral_congr_ae (Filter.Eventually.of_forall hneg)
        _ = -(∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z)) := integral_neg _
    have h2 : (2 : ℂ) * ∫ z : EuclideanSpace ℝ (Fin 2), G (e2 z) = 0 := by
      linear_combination hflip
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Real-linear isometry identifying `EuclideanSpace ℂ ι` with `EuclideanSpace ℝ (ι × Bool)`. -/
def complexRealEquiv (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Bool) where
  toFun z := WithLp.toLp 2 fun p => if p.2 then (z.ofLp p.1).im else (z.ofLp p.1).re
  invFun x := WithLp.toLp 2 fun i =>
    ((x.ofLp (i, false) : ℂ) + (x.ofLp (i, true) : ℂ) * Complex.I)
  map_add' _ _ := by ext ⟨i, b⟩; cases b <;> simp
  map_smul' _ _ := by ext ⟨i, b⟩; cases b <;> simp
  left_inv z := by ext i; simp [Complex.re_add_im]
  right_inv x := by ext ⟨i, b⟩; cases b <;> simp
  norm_map' z := by
    change ‖WithLp.toLp 2 (fun p : ι × Bool =>
        if p.2 then (z.ofLp p.1).im else (z.ofLp p.1).re)‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (fun p : ι × Bool =>
        if p.2 then (z.ofLp p.1).im else (z.ofLp p.1).re)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs, sq_abs]
      have hns := Complex.sq_norm (z.ofLp i)
      rw [Complex.normSq_apply] at hns
      linarith
    nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 (fun p : ι × Bool =>
      if p.2 then (z.ofLp p.1).im else (z.ofLp p.1).re))]

/-- Coordinate formula for `(complexRealEquiv ι).symm`. -/
@[simp] theorem complexRealEquiv_symm_apply {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ (ι × Bool)) (i : ι) :
    ((complexRealEquiv ι).symm x).ofLp i =
      (x.ofLp (i, false) : ℂ) + (x.ofLp (i, true) : ℂ) * Complex.I := by
  rfl

/-- Unitary matrix `U ∈ U(ι)` viewed as a real-linear isometry on `EuclideanSpace ℝ (ι × Bool)`. -/
noncomputable def realUnitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Bool) where
  toFun x := complexRealEquiv ι (Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x))
  invFun x := complexRealEquiv ι ((Cslib.Quantum.unitaryEquiv U).symm ((complexRealEquiv ι).symm x))
  map_add' x y := by simp
  map_smul' r x := by
    have hsm : ∀ z : EuclideanSpace ℂ ι,
        Cslib.Quantum.unitaryEquiv U (r • z) = r • Cslib.Quantum.unitaryEquiv U z := fun z => by
      have h1 : (r : ℝ) • z = ((r : ℂ) • z) := rfl
      have h2 : (r : ℝ) • Cslib.Quantum.unitaryEquiv U z =
          ((r : ℂ) • Cslib.Quantum.unitaryEquiv U z) := rfl
      rw [h1, map_smul, ← h2]
    simp [hsm]
  left_inv x := by simp
  right_inv x := by simp
  norm_map' x := by simp

/-- Action formula for `realUnitaryEquiv U`. -/
theorem realUnitaryEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℝ (ι × Bool)) :
    realUnitaryEquiv U x =
      complexRealEquiv ι (Cslib.Quantum.unitaryEquiv U ((complexRealEquiv ι).symm x)) := by
  rfl

/-- Standard complex Gaussian density `(π⁻¹)^|ι| * exp(-‖x‖²)` on `EuclideanSpace ℝ (ι × Bool)`. -/
noncomputable def stdGaussDensity (ι : Type*) [Fintype ι]
    (x : EuclideanSpace ℝ (ι × Bool)) : ℝ :=
  (Real.pi)⁻¹ ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2)

/-- Formula for `stdGaussDensity`. -/
theorem stdGaussDensity_apply (ι : Type*) [Fintype ι] (x : EuclideanSpace ℝ (ι × Bool)) :
    stdGaussDensity ι x = (Real.pi)⁻¹ ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2) := by
  rfl

/-- `stdGaussDensity` is strictly positive everywhere. -/
theorem stdGaussDensity_pos (ι : Type*) [Fintype ι] (x : EuclideanSpace ℝ (ι × Bool)) :
    0 < stdGaussDensity ι x := by
  unfold stdGaussDensity
  exact mul_pos (pow_pos (inv_pos.mpr Real.pi_pos) _) (Real.exp_pos _)

/-- `stdGaussDensity` is invariant under every real-linear isometry. -/
theorem stdGaussDensity_realUnitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℝ (ι × Bool)) :
    stdGaussDensity ι (realUnitaryEquiv U x) = stdGaussDensity ι x := by
  rw [stdGaussDensity_apply, stdGaussDensity_apply, LinearIsometryEquiv.norm_map]

private theorem stdGaussDensity_eq_prod (ι : Type*) [Fintype ι]
    (x : EuclideanSpace ℝ (ι × Bool)) :
    stdGaussDensity ι x =
      ∏ i : ι, (Real.pi)⁻¹ * Real.exp (-((x.ofLp (i, false)) ^ 2 + (x.ofLp (i, true)) ^ 2)) := by
  unfold stdGaussDensity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  congr 2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, Real.norm_eq_abs, sq_abs]
  ring

/-- Complex Gaussian Wick formula:
`∫_{ℂ^ι} (∏_{j : Fin t} z_{a j} \overline{z_{b j}}) dγ_ι(z) = t! · (symProj t ι)_{a, b}`. -/
theorem complexGauss_wick {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (a b : Fin t → ι) :
    (∫ x : EuclideanSpace ℝ (ι × Bool),
        (stdGaussDensity ι x) •
          ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
            star (((complexRealEquiv ι).symm x).ofLp (b j))) =
      (t.factorial : ℂ) * symProj t ι a b := by
  let pCount : ι → ℕ := fun i => #(Finset.univ.filter fun j : Fin t => a j = i)
  let qCount : ι → ℕ := fun i => #(Finset.univ.filter fun j : Fin t => b j = i)
  have hgroup : ∀ z : EuclideanSpace ℂ ι,
      (∏ j : Fin t, z.ofLp (a j) * star (z.ofLp (b j))) =
        ∏ i : ι, (z.ofLp i) ^ (pCount i) * (star (z.ofLp i)) ^ (qCount i) := fun z => by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to (g := a) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.prod_const]
    · rw [← Finset.prod_fiberwise_of_maps_to (g := b) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.prod_const]
  let G1 (i : ι) (u v : ℝ) : ℂ :=
    ((Real.pi)⁻¹ * Real.exp (-(u ^ 2 + v ^ 2))) •
      (((u : ℂ) + (v : ℂ) * Complex.I) ^ (pCount i) *
        ((u : ℂ) - (v : ℂ) * Complex.I) ^ (qCount i))
  have hintegrand : ∀ x : EuclideanSpace ℝ (ι × Bool),
      (stdGaussDensity ι x) •
        (∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
          star (((complexRealEquiv ι).symm x).ofLp (b j))) =
      ∏ i : ι, G1 i (x.ofLp (i, false)) (x.ofLp (i, true)) := fun x => by
    rw [hgroup, stdGaussDensity_eq_prod, Complex.real_smul, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hz : ((complexRealEquiv ι).symm x).ofLp i =
        (x.ofLp (i, false) : ℂ) + (x.ofLp (i, true) : ℂ) * Complex.I := rfl
    have hst : star (((complexRealEquiv ι).symm x).ofLp i) =
        (x.ofLp (i, false) : ℂ) - (x.ofLp (i, true) : ℂ) * Complex.I := by
      rw [hz, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [hst, hz]
    dsimp only [G1]
    rw [Complex.real_smul]
  simp_rw [hintegrand]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := ι × Bool)
  rw [show (∫ x : EuclideanSpace ℝ (ι × Bool),
      ∏ i : ι, G1 i (x.ofLp (i, false)) (x.ofLp (i, true))) =
      ∫ y : ι × Bool → ℝ, ∏ i : ι, G1 i (y (i, false)) (y (i, true)) from
    hmp.integral_comp' (fun y : ι × Bool → ℝ => ∏ i : ι, G1 i (y (i, false)) (y (i, true)))]
  let termIdx (i : ι) := Fin (pCount i + 1) × Fin (qCount i + 1)
  let cTerm (i : ι) (k : termIdx i) : ℂ :=
    (Real.pi⁻¹ : ℂ) * (Nat.choose (pCount i) k.1.val : ℂ) *
      (Nat.choose (qCount i) k.2.val : ℂ) *
      Complex.I ^ (pCount i - k.1.val) * (-Complex.I) ^ (qCount i - k.2.val)
  let uTerm (i : ι) (k : termIdx i) (u : ℝ) : ℂ :=
    ((u ^ (k.1.val + k.2.val) * Real.exp (-u ^ 2) : ℝ) : ℂ)
  let vTerm (i : ι) (k : termIdx i) (v : ℝ) : ℂ :=
    ((v ^ ((pCount i - k.1.val) + (qCount i - k.2.val)) * Real.exp (-v ^ 2) : ℝ) : ℂ)
  have hG1_sum : ∀ (i : ι) (u v : ℝ),
      G1 i u v = ∑ k : termIdx i, cTerm i k * (uTerm i k u * vTerm i k v) := fun i u v => by
    dsimp only [G1, cTerm, uTerm, vTerm]
    rw [add_pow, sub_eq_add_neg, add_pow, Finset.sum_mul, Complex.real_smul, Finset.mul_sum,
      Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [neg_add, Real.exp_add]
    simp only [mul_pow, ← mul_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      pow_add]
    ring
  have hprod_sum : ∀ y : ι × Bool → ℝ,
      (∏ i : ι, G1 i (y (i, false)) (y (i, true))) =
        ∑ K : (i : ι) → termIdx i,
          (∏ i : ι, cTerm i (K i)) *
            ∏ p : ι × Bool,
              if p.2 then vTerm p.1 (K p.1) (y p) else uTerm p.1 (K p.1) (y p) := fun y => by
    simp_rw [hG1_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hint_K : ∀ K : (i : ι) → termIdx i,
      Integrable (fun y : ι × Bool → ℝ =>
        (∏ i : ι, cTerm i (K i)) *
          ∏ p : ι × Bool,
            if p.2 then vTerm p.1 (K p.1) (y p) else uTerm p.1 (K p.1) (y p)) volume := by
    intro K
    refine Integrable.const_mul ?_ _
    change Integrable (fun y : ι × Bool → ℝ =>
      ∏ p : ι × Bool, if p.2 then vTerm p.1 (K p.1) (y p) else uTerm p.1 (K p.1) (y p))
      (Measure.pi fun _ : ι × Bool => (volume : Measure ℝ))
    refine MeasureTheory.Integrable.fintype_prod
      (f := fun (p : ι × Bool) (r : ℝ) =>
        if p.2 then vTerm p.1 (K p.1) r else uTerm p.1 (K p.1) r) fun ⟨i, b⟩ => ?_
    cases b
    · exact Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq _)
    · exact Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq _)
  simp_rw [hprod_sum]
  rw [integral_finsetSum Finset.univ fun K _ => hint_K K]
  have hK_eval : ∀ K : (i : ι) → termIdx i,
      (∫ y : ι × Bool → ℝ,
          (∏ i : ι, cTerm i (K i)) *
            ∏ p : ι × Bool,
              if p.2 then vTerm p.1 (K p.1) (y p) else uTerm p.1 (K p.1) (y p)) =
        ∏ i : ι, cTerm i (K i) * ((∫ u : ℝ, uTerm i (K i) u) * (∫ v : ℝ, vTerm i (K i) v)) := by
    intro K
    rw [integral_const_mul]
    have hpi : (∫ y : ι × Bool → ℝ,
          ∏ p : ι × Bool,
            if p.2 then vTerm p.1 (K p.1) (y p) else uTerm p.1 (K p.1) (y p)) =
        ∏ p : ι × Bool, ∫ r : ℝ,
          if p.2 then vTerm p.1 (K p.1) r else uTerm p.1 (K p.1) r :=
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : ι × Bool => (volume : Measure ℝ))
        (f := fun (p : ι × Bool) (r : ℝ) =>
          if p.2 then vTerm p.1 (K p.1) r else uTerm p.1 (K p.1) r)
    rw [hpi, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [mul_comm]
  simp_rw [hK_eval]
  rw [← Fintype.prod_sum (fun i k =>
    cTerm i k * ((∫ u : ℝ, uTerm i k u) * (∫ v : ℝ, vTerm i k v)))]
  have h1d_recombine : ∀ i : ι,
      (∑ k : termIdx i, cTerm i k * ((∫ u : ℝ, uTerm i k u) * (∫ v : ℝ, vTerm i k v))) =
        complexGauss1D (pCount i) (qCount i) := fun i => by
    have hstep : ∀ k : termIdx i,
        cTerm i k * ((∫ u : ℝ, uTerm i k u) * (∫ v : ℝ, vTerm i k v)) =
          ∫ u : ℝ, ∫ v : ℝ, cTerm i k * (uTerm i k u * vTerm i k v) := fun k => by
      simp_rw [integral_const_mul, integral_mul_const]
    simp_rw [hstep]
    have hint_uv : ∀ k : termIdx i,
        Integrable (fun z : ℝ × ℝ => cTerm i k * (uTerm i k z.1 * vTerm i k z.2))
          (volume.prod volume) := fun k =>
      ((Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq _)).mul_prod
        (Complex.ofRealCLM.integrable_comp (integrable_pow_mul_exp_neg_sq _))).const_mul _
    simp_rw [← integral_prod _ (hint_uv _)]
    rw [← integral_finsetSum Finset.univ fun k _ => hint_uv k]
    have hprod_eq : (∫ z : ℝ × ℝ,
          ∑ k : termIdx i, cTerm i k * (uTerm i k z.1 * vTerm i k z.2) ∂volume.prod volume) =
        ∫ z : ℝ × ℝ, G1 i z.1 z.2 ∂volume.prod volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (hG1_sum i z.1 z.2).symm)
    rw [hprod_eq, integral_prod _ (integrable_poly_exp_2d (pCount i) (qCount i))]
    rfl
  simp_rw [h1d_recombine, complexGauss1D_eq]
  rw [symProj_apply, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)),
    one_mul, card_perm_comp_eq_prod_factorial]

/-- Integrability of any degree-`2t` complex monomial against the standard complex Gaussian. -/
theorem integrable_stdGauss_monomial {ι : Type*} [Fintype ι]
    (t : ℕ) (a b : Fin t → ι) :
    Integrable (fun x : EuclideanSpace ℝ (ι × Bool) =>
      (stdGaussDensity ι x) •
        ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
          star (((complexRealEquiv ι).symm x).ofLp (b j))) volume := by
  classical
  let pCount : ι → ℕ := fun i => #(Finset.univ.filter fun j : Fin t => a j = i)
  let qCount : ι → ℕ := fun i => #(Finset.univ.filter fun j : Fin t => b j = i)
  have hgroup : ∀ z : EuclideanSpace ℂ ι,
      (∏ j : Fin t, z.ofLp (a j) * star (z.ofLp (b j))) =
        ∏ i : ι, (z.ofLp i) ^ (pCount i) * (star (z.ofLp i)) ^ (qCount i) := fun z => by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_fiberwise_of_maps_to (g := a) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.prod_const]
    · rw [← Finset.prod_fiberwise_of_maps_to (g := b) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.prod_const]
  let g : (ι × Bool → ℝ) → ℂ := fun y =>
    (stdGaussDensity ι (WithLp.toLp 2 y)) •
      ∏ j : Fin t, ((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp (a j) *
        star (((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp (b j))
  have hg : Integrable g volume := by
    have hbound : ∀ y : ι × Bool → ℝ,
        ‖g y‖ ≤ (Real.pi)⁻¹ ^ Fintype.card ι *
          ∏ i : ι,
            (((1 + |y (i, false)|) ^ (pCount i + qCount i) * Real.exp (-y (i, false) ^ 2)) *
              ((1 + |y (i, true)|) ^ (pCount i + qCount i) * Real.exp (-y (i, true) ^ 2))) := by
      intro y
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (stdGaussDensity_pos ι _).le, stdGaussDensity_eq_prod,
        hgroup, norm_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr Real.pi_pos.le) _)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      have hz : ((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp i =
          (y (i, false) : ℂ) + (y (i, true) : ℂ) * Complex.I := rfl
      have hnorm_z : ‖((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp i‖ ≤
          (1 + |y (i, false)|) * (1 + |y (i, true)|) := by
        rw [hz]
        calc
          ‖(y (i, false) : ℂ) + (y (i, true) : ℂ) * Complex.I‖
              ≤ ‖(y (i, false) : ℂ)‖ + ‖(y (i, true) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |y (i, false)| + |y (i, true)| := by simp
          _ ≤ (1 + |y (i, false)|) * (1 + |y (i, true)|) := by
            nlinarith [abs_nonneg (y (i, false)), abs_nonneg (y (i, true))]
      rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add, neg_add, Real.exp_add]
      calc
        Real.exp (-y (i, false) ^ 2) * Real.exp (-y (i, true) ^ 2) *
            ‖((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp i‖ ^ (pCount i + qCount i)
            ≤ Real.exp (-y (i, false) ^ 2) * Real.exp (-y (i, true) ^ 2) *
                ((1 + |y (i, false)|) * (1 + |y (i, true)|)) ^ (pCount i + qCount i) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_z _) (by positivity)
        _ = ((1 + |y (i, false)|) ^ (pCount i + qCount i) * Real.exp (-y (i, false) ^ 2)) *
              ((1 + |y (i, true)|) ^ (pCount i + qCount i) * Real.exp (-y (i, true) ^ 2)) := by
          rw [mul_pow]; ring
    have hint_factor : ∀ (m : ℕ),
        Integrable (fun u : ℝ => (1 + |u|) ^ m * Real.exp (-u ^ 2)) volume := fun m => by
      have hsum : (fun u : ℝ => (1 + |u|) ^ m * Real.exp (-u ^ 2)) =
          fun u : ℝ => ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) *
            (|u| ^ k * Real.exp (-u ^ 2)) := by
        funext u; rw [add_comm 1 |u|, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      refine integrable_finsetSum _ fun k _ => ?_
      refine ((integrable_pow_mul_exp_neg_sq k).norm.congr
        (Filter.Eventually.of_forall fun u => ?_)).const_mul _
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hdom : Integrable (fun y : ι × Bool → ℝ =>
        (Real.pi)⁻¹ ^ Fintype.card ι *
          ∏ p : ι × Bool, (1 + |y p|) ^ (pCount p.1 + qCount p.1) * Real.exp (-y p ^ 2))
        volume := by
      refine Integrable.const_mul ?_ _
      change Integrable (fun y : ι × Bool → ℝ =>
          ∏ p : ι × Bool, (1 + |y p|) ^ (pCount p.1 + qCount p.1) * Real.exp (-y p ^ 2))
        (Measure.pi fun _ : ι × Bool => (volume : Measure ℝ))
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun (p : ι × Bool) (u : ℝ) =>
          (1 + |u|) ^ (pCount p.1 + qCount p.1) * Real.exp (-u ^ 2))
        fun p => hint_factor (pCount p.1 + qCount p.1)
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      dsimp only [g]
      have hcont_z : ∀ i : ι, Continuous fun y : ι × Bool → ℝ =>
          ((complexRealEquiv ι).symm (WithLp.toLp 2 y)).ofLp i := fun i =>
        (Complex.continuous_ofReal.comp (continuous_apply (i, false))).add
          ((Complex.continuous_ofReal.comp (continuous_apply (i, true))).mul continuous_const)
      have hcont_d : Continuous fun y : ι × Bool → ℝ => stdGaussDensity ι (WithLp.toLp 2 y) := by
        simp_rw [stdGaussDensity_eq_prod]
        exact continuous_finsetProd _ fun i _ => continuous_const.mul (Real.continuous_exp.comp
          (((continuous_apply (i, false)).pow 2).add ((continuous_apply (i, true)).pow 2)).neg)
      exact hcont_d.smul (continuous_finsetProd _ fun j _ =>
        (hcont_z (a j)).mul (continuous_star.comp (hcont_z (b j))))
    · rw [Fintype.prod_prod_type]
      have heq : (∏ i : ι, ∏ b : Bool,
          (1 + |y (i, b)|) ^ (pCount i + qCount i) * Real.exp (-y (i, b) ^ 2)) =
        ∏ i : ι,
          ((1 + |y (i, false)|) ^ (pCount i + qCount i) * Real.exp (-y (i, false) ^ 2)) *
            ((1 + |y (i, true)|) ^ (pCount i + qCount i) * Real.exp (-y (i, true) ^ 2)) :=
        Finset.prod_congr rfl fun i _ => by simp [mul_comm]
      rw [heq]
      exact hbound y
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := ι × Bool)
  exact (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ι × Bool → ℝ)).symm.measurableEmbedding).mpr hg

/-- Integrability of `‖x‖^(2t)` against the standard complex Gaussian density. -/
theorem integrable_stdGauss_norm_pow {ι : Type*} [Fintype ι] (t : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (ι × Bool) =>
      (stdGaussDensity ι x) • ((‖x‖ : ℂ) ^ (2 * t))) volume := by
  have hexp : ∀ x : EuclideanSpace ℝ (ι × Bool),
      (stdGaussDensity ι x) • ((‖x‖ : ℂ) ^ (2 * t)) =
        ∑ a : Fin t → ι,
          (stdGaussDensity ι x) •
            ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
              star (((complexRealEquiv ι).symm x).ofLp (a j)) := fun x => by
    rw [← Finset.smul_sum]
    congr 1
    have hnorm : ((‖x‖ : ℂ) ^ 2) =
        ∑ i : ι, ((complexRealEquiv ι).symm x).ofLp i *
          star (((complexRealEquiv ι).symm x).ofLp i) := by
      have h1 : ‖(complexRealEquiv ι).symm x‖ = ‖x‖ := (complexRealEquiv ι).symm.norm_map x
      rw [← h1, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [pow_mul, hnorm]
    calc
      (∑ i : ι, ((complexRealEquiv ι).symm x).ofLp i *
            star (((complexRealEquiv ι).symm x).ofLp i)) ^ t
          = ∏ _j : Fin t, ∑ i : ι, ((complexRealEquiv ι).symm x).ofLp i *
              star (((complexRealEquiv ι).symm x).ofLp i) := by simp
      _ = ∑ a : Fin t → ι, ∏ j : Fin t, ((complexRealEquiv ι).symm x).ofLp (a j) *
            star (((complexRealEquiv ι).symm x).ofLp (a j)) := Fintype.prod_sum _
  simp_rw [hexp]
  exact integrable_finsetSum Finset.univ fun a _ => integrable_stdGauss_monomial t a a

/-- Every unit vector in `Qubits n` is the image of `|0^n⟩` under some unitary matrix. -/
theorem exists_unitary_apply_ketZero {n : ℕ} (u : Cslib.Quantum.Qubits n) (hu : ‖u‖ = 1) :
    ∃ V : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      Cslib.Quantum.unitaryEquiv V (ketZero n) = u := by
  let s : Set (Fin n → Bool) := {bitZero n}
  let f : (Fin n → Bool) → Cslib.Quantum.Qubits n := fun _ => u
  have hf_on : Orthonormal ℂ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    have h1 : x₁ = bitZero n := hx₁
    have h2 : x₂ = bitZero n := hx₂
    subst h1; subst h2
    simp [Set.domRestrict_apply, f, inner_self_eq_norm_sq_to_K, hu]
  have hcard : Module.finrank ℂ (Cslib.Quantum.Qubits n) = Fintype.card (Fin n → Bool) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hf_on.exists_orthonormalBasis_extension_of_card_eq hcard
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.of fun row col => (b col).ofLp row
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext c₁ c₂
    have horth := (orthonormal_iff_ite.mp b.orthonormal) c₁ c₂
    simpa [M, Matrix.mul_apply, conjTranspose_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.one_apply, mul_comm] using horth
  refine ⟨⟨M, hM_unit⟩, ?_⟩
  ext row
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, ketZero_apply, M,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (bitZero n)]
  · simp [hb (bitZero n) rfl, f]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2507_18796
