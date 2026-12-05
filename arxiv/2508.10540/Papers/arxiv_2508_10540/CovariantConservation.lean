module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10540.GaugeMetricCouplings
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 4 (Part II): Laws of Covariant Conservation and Matter Current Parcels

Formalizes the unified law of covariant conservation (`\eqref{bil}`–`\eqref{law}`), its
specializations to non-abelian gauge theories (`gauge_covariant_conservation`) and diffeomorphism
metric theories (`diffeo_covariant_conservation`), and the matter current expansion and
on-shell/remainder parcels (`\eqref{278}`–`\eqref{282}`) from Section 4 of Nuno Barros e Sá,
*"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), under standard
Lean axioms.

## Main Definitions and Theorems

* `law_of_covariant_conservation`, `covariant_conservation_onShell`: unified off-shell covariant
  conservation law (`\eqref{law}`) and on-shell vanishing.
* `gauge_covariant_conservation`, `diffeo_covariant_conservation`: non-abelian gauge and
  Levi-Civita metric covariant conservation theorems.
* `matterCurrentExpansion`, `covariantOnShellTerm`,
  `covariantOnShellTerm_eq_zero_of_matter_onShell`,
  `covariantRemainderDivTerm`, `spacetimeDiv_covariantRemainderDivTerm_eq_zero`: matter current
  parcels `Ψ_a^μ` and `S_a^μ` (`\eqref{278}`–`\eqref{282}`) and off-shell divergence vanishing.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private def eCons {D k : ℕ} : (Fin D × (Fin k → Fin D)) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun γ ↦ (γ 0, Fin.tail γ),
   fun _ ↦ Prod.ext (by simp) (by simp), Fin.cons_self_tail⟩

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private def singleParam {D A : ℕ} (a₀ : Fin A) (η : EuclideanSpace ℝ (Fin D) → ℝ) :
    Fin A → EuclideanSpace ℝ (Fin D) → ℝ :=
  fun a y ↦ if a = a₀ then η y else 0

private theorem contDiff_top_singleParam {D A : ℕ} (a₀ : Fin A)
    {η : EuclideanSpace ℝ (Fin D) → ℝ} (hη : ContDiff ℝ ∞ η) (a : Fin A) :
    ContDiff ℝ ∞ (singleParam a₀ η a) := by
  by_cases ha : a = a₀
  · rw [show singleParam a₀ η a = η from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    exact hη
  · rw [show singleParam a₀ η a = fun _ ↦ 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact contDiff_const

private theorem hasCompactSupport_singleParam {D A : ℕ} (a₀ : Fin A)
    {η : EuclideanSpace ℝ (Fin D) → ℝ} (hη : HasCompactSupport η) (a : Fin A) :
    HasCompactSupport (singleParam a₀ η a) := by
  by_cases ha : a = a₀
  · rw [show singleParam a₀ η a = η from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    exact hη
  · rw [show singleParam a₀ η a = 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact HasCompactSupport.zero

private theorem sum_mul_singleParam {D A : ℕ} (F : Fin A → ℝ) (a₀ : Fin A)
    (η : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    (∑ a : Fin A, F a * singleParam a₀ η a x) = F a₀ * η x := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [singleParam, ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [singleParam]

private theorem integral_sum_dep4 {D : ℕ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {δ : γ → Type*} [∀ c, Fintype (δ c)]
    (F : α → β → (c : γ) → δ c → EuclideanSpace ℝ (Fin D) → ℝ)
    (hF : ∀ a b c d, Integrable (F a b c d)) :
    (∫ x, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d x) = ∑ a, ∑ b, ∑ c, ∑ d, ∫ x, F a b c d x := by
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hF _ _ _ _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun _ _ ↦ hF _ _ _ _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hF _ _ _ _]
  exact Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun _ _ ↦ hF _ _ _ _

private theorem integral_localSymmetryVariation_eq_signed {D N_m A m : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (hε_supp : ∀ a, HasCompactSupport (ε a)) :
    (∫ x, ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x) =
      ∫ x, ∑ a : Fin A, (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x) * ε a x := by
  have hI1 : ∀ I a (k : Fin (m + 1)) (μ : Fin k → Fin D),
      Integrable (fun x ↦ (Ψ I x * f I a k μ x) * iteratedPartial μ (ε a) x) := fun I a k μ ↦
    (((hΨ I).continuous.mul (hf I a k μ).continuous).mul
      (contDiff_top_iteratedPartial μ (hε a)).continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_iteratedPartial μ (hε_supp a)).mul_left)
  have hI2 : ∀ I a (k : Fin (m + 1)) (μ : Fin k → Fin D),
      Integrable (fun x ↦ (-1 : ℝ) ^ (k : ℕ) *
        (iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x * ε a x)) := fun I a k μ ↦
    (continuous_const.mul ((contDiff_top_iteratedPartial μ
      ((hΨ I).mul (hf I a k μ))).continuous.mul
      (hε a).continuous)).integrable_of_hasCompactSupport ((hε_supp a).mul_left.mul_left)
  have hL : (fun x ↦ ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x) =
      fun x ↦ ∑ I : Fin N_m, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        (Ψ I x * f I a k μ x) * iteratedPartial μ (ε a) x := funext fun x ↦ by
    simp_rw [localSymmetryVariation_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  have hR : (fun x ↦ ∑ a : Fin A, (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x) * ε a x) =
      fun x ↦ ∑ I : Fin N_m, ∑ a : Fin A, ∑ k : Fin (m + 1), ∑ μ : Fin k → Fin D,
        (-1 : ℝ) ^ (k : ℕ) * (iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x * ε a x) :=
    funext fun x ↦ by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hL, hR, integral_sum_dep4 _ hI1, integral_sum_dep4 _ hI2]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [integral_mul_iteratedPartial_eq_signed μ ((hΨ I).mul (hf I a k μ))
    (hε a) (hε_supp a), ← integral_const_mul]

/-! ### 1. Unified Law of Covariant Conservation -/

/-- **Law of Covariant Conservation (`main.tex:247-256`, Eqs. `\eqref{bil}` and `\eqref{law}`)**:
if the matter action invariance identity
`∂_μ (\sum_a \mathcal{J}_a^μ ε^a - J_m^μ) - \sum_a (D_Jcov a) ε^a + \sum_I Ψ^I δφ_I = 0`
holds for every compactly supported smooth `ε`, then identically off-shell
`D_Jcov a x = ∑_{I,k} (-1)^k ∂_{μ_k} ⋯ ∂_{μ_1} (Ψ^I f_{Ia}^{μ_k … μ_1})`. -/
theorem law_of_covariant_conservation {D N_m A m : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hJcov : ∀ a μ, ContDiff ℝ 1 (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∃ J_m : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ μ, ContDiff ℝ 1 (J_m μ)) ∧ (∀ μ, HasCompactSupport (J_m μ)) ∧
        ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y - J_m μ y) x -
          ∑ a : Fin A, D_Jcov a x * ε a x +
          ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (a₀ : Fin A) (x₀ : EuclideanSpace ℝ (Fin D)) :
    D_Jcov a₀ x₀ = ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x₀ := by
  have hRHS_cd : ∀ a, ContDiff ℝ ∞ (fun y ↦ ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ∑ μ : Fin k → Fin D, iteratedPartial μ (fun z ↦ Ψ I z * f I a k μ z) y) := fun a ↦
    ContDiff.sum fun I _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul <|
      ContDiff.sum fun μ _ ↦ contDiff_top_iteratedPartial μ ((hΨ I).mul (hf I a k μ))
  refine sub_eq_zero.mp (eq_zero_of_forall_integral_mul_compactSupport_eq_zero
    ((hD a₀).sub (hRHS_cd a₀).continuous) (fun η hη_cd hη_supp ↦ ?_) x₀)
  let ε := singleParam a₀ η
  have hε_cd := contDiff_top_singleParam a₀ hη_cd
  have hε_supp := hasCompactSupport_singleParam a₀ hη_supp
  obtain ⟨J_m, hJm_cd, hJm_supp, hid⟩ := hinv ε hε_cd hε_supp
  let V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y - J_m μ y
  have hV_cd : ∀ μ, ContDiff ℝ 1 (V μ) := fun μ ↦
    (ContDiff.sum fun a _ ↦ (hJcov a μ).mul ((hε_cd a).of_le (by simp))).sub (hJm_cd μ)
  have hV_supp : ∀ μ, HasCompactSupport (V μ) := fun μ ↦ by
    have hs : HasCompactSupport (fun y ↦ ∑ a : Fin A, Jcov a μ y * ε a y) := by
      rw [show (fun y ↦ ∑ a : Fin A, Jcov a μ y * ε a y) = ∑ a : Fin A, fun y ↦
          Jcov a μ y * ε a y from by ext y; simp]
      exact HasCompactSupport.finset_sum fun a _ ↦ (hε_supp a).mul_left
    exact hs.sub (hJm_supp μ)
  have hD_int : Integrable (fun x ↦ ∑ a : Fin A, D_Jcov a x * ε a x) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      ((hD a).mul (hε_cd a).continuous).integrable_of_hasCompactSupport (hε_supp a).mul_left
  have hΨ_int : Integrable (fun x ↦ ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x) := by
    simp_rw [localSymmetryVariation_apply, Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun I _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun μ _ ↦
        ((hΨ I).continuous.mul ((hf I a k μ).continuous.mul
          (contDiff_top_iteratedPartial μ (hε_cd a)).continuous)).integrable_of_hasCompactSupport
          ((hasCompactSupport_iteratedPartial μ (hε_supp a)).mul_left.mul_left)
  have hV_int : Integrable (spacetimeDiv V) := by
    rw [show spacetimeDiv V = fun y ↦ ∑ μ : Fin D, partialDeriv μ (V μ) y from by
      ext y; simp [spacetimeDiv_apply]]
    exact integrable_finsetSum Finset.univ fun μ _ ↦
      (continuous_partialDeriv μ (hV_cd μ)).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv μ (hV_supp μ))
  have h0 : ∫ x, (spacetimeDiv V x - ∑ a : Fin A, D_Jcov a x * ε a x +
      ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x) = 0 := by
    change ∫ x, (fun y ↦ spacetimeDiv V y - ∑ a : Fin A, D_Jcov a y * ε a y +
      ∑ I : Fin N_m, Ψ I y * localSymmetryVariation f ε I y) x = 0
    rw [funext hid, integral_zero]
  have hint_eq : (∫ x, ∑ a : Fin A, D_Jcov a x * ε a x) =
      ∫ x, ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x := by
    have hdiv0 := integral_spacetimeDiv_eq_zero_of_hasCompactSupport hV_cd hV_supp
    have hadd : ∫ x, (spacetimeDiv V x - ∑ a : Fin A, D_Jcov a x * ε a x) +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x =
        (∫ x, spacetimeDiv V x - ∑ a : Fin A, D_Jcov a x * ε a x) +
          ∫ x, ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x :=
      integral_add (hV_int.sub hD_int) hΨ_int
    have hsub : ∫ x, spacetimeDiv V x - ∑ a : Fin A, D_Jcov a x * ε a x =
        (∫ x, spacetimeDiv V x) - ∫ x, ∑ a : Fin A, D_Jcov a x * ε a x :=
      integral_sub hV_int hD_int
    linarith
  rw [integral_localSymmetryVariation_eq_signed hΨ hf hε_cd hε_supp] at hint_eq
  have hL : (fun x ↦ ∑ a : Fin A, D_Jcov a x * ε a x) = fun x ↦ D_Jcov a₀ x * η x :=
    funext fun x ↦ sum_mul_singleParam (fun a ↦ D_Jcov a x) a₀ η x
  have hR : (fun x ↦ ∑ a : Fin A, (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x) * ε a x) =
      fun x ↦ (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x :=
    funext fun x ↦ sum_mul_singleParam _ a₀ η x
  change ∫ x, (D_Jcov a₀ x - ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x = 0
  rw [show (fun x ↦ (D_Jcov a₀ x - ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x) =
      fun x ↦ D_Jcov a₀ x * η x - (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x from
      funext fun x ↦ sub_mul _ _ _,
    integral_sub (f := fun x ↦ D_Jcov a₀ x * η x)
      (g := fun x ↦ (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x)
      (((hD a₀).mul hη_cd.continuous).integrable_of_hasCompactSupport hη_supp.mul_left)
      (((hRHS_cd a₀).continuous.mul hη_cd.continuous).integrable_of_hasCompactSupport
        hη_supp.mul_left)]
  have hint_eq' : (∫ x, D_Jcov a₀ x * η x) =
      ∫ x, (∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x) * η x := by
    rw [← hL, ← hR]; exact hint_eq
  rw [hint_eq', sub_self]

/-- **On-shell covariant conservation**: when the matter fields are on-shell (`∀ I x, Ψ I x = 0`),
the covariantly conserved current satisfies `D_Jcov a x = 0` everywhere (`main.tex:253`). -/
theorem covariant_conservation_onShell {D N_m A m : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hJcov : ∀ a μ, ContDiff ℝ 1 (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∃ J_m : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ μ, ContDiff ℝ 1 (J_m μ)) ∧ (∀ μ, HasCompactSupport (J_m μ)) ∧
        ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y - J_m μ y) x -
          ∑ a : Fin A, D_Jcov a x * ε a x +
          ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (hon : ∀ I x, Ψ I x = 0) (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) : D_Jcov a x = 0 := by
  rw [law_of_covariant_conservation hΨ hf hJcov hD hinv a x]
  refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_eq_zero fun μ _ ↦ by
    rw [show (fun y ↦ Ψ I y * f I a k μ y) = 0 from funext fun y ↦ by
      change Ψ I y * f I a k μ y = 0; rw [hon I y, zero_mul], iteratedPartial_zero], mul_zero]

/-- **Non-abelian gauge covariant conservation law**: specializing `law_of_covariant_conservation`
to a matter Lagrangian `L_m(A, φ_m)` with `A_field` gauge fields and `Jcov = δL_m / δA`. -/
theorem gauge_covariant_conservation {D N_m A m : ℕ}
    (g_coup : ℝ) (C : Fin A → Fin A → Fin A → ℝ)
    {A_field : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hA : ∀ b μ, Continuous (A_field b μ)) (hJcov : ∀ a μ, ContDiff ℝ 1 (Jcov a μ))
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∃ J_m : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ μ, ContDiff ℝ 1 (J_m μ)) ∧ (∀ μ, HasCompactSupport (J_m μ)) ∧
        ∀ x, ∑ a : Fin A, ∑ μ : Fin D, Jcov a μ x * gaugeCovariantDeriv g_coup C A_field ε μ a x +
          ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x - spacetimeDiv J_m x = 0)
    (a₀ : Fin A) (x₀ : EuclideanSpace ℝ (Fin D)) :
    gaugeCovariantDiv g_coup C A_field Jcov a₀ x₀ =
      ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x₀ := by
  have hD : ∀ a, Continuous (gaugeCovariantDiv g_coup C A_field Jcov a) := fun a ↦
    (continuous_finsetSum Finset.univ fun μ _ ↦ continuous_partialDeriv μ (hJcov a μ)).sub
      (continuous_const.mul <| continuous_finsetSum Finset.univ fun μ _ ↦
        continuous_finsetSum Finset.univ fun b _ ↦ continuous_finsetSum Finset.univ fun c _ ↦
          ((continuous_const.mul (hA b μ)).mul (hJcov c μ).continuous))
  refine law_of_covariant_conservation hΨ hf hJcov hD (fun ε hε_cd hε_supp ↦ ?_) a₀ x₀
  obtain ⟨J_m, hJm_cd, hJm_supp, hid⟩ := hinv ε hε_cd hε_supp
  refine ⟨J_m, hJm_cd, hJm_supp, fun x ↦ ?_⟩
  have hpair := gauge_pairing_eq_div_sub_covariantDiv g_coup C A_field Jcov ε
    (fun a μ ↦ (hJcov a μ).differentiable (by simp) x)
    (fun a ↦ (hε_cd a).differentiable (by simp) x)
  have hdiv_sub :
      spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y - J_m μ y) x =
        spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y) x - spacetimeDiv J_m x :=
    spacetimeDiv_sub
      (fun μ ↦ DifferentiableAt.fun_sum fun a _ ↦
        ((hJcov a μ).mul ((hε_cd a).of_le (by simp))).differentiable (by simp) x)
      (fun μ ↦ (hJm_cd μ).differentiable (by simp) x)
  linarith [hid x]

/-- **Diffeomorphism covariant conservation law**: specializing `law_of_covariant_conservation` to
a diffeomorphism-invariant matter action with metric `g`, symmetric `E_g`, and Levi-Civita
covariant divergence of `metricCovariantCurrent g E_g`. -/
theorem diffeo_covariant_conservation {D N_m m : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {E_g : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin D → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hsymm : ∀ y, (g y).toBilinForm.IsSymm)
    (hnd : ∀ y, (g y).toBilinForm.Nondegenerate) (hE : ∀ μ ν, ContDiff ℝ ∞ (E_g μ ν))
    (hEsymm : ∀ μ ν y, E_g μ ν y = E_g ν μ y) (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I))
    (hf : ∀ I χ k μ, ContDiff ℝ ∞ (f I χ k μ))
    (hinv : ∀ ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ χ, ContDiff ℝ ∞ (ε χ)) → (∀ χ, HasCompactSupport (ε χ)) →
      ∃ J_m : Fin D → EuclideanSpace ℝ (Fin D) → ℝ,
        (∀ μ, ContDiff ℝ 1 (J_m μ)) ∧ (∀ μ, HasCompactSupport (J_m μ)) ∧
        ∀ x, ∑ μ : Fin D, ∑ ν : Fin D, E_g μ ν x * diffeoMetricVariation g ε μ ν x +
          ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x - spacetimeDiv J_m x = 0)
    (χ₀ : Fin D) (x₀ : EuclideanSpace ℝ (Fin D)) :
    tensorDensityCovariantDiv g (metricCovariantCurrent g E_g) χ₀ x₀ =
      ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
        ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I χ₀ k μ y) x₀ := by
  have hJcov := contDiff_top_metricCovariantCurrent hg hE
  have hD : ∀ χ, Continuous (tensorDensityCovariantDiv g (metricCovariantCurrent g E_g) χ) :=
    fun χ ↦ (contDiff_top_spacetimeDiv (hJcov χ)).continuous.sub
      (continuous_finsetSum Finset.univ fun μ _ ↦ continuous_finsetSum Finset.univ fun ρ _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) ρ).continuous.comp
          (((contDiff_iff_contDiffAt.mpr fun y ↦
            TauCeti.Manifold.contDiffAt_christoffelSecondKind (n := (0 : WithTop ℕ∞))
              (hg.contDiffAt) (by simp) (hnd y)).continuous.clm_apply
            continuous_const).clm_apply continuous_const)).mul (hJcov ρ μ).continuous))
  refine law_of_covariant_conservation hΨ hf (fun χ μ ↦ (hJcov χ μ).of_le (by simp)) hD
    (fun ε hε_cd hε_supp ↦ ?_) χ₀ x₀
  obtain ⟨J_m, hJm_cd, hJm_supp, hid⟩ := hinv ε hε_cd hε_supp
  refine ⟨J_m, hJm_cd, hJm_supp, fun x ↦ ?_⟩
  have hpair := metric_pairing_eq_div_sub_covariantDiv E_g ε (hg.differentiable (by simp) x)
    (Eventually.of_forall hsymm) (hnd x) (fun μ ν ↦ hEsymm μ ν x)
    (fun χ μ ↦ (hJcov χ μ).differentiable (by simp) x)
    (fun χ ↦ (hε_cd χ).differentiable (by simp) x)
  have hdiv_sub :
      spacetimeDiv (fun μ y ↦ ∑ χ : Fin D, metricCovariantCurrent g E_g χ μ y * ε χ y -
          J_m μ y) x =
        spacetimeDiv (fun μ y ↦ ∑ χ : Fin D, metricCovariantCurrent g E_g χ μ y * ε χ y) x -
          spacetimeDiv J_m x :=
    spacetimeDiv_sub
      (fun μ ↦ DifferentiableAt.fun_sum fun χ _ ↦
        ((hJcov χ μ).mul (hε_cd χ)).differentiable (by simp) x)
      (fun μ ↦ (hJm_cd μ).differentiable (by simp) x)
  linarith [hid x]

/-! ### 2. Matter Current Expansion and On-Shell / Remainder Parcels -/

/-- Expansion `J_m^{μ_0}(ε) = ∑_a ∑_{i=0}^P j_a^{μ_i … μ_0} ∂_{μ_i} ⋯ ∂_{μ_1} ε^a`
of the matter Noether current in derivatives of the symmetry parameters `ε^a`. -/
noncomputable def matterCurrentExpansion {D A P : ℕ}
    (jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
    jCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x

/-- Pointwise evaluation equation for `matterCurrentExpansion`. -/
theorem matterCurrentExpansion_apply {D A P : ℕ}
    (jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    matterCurrentExpansion jCoeff ε μ₀ x = ∑ a : Fin A, ∑ i : Fin (P + 1),
      ∑ α : Fin i.1 → Fin D, jCoeff a i (Fin.snoc α μ₀) x * iteratedPartial α (ε a) x := rfl

/-- Equation-of-motion parcel `Ψ_a^μ` in Eq. (278):
`Ψ_a^μ = ∑_{j=0}^{m-1} (-1)^j ∂_{ν_j} ⋯ ∂_{ν_1} (∑_I Ψ^I f_{Ia}^{μ ν_j … ν_1})`. -/
noncomputable def covariantOnShellTerm {D N_m A m : ℕ}
    (Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j : Fin m, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
    iteratedPartial ν (fun y ↦ ∑ I : Fin N_m, Ψ I y *
      f I a ⟨j.1 + 1, by omega⟩ (Fin.cons μ ν) y) x

/-- Pointwise evaluation equation for `covariantOnShellTerm` (Eq. 278). -/
theorem covariantOnShellTerm_apply {D N_m A m : ℕ}
    (Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    covariantOnShellTerm Ψ f a μ x = ∑ j : Fin m, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
      iteratedPartial ν (fun y ↦ ∑ I : Fin N_m, Ψ I y *
        f I a ⟨j.1 + 1, by omega⟩ (Fin.cons μ ν) y) x := rfl

/-- On-shell vanishing (`main.tex:281`): whenever all matter equations of motion vanish
(`∀ I x, Ψ I x = 0`), `covariantOnShellTerm Ψ f a μ x = 0` everywhere. -/
theorem covariantOnShellTerm_eq_zero_of_matter_onShell {D N_m A m : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    (f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (hon : ∀ I x, Ψ I x = 0) (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    covariantOnShellTerm Ψ f a μ x = 0 := by
  rw [covariantOnShellTerm_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_eq_zero fun ν _ ↦ by
    rw [show (fun y ↦ ∑ I : Fin N_m, Ψ I y * f I a ⟨j.1 + 1, by omega⟩ (Fin.cons μ ν) y) = 0 from
      funext fun y ↦ Finset.sum_eq_zero fun I _ ↦ by rw [hon I y, zero_mul],
      iteratedPartial_zero], mul_zero]

/-- Off-shell divergence-free parcel `S_a^μ` in Eq. (279):
`S_a^μ = ∑_{j=1}^P (-1)^j ∂_{ν_j} ⋯ ∂_{ν_1} R_a^{μ ν_j … ν_1}`. -/
noncomputable def covariantRemainderDivTerm {D A P : ℕ}
    (jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j : Fin P, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν
    (fun y ↦ remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ ν)) x

/-- Pointwise evaluation equation for `covariantRemainderDivTerm` (Eq. 279). -/
theorem covariantRemainderDivTerm_apply {D A P : ℕ}
    (jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    covariantRemainderDivTerm jCoeff a μ x = ∑ j : Fin P, (-1 : ℝ) ^ (j.1 + 1) *
      ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν (fun y ↦
        remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ ν)) x := rfl

/-- **Off-shell divergence vanishing of `S_a^μ` (`main.tex:282`)**: for ANY smooth `jCoeff`,
`∂_μ S_a^μ = 0` identically off-shell because `symmetrizeTensor (remainderTensor ...) = 0`. -/
theorem spacetimeDiv_covariantRemainderDivTerm_eq_zero {D A P : ℕ}
    {jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ)) (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (covariantRemainderDivTerm jCoeff a) x = 0 := by
  have hrem_cd : ∀ (i : Fin (P + 1)) (γ : Fin (i.1 + 1) → Fin D),
      ContDiff ℝ ∞ (fun y ↦ remainderTensor (fun δ ↦ jCoeff a i δ y) γ) := fun i γ ↦
    (hj a i γ).sub (contDiff_const.mul <| ContDiff.sum fun σ _ ↦ hj a i (γ ∘ σ))
  rw [spacetimeDiv_apply]
  have hμ : ∀ μ : Fin D, partialDeriv μ (covariantRemainderDivTerm jCoeff a μ) x =
      ∑ j : Fin P, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial (Fin.cons μ ν) (fun y ↦
          remainderTensor (fun δ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ δ y) (Fin.cons μ ν)) x :=
    fun μ ↦ by
      rw [show covariantRemainderDivTerm jCoeff a μ = fun y ↦ ∑ j : Fin P, (-1 : ℝ) ^ (j.1 + 1) *
            ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν (fun z ↦
              remainderTensor (fun δ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ δ z) (Fin.cons μ ν)) y from
          funext fun y ↦ covariantRemainderDivTerm_apply jCoeff a μ y,
        partialDeriv_univ μ fun j ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
          contDiff_top_iteratedPartial ν (hrem_cd ⟨j.1 + 1, by omega⟩ (Fin.cons μ ν))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv_const_mul, partialDeriv_univ μ fun ν ↦
        contDiff_top_iteratedPartial ν (hrem_cd ⟨j.1 + 1, by omega⟩ (Fin.cons μ ν))]; rfl
  simp_rw [hμ]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum, show (∑ μ : Fin D, ∑ ν : Fin (j.1 + 1) → Fin D,
      iteratedPartial (Fin.cons μ ν) (fun y ↦
        remainderTensor (fun δ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ δ y) (Fin.cons μ ν)) x) =
      ∑ γ : Fin (j.1 + 2) → Fin D, iteratedPartial γ (fun y ↦
        remainderTensor (fun δ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ δ y) γ) x from by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv eCons _ _ fun _ ↦ rfl,
    sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero
      (fun γ : Fin (j.1 + 2) → Fin D ↦ hrem_cd ⟨j.1 + 1, by omega⟩ γ)
      (fun y γ ↦ symmetrizeTensor_remainderTensor _ γ) x, mul_zero]

end Papers.arxiv_2508_10540
