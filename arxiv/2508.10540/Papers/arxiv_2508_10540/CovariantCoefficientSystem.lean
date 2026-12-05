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

public import Papers.arxiv_2508_10540.CovariantConservation
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Section 4 (Part III): Substituted Invariance and Covariant Coefficient System

Formalizes the substitution of the covariant conservation law back into the matter invariance
identity (`\eqref{259}`–`\eqref{265}`) and derives the symmetric recurrence equations for the
shifted matter current coefficients `j_a^μ - \mathcal{J}_a^μ` (`\eqref{269}`–`\eqref{270}`) from
Section 4 of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `substituted_matter_invariance_eq`: eliminates the `i = 0` term `Ψ^I f_{Ia} ε^a` in favor of
  higher derivatives and shifts `j_a^μ ↦ j_a^μ - \mathcal{J}_a^μ`.
* `cov_jetCoeff_sym_equation`: symmetrized coefficient recurrence equations for the shifted
  matter current at all orders `0 ≤ i ≤ P`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private theorem partialDeriv_univ {D : ℕ} {ι : Type*} [Fintype ι] (ν : Fin D)
    {F : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv ν (fun y ↦ ∑ i, F i y) x = ∑ i, partialDeriv ν (F i) x :=
  partialDeriv_sum ν Finset.univ fun i _ ↦ (hF i).differentiable (by simp) x

private theorem sum_fin_nat_eq_elim0 {D n : ℕ} (hn : n = 0) (f : (Fin n → Fin D) → ℝ) :
    (∑ α : Fin n → Fin D, f α) = f (Fin.elim0 ∘ finCongr hn) := by
  subst hn
  exact Finset.sum_eq_single Fin.elim0 (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private theorem iteratedPartial_elim0_comp {D n : ℕ} (hn : n = 0)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.elim0 ∘ finCongr hn) f x = f x := by
  subst hn; rfl

private theorem sum_fin0_snoc_mul_aux {D n : ℕ} (hn : n = 0) (μ₀ : Fin D)
    (F : (Fin (n + 1) → Fin D) → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    (∑ α : Fin n → Fin D, F (Fin.snoc α μ₀) * iteratedPartial α f x) =
      F (fun _ ↦ μ₀) * f x := by
  subst hn
  rw [Finset.sum_eq_single Fin.elim0 (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hsn : Fin.snoc (Fin.elim0 : Fin 0 → Fin D) μ₀ = fun _ ↦ μ₀ :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hsn, iteratedPartial_zero_order]

private theorem sum_fin0_snoc_mul {D K : ℕ} (μ₀ : Fin D)
    (F : (Fin ((0 : Fin (K + 1)).1 + 1) → Fin D) → ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    (∑ α : Fin (0 : Fin (K + 1)).1 → Fin D, F (Fin.snoc α μ₀) * iteratedPartial α f x) =
      F (fun _ ↦ μ₀) * f x :=
  sum_fin0_snoc_mul_aux (Fin.val_zero _) μ₀ F f x

private theorem sum_fin0_iteratedPartial_val_zero {D K : ℕ}
    (F : (Fin (0 : Fin (K + 1)).1 → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    (∑ μ : Fin (0 : Fin (K + 1)).1 → Fin D, iteratedPartial μ (F μ) x) = F Fin.elim0 x := by
  change (∑ μ : Fin 0 → Fin D, iteratedPartial μ (F μ) x) = F Fin.elim0 x
  rw [Finset.sum_eq_single Fin.elim0 (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rfl

private theorem sum_fin_lt_eq {n m : ℕ} (hmn : m ≤ n) (G : ℕ → ℝ) :
    (∑ k : Fin n, if k.1 < m then G k.1 else 0) = ∑ k : Fin m, G k.1 := by
  have hL : (∑ k : Fin n, if k.1 < m then G k.1 else 0) =
      ∑ k ∈ Finset.range n, if k < m then G k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
  have hR : (∑ k : Fin m, G k.1) = ∑ k ∈ Finset.range m, if k < m then G k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  rw [hL, hR]
  exact (Finset.sum_subset (Finset.range_mono hmn) fun k _ hk ↦ by
    simp [show ¬k < m from fun h ↦ hk (Finset.mem_range.mpr h)]).symm

private def eSnoc {D k : ℕ} : ((Fin k → Fin D) × Fin D) ≃ (Fin (k + 1) → Fin D) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun γ ↦ (Fin.init γ, γ (Fin.last k)),
   fun _ ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp), Fin.snoc_init_self⟩

private theorem iteratedPartial_snoc_eq_cons_local {D k : ℕ} (α : Fin k → Fin D) (ν : Fin D)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : ContDiff ℝ ∞ g) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.snoc α ν) g x = iteratedPartial (Fin.cons ν α) g x := by
  let σ : Equiv.Perm (Fin (k + 1)) :=
    ⟨Fin.lastCases 0 Fin.succ, Fin.cases (Fin.last k) Fin.castSucc,
     fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
     fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i⟩
  rw [show Fin.snoc α ν = Fin.cons ν α ∘ σ from by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [σ]]
  exact iteratedPartial_comp_perm (Fin.cons ν α) σ hg x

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

private theorem singleParam_self {D A : ℕ} (a₀ : Fin A) (η : EuclideanSpace ℝ (Fin D) → ℝ) :
    singleParam a₀ η a₀ = η := by
  ext y; simp [singleParam]

private theorem iteratedPartial_singleParam_ne {D A j : ℕ} {a a₀ : Fin A} (ha : a ≠ a₀)
    (η : EuclideanSpace ℝ (Fin D) → ℝ) (α : Fin j → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial α (singleParam a₀ η a) x = 0 := by
  rw [show singleParam a₀ η a = 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha,
    iteratedPartial_zero]

private theorem sum_mul_singleParam {D A : ℕ} (F : Fin A → ℝ) (a₀ : Fin A)
    (η : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    (∑ a : Fin A, F a * singleParam a₀ η a x) = F a₀ * η x := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [singleParam, ha])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [singleParam]

private theorem cov_tensor_congr {D K : ℕ} {T : (k : Fin K) → (Fin (k.1 + 1) → Fin D) → ℝ}
    {k₁ k₂ : Fin K} (hk : k₁.1 = k₂.1) {γ₁ : Fin (k₁.1 + 1) → Fin D}
    {γ₂ : Fin (k₂.1 + 1) → Fin D} (hγ : γ₁ = γ₂ ∘ finCongr (by omega)) : T k₁ γ₁ = T k₂ γ₂ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk; subst hγ; rfl

/-- **Substituted matter invariance identity (`main.tex:259-265`)**: plugging the law of
covariant conservation (Eq. 253) back into Eq. (247) eliminates the undifferentiated
`i = 0` term `Ψ^I f_{Ia} ε^a`, replacing it by `(-1)^i ∂_{μ_{i+1}}…∂_{μ_1}(Ψ^I f_{Ia}) ε^a`
and shifting `j_a^μ ↦ j_a^μ - \mathcal{J}_a^μ` (Eqs. 269–270). -/
theorem substituted_matter_invariance_eq {D N_m A m P : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hJcov : ∀ a μ, ContDiff ℝ 1 (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
          matterCurrentExpansion jCoeff ε μ y) x -
        ∑ a : Fin A, D_Jcov a x * ε a x +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    (hε : ∀ a, ContDiff ℝ ∞ (ε a)) (hε_supp : ∀ a, HasCompactSupport (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    let jModified : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
        EuclideanSpace ℝ (Fin D) → ℝ :=
      fun a i γ y ↦ if i.1 = 0 then jCoeff a i γ y - Jcov a (γ 0) y else jCoeff a i γ y
    spacetimeDiv (matterCurrentExpansion jModified ε) x =
      (∑ a : Fin A, (∑ I : Fin N_m, ∑ i : Fin m, (-1 : ℝ) ^ i.1 *
          ∑ α : Fin (i.1 + 1) → Fin D,
            iteratedPartial α (fun y ↦ Ψ I y * f I a ⟨i.1 + 1, by omega⟩ α y) x) * ε a x) +
        ∑ a : Fin A, ∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
          (∑ I : Fin N_m, Ψ I x * f I a ⟨i.1 + 1, by omega⟩ α x) * iteratedPartial α (ε a) x := by
  intro jModified
  have hlaw : ∀ a₀, D_Jcov a₀ x = ∑ I : Fin N_m, ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
      ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a₀ k μ y) x := fun a₀ ↦
    law_of_covariant_conservation hΨ hf hJcov hD (fun ε' hε' hsupp' ↦
      ⟨matterCurrentExpansion jCoeff ε',
        fun μ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun α _ ↦
          ((hj a i (Fin.snoc α μ)).mul (contDiff_top_iteratedPartial α (hε' a))).of_le (by simp),
        fun μ ↦ by
          rw [show matterCurrentExpansion jCoeff ε' μ = ∑ a : Fin A, ∑ i : Fin (P + 1),
              ∑ α : Fin i.1 → Fin D,
                fun y ↦ jCoeff a i (Fin.snoc α μ) y * iteratedPartial α (ε' a) y from by
            ext y; simp [matterCurrentExpansion_apply]]
          exact HasCompactSupport.finset_sum fun a _ ↦ HasCompactSupport.finset_sum fun i _ ↦
            HasCompactSupport.finset_sum fun α _ ↦
              (hasCompactSupport_iteratedPartial α (hsupp' a)).mul_left,
        hinv ε' hε' hsupp'⟩) a₀ x
  have hmod_eq : ∀ μ₀ y, matterCurrentExpansion jModified ε μ₀ y =
      matterCurrentExpansion jCoeff ε μ₀ y - ∑ a : Fin A, Jcov a μ₀ y * ε a y := fun μ₀ y ↦ by
    simp only [matterCurrentExpansion_apply, Fin.sum_univ_succ]
    have h0 : ∀ a : Fin A, (∑ α : Fin (0 : Fin (P + 1)).1 → Fin D,
          jModified a 0 (Fin.snoc α μ₀) y * iteratedPartial α (ε a) y) =
        (∑ α : Fin (0 : Fin (P + 1)).1 → Fin D,
          jCoeff a 0 (Fin.snoc α μ₀) y * iteratedPartial α (ε a) y) - Jcov a μ₀ y * ε a y :=
      fun a ↦ by
        rw [sum_fin0_snoc_mul (K := P) μ₀ (fun γ ↦ jModified a 0 γ y) (ε a) y,
          sum_fin0_snoc_mul (K := P) μ₀ (fun γ ↦ jCoeff a 0 γ y) (ε a) y]
        dsimp only [jModified]
        simp only [Fin.val_zero, ↓reduceIte]
        ring
    have htail : ∀ (a : Fin A) (i : Fin P), (∑ α : Fin i.succ.1 → Fin D,
          jModified a i.succ (Fin.snoc α μ₀) y * iteratedPartial α (ε a) y) =
        ∑ α : Fin i.succ.1 → Fin D,
          jCoeff a i.succ (Fin.snoc α μ₀) y * iteratedPartial α (ε a) y := fun a i ↦
      Finset.sum_congr rfl fun α _ ↦ by dsimp only [jModified]; simp [Fin.val_succ]
    simp_rw [h0, htail, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hdiv_mod : spacetimeDiv (matterCurrentExpansion jModified ε) x =
      -spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
        matterCurrentExpansion jCoeff ε μ y) x := by
    rw [show matterCurrentExpansion jModified ε = fun μ y ↦ -(∑ a : Fin A, Jcov a μ y * ε a y -
        matterCurrentExpansion jCoeff ε μ y) from by ext μ y; rw [hmod_eq μ y]; ring,
      spacetimeDiv_neg]
  have hEL : ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x =
      (∑ a : Fin A, (∑ I : Fin N_m, Ψ I x * f I a 0 Fin.elim0 x) * ε a x) +
        ∑ a : Fin A, ∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
          (∑ I : Fin N_m, Ψ I x * f I a ⟨i.1 + 1, by omega⟩ α x) *
            iteratedPartial α (ε a) x := by
    simp_rw [localSymmetryVariation_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hs : ∀ a : Fin A, (∑ I : Fin N_m, ∑ k : Fin (m + 1), ∑ α : Fin k.1 → Fin D,
          Ψ I x * (f I a k α x * iteratedPartial α (ε a) x)) =
        (∑ I : Fin N_m, Ψ I x * f I a 0 Fin.elim0 x) * ε a x +
          ∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
            (∑ I : Fin N_m, Ψ I x * f I a ⟨i.1 + 1, by omega⟩ α x) *
              iteratedPartial α (ε a) x := fun a ↦ by
      rw [Finset.sum_comm, Fin.sum_univ_succ]; congr 1
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hs0 : (∑ α : Fin (0 : Fin (m + 1)).1 → Fin D,
            Ψ I x * (f I a 0 α x * iteratedPartial α (ε a) x)) =
            Ψ I x * f I a 0 Fin.elim0 x * ε a x := by
          change (∑ α : Fin 0 → Fin D,
            Ψ I x * (f I a 0 α x * iteratedPartial α (ε a) x)) = _
          rw [Finset.sum_eq_single Fin.elim0
            (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          rw [iteratedPartial_zero_order]; ring
        exact hs0
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ ↦ by
          change Ψ I x * (f I a ⟨i.1 + 1, by omega⟩ α x * iteratedPartial α (ε a) x) = _; ring
    simp_rw [hs, Finset.sum_add_distrib]
  have hD_exp : ∑ a : Fin A, D_Jcov a x * ε a x =
      (∑ a : Fin A, (∑ I : Fin N_m, Ψ I x * f I a 0 Fin.elim0 x) * ε a x) -
        ∑ a : Fin A, (∑ I : Fin N_m, ∑ i : Fin m, (-1 : ℝ) ^ i.1 *
          ∑ α : Fin (i.1 + 1) → Fin D,
            iteratedPartial α (fun y ↦ Ψ I y * f I a ⟨i.1 + 1, by omega⟩ α y) x) * ε a x := by
    have ha : ∀ a : Fin A, D_Jcov a x * ε a x =
        (∑ I : Fin N_m, Ψ I x * f I a 0 Fin.elim0 x) * ε a x -
          (∑ I : Fin N_m, ∑ i : Fin m, (-1 : ℝ) ^ i.1 *
            ∑ α : Fin (i.1 + 1) → Fin D,
              iteratedPartial α (fun y ↦ Ψ I y * f I a ⟨i.1 + 1, by omega⟩ α y) x) * ε a x :=
      fun a ↦ by
        rw [hlaw a]
        have hi : ∀ I : Fin N_m, (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) *
              ∑ μ : Fin k → Fin D, iteratedPartial μ (fun y ↦ Ψ I y * f I a k μ y) x) =
            Ψ I x * f I a 0 Fin.elim0 x - ∑ i : Fin m, (-1 : ℝ) ^ i.1 *
              ∑ α : Fin (i.1 + 1) → Fin D,
                iteratedPartial α (fun y ↦ Ψ I y * f I a ⟨i.1 + 1, by omega⟩ α y) x := fun I ↦ by
          rw [Fin.sum_univ_succ,
            sum_fin0_iteratedPartial_val_zero (fun μ y ↦ Ψ I y * f I a 0 μ y) x,
            sub_eq_add_neg, ← Finset.sum_neg_distrib]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hs : (-1 : ℝ) ^ (i.1 + 1) = -((-1 : ℝ) ^ i.1) := by rw [pow_succ]; ring
          rw [hs, neg_mul]; rfl
        simp_rw [hi, Finset.sum_sub_distrib, sub_mul]
    simp_rw [ha, Finset.sum_sub_distrib]
  linarith [hinv ε hε hε_supp x, hdiv_mod, hEL, hD_exp]

private theorem cov_matterCurrent_div_eq {D A P : ℕ}
    {jMod : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jMod a i μ))
    {ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ} (hε : ∀ a, ContDiff ℝ ∞ (ε a))
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (matterCurrentExpansion jMod ε) x =
      (∑ a : Fin A, ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
        (∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a i (Fin.snoc α ν) y) x) *
          iteratedPartial α (ε a) x) +
      (∑ a : Fin A, ∑ i : Fin (P + 1), ∑ γ : Fin (i.1 + 1) → Fin D,
        jMod a i γ x * iteratedPartial γ (ε a) x) := by
  rw [spacetimeDiv_apply]
  have hpd : ∀ ν : Fin D, partialDeriv ν (matterCurrentExpansion jMod ε ν) x =
      ∑ a : Fin A, ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
        (partialDeriv ν (fun y ↦ jMod a i (Fin.snoc α ν) y) x * iteratedPartial α (ε a) x +
          jMod a i (Fin.snoc α ν) x * iteratedPartial (Fin.snoc α ν) (ε a) x) := fun ν ↦ by
    rw [show matterCurrentExpansion jMod ε ν = fun y ↦ ∑ a : Fin A, ∑ i : Fin (P + 1),
        ∑ α : Fin i.1 → Fin D, jMod a i (Fin.snoc α ν) y * iteratedPartial α (ε a) y from
        funext fun y ↦ matterCurrentExpansion_apply jMod ε ν y,
      partialDeriv_univ ν fun a ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun α _ ↦
        (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [partialDeriv_univ ν fun i ↦ ContDiff.sum fun α _ ↦
      (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_univ ν fun α ↦
      (hj a i (Fin.snoc α ν)).mul (contDiff_top_iteratedPartial α (hε a))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDeriv_mul ν ((hj a i (Fin.snoc α ν)).differentiable (by simp) x)
      ((contDiff_top_iteratedPartial α (hε a)).differentiable (by simp) x),
      ← iteratedPartial_cons, iteratedPartial_snoc_eq_cons_local α ν (hε a) x]
  simp_rw [hpd]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [Finset.sum_add_distrib]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact Fintype.sum_equiv eSnoc _ _ fun _ ↦ rfl

/-- Symmetrized jet-coefficient recurrence equation for `j_a^μ - \mathcal{J}_a^μ` obtained from
`substituted_matter_invariance_eq` for all orders `0 ≤ i ≤ P`. -/
theorem cov_jetCoeff_sym_equation {D N_m A m P : ℕ} (hmP : m ≤ P)
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hJcov : ∀ a μ, ContDiff ℝ ∞ (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
          matterCurrentExpansion jCoeff ε μ y) x -
        ∑ a : Fin A, D_Jcov a x * ε a x +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (a₀ : Fin A) (i : ℕ) (hi : i ≤ P) (μ : Fin (i + 1) → Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    let jMod : Fin A → (l : Fin (P + 1)) → (Fin (l.1 + 1) → Fin D) →
        EuclideanSpace ℝ (Fin D) → ℝ :=
      fun a l γ y ↦ if l.1 = 0 then jCoeff a l γ y - Jcov a (γ 0) y else jCoeff a l γ y
    symmetrizeTensor (fun α : Fin (i + 1) → Fin D ↦
      (if hiP : i < P then
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y) x
      else 0) + jMod a₀ ⟨i, Nat.lt_succ_of_le hi⟩ α x -
      (if _ : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ α x else 0)) μ = 0 := by
  intro jMod
  have hjMod_cd : ∀ a l γ, ContDiff ℝ ∞ (jMod a l γ) := fun a l γ ↦ by
    by_cases hl : l.1 = 0 <;> simp only [jMod, hl, ↓reduceIte]
    · exact (hj a l γ).sub (hJcov a (γ 0))
    · exact hj a l γ
  let R0 : ℝ := ∑ I : Fin N_m, ∑ j : Fin m, (-1 : ℝ) ^ j.1 * ∑ α : Fin (j.1 + 1) → Fin D,
    iteratedPartial α (fun y ↦ Ψ I y * f I a₀ ⟨j.1 + 1, by omega⟩ α y) x
  let c : (j : Fin (P + 2)) → (Fin j.1 → Fin D) → ℝ := fun j α ↦
    (if hj : j.1 < P + 1 then
      ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨j.1, hj⟩ (Fin.snoc α ν) y) x else 0) +
    (if hj : 0 < j.1 then
      jMod a₀ ⟨j.1 - 1, by have hlt := j.2; omega⟩
        (α ∘ finCongr (by dsimp only; omega)) x else 0) -
    (if hj : j.1 = 0 then R0 else 0) -
    (if hj : 0 < j.1 ∧ j.1 < m + 1 then
      ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨j.1, by have hjt := hj.2; omega⟩ α x else 0)
  have hcoeff_eq : ∀ (η : EuclideanSpace ℝ (Fin D) → ℝ),
      ContDiff ℝ ∞ η → HasCompactSupport η →
      ∑ j : Fin (P + 2), ∑ α : Fin j.1 → Fin D, c j α * iteratedPartial α η x = 0 :=
    fun η hη hη_supp ↦ by
      let ε := singleParam a₀ η
      have hε_cd := contDiff_top_singleParam a₀ hη
      have hsub := substituted_matter_invariance_eq hΨ hf (fun a μ ↦ (hJcov a μ).of_le (by simp))
        hD hj hinv hε_cd (hasCompactSupport_singleParam a₀ hη_supp) x
      change spacetimeDiv (matterCurrentExpansion jMod ε) x = _ at hsub
      rw [cov_matterCurrent_div_eq hjMod_cd hε_cd x] at hsub
      have hkill : ∀ {K : Type} [Fintype K] {δ : K → ℕ}
          (T : Fin A → (k : K) → (Fin (δ k) → Fin D) → ℝ),
          (∑ a : Fin A, ∑ k : K, ∑ α : Fin (δ k) → Fin D, T a k α * iteratedPartial α (ε a) x) =
            ∑ k : K, ∑ α : Fin (δ k) → Fin D, T a₀ k α * iteratedPartial α η x :=
        fun {K _ δ} T ↦ by
          rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun k _ ↦
              Finset.sum_eq_zero fun α _ ↦ by
                rw [iteratedPartial_singleParam_ne ha η α x, mul_zero])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [ε, singleParam_self]
      have hL1 := hkill (K := Fin (P + 1)) (δ := fun i ↦ i.1)
        (fun a i α ↦ ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a i (Fin.snoc α ν) y) x)
      have hL2 := hkill (K := Fin (P + 1)) (δ := fun i ↦ i.1 + 1) (fun a i γ ↦ jMod a i γ x)
      have hR1 : (∑ a : Fin A, (∑ I : Fin N_m, ∑ j : Fin m, (-1 : ℝ) ^ j.1 *
          ∑ α : Fin (j.1 + 1) → Fin D,
            iteratedPartial α (fun y ↦ Ψ I y * f I a ⟨j.1 + 1, by omega⟩ α y) x) * ε a x) =
          R0 * η x := sum_mul_singleParam _ a₀ η x
      have hR2 := hkill (K := Fin m) (δ := fun i ↦ i.1 + 1)
        (fun a i α ↦ ∑ I : Fin N_m, Ψ I x * f I a ⟨i.1 + 1, by omega⟩ α x)
      rw [hL1, hL2, hR1, hR2] at hsub
      have hS1 : (∑ j : Fin (P + 2), ∑ α : Fin j.1 → Fin D, (if hj : j.1 < P + 1 then
            ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨j.1, hj⟩ (Fin.snoc α ν) y) x else 0) *
            iteratedPartial α η x) = ∑ i : Fin (P + 1), ∑ α : Fin i.1 → Fin D,
          (∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ i (Fin.snoc α ν) y) x) *
            iteratedPartial α η x := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬(Fin.last (P + 1) : Fin (P + 2)).1 < P + 1 := by simp
        simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hlast, zero_mul,
          Finset.sum_const_zero, add_zero]
      have hS2 : (∑ j : Fin (P + 2), ∑ α : Fin j.1 → Fin D, (if hj : 0 < j.1 then
            jMod a₀ ⟨j.1 - 1, by have hlt := j.2; omega⟩
              (α ∘ finCongr (by dsimp only; omega)) x else 0) *
            iteratedPartial α η x) = ∑ i : Fin (P + 1), ∑ γ : Fin (i.1 + 1) → Fin D,
          jMod a₀ i γ x * iteratedPartial γ η x := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
          zero_mul, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
          simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]; rfl
      have hS0 : (∑ j : Fin (P + 2), ∑ α : Fin j.1 → Fin D,
          (if hj : j.1 = 0 then R0 else 0) * iteratedPartial α η x) = R0 * η x := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h00 : (0 : Fin (P + 2)).1 = 0 := rfl
        rw [sum_fin_nat_eq_elim0 h00, iteratedPartial_elim0_comp]
        simp
      have hS3 : (∑ j : Fin (P + 2), ∑ α : Fin j.1 → Fin D, (if hj : 0 < j.1 ∧ j.1 < m + 1 then
            ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨j.1, by have hjt := hj.2; omega⟩ α x else 0) *
            iteratedPartial α η x) = ∑ i : Fin m, ∑ α : Fin (i.1 + 1) → Fin D,
          (∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i.1 + 1, by omega⟩ α x) * iteratedPartial α η x := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, false_and,
          ↓reduceDIte, zero_mul, Finset.sum_const_zero, zero_add]
        let G3 : ℕ → ℝ := fun k ↦ if hk : k < m then ∑ α : Fin (k + 1) → Fin D,
          (∑ I : Fin N_m, Ψ I x * f I a₀ ⟨k + 1, by omega⟩ α x) * iteratedPartial α η x else 0
        have hlt : ∀ j : Fin (P + 1),
            (∑ α : Fin j.succ.1 → Fin D, (if hj : 0 < j.succ.1 ∧ j.succ.1 < m + 1 then
              ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨j.succ.1, by omega⟩ α x else 0) *
              iteratedPartial α η x) = if j.1 < m then G3 j.1 else 0 := fun j ↦ by
          by_cases hjm : j.1 < m
          · have hjc : 0 < j.1 + 1 ∧ j.1 + 1 < m + 1 := by omega
            simp [G3, hjm, hjc]
          · have hjc : ¬(0 < j.succ.1 ∧ j.succ.1 < m + 1) := by simp [hjm]
            simp only [hjm, hjc, ↓reduceIte, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
        simp_rw [hlt]
        rw [sum_fin_lt_eq (by omega : m ≤ P + 1) G3]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [G3, k.2, ↓reduceDIte]
      simp_rw [c, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hS1, hS2, hS0, hS3, hsub]; ring
  have hsym := symmetrizeTensor_eq_zero_of_forall_jet_expansion_eq_zero x c hcoeff_eq
    ⟨i + 1, by omega⟩ μ
  have hcon : c ⟨i + 1, by omega⟩ = fun α : Fin (i + 1) → Fin D ↦
      (if hiP : i < P then
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y) x
      else 0) + jMod a₀ ⟨i, Nat.lt_succ_of_le hi⟩ α x -
      (if _ : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ α x else 0) := by
    ext α; dsimp only [c]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      sub_zero]
    have hc1 : (if h : i + 1 < P + 1 then
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, h⟩ (Fin.snoc α ν) y) x else 0) =
        if hiP : i < P then
          ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y) x
        else 0 := by
      by_cases hiP : i < P <;>
        simp [hiP, show i + 1 < P + 1 ↔ i < P from Nat.add_lt_add_iff_right]
    have hc2 : jMod a₀ ⟨i + 1 - 1, by omega⟩ (α ∘ finCongr (by dsimp only; omega)) x =
        jMod a₀ ⟨i, Nat.lt_succ_of_le hi⟩ α x :=
      cov_tensor_congr (T := fun k γ ↦ jMod a₀ k γ x) (by simp) rfl
    have hc3 : (if h : True ∧ i + 1 < m + 1 then
        ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, h.2⟩ α x else 0) =
        if him : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ α x else 0 := by
      by_cases him : i < m <;> simp [him]
    rw [hc1, hc2, hc3]
  rwa [hcon] at hsym

end Papers.arxiv_2508_10540
