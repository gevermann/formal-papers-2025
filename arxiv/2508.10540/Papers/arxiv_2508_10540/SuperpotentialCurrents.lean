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
public import Papers.arxiv_2508_10540.CovariantCurrents
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part II): Superpotential Formulation, Yang–Mills/GR Limits, and Antisymmetry

Formalizes the superpotential tensor `\mathcal{S}_a^{\mu\chi}` (`\eqref{309}`), the rewritten
decomposition `j_a^\mu = \mathcal{J}_a^\mu + \Psi_a^\mu - \partial_\chi \mathcal{S}_a^{\mu\chi}`
(`\eqref{304}`), off-shell double-divergence vanishing `\partial_\mu \partial_\chi
\mathcal{S}_a^{\mu\chi} = 0` (`main.tex:50`), the Yang–Mills (`m = 0, P = 0`) and General
Relativity (`m = 1, P = 1`) specializations (`main.tex:313-319, 334`), and the symmetric
counterexample showing `\partial_\mu \partial_\chi \mathcal{S}^{\mu\chi} = 0` does not imply
antisymmetry `\mathcal{S}^{\mu\chi} + \mathcal{S}^{\chi\mu} = 0` (`\eqref{336}`–`\eqref{345}`) from
Section 5 of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `superpotential`, `neg_spacetimeDiv_superpotential_eq_covariantRemainderDivTerm`,
  `lowest_order_current_eq_covariant_sub_div_superpotential`,
  `spacetimeDiv_spacetimeDiv_superpotential_eq_zero`: superpotential `\mathcal{S}_a^{\mu\chi}`
  (`\eqref{309}`) and main decomposition `\eqref{304}`.
* `yangMills_canonical_eq_metric_current`, `yangMills_sharpness_onShell_ne_zero`,
  `yangMills_sharpness_superpotential_ne_zero`: exact equality for `m = 0, P = 0` and sharpness
  for `m ≥ 1` or `P ≥ 1`.
* `gr_covariantOnShellTerm_eq`, `gr_superpotential_eq`, `gr_superpotential_antisymm`,
  `gr_lowest_order_current_eq`: General Relativity `m = 1, P = 1` formulas (`\eqref{317}`–
  `\eqref{318}`) and antisymmetry of `\mathcal{S}_a^{\mu\chi}`.
* `spacetimeDiv_spacetimeDiv_eq_zero_of_antisymm`, `counterSuperpotentialKernel`,
  `counterSuperpotential`, `counterSuperpotential_symm`,
  `symmetrizeTensor_counterSuperpotentialKernel_eq_zero`,
  `spacetimeDiv_spacetimeDiv_counterSuperpotential_eq_zero`, `not_antisymm_of_double_div_zero`:
  antisymmetry implies zero double divergence, and smooth symmetric counterexample for `D ≥ 2`.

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

/-! ### 1. Superpotential Formulation (`\eqref{304}`–`\eqref{309}`) -/

/-- Superpotential tensor `\mathcal{S}_a^{\mu\chi} = ∑_{j=0}^{P-1} (-1)^j ∂_{ν_j} … ∂_{ν_1}
R_a^{\mu (\nu_j … \nu_1 \chi)}` (`\eqref{309}` with `P = m + n - 1`). -/
noncomputable def superpotential {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ j : Fin P, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
    iteratedPartial ν (fun y ↦
      symmetrizeTensor (fun δ : Fin (j.1 + 1) → Fin D ↦
        remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ δ))
        (Fin.cons χ ν)) x

/-- Pointwise evaluation equation for `superpotential` (`\eqref{309}`). -/
theorem superpotential_apply {D A P : ℕ} (jCoeff : CurrentCoeff D A P)
    (a : Fin A) (μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    superpotential jCoeff a μ χ x =
      ∑ j : Fin P, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun y ↦
          symmetrizeTensor (fun δ : Fin (j.1 + 1) → Fin D ↦
            remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ δ))
            (Fin.cons χ ν)) x := rfl

private theorem contDiff_top_symmRemainder {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ)) (a : Fin A) (μ : Fin D)
    (k : Fin P) (δ : Fin (k.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (fun y ↦
      symmetrizeTensor (fun δ' : Fin (k.1 + 1) → Fin D ↦
        remainderTensor (fun γ ↦ jCoeff a ⟨k.1 + 1, by omega⟩ γ y) (Fin.cons μ δ')) δ) := by
  have hrem_cd : ∀ δ' : Fin (k.1 + 1) → Fin D, ContDiff ℝ ∞ (fun y ↦
      remainderTensor (fun γ ↦ jCoeff a ⟨k.1 + 1, by omega⟩ γ y) (Fin.cons μ δ')) := fun δ' ↦ by
    simp only [remainderTensor_apply, symmetrizeTensor_apply]
    exact (hj a ⟨k.1 + 1, by omega⟩ (Fin.cons μ δ')).sub
      (contDiff_const.mul <| ContDiff.sum fun σ _ ↦
        hj a ⟨k.1 + 1, by omega⟩ (Fin.cons μ δ' ∘ σ))
  simp only [symmetrizeTensor_apply]
  exact contDiff_const.mul <| ContDiff.sum fun σ _ ↦ hrem_cd (δ ∘ σ)

/-- Smoothness of `superpotential` for smooth `jCoeff`. -/
theorem contDiff_top_superpotential {D A P : ℕ} {jCoeff : CurrentCoeff D A P}
    (hj : ∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ)) (a : Fin A) (μ χ : Fin D) :
    ContDiff ℝ ∞ (superpotential jCoeff a μ χ) := by
  rw [show superpotential jCoeff a μ χ = fun y ↦ ∑ j : Fin P, (-1 : ℝ) ^ j.1 *
      ∑ ν : Fin j.1 → Fin D, iteratedPartial ν (fun z ↦
        symmetrizeTensor (fun δ' : Fin (j.1 + 1) → Fin D ↦
          remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ z) (Fin.cons μ δ'))
          (Fin.cons χ ν)) y from funext fun y ↦ superpotential_apply jCoeff a μ χ y]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
    contDiff_top_iteratedPartial ν (contDiff_top_symmRemainder hj a μ j (Fin.cons χ ν))

private theorem sum_iteratedPartial_symmetrizeTensor {D r : ℕ}
    {H : (Fin r → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} (hH : ∀ δ, ContDiff ℝ ∞ (H δ))
    (x : EuclideanSpace ℝ (Fin D)) :
    (∑ δ : Fin r → Fin D,
        iteratedPartial δ (fun y ↦ symmetrizeTensor (fun δ' ↦ H δ' y) δ) x) =
      ∑ δ : Fin r → Fin D, iteratedPartial δ (H δ) x := by
  have h1 : ∀ δ : Fin r → Fin D,
      iteratedPartial δ (fun y ↦ symmetrizeTensor (fun δ' ↦ H δ' y) δ) x =
        ((Nat.factorial r : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin r), iteratedPartial δ (H (δ ∘ σ)) x := fun δ ↦ by
    have hfun : (fun y ↦ symmetrizeTensor (fun δ' ↦ H δ' y) δ) =
        fun y ↦ ((Nat.factorial r : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin r), H (δ ∘ σ) y := by
      ext y; exact symmetrizeTensor_apply (fun δ' ↦ H δ' y) δ
    rw [hfun, iteratedPartial_const_mul]
    congr 1
    exact iteratedPartial_sum δ Finset.univ (fun (σ : Equiv.Perm (Fin r)) _ ↦ hH (δ ∘ σ)) x
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ σ : Equiv.Perm (Fin r),
      (∑ δ : Fin r → Fin D, iteratedPartial δ (H (δ ∘ σ)) x) =
        ∑ δ' : Fin r → Fin D, iteratedPartial δ' (H δ') x := fun σ ↦ by
    let e : (Fin r → Fin D) ≃ (Fin r → Fin D) :=
      ⟨fun δ ↦ δ ∘ σ, fun δ ↦ δ ∘ σ.symm,
        fun δ ↦ by ext i; simp [Function.comp_apply],
        fun δ ↦ by ext i; simp [Function.comp_apply]⟩
    rw [Fintype.sum_equiv e _ (fun δ' ↦ iteratedPartial (δ' ∘ σ.symm) (H δ') x)
        (fun δ ↦ by
          have hinv : (δ ∘ σ) ∘ σ.symm = δ := by ext i; simp
          dsimp only [e, Equiv.coe_fn_mk]; rw [hinv])]
    exact Finset.sum_congr rfl fun δ' _ ↦ iteratedPartial_comp_perm δ' σ.symm (hH δ') x
  simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_mul]

/-- **Divergence of Superpotential Identity**: `-∂_χ \mathcal{S}_a^{μχ} = S_a^μ`
(`covariantRemainderDivTerm`), connecting Eq. `\eqref{309}` with Eq. `\eqref{279}`. -/
theorem neg_spacetimeDiv_superpotential_eq_covariantRemainderDivTerm {D A P : ℕ}
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ))
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    -spacetimeDiv (fun χ y ↦ superpotential jCoeff a μ χ y) x =
      covariantRemainderDivTerm jCoeff a μ x := by
  have hrem_cd : ∀ (k : Fin P) (δ' : Fin (k.1 + 1) → Fin D), ContDiff ℝ ∞ (fun y ↦
      remainderTensor (fun γ ↦ jCoeff a ⟨k.1 + 1, by omega⟩ γ y) (Fin.cons μ δ')) := fun k δ' ↦ by
    simp only [remainderTensor_apply, symmetrizeTensor_apply]
    exact (hj a ⟨k.1 + 1, by omega⟩ (Fin.cons μ δ')).sub
      (contDiff_const.mul <| ContDiff.sum fun σ _ ↦
        hj a ⟨k.1 + 1, by omega⟩ (Fin.cons μ δ' ∘ σ))
  rw [spacetimeDiv_apply]
  have hχ : ∀ χ : Fin D, partialDeriv χ (fun y ↦ superpotential jCoeff a μ χ y) x =
      ∑ j : Fin P, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons χ ν) (fun y ↦
          symmetrizeTensor (fun δ' : Fin (j.1 + 1) → Fin D ↦
            remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ δ'))
            (Fin.cons χ ν)) x := fun χ ↦ by
    rw [show (fun y ↦ superpotential jCoeff a μ χ y) = fun y ↦ ∑ j : Fin P, (-1 : ℝ) ^ j.1 *
        ∑ ν : Fin j.1 → Fin D, iteratedPartial ν (fun z ↦
          symmetrizeTensor (fun δ' : Fin (j.1 + 1) → Fin D ↦
            remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ z) (Fin.cons μ δ'))
            (Fin.cons χ ν)) y from funext fun y ↦ superpotential_apply jCoeff a μ χ y,
      partialDeriv_univ χ fun j ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
        contDiff_top_iteratedPartial ν (contDiff_top_symmRemainder hj a μ j (Fin.cons χ ν))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_univ χ fun ν ↦
      contDiff_top_iteratedPartial ν (contDiff_top_symmRemainder hj a μ j (Fin.cons χ ν))]
    congr 1
  simp_rw [hχ]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib, covariantRemainderDivTerm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsgn : ∀ c : ℝ, -((-1 : ℝ) ^ j.1 * c) = (-1 : ℝ) ^ (j.1 + 1) * c := fun c ↦ by
    rw [pow_succ]; ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hsgn]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (eCons (D := D) (k := j.1)) _
    (fun δ : Fin (j.1 + 1) → Fin D ↦ iteratedPartial δ (fun y ↦
      symmetrizeTensor (fun δ' : Fin (j.1 + 1) → Fin D ↦
        remainderTensor (fun γ ↦ jCoeff a ⟨j.1 + 1, by omega⟩ γ y) (Fin.cons μ δ')) δ) x)
    fun ⟨_, _⟩ ↦ rfl]
  exact sum_iteratedPartial_symmetrizeTensor (fun δ' ↦ hrem_cd j δ') x

/-- **Main Superpotential Decomposition (`\eqref{304}`, `main.tex:304`)**:
`j_a^μ = \mathcal{J}_a^μ + Ψ_a^μ - ∂_χ \mathcal{S}_a^{μχ}`. -/
theorem lowest_order_current_eq_covariant_sub_div_superpotential {D N_m A m P : ℕ}
    (hmP : m ≤ P)
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : CurrentCoeff D A P}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hJcov : ∀ a μ, ContDiff ℝ ∞ (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
          matterCurrentExpansion jCoeff ε μ y) x -
        ∑ a : Fin A, D_Jcov a x * ε a x +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a 0 (fun _ ↦ μ) x =
      Jcov a μ x + covariantOnShellTerm Ψ f a μ x -
        spacetimeDiv (fun χ y ↦ superpotential jCoeff a μ χ y) x := by
  rw [lowest_order_current_eq_covariant_add_improper hmP hΨ hf hf_sym hJcov hD hj hj_pref hinv,
    ← neg_spacetimeDiv_superpotential_eq_covariantRemainderDivTerm hj a μ x, sub_eq_add_neg]

/-- **Off-Shell Double Divergence of Superpotential (`main.tex:50`)**:
`∂_μ ∂_χ \mathcal{S}_a^{μχ} = 0` identically off-shell. -/
theorem spacetimeDiv_spacetimeDiv_superpotential_eq_zero {D A P : ℕ}
    {jCoeff : CurrentCoeff D A P} (hj : ∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ))
    (a : Fin A) (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ spacetimeDiv (fun χ z ↦ superpotential jCoeff a μ χ z) y) x = 0 := by
  have hfun : (fun μ y ↦ spacetimeDiv (fun χ z ↦ superpotential jCoeff a μ χ z) y) =
      fun μ y ↦ -covariantRemainderDivTerm jCoeff a μ y := funext fun μ ↦ funext fun y ↦ by
    rw [← neg_spacetimeDiv_superpotential_eq_covariantRemainderDivTerm hj a μ y, neg_neg]
  rw [hfun, spacetimeDiv_neg, spacetimeDiv_covariantRemainderDivTerm_eq_zero hj a x, neg_zero]

/-! ### 2. Yang–Mills (`m = 0, P = 0`) and General Relativity (`m = 1, P = 1`) Specializations -/

/-- When `m = 0`, the on-shell equation-of-motion parcel `Ψ_a^μ` vanishes identically. -/
theorem covariantOnShellTerm_zero_order {D N_m A : ℕ}
    (Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : Fin N_m → Fin A → (k : Fin 1) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    covariantOnShellTerm Ψ f a μ x = 0 := by
  rw [covariantOnShellTerm_apply]; exact Fin.sum_univ_zero _

/-- When `P = 0`, the superpotential `\mathcal{S}_a^{μχ}` vanishes identically. -/
theorem superpotential_zero_order {D A : ℕ} (jCoeff : CurrentCoeff D A 0)
    (a : Fin A) (μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    superpotential jCoeff a μ χ x = 0 := by
  rw [superpotential_apply]; exact Fin.sum_univ_zero _

/-- **Yang–Mills Specialization (`main.tex:313`)**: for `n = 1, m = 0` (`P = 0` in Lean),
both `Ψ_a^μ = 0` and `\mathcal{S}_a^{μχ} = 0`, so `j_a^μ = \mathcal{J}_a^μ` identically. -/
theorem yangMills_canonical_eq_metric_current {D N_m A : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin 1) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : CurrentCoeff D A 0}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hJcov : ∀ a μ, ContDiff ℝ ∞ (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
          matterCurrentExpansion jCoeff ε μ y) x -
        ∑ a : Fin A, D_Jcov a x * ε a x +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a 0 (fun _ ↦ μ) x = Jcov a μ x := by
  rw [lowest_order_current_eq_covariant_sub_div_superpotential (le_refl 0) hΨ hf hf_sym hJcov
    hD hj hj_pref hinv, covariantOnShellTerm_zero_order,
    show (fun χ y ↦ superpotential jCoeff a μ χ y) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin D) → ℝ) from
      funext fun χ ↦ funext fun y ↦ superpotential_zero_order jCoeff a μ χ y,
    spacetimeDiv_zero, add_zero, sub_zero]

/-- **Sharpness for `m ≥ 1`**: once matter variations involve first derivatives (`m = 1`),
`Ψ_a^μ` (`covariantOnShellTerm`) need not vanish off-shell. -/
theorem yangMills_sharpness_onShell_ne_zero :
    ∃ (Ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : Fin 1 → Fin 1 → (k : Fin 2) → (Fin k → Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ I, ContDiff ℝ ∞ (Ψ I)) ∧ (∀ I a k μ, ContDiff ℝ ∞ (f I a k μ)) ∧
      covariantOnShellTerm Ψ f 0 0 0 ≠ 0 := by
  let Ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
  let f : Fin 1 → Fin 1 → (k : Fin 2) → (Fin k → Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ _ _ _ _ ↦ 1
  refine ⟨Ψ, f, fun _ ↦ contDiff_const, fun _ _ _ _ ↦ contDiff_const, ?_⟩
  rw [covariantOnShellTerm_apply, Fin.sum_univ_one]
  simp [Ψ, f]

private theorem perm_fin2_eq (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0 <;> by_cases h1 : σ 1 = 0
  · exfalso; exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0.trans h1.symm))
  · left; apply Equiv.ext; intro i; fin_cases i
    · exact h0
    · exact Fin.ext (by
        have hlt := (σ 1).2
        have hne : (σ 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
        change (σ 1).1 = 1; omega)
  · right; apply Equiv.ext; intro i; fin_cases i
    · exact Fin.ext (by
        have hlt := (σ 0).2
        have hne : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        change (σ 0).1 = 1; omega)
    · exact h1
  · exfalso
    have h0' : σ 0 = 1 := Fin.ext (by
      have hlt := (σ 0).2; have hne : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      change (σ 0).1 = 1; omega)
    have h1' : σ 1 = 1 := Fin.ext (by
      have hlt := (σ 1).2; have hne : (σ 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
      change (σ 1).1 = 1; omega)
    exact (by decide : (0 : Fin 2) ≠ 1) (σ.injective (h0'.trans h1'.symm))

private theorem sum_perm_fin2 (G : Equiv.Perm (Fin 2) → ℝ) :
    (∑ σ : Equiv.Perm (Fin 2), G σ) = G 1 + G (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp [perm_fin2_eq σ]
  rw [huniv, Finset.sum_pair (by decide)]

/-- **Sharpness for `P ≥ 1`**: once `jCoeff` depends on first derivatives of `ε` (`P = 1`),
`\mathcal{S}_a^{μχ}` and its divergence need not vanish identically. -/
theorem yangMills_sharpness_superpotential_ne_zero :
    ∃ (jCoeff : CurrentCoeff 2 1 1) (x : EuclideanSpace ℝ (Fin 2)),
      (∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ)) ∧
      superpotential jCoeff 0 0 1 x ≠ 0 ∧
      spacetimeDiv (fun χ y ↦ superpotential jCoeff 0 0 χ y) x ≠ 0 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let jCoeff : CurrentCoeff 2 1 1 := fun _ i γ y ↦
    if i.1 = 1 then (if γ 0 = 0 ∧ γ 1 = 1 then p1 y else 0) else 0
  have hj : ∀ a i γ, ContDiff ℝ ∞ (jCoeff a i γ) := fun a i γ ↦ by
    dsimp only [jCoeff]
    split_ifs <;> [exact p1.contDiff; exact contDiff_const; exact contDiff_const]
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
  have hS : ∀ μ χ y, superpotential jCoeff 0 μ χ y =
      if μ = 0 ∧ χ = 1 then y 1 / 2 else if μ = 1 ∧ χ = 0 then -(y 1 / 2) else 0 := fun μ χ y ↦ by
    rw [superpotential_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Fintype.sum_unique, iteratedPartial_zero_order]
    rw [symmetrizeTensor_eq_self (fun σ δ ↦ congrArg _ (funext fun i ↦ congrArg δ
      (Fin.ext (by have := (σ i).2; have := i.2; omega))))]
    let v : Fin (0 + 1 + 1) → Fin 2 := Fin.cons μ (Fin.cons χ default)
    change remainderTensor (fun γ ↦ jCoeff 0 ⟨0 + 1, by omega⟩ γ y) v = _
    rw [remainderTensor_apply, symmetrizeTensor_apply, sum_perm_fin2]
    have h0 : v 0 = μ := rfl
    have h1 : v 1 = χ := rfl
    have hr1 : ∀ a : ℝ, a - a / 2 = a / 2 := fun a ↦ by ring
    have hr2 : ∀ a : ℝ, (2 : ℝ)⁻¹ * a = a / 2 := fun a ↦ by ring
    fin_cases μ <;> fin_cases χ <;> simp [jCoeff, p1, Nat.factorial_two, h0, h1, hr1, hr2]
  refine ⟨jCoeff, x, hj, ?_, ?_⟩
  · rw [hS]; simp [x]
  · have hfn : (fun χ y ↦ superpotential jCoeff 0 0 χ y) =
        fun χ y ↦ if χ = 1 then p1 y / 2 else 0 := by
      ext χ y; rw [hS]; fin_cases χ <;> simp [p1]
    rw [hfn, spacetimeDiv_apply, Fin.sum_univ_two]
    have h0 : (fun y ↦ if (0 : Fin 2) = 1 then p1 y / 2 else 0) = 0 := by ext y; simp
    have h1 : (fun y ↦ if (1 : Fin 2) = 1 then p1 y / 2 else 0) = fun y ↦ (1 / 2 : ℝ) * p1 y := by
      ext y; simp [div_eq_mul_inv]; ring
    rw [h0, partialDeriv_zero, zero_add, h1, partialDeriv_const_mul]
    change (1 / 2 : ℝ) * partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x ≠ 0
    rw [partialDeriv_coord]; norm_num

/-- **General Relativity `m = 1` On-Shell Parcel (`\eqref{317}`)**:
when `m = 1`, `Ψ_a^μ = ∑_I Ψ^I f_{Ia}^μ`. -/
theorem gr_covariantOnShellTerm_eq {D N_m A : ℕ}
    (Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : Fin N_m → Fin A → (k : Fin 2) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    covariantOnShellTerm Ψ f a μ x = ∑ I : Fin N_m, Ψ I x * f I a 1 (fun _ ↦ μ) x := by
  rw [covariantOnShellTerm_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.sum_unique, iteratedPartial_zero_order]
  refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
  exact congrArg (f I a 1 · x) (by ext i; fin_cases i; simp [Fin.cons_zero])

/-- **General Relativity `P = 1` Superpotential (`\eqref{318}`)**:
when `P = 1`, `\mathcal{S}_a^{μχ} = R_a^{μχ}`. -/
theorem gr_superpotential_eq {D A : ℕ} (jCoeff : CurrentCoeff D A 1)
    (a : Fin A) (μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    superpotential jCoeff a μ χ x =
      remainderTensor (fun γ ↦ jCoeff a 1 γ x) ![μ, χ] := by
  rw [superpotential_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.sum_unique, iteratedPartial_zero_order]
  have hs1 : ∀ (T : (Fin (0 + 1) → Fin D) → ℝ) (δ₀ : Fin (0 + 1) → Fin D),
      symmetrizeTensor T δ₀ = T δ₀ := fun T δ₀ ↦
    symmetrizeTensor_eq_self (fun σ δ ↦ congrArg T (funext fun i ↦ congrArg δ
      (Fin.ext (by have := (σ i).2; have := i.2; omega)))) δ₀
  rw [hs1]
  congr 1

/-- **General Relativity Superpotential Antisymmetry (`main.tex:334`)**:
when `P = 1` (`n = 1, m = 1` in paper indexing), `\mathcal{S}_a^{μχ} + \mathcal{S}_a^{χμ} = 0`. -/
theorem gr_superpotential_antisymm {D A : ℕ} (jCoeff : CurrentCoeff D A 1)
    (a : Fin A) (μ χ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    superpotential jCoeff a μ χ x + superpotential jCoeff a χ μ x = 0 := by
  rw [gr_superpotential_eq, gr_superpotential_eq, remainderTensor_apply, remainderTensor_apply]
  have hsym_eq : symmetrizeTensor (fun γ ↦ jCoeff a 1 γ x) ![μ, χ] =
      symmetrizeTensor (fun γ ↦ jCoeff a 1 γ x) ![χ, μ] := by
    have hsw : ![χ, μ] = ![μ, χ] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> rfl
    rw [hsw]
    exact (isTotallySymmetric_symmetrizeTensor _ (Equiv.swap 0 1) ![μ, χ]).symm
  have hsym_val : ∀ γ : Fin 2 → Fin D,
      symmetrizeTensor (fun δ ↦ jCoeff a 1 δ x) γ =
        (1 / 2 : ℝ) * (jCoeff a 1 γ x + jCoeff a 1 (γ ∘ Equiv.swap 0 1) x) := fun γ ↦ by
    rw [symmetrizeTensor_apply, show ((Nat.factorial ((1 : Fin 2).1 + 1) : ℝ)⁻¹) = 1 / 2 by
      simp [Nat.factorial_two]]
    congr 1
    exact sum_perm_fin2 fun σ ↦ jCoeff a 1 (γ ∘ σ) x
  rw [hsym_eq, hsym_val ![χ, μ]]
  have hsw' : ![χ, μ] ∘ Equiv.swap 0 1 = ![μ, χ] := by ext i; fin_cases i <;> rfl
  rw [hsw']; ring

/-- Combined General Relativity (`m = 1, P = 1`) lowest-order current decomposition
(`\eqref{304}`, `\eqref{317}`–`\eqref{318}`). -/
theorem gr_lowest_order_current_eq {D N_m A : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin 2) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : CurrentCoeff D A 1}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I a k μ, ContDiff ℝ ∞ (f I a k μ))
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f I a k α x))
    (hJcov : ∀ a μ, ContDiff ℝ ∞ (Jcov a μ)) (hD : ∀ a, Continuous (D_Jcov a))
    (hj : ∀ a i μ, ContDiff ℝ ∞ (jCoeff a i μ))
    (hj_pref : ∀ a i x, IsPrefixSymmetric (fun μ ↦ jCoeff a i μ x))
    (hinv : ∀ ε : Fin A → EuclideanSpace ℝ (Fin D) → ℝ,
      (∀ a, ContDiff ℝ ∞ (ε a)) → (∀ a, HasCompactSupport (ε a)) →
      ∀ x, spacetimeDiv (fun μ y ↦ ∑ a : Fin A, Jcov a μ y * ε a y -
          matterCurrentExpansion jCoeff ε μ y) x -
        ∑ a : Fin A, D_Jcov a x * ε a x +
        ∑ I : Fin N_m, Ψ I x * localSymmetryVariation f ε I x = 0)
    (a : Fin A) (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    jCoeff a 0 (fun _ ↦ μ) x =
      Jcov a μ x + (∑ I : Fin N_m, Ψ I x * f I a 1 (fun _ ↦ μ) x) -
        spacetimeDiv (fun χ y ↦ remainderTensor (fun γ ↦ jCoeff a 1 γ y) ![μ, χ]) x := by
  have h := lowest_order_current_eq_covariant_sub_div_superpotential (le_refl 1) hΨ hf hf_sym
    hJcov hD hj hj_pref hinv a μ x
  rw [gr_covariantOnShellTerm_eq] at h
  have hS : (fun χ y ↦ superpotential jCoeff a μ χ y) =
      fun χ y ↦ remainderTensor (fun γ ↦ jCoeff a 1 γ y) ![μ, χ] :=
    funext fun χ ↦ funext fun y ↦ gr_superpotential_eq jCoeff a μ χ y
  rwa [hS] at h

/-! ### 3. Antisymmetry vs Double Divergence (`\eqref{336}`–`\eqref{345}`) -/

/-- **Forward Direction (`\eqref{336}`)**: any `C^2` antisymmetric tensor `S^{μχ} + S^{χμ} = 0`
has identically vanishing double divergence `∂_μ ∂_χ S^{μχ} = 0`. -/
theorem spacetimeDiv_spacetimeDiv_eq_zero_of_antisymm {D : ℕ}
    {S : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hS : ∀ μ χ, ContDiff ℝ 2 (S μ χ)) (hanti : ∀ μ χ y, S μ χ y + S χ μ y = 0)
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ spacetimeDiv (S μ) y) x = 0 := by
  have hsum_zero : ∀ μ χ : Fin D, S μ χ + S χ μ = 0 := fun μ χ ↦ funext (hanti μ χ)
  have h2 : 2 * spacetimeDiv (fun μ y ↦ spacetimeDiv (S μ) y) x = 0 := by
    rw [spacetimeDiv_apply]
    have hterm : ∀ μ : Fin D, partialDeriv μ (fun y ↦ spacetimeDiv (S μ) y) x =
        ∑ χ : Fin D, partialDeriv μ (partialDeriv χ (S μ χ)) x := fun μ ↦ by
      have hcd : ∀ χ : Fin D, DifferentiableAt ℝ (partialDeriv χ (S μ χ)) x := fun χ ↦
        (contDiff_partialDeriv (k := (1 : WithTop ℕ∞)) χ
          (one_add_one_eq_two (R := WithTop ℕ∞) ▸ hS μ χ)).differentiable (by simp) x
      rw [show (fun y ↦ spacetimeDiv (S μ) y) = fun y ↦ ∑ χ : Fin D, partialDeriv χ (S μ χ) y from
        funext fun y ↦ spacetimeDiv_apply (S μ) y, partialDeriv_sum μ Finset.univ fun χ _ ↦ hcd χ]
    simp_rw [hterm]
    have hswap : (∑ μ : Fin D, ∑ χ : Fin D, partialDeriv μ (partialDeriv χ (S μ χ)) x) =
        ∑ μ : Fin D, ∑ χ : Fin D, partialDeriv μ (partialDeriv χ (S χ μ)) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun χ _ ↦ ?_
      exact partialDeriv_comm χ μ ((hS χ μ).contDiffAt)
    have hadd : (∑ μ : Fin D, ∑ χ : Fin D, partialDeriv μ (partialDeriv χ (S μ χ)) x) +
        (∑ μ : Fin D, ∑ χ : Fin D, partialDeriv μ (partialDeriv χ (S χ μ)) x) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun χ _ ↦ ?_
      have hcd1 : DifferentiableAt ℝ (partialDeriv χ (S μ χ)) x :=
        (contDiff_partialDeriv (k := (1 : WithTop ℕ∞)) χ
          (one_add_one_eq_two (R := WithTop ℕ∞) ▸ hS μ χ)).differentiable (by simp) x
      have hcd2 : DifferentiableAt ℝ (partialDeriv χ (S χ μ)) x :=
        (contDiff_partialDeriv (k := (1 : WithTop ℕ∞)) χ
          (one_add_one_eq_two (R := WithTop ℕ∞) ▸ hS χ μ)).differentiable (by simp) x
      rw [← partialDeriv_add μ hcd1 hcd2]
      have hsum_pd : (fun y ↦ partialDeriv χ (S μ χ) y + partialDeriv χ (S χ μ) y) = 0 :=
        funext fun y ↦ by
          rw [← partialDeriv_add χ ((hS μ χ).differentiable (by simp) y)
            ((hS χ μ).differentiable (by simp) y)]
          change partialDeriv χ (S μ χ + S χ μ) y = 0
          rw [hsum_zero μ χ, partialDeriv_zero]
      rw [hsum_pd, partialDeriv_zero]
    linarith
  linarith

/-- Kernel `K^{μνχ} = X^μ X^ν Y^χ + X^χ X^ν Y^μ - 2 X^μ X^χ Y^ν` of the symmetric
superpotential counterexample (`\eqref{344}`). -/
def counterSuperpotentialKernel {D : ℕ}
    (X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ ν χ : Fin D) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  X μ y * X ν y * Y χ y + X χ y * X ν y * Y μ y - 2 * X μ y * X χ y * Y ν y

/-- Superpotential counterexample `\mathcal{S}^{μχ} = ∂_ν K^{μνχ}` (`\eqref{344}`). -/
noncomputable def counterSuperpotential {D : ℕ}
    (X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ χ : Fin D) (y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  spacetimeDiv (fun ν z ↦ counterSuperpotentialKernel X Y μ ν χ z) y

/-- Smoothness of `counterSuperpotential` for smooth `X` and `Y`. -/
theorem contDiff_top_counterSuperpotential {D : ℕ}
    {X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hX : ∀ μ, ContDiff ℝ ∞ (X μ)) (hY : ∀ μ, ContDiff ℝ ∞ (Y μ))
    (μ χ : Fin D) : ContDiff ℝ ∞ (counterSuperpotential X Y μ χ) := by
  rw [show counterSuperpotential X Y μ χ =
      fun y ↦ spacetimeDiv (fun ν z ↦ counterSuperpotentialKernel X Y μ ν χ z) y from rfl]
  exact contDiff_top_spacetimeDiv fun ν ↦
    (((hX μ).mul (hX ν)).mul (hY χ)).add (((hX χ).mul (hX ν)).mul (hY μ)) |>.sub
      (((contDiff_const.mul (hX μ)).mul (hX χ)).mul (hY ν))

/-- `counterSuperpotential X Y` is symmetric in `(μ, χ)` (`main.tex:346`). -/
theorem counterSuperpotential_symm {D : ℕ}
    (X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (μ χ : Fin D) (y : EuclideanSpace ℝ (Fin D)) :
    counterSuperpotential X Y μ χ y = counterSuperpotential X Y χ μ y := by
  have hker : ∀ ν, (fun z ↦ counterSuperpotentialKernel X Y μ ν χ z) =
      fun z ↦ counterSuperpotentialKernel X Y χ ν μ z := fun ν ↦ by
    ext z; simp only [counterSuperpotentialKernel]; ring
  simp only [counterSuperpotential, spacetimeDiv_apply]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [hker ν]

/-- The 3-index kernel `counterSuperpotentialKernel` has vanishing total symmetrization. -/
theorem symmetrizeTensor_counterSuperpotentialKernel_eq_zero {D : ℕ}
    (X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (α : Fin 3 → Fin D) (y : EuclideanSpace ℝ (Fin D)) :
    symmetrizeTensor
        (fun γ : Fin 3 → Fin D ↦ counterSuperpotentialKernel X Y (γ 0) (γ 1) (γ 2) y) α = 0 := by
  simp only [symmetrizeTensor_apply]
  refine mul_eq_zero_of_right _ ?_
  let cyc : Equiv.Perm (Fin 3) :=
    ⟨![1, 2, 0], ![2, 0, 1],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  let T : Equiv.Perm (Fin 3) → ℝ := fun σ ↦
    counterSuperpotentialKernel X Y (α (σ 0)) (α (σ 1)) (α (σ 2)) y
  have h3 : (∑ σ : Equiv.Perm (Fin 3), T σ) +
      (∑ σ : Equiv.Perm (Fin 3), T (σ * cyc)) +
      (∑ σ : Equiv.Perm (Fin 3), T (σ * cyc * cyc)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hc0 : (σ * cyc) 0 = σ 1 := rfl
    have hc1 : (σ * cyc) 1 = σ 2 := rfl
    have hc2 : (σ * cyc) 2 = σ 0 := rfl
    have hcc0 : (σ * cyc * cyc) 0 = σ 2 := rfl
    have hcc1 : (σ * cyc * cyc) 1 = σ 0 := rfl
    have hcc2 : (σ * cyc * cyc) 2 = σ 1 := rfl
    simp only [T, hc0, hc1, hc2, hcc0, hcc1, hcc2, counterSuperpotentialKernel]
    ring
  have hs1 : (∑ σ : Equiv.Perm (Fin 3), T (σ * cyc)) = ∑ σ : Equiv.Perm (Fin 3), T σ :=
    Fintype.sum_equiv (Equiv.mulRight cyc) _ _ fun _ ↦ rfl
  have hs2 : (∑ σ : Equiv.Perm (Fin 3), T (σ * cyc * cyc)) = ∑ σ : Equiv.Perm (Fin 3), T σ :=
    Fintype.sum_equiv (Equiv.mulRight (cyc * cyc)) _ _ fun σ ↦ by
      simp [T, mul_assoc]
  rw [hs1, hs2] at h3
  dsimp only [T] at h3
  dsimp only [Function.comp_apply]
  linarith

/-- **Off-Shell Double Divergence of `counterSuperpotential` (`main.tex:346`)**:
`∂_μ ∂_χ \mathcal{S}^{μχ} = 0` identically for all smooth vector fields `X, Y`. -/
theorem spacetimeDiv_spacetimeDiv_counterSuperpotential_eq_zero {D : ℕ}
    {X Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hX : ∀ μ, ContDiff ℝ ∞ (X μ)) (hY : ∀ μ, ContDiff ℝ ∞ (Y μ))
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ spacetimeDiv (counterSuperpotential X Y μ) y) x = 0 := by
  let Kcd : ∀ μ ν χ, ContDiff ℝ ∞ (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) :=
    fun μ ν χ ↦ (((hX μ).mul (hX ν)).mul (hY χ)).add (((hX χ).mul (hX ν)).mul (hY μ)) |>.sub
      (((contDiff_const.mul (hX μ)).mul (hX χ)).mul (hY ν))
  have hS_cd : ∀ μ χ, ContDiff ℝ ∞ (counterSuperpotential X Y μ χ) :=
    contDiff_top_counterSuperpotential hX hY
  rw [spacetimeDiv_apply]
  have hterm : ∀ μ : Fin D,
      partialDeriv μ (fun y ↦ spacetimeDiv (counterSuperpotential X Y μ) y) x =
      ∑ ν : Fin D, ∑ χ : Fin D, iteratedPartial ![μ, ν, χ]
        (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) x := fun μ ↦ by
    rw [show (fun y ↦ spacetimeDiv (counterSuperpotential X Y μ) y) =
        fun y ↦ ∑ χ : Fin D, partialDeriv χ (counterSuperpotential X Y μ χ) y from
        funext fun y ↦ spacetimeDiv_apply _ y,
      partialDeriv_univ μ fun χ ↦ contDiff_top_partialDeriv χ (hS_cd μ χ)]
    rw [show (∑ χ : Fin D, partialDeriv μ (partialDeriv χ (counterSuperpotential X Y μ χ)) x) =
        ∑ χ : Fin D, ∑ ν : Fin D, iteratedPartial ![μ, ν, χ]
          (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) x from
      Finset.sum_congr rfl fun χ _ ↦ by
        have hχ_pd : ∀ y, partialDeriv χ (counterSuperpotential X Y μ χ) y =
            ∑ ν : Fin D, partialDeriv χ (partialDeriv ν (fun w ↦
              counterSuperpotentialKernel X Y μ ν χ w)) y := fun y ↦ by
          rw [show counterSuperpotential X Y μ χ = fun z ↦ ∑ ν : Fin D,
              partialDeriv ν (fun w ↦ counterSuperpotentialKernel X Y μ ν χ w) z from
              funext fun z ↦ spacetimeDiv_apply _ z]
          exact partialDeriv_univ χ (fun ν ↦ contDiff_top_partialDeriv ν (Kcd μ ν χ)) y
        rw [show partialDeriv χ (counterSuperpotential X Y μ χ) =
            fun y ↦ ∑ ν : Fin D, partialDeriv χ (partialDeriv ν (fun w ↦
              counterSuperpotentialKernel X Y μ ν χ w)) y from funext hχ_pd,
          partialDeriv_univ μ fun ν ↦ contDiff_top_partialDeriv χ (contDiff_top_partialDeriv ν
            (Kcd μ ν χ))]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hsw : (![μ, χ, ν] : Fin 3 → Fin D) = ![μ, ν, χ] ∘ Equiv.swap 1 2 := by
          ext i; fin_cases i <;> rfl
        change iteratedPartial ![μ, χ, ν] (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) x = _
        rw [hsw]
        exact iteratedPartial_comp_perm ![μ, ν, χ] (Equiv.swap 1 2) (Kcd μ ν χ) x]
    exact Finset.sum_comm
  simp_rw [hterm]
  have hsum_3 : (∑ μ : Fin D, ∑ ν : Fin D, ∑ χ : Fin D,
        iteratedPartial ![μ, ν, χ] (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) x) =
      ∑ γ : Fin 3 → Fin D, iteratedPartial γ (fun y ↦
        counterSuperpotentialKernel X Y (γ 0) (γ 1) (γ 2) y) x := by
    let e3 : (Fin D × Fin D × Fin D) ≃ (Fin 3 → Fin D) :=
      ⟨fun p ↦ ![p.1, p.2.1, p.2.2], fun γ ↦ (γ 0, γ 1, γ 2),
        fun ⟨_, _, _⟩ ↦ rfl, fun γ ↦ by ext i; fin_cases i <;> rfl⟩
    calc ∑ μ : Fin D, ∑ ν : Fin D, ∑ χ : Fin D,
          iteratedPartial ![μ, ν, χ] (fun y ↦ counterSuperpotentialKernel X Y μ ν χ y) x
        = ∑ μ : Fin D, ∑ p : Fin D × Fin D,
          iteratedPartial ![μ, p.1, p.2]
            (fun y ↦ counterSuperpotentialKernel X Y μ p.1 p.2 y) x :=
          Finset.sum_congr rfl fun μ _ ↦
            (Fintype.sum_prod_type (fun p : Fin D × Fin D ↦
              iteratedPartial ![μ, p.1, p.2]
                (fun y ↦ counterSuperpotentialKernel X Y μ p.1 p.2 y) x)).symm
      _ = ∑ p : Fin D × Fin D × Fin D,
          iteratedPartial ![p.1, p.2.1, p.2.2]
            (fun y ↦ counterSuperpotentialKernel X Y p.1 p.2.1 p.2.2 y) x :=
          (Fintype.sum_prod_type (fun p : Fin D × Fin D × Fin D ↦
            iteratedPartial ![p.1, p.2.1, p.2.2]
              (fun y ↦ counterSuperpotentialKernel X Y p.1 p.2.1 p.2.2 y) x)).symm
      _ = ∑ γ : Fin 3 → Fin D, iteratedPartial γ (fun y ↦
            counterSuperpotentialKernel X Y (γ 0) (γ 1) (γ 2) y) x :=
          Fintype.sum_equiv e3 _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum_3]
  exact sum_iteratedPartial_eq_zero_of_symmetrizeTensor_eq_zero
    (fun γ ↦ Kcd (γ 0) (γ 1) (γ 2))
    (fun y γ ↦ symmetrizeTensor_counterSuperpotentialKernel_eq_zero X Y γ y) x

/-- **Converse Failure (`\eqref{340}`, `main.tex:340`)**: for every spacetime dimension `D ≥ 2`,
there exists a smooth symmetric tensor `\mathcal{S}^{μχ}` whose double divergence vanishes
identically off-shell (`∂_μ ∂_χ \mathcal{S}^{μχ} = 0`), yet
`\mathcal{S}^{μχ} + \mathcal{S}^{χμ} ≠ 0`. -/
theorem not_antisymm_of_double_div_zero {D : ℕ} (hD : 2 ≤ D) :
    ∃ (S : Fin D → Fin D → EuclideanSpace ℝ (Fin D) → ℝ),
      (∀ μ χ, ContDiff ℝ ∞ (S μ χ)) ∧
      (∀ μ χ y, S μ χ y = S χ μ y) ∧
      (∀ x, spacetimeDiv (fun μ y ↦ spacetimeDiv (S μ) y) x = 0) ∧
      (∃ μ χ x, S μ χ x + S χ μ x ≠ 0) := by
  let i1 : Fin D := ⟨1, by omega⟩
  let X : Fin D → EuclideanSpace ℝ (Fin D) → ℝ := fun μ y ↦ y μ
  let Y : Fin D → EuclideanSpace ℝ (Fin D) → ℝ := fun μ _ ↦ if μ = i1 then 1 else 0
  have hX : ∀ μ, ContDiff ℝ ∞ (X μ) := fun μ ↦ (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff
  have hY : ∀ μ, ContDiff ℝ ∞ (Y μ) := fun μ ↦ contDiff_const
  let x : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i1 1
  have hx1 : x i1 = 1 := by simp [x]
  refine ⟨counterSuperpotential X Y, contDiff_top_counterSuperpotential hX hY,
    counterSuperpotential_symm X Y, spacetimeDiv_spacetimeDiv_counterSuperpotential_eq_zero hX hY,
    i1, i1, x, ?_⟩
  have hS11 : counterSuperpotential X Y i1 i1 x = 2 * ((D : ℝ) - 1) := by
    rw [counterSuperpotential, spacetimeDiv_apply]
    have hν : ∀ ν : Fin D, partialDeriv ν
        (fun z ↦ counterSuperpotentialKernel X Y i1 ν i1 z) x =
        if ν = i1 then 0 else 2 := fun ν ↦ by
      by_cases hν1 : ν = i1
      · subst hν1
        have hz : (fun z ↦ counterSuperpotentialKernel X Y i1 i1 i1 z) = 0 := by
          ext z; simp only [counterSuperpotentialKernel, X, Y, ↓reduceIte, Pi.zero_apply]; ring
        rw [hz, partialDeriv_zero]
        simp only [↓reduceIte]
      · have hfn : (fun z : EuclideanSpace ℝ (Fin D) ↦
            counterSuperpotentialKernel X Y i1 ν i1 z) =
            fun z ↦ 2 * (EuclideanSpace.proj (𝕜 := ℝ) i1 z *
              EuclideanSpace.proj (𝕜 := ℝ) ν z) := by
          ext z
          simp only [counterSuperpotentialKernel, X, Y, PiLp.proj_apply, ↓reduceIte, hν1]
          ring
        rw [hfn, partialDeriv_const_mul, partialDeriv_mul ν
          (EuclideanSpace.proj (𝕜 := ℝ) i1).differentiableAt
          (EuclideanSpace.proj (𝕜 := ℝ) ν).differentiableAt]
        change 2 * (partialDeriv ν (fun z : EuclideanSpace ℝ (Fin D) ↦ z i1) x * x ν +
          x i1 * partialDeriv ν (fun z : EuclideanSpace ℝ (Fin D) ↦ z ν) x) = _
        rw [partialDeriv_coord, partialDeriv_coord]
        simp only [hν1, ↓reduceIte, hx1]
        ring
    simp_rw [hν, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun ν : Fin D ↦ ¬ν = i1).card = D - 1 := by
      have hs : (Finset.univ.filter fun ν : Fin D ↦ ¬ν = i1) = Finset.univ.erase i1 := by
        ext ν; simp [Finset.mem_erase]
      rw [hs, Finset.card_erase_of_mem (Finset.mem_univ i1), Finset.card_fin]
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]; ring
  rw [hS11]
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

end Papers.arxiv_2508_10540
