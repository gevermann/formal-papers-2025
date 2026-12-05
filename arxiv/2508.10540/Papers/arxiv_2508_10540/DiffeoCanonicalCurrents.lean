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

public import Papers.arxiv_2508_10540.CanonicalCurrents
public import Papers.arxiv_2508_10540.CurrentJetExpansion
public import Papers.arxiv_2508_10540.ElectromagneticCurrent
public import Papers.arxiv_2508_10540.GaugeMetricCouplings
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.NoetherTheorems
public import Papers.arxiv_2508_10540.VariationalCalculus
public import Papers.arxiv_2508_10540.VariationalJet
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Section 5 (Part Ib): Diffeomorphism Lowest-Order Current and Minkowski Limit

Formalizes the explicit lowest-order current `j_{\nu_1}^{\mu_1}` for diffeomorphism-invariant
metric-matter theories (repaired Eq. `\eqref{labo2}`, `main.tex:294`) and its reduction at
`g_{\mu\nu} = \eta_{\mu\nu}` (`minkowskiMetricField D`) to the canonical energy-momentum current of
the Minkowski matter theory `L_m|_{g = \eta}` (`main.tex:298, 311`) from Section 5 of Nuno Barros
e Sá, *"Improper currents in theories with local invariance"* (`arXiv:2508.10540v1`), under standard
Lean axioms.

## Main Definitions and Theorems

* `diffeoMatterConfig`, `diffeoMatterSymCoeff`, `diffeoCoordCoeff`,
  `localSymmetryVariation_diffeoMatterSymCoeff_metric`, `expandedCurrent_diffeoCoordCoeff`:
  metric-plus-matter field configuration, Levi-Civita metric variation coefficients, and coordinate
  variation coefficients `δx^{μ₁} = ε^{μ₁}`.
* `diffeo_lowest_order_current_eq`: derives `j_{\nu_1}^{\mu_1}` directly from
  `fullNoetherJetCoeff`, repairing the missing overall minus sign and repeated
  `\Gamma_{\nu_1 \nu_2 \nu_3}` index in `\eqref{labo2}`.
* `diffeo_lowest_order_current_at_minkowski`: proves that setting `g_{\mu\nu} = \eta_{\mu\nu}`
  annihilates the Christoffel metric sum and recovers the canonical current of `L_m|_{g = \eta}`.

Source discrepancies: `diffeo_lowest_order_current_eq` repairs the missing overall minus sign
and repeated
`\Gamma_{\nu_1 \nu_2 \nu_3}` index in `\eqref{labo2}` (`main.tex:294`); see `DiffeoCurrentErrata`
for a compiling curved-metric counterexample to the printed formula.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open MeasureTheory Topology Filter
open scoped ContDiff

private theorem sum_fin_two_add {n : ℕ} (F : Fin (n + 2) → ℝ) :
    (∑ k : Fin (n + 2), F k) = F 0 + F 1 + ∑ k : Fin n, F k.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : F (0 : Fin (n + 1)).succ = F 1 := by congr 1
  rw [h1, ← add_assoc]

private theorem sum_fin_max_one_add {m : ℕ} (F : Fin (max 1 m + 1) → ℝ) :
    (∑ k : Fin (max 1 m + 1), F k) =
      F ⟨0, by omega⟩ + F ⟨1, by omega⟩ +
        ∑ k : Fin (max 1 m - 1), F ⟨k.1 + 2, by omega⟩ := by
  have h1 : max 1 m + 1 = (max 1 m - 1) + 2 := by omega
  rw [Fintype.sum_equiv (finCongr h1) _ (fun k ↦ F (finCongr h1.symm k))
      (fun k ↦ congrArg F (Equiv.symm_apply_apply (finCongr h1) k).symm),
    sum_fin_two_add]
  have hz : finCongr h1.symm 0 = (⟨0, by omega⟩ : Fin (max 1 m + 1)) := by ext; simp
  have ho : finCongr h1.symm 1 = (⟨1, by omega⟩ : Fin (max 1 m + 1)) := by
    ext; simp [Nat.mod_eq_of_lt (by omega : 1 < max 1 m - 1 + 2)]
  rw [hz, ho]
  congr 1

private theorem sum_fin_val_zero {D M : ℕ} {k : Fin M} (hk : k.1 = 0)
    (F : (Fin k.1 → Fin D) → ℝ) :
    (∑ μ : Fin k.1 → Fin D, F μ) = F (Fin.elim0 ∘ finCongr hk) := by
  have heq : ∀ μ : Fin k.1 → Fin D, μ = Fin.elim0 ∘ finCongr hk := fun μ ↦
    funext fun i ↦ absurd i.2 (by omega)
  exact Finset.sum_eq_single (Fin.elim0 ∘ finCongr hk) (fun μ _ hne ↦ absurd (heq μ) hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private theorem sum_fin_val_one {D M : ℕ} {k : Fin M} (hk : k.1 = 1)
    (F : (Fin k.1 → Fin D) → ℝ) :
    (∑ μ : Fin k.1 → Fin D, F μ) = ∑ ν : Fin D, F ((fun _ : Fin 1 ↦ ν) ∘ finCongr hk) := by
  let e : Fin D ≃ (Fin k.1 → Fin D) :=
    ⟨fun ν ↦ (fun _ : Fin 1 ↦ ν) ∘ finCongr hk, fun μ ↦ μ ⟨0, by omega⟩,
      fun _ ↦ rfl, fun μ ↦ funext fun i ↦ congrArg μ (Fin.ext (by have := i.2; omega))⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Flattens metric components `g_{ν₂ ν₃}` (`finProdFinEquiv (ν₂, ν₃)`) and matter fields `φ_I`
into a single `Fin (D * D + N_m)` field configuration. -/
noncomputable def diffeoMatterConfig {D N_m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) :
    Fin (D * D + N_m) → EuclideanSpace ℝ (Fin D) → ℝ :=
  Fin.append (fun idx ↦ let p := finProdFinEquiv.symm idx; metricComp g p.1 p.2) φ_m

/-- Metric component evaluation for `diffeoMatterConfig`. -/
@[simp]
theorem diffeoMatterConfig_metric {D N_m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (ν₂ ν₃ : Fin D) :
    diffeoMatterConfig g φ_m (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) =
      metricComp g ν₂ ν₃ := by
  dsimp only [diffeoMatterConfig]
  rw [Fin.append_left, Equiv.symm_apply_apply]

/-- Matter component evaluation for `diffeoMatterConfig`. -/
@[simp]
theorem diffeoMatterConfig_matter {D N_m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (I : Fin N_m) :
    diffeoMatterConfig g φ_m (Fin.natAdd (D * D) I) = φ_m I := by
  simp [diffeoMatterConfig, Fin.append_right]

/-- `diffeoMatterConfig` is `C^∞` for smooth `g` and `φ_m`. -/
theorem contDiff_top_diffeoMatterConfig {D N_m : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hφ : ∀ I, ContDiff ℝ ∞ (φ_m I))
    (K : Fin (D * D + N_m)) : ContDiff ℝ ∞ (diffeoMatterConfig g φ_m K) :=
  Fin.addCases (fun idx ↦ by
    simpa [diffeoMatterConfig, Fin.append_left] using
      contDiff_top_metricComp hg (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    (fun I ↦ by simpa [diffeoMatterConfig, Fin.append_right] using hφ I) K

/-- Unified diffeomorphism symmetry variation coefficients for the metric tensor
(`δg_{ν₂ ν₃} = -(Γ_{ν₁ ν₂ ν₃} + Γ_{ν₁ ν₃ ν₂}) ξ^{ν₁} - g_{ν₁ ν₂} ∂_{ν₃} ξ^{ν₁} -
g_{ν₁ ν₃} ∂_{ν₂} ξ^{ν₁}`, Eq. 233) coupled to matter fields with coefficients `f_m`. -/
noncomputable def diffeoMatterSymCoeff {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (f_m : SymCoeff D N_m D m) : SymCoeff D (D * D + N_m) D (max 1 m) :=
  Fin.addCases
    (fun idx ν₁ k μ x ↦
      let p := finProdFinEquiv.symm idx
      if k.1 = 0 then
        -(TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) +
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single p.2 1) (EuclideanSpace.single p.1 1))
      else if hk1 : k.1 = 1 then
        -(if μ ⟨0, by omega⟩ = p.2 then metricComp g ν₁ p.1 x else 0) -
          (if μ ⟨0, by omega⟩ = p.1 then metricComp g ν₁ p.2 x else 0)
      else 0)
    (fun I ν₁ k μ x ↦ if hk : k.1 < m + 1 then f_m I ν₁ ⟨k.1, hk⟩ μ x else 0)

/-- Matter component evaluation for `diffeoMatterSymCoeff`. -/
theorem diffeoMatterSymCoeff_matter {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (f_m : SymCoeff D N_m D m) (I : Fin N_m) (ν₁ : Fin D)
    (k : Fin (max 1 m + 1)) (μ : Fin k.1 → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    diffeoMatterSymCoeff g f_m (Fin.natAdd (D * D) I) ν₁ k μ x =
      if hk : k.1 < m + 1 then f_m I ν₁ ⟨k.1, hk⟩ μ x else 0 := by
  dsimp only [diffeoMatterSymCoeff]
  rw [Fin.addCases_right]

/-- `diffeoMatterSymCoeff` is totally symmetric whenever `f_m` is totally symmetric. -/
theorem isTotallySymmetric_diffeoMatterSymCoeff {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    {f_m : SymCoeff D N_m D m}
    (hf_sym : ∀ I a k x, IsTotallySymmetric (fun α ↦ f_m I a k α x))
    (K : Fin (D * D + N_m)) (ν₁ : Fin D) (k : Fin (max 1 m + 1))
    (x : EuclideanSpace ℝ (Fin D)) :
    IsTotallySymmetric (fun α ↦ diffeoMatterSymCoeff g f_m K ν₁ k α x) := by
  refine Fin.addCases (fun idx ↦ ?_) (fun I ↦ ?_) K
  · intro σ α; simp only [diffeoMatterSymCoeff, Fin.addCases_left]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
    · by_cases hk1 : k.1 = 1
      · simp only [hk0, ↓reduceIte]
        simp only [hk1, ↓reduceDIte]
        have hperm : ∀ i : Fin k.1, α (σ i) = α i := fun i ↦ by
          have hsub : Subsingleton (Fin k.1) :=
            ⟨fun u v ↦ Fin.ext (by have hu := u.2; have hv := v.2; omega)⟩
          exact congrArg α (Subsingleton.elim (σ i) i)
        simp [hperm]
      · simp only [hk0, hk1, ↓reduceIte, ↓reduceDIte]
  · intro σ α; simp only [diffeoMatterSymCoeff, Fin.addCases_right]
    split_ifs with hk
    · exact hf_sym I ν₁ ⟨k.1, hk⟩ x σ α
    · rfl

/-- `diffeoMatterSymCoeff` is `C^∞` for smooth `g` and `f_m`. -/
theorem contDiff_top_diffeoMatterSymCoeff {D N_m m : ℕ}
    {g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ}
    {f_m : SymCoeff D N_m D m} (hg : ContDiff ℝ ∞ g)
    (hf : ∀ I a k μ, ContDiff ℝ ∞ (f_m I a k μ))
    (K : Fin (D * D + N_m)) (ν₁ : Fin D) (k : Fin (max 1 m + 1)) (μ : Fin k.1 → Fin D) :
    ContDiff ℝ ∞ (diffeoMatterSymCoeff g f_m K ν₁ k μ) := by
  refine Fin.addCases (fun idx ↦ ?_) (fun I ↦ ?_) K
  · by_cases hk0 : k.1 = 0
    · simp only [diffeoMatterSymCoeff, Fin.addCases_left, hk0, ↓reduceIte]
      have hch : ∀ u v w : EuclideanSpace ℝ (Fin D), ContDiff ℝ ∞
          (fun x ↦ TauCeti.Manifold.christoffelFirstKind g x u v w) := fun u v w ↦ by
        simp only [TauCeti.Manifold.christoffelFirstKind_apply]
        have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
        exact ((((hfd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
          contDiff_const).add
          (((hfd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
            contDiff_const) |>.sub
          (((hfd.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
            contDiff_const)).div_const 2
      exact ((hch _ _ _).add (hch _ _ _)).neg
    · by_cases hk1 : k.1 = 1
      · simp only [diffeoMatterSymCoeff, Fin.addCases_left, hk0, ↓reduceIte]
        simp only [hk1, ↓reduceDIte]
        refine (ContDiff.neg ?_).sub ?_
        · by_cases hμ : μ ⟨0, by omega⟩ = (finProdFinEquiv.symm idx).2
          · simp only [hμ, ↓reduceIte]; exact contDiff_top_metricComp hg _ _
          · simp only [hμ, ↓reduceIte]; exact contDiff_const
        · by_cases hμ : μ ⟨0, by omega⟩ = (finProdFinEquiv.symm idx).1
          · simp only [hμ, ↓reduceIte]; exact contDiff_top_metricComp hg _ _
          · simp only [hμ, ↓reduceIte]; exact contDiff_const
      · simp only [diffeoMatterSymCoeff, Fin.addCases_left, hk0, hk1, ↓reduceIte, ↓reduceDIte]
        exact contDiff_const
  · simp only [diffeoMatterSymCoeff, Fin.addCases_right]
    split_ifs with hk
    · exact hf I ν₁ ⟨k.1, hk⟩ μ
    · exact contDiff_const

/-- Evaluating `localSymmetryVariation` on a metric component of `diffeoMatterSymCoeff` yields
`diffeoMetricVariation g ε ν₂ ν₃ x` (`\eqref{labu0}`). -/
theorem localSymmetryVariation_diffeoMatterSymCoeff_metric {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (f_m : SymCoeff D N_m D m) (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (ν₂ ν₃ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    localSymmetryVariation (diffeoMatterSymCoeff g f_m) ε
        (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) x =
      diffeoMetricVariation g ε ν₂ ν₃ x := by
  rw [localSymmetryVariation_apply]
  have hterm : ∀ ν₁ : Fin D, (∑ k : Fin (max 1 m + 1), ∑ μ : Fin k.1 → Fin D,
        diffeoMatterSymCoeff g f_m
          (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ν₁ k μ x *
          iteratedPartial μ (ε ν₁) x) =
      -((TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) * ε ν₁ x +
        metricComp g ν₁ ν₂ x * partialDeriv ν₃ (ε ν₁) x +
        metricComp g ν₁ ν₃ x * partialDeriv ν₂ (ε ν₁) x) := fun ν₁ ↦ by
    rw [sum_fin_max_one_add]
    have h0 : (∑ μ : Fin (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 → Fin D,
          diffeoMatterSymCoeff g f_m
            (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ν₁ ⟨0, by omega⟩ μ x *
            iteratedPartial μ (ε ν₁) x) =
        -(TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
          TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single ν₁ 1)
            (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) * ε ν₁ x := by
      rw [sum_fin_val_zero (rfl : (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 = 0),
        iteratedPartial_of_val_zero (rfl : (⟨0, by omega⟩ : Fin (max 1 m + 1)).1 = 0)]
      dsimp only [diffeoMatterSymCoeff]
      rw [Fin.addCases_left, Equiv.symm_apply_apply]
      rfl
    have h1 : (∑ μ : Fin (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 → Fin D,
          diffeoMatterSymCoeff g f_m
            (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ν₁ ⟨1, by omega⟩ μ x *
            iteratedPartial μ (ε ν₁) x) =
        -(metricComp g ν₁ ν₂ x * partialDeriv ν₃ (ε ν₁) x +
          metricComp g ν₁ ν₃ x * partialDeriv ν₂ (ε ν₁) x) := by
      rw [sum_fin_val_one (rfl : (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 = 1)]
      have hsub : ∀ μ : Fin D,
          diffeoMatterSymCoeff g f_m
              (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ν₁ ⟨1, by omega⟩
              ((fun _ : Fin 1 ↦ μ) ∘ finCongr rfl) x *
            iteratedPartial ((fun _ : Fin 1 ↦ μ) ∘ finCongr rfl) (ε ν₁) x =
          -(if μ = ν₃ then metricComp g ν₁ ν₂ x * partialDeriv ν₃ (ε ν₁) x else 0) -
            (if μ = ν₂ then metricComp g ν₁ ν₃ x * partialDeriv ν₂ (ε ν₁) x else 0) := fun μ ↦ by
        rw [iteratedPartial_of_val_one (rfl : (⟨1, by omega⟩ : Fin (max 1 m + 1)).1 = 1) μ]
        dsimp only [diffeoMatterSymCoeff]
        rw [Fin.addCases_left, Equiv.symm_apply_apply]
        simp only [Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte, Function.comp_apply]
        by_cases h1 : μ = ν₃ <;> by_cases h2 : μ = ν₂
        · subst h1; subst h2; simp; ring
        · subst h1; simp only [↓reduceIte, h2]; ring
        · subst h2; simp only [↓reduceIte, h1]; ring
        · simp only [h1, h2, ↓reduceIte, neg_zero, sub_self, zero_mul]
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have htail : (∑ k : Fin (max 1 m - 1), ∑ μ : Fin (⟨k.1 + 2, by omega⟩ :
            Fin (max 1 m + 1)).1 → Fin D,
          diffeoMatterSymCoeff g f_m
            (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ν₁ ⟨k.1 + 2, by omega⟩ μ x *
            iteratedPartial μ (ε ν₁) x) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun μ _ ↦ by
        dsimp only [diffeoMatterSymCoeff]
        rw [Fin.addCases_left]
        simp only [show k.1 + 2 ≠ 0 from by omega, show k.1 + 2 ≠ 1 from by omega,
          ↓reduceIte, ↓reduceDIte, zero_mul]
    rw [h0, h1, htail, add_zero]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [← neg_neg (diffeoMetricVariation g ε ν₂ ν₃ x), neg_diffeoMetricVariation_eq_christoffel]

/-- Coordinate variation coefficient `ξCoeff` for `δx^{μ₁} = ε^{μ₁}` (`ξ^{μ₁} = ∑_{ν₁}
δ_{ν₁}^{μ₁} ε^{ν₁}`). -/
def diffeoCoordCoeff {D P : ℕ} : CurrentCoeff D D P :=
  fun ν₁ i μ _ ↦ if i.1 = 0 then (if μ 0 = ν₁ then 1 else 0) else 0

/-- Evaluating `expandedCurrent diffeoCoordCoeff ε μ₀ x` yields `ε μ₀ x`. -/
@[simp]
theorem expandedCurrent_diffeoCoordCoeff {D P : ℕ}
    (ε : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (μ₀ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    expandedCurrent (diffeoCoordCoeff (D := D) (P := P)) ε μ₀ x = ε μ₀ x := by
  have hlast : (0 : Fin ((0 : Fin (P + 1)).1 + 1)) = Fin.last _ := by ext; simp
  rw [expandedCurrent_apply, Finset.sum_eq_single μ₀]
  · rw [Fin.sum_univ_succ]
    have h0 : (∑ α : Fin ((0 : Fin (P + 1)).1) → Fin D,
        diffeoCoordCoeff (D := D) (P := P) μ₀ 0 (Fin.snoc α μ₀) x *
          iteratedPartial α (ε μ₀) x) = ε μ₀ x := by
      rw [sum_fin_val_zero (rfl : (0 : Fin (P + 1)).1 = 0),
        iteratedPartial_of_val_zero (rfl : (0 : Fin (P + 1)).1 = 0)]
      dsimp only [diffeoCoordCoeff]
      rw [hlast, Fin.snoc_last]
      simp
    have htail : (∑ i : Fin P, ∑ α : Fin i.succ.1 → Fin D,
        diffeoCoordCoeff (D := D) (P := P) μ₀ i.succ (Fin.snoc α μ₀) x *
          iteratedPartial α (ε μ₀) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ by
        simp [diffeoCoordCoeff]
    rw [h0, htail, add_zero]
  · intro a _ ha
    rw [Fin.sum_univ_succ]
    have h0 : (∑ α : Fin ((0 : Fin (P + 1)).1) → Fin D,
        diffeoCoordCoeff (D := D) (P := P) a 0 (Fin.snoc α μ₀) x *
          iteratedPartial α (ε a) x) = 0 := by
      rw [sum_fin_val_zero (rfl : (0 : Fin (P + 1)).1 = 0)]
      dsimp only [diffeoCoordCoeff]
      rw [hlast, Fin.snoc_last]
      simp [ha.symm]
    have htail : (∑ i : Fin P, ∑ α : Fin i.succ.1 → Fin D,
        diffeoCoordCoeff (D := D) (P := P) a i.succ (Fin.snoc α μ₀) x *
          iteratedPartial α (ε a) x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ by
        simp [diffeoCoordCoeff]
    rw [h0, htail, add_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `diffeoCoordCoeff` is `C^∞` and prefix-symmetric. -/
theorem contDiff_top_diffeoCoordCoeff {D P : ℕ}
    (a : Fin D) (i : Fin (P + 1)) (μ : Fin (i.1 + 1) → Fin D) :
    ContDiff ℝ ∞ (diffeoCoordCoeff (D := D) (P := P) a i μ) := by
  change ContDiff ℝ ∞ (fun _ ↦ if i.1 = 0 then (if μ 0 = a then (1 : ℝ) else 0) else 0)
  exact contDiff_const

/-- `diffeoCoordCoeff` is prefix-symmetric. -/
theorem isPrefixSymmetric_diffeoCoordCoeff {D P : ℕ}
    (a : Fin D) (i : Fin (P + 1)) (x : EuclideanSpace ℝ (Fin D)) :
    IsPrefixSymmetric (fun μ ↦ diffeoCoordCoeff (D := D) (P := P) a i μ x) := by
  intro σ μ ν; dsimp only [diffeoCoordCoeff]
  by_cases hi : i.1 = 0
  · obtain rfl : i = 0 := Fin.ext hi
    have hμ : μ ∘ σ = μ := funext fun k ↦ absurd k.2 (by simp)
    rw [hμ]
  · simp [hi]

private theorem diffeoMatterSymCoeff_metric_zero {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (f_m : SymCoeff D N_m D m) (idx : Fin (D * D)) (ν₁ : Fin D) :
    diffeoMatterSymCoeff g f_m (Fin.castAdd N_m idx) ν₁ 0 Fin.elim0 =
      fun z ↦ -(
        TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
          (EuclideanSpace.single (finProdFinEquiv.symm idx).1 1)
          (EuclideanSpace.single (finProdFinEquiv.symm idx).2 1) +
        TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
          (EuclideanSpace.single (finProdFinEquiv.symm idx).2 1)
          (EuclideanSpace.single (finProdFinEquiv.symm idx).1 1)) := by
  ext z; simp [diffeoMatterSymCoeff]

private theorem diffeoMatterSymCoeff_matter_zero {D N_m m : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (f_m : SymCoeff D N_m D m) (I : Fin N_m) (ν₁ : Fin D) :
    diffeoMatterSymCoeff g f_m (Fin.natAdd (D * D) I) ν₁ 0 Fin.elim0 =
      f_m I ν₁ 0 Fin.elim0 := by
  ext z; simp [diffeoMatterSymCoeff]

/-- **Diffeomorphism Lowest-Order Current (`\eqref{labo2}`, repaired)**:
derives the exact lowest-order coefficient `j_{ν_1}^{μ_1}` from `bVertJetCoeff`, `-L δx^{μ_1}`, and
`kCoeff`, repairing the missing overall minus sign and the repeated index
`Γ_{ν₁ ν₂ ν₃} + Γ_{ν₁ ν₂ ν₃} \mapsto -(Γ_{ν₁ ν₂ ν₃} + Γ_{ν₁ ν₃ ν₂})` in `\eqref{labo2}`. -/
theorem diffeo_lowest_order_current_eq {D N_m m n : ℕ}
    (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) →L[ℝ]
      EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ)
    (L_m : JetFiber D (D * D + N_m) (n + 1) → ℝ)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (f_m : SymCoeff D N_m D m)
    (kCoeff : CurrentCoeff D D (max 1 m + n)) (ν₁ μ₁ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L_m (diffeoMatterConfig g φ_m)
        (diffeoMatterSymCoeff g f_m) diffeoCoordCoeff kCoeff ν₁ 0 (fun _ ↦ μ₁) x =
      -(∑ ν₂ : Fin D, ∑ ν₃ : Fin D, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃)))
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig g φ_m) y) *
              iteratedPartial γ (fun z ↦
                TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                  (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
                TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                  (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) y) x) +
      (∑ I : Fin N_m, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.natAdd (D * D) I)
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig g φ_m) y) *
              iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y) x) -
      L_m (jetProlongation (diffeoMatterConfig g φ_m) x) * (if μ₁ = ν₁ then 1 else 0) +
      kCoeff ν₁ 0 (fun _ ↦ μ₁) x := by
  rw [fullNoetherJetCoeff_zero_eq]
  have hcoord : diffeoCoordCoeff (D := D) (P := max 1 m + n) ν₁ 0 (fun _ ↦ μ₁) x =
      if μ₁ = ν₁ then 1 else 0 := rfl
  rw [hcoord]
  have hb : (∑ K : Fin (D * D + N_m), ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m K ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig g φ_m) y) *
              iteratedPartial γ (diffeoMatterSymCoeff g f_m K ν₁ 0 Fin.elim0) y) x) =
      -(∑ ν₂ : Fin D, ∑ ν₃ : Fin D, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃)))
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig g φ_m) y) *
              iteratedPartial γ (fun z ↦
                TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                  (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
                TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                  (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)) y) x) +
      (∑ I : Fin N_m, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.natAdd (D * D) I)
                ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig g φ_m) y) *
              iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y) x) := by
    rw [Fin.sum_univ_add]
    congr 1
    · simp_rw [diffeoMatterSymCoeff_metric_zero]
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin D × Fin D ↦
          ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
            (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
              ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
                iteratedPartial β (fun y ↦
                  lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv p))
                    ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                    ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                      have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                      change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                    (jetProlongation (diffeoMatterConfig g φ_m) y) *
                  iteratedPartial γ (fun z ↦ -(
                    TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) +
                    TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                      (EuclideanSpace.single p.2 1) (EuclideanSpace.single p.1 1))) y) x)
          (fun idx ↦ by dsimp only; rw [Equiv.apply_symm_apply])]
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν₂ _ ↦ by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ν₃ _ ↦ by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by
              rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun β _ ↦ by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun γ _ ↦ ?_
                let chSum : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦
                  TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                    (EuclideanSpace.single ν₂ 1) (EuclideanSpace.single ν₃ 1) +
                  TauCeti.Manifold.christoffelFirstKind g z (EuclideanSpace.single ν₁ 1)
                    (EuclideanSpace.single ν₃ 1) (EuclideanSpace.single ν₂ 1)
                have hneg1 : ∀ y, iteratedPartial γ (-chSum) y = -iteratedPartial γ chSum y :=
                  fun y ↦ iteratedPartial_neg γ chSum y
                have hneg : (fun y ↦ lagrangianJetPartial L_m
                      (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                      ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                        change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                      (jetProlongation (diffeoMatterConfig g φ_m) y) *
                    iteratedPartial γ (fun z ↦ -chSum z) y) =
                    -(fun y ↦ lagrangianJetPartial L_m
                      (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃))) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                      ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                        change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                      (jetProlongation (diffeoMatterConfig g φ_m) y) *
                    iteratedPartial γ chSum y) := by
                  ext y
                  change _ * iteratedPartial γ (-chSum) y = -(_ * _)
                  rw [hneg1 y]; ring
                rw [hneg, iteratedPartial_neg]
    · simp_rw [diffeoMatterSymCoeff_matter_zero]
  rw [hb]

/-- **Canonical Current in Flat Minkowski Spacetime (`main.tex:298`)**: setting
`g_{μν} = η_{μν}` (`minkowskiMetricField D`) annihilates the Christoffel metric sum and leaves
the canonical energy-momentum current of the Minkowski matter theory `L_m|_{g = η}`. -/
theorem diffeo_lowest_order_current_at_minkowski {D N_m m n : ℕ}
    {L_m : JetFiber D (D * D + N_m) (n + 1) → ℝ} (hLm : ContDiff ℝ ∞ L_m)
    (φ_m : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ) (f_m : SymCoeff D N_m D m)
    (kCoeff : CurrentCoeff D D (max 1 m + n)) (ν₁ μ₁ : Fin D)
    (x : EuclideanSpace ℝ (Fin D)) :
    fullNoetherJetCoeff L_m (diffeoMatterConfig (minkowskiMetricField D) φ_m)
        (diffeoMatterSymCoeff (minkowskiMetricField D) f_m) diffeoCoordCoeff kCoeff ν₁ 0
        (fun _ ↦ μ₁) x =
      bVertJetCoeff
          (restrictMatterLagrangian L_m (constFieldJet (fun idx ↦
            let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2))) φ_m f_m ν₁ 0
          (fun _ ↦ μ₁) x -
        restrictMatterLagrangian L_m (constFieldJet (fun idx ↦
          let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2)) (jetProlongation φ_m x) *
          (if μ₁ = ν₁ then 1 else 0) +
        kCoeff ν₁ 0 (fun _ ↦ μ₁) x := by
  rw [diffeo_lowest_order_current_eq]
  have hch : ∀ ν₂ ν₃ : Fin D, (fun z ↦
      TauCeti.Manifold.christoffelFirstKind (minkowskiMetricField D) z
        (EuclideanSpace.single ν₁ 1) (EuclideanSpace.single ν₂ 1)
        (EuclideanSpace.single ν₃ 1) +
      TauCeti.Manifold.christoffelFirstKind (minkowskiMetricField D) z
        (EuclideanSpace.single ν₁ 1) (EuclideanSpace.single ν₃ 1)
        (EuclideanSpace.single ν₂ 1)) = 0 := fun ν₂ ν₃ ↦ by
    ext z; simp [christoffelFirstKind_minkowski]
  have hzero_ch : -(∑ ν₂ : Fin D, ∑ ν₃ : Fin D, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
      (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
        ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
          iteratedPartial β (fun y ↦
            lagrangianJetPartial L_m (Fin.castAdd N_m (finProdFinEquiv (ν₂, ν₃)))
              ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
              ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
              (jetProlongation (diffeoMatterConfig (minkowskiMetricField D) φ_m) y) *
            iteratedPartial γ (fun z ↦
              TauCeti.Manifold.christoffelFirstKind (minkowskiMetricField D) z
                (EuclideanSpace.single ν₁ 1) (EuclideanSpace.single ν₂ 1)
                (EuclideanSpace.single ν₃ 1) +
              TauCeti.Manifold.christoffelFirstKind (minkowskiMetricField D) z
                (EuclideanSpace.single ν₁ 1) (EuclideanSpace.single ν₃ 1)
                (EuclideanSpace.single ν₂ 1)) y) x) = 0 := by
    simp_rw [hch]
    have h0 : ∀ (r : ℕ) (γ : Fin r → Fin D) (y : EuclideanSpace ℝ (Fin D)),
        iteratedPartial γ (0 : EuclideanSpace ℝ (Fin D) → ℝ) y = 0 := fun r γ y ↦
      iteratedPartial_zero γ y
    simp_rw [h0, mul_zero]
    have h0' : ∀ (r : ℕ) (β : Fin r → Fin D),
        iteratedPartial β (fun _ : EuclideanSpace ℝ (Fin D) ↦ (0 : ℝ)) x = 0 := fun r β ↦
      iteratedPartial_zero β x
    simp_rw [h0']
    simp
  rw [hzero_ch, zero_add, bVertJetCoeff_zero_eq]
  have hcfg : diffeoMatterConfig (minkowskiMetricField D) φ_m =
      Fin.append (fun idx _ ↦
        let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2) φ_m := by
    ext K y; refine Fin.addCases (fun idx ↦ by
      simp [diffeoMatterConfig, Fin.append_left, metricComp_apply, minkowskiMetricField_comp])
      (fun I ↦ by simp [diffeoMatterConfig, Fin.append_right]) K
  have hmat : (∑ I : Fin N_m, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial L_m (Fin.natAdd (D * D) I) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation (diffeoMatterConfig (minkowskiMetricField D) φ_m) y) *
              iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y) x) =
      ∑ I : Fin N_m, ∑ j : Fin (n + 1), ∑ i : Fin (j.1 + 1),
        (-1 : ℝ) ^ (i.1 + 1) * (Nat.choose (j.1 + 1) (i.1 + 1) : ℝ) *
          ∑ β : Fin i.1 → Fin D, ∑ γ : Fin (j.1 - i.1) → Fin D,
            iteratedPartial β (fun y ↦
              lagrangianJetPartial
                (restrictMatterLagrangian L_m (constFieldJet (fun idx ↦
                  let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2)))
                I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
                ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
                  have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
                  change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
                (jetProlongation φ_m y) *
              iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y) x := by
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ ?_)
    have hfn : (fun y ↦ lagrangianJetPartial L_m (Fin.natAdd (D * D) I)
          ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
            have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
            change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
          (jetProlongation (diffeoMatterConfig (minkowskiMetricField D) φ_m) y) *
          iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y) =
        fun y ↦ lagrangianJetPartial
          (restrictMatterLagrangian L_m (constFieldJet (fun idx ↦
            let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2)))
          I ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          ((Fin.cons μ₁ (Fin.append β γ)) ∘ finCongr (by
            have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
            change j.1 + 1 = i.1 + (j.1 - i.1) + 1; omega))
          (jetProlongation φ_m y) *
          iteratedPartial γ (f_m I ν₁ 0 Fin.elim0) y := by
      ext y; rw [hcfg, ← lagrangianJetPartial_restrictMatterLagrangian hLm _ φ_m I]
    rw [hfn]
  have hlag : L_m (jetProlongation (diffeoMatterConfig (minkowskiMetricField D) φ_m) x) =
      restrictMatterLagrangian L_m (constFieldJet (fun idx ↦
        let p := finProdFinEquiv.symm idx; minkowskiEta p.1 p.2)) (jetProlongation φ_m x) := by
    rw [restrictMatterLagrangian_apply, hcfg, append_const_jetProlongation]
  rw [hmat, hlag]

end Papers.arxiv_2508_10540
