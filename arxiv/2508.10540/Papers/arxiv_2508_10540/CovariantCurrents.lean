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

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2508_10540.CovariantCoefficientSystem
public import Papers.arxiv_2508_10540.CovariantConservation
public import Papers.arxiv_2508_10540.GaugeMetricCouplings
public import Papers.arxiv_2508_10540.JetCalculus
public import Papers.arxiv_2508_10540.VariationalCalculus
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Section 4 (Part IV): Canonical–Covariant Current Decomposition and Witnesses

Formalizes the backward recursion solution for `j_a^μ - \mathcal{J}_a^μ`, the main
canonical–covariant current decomposition `j_a^μ = \mathcal{J}_a^μ + Ψ_a^μ + S_a^μ`
(`\eqref{e41}`, `main.tex:274-282`), and concrete smooth non-abelian `𝔰𝔬(3)` gauge and non-flat
Riemannian metric witnesses from Section 4 of Nuno Barros e Sá, *"Improper currents in theories
with local invariance"* (`arXiv:2508.10540v1`), under standard Lean axioms.

## Main Definitions and Theorems

* `lowest_order_current_eq_covariant_add_improper`: proves `j_a^μ = \mathcal{J}_a^μ + Ψ_a^μ +
  S_a^μ` (`\eqref{e41}`) under matter local invariance with `m ≤ P`.
* `so3_gauge_covariant_nonvacuous`, `nonflat_metric_diffeo_nonvacuous`: smooth non-abelian
  `Cross.lieRing` (`𝔰𝔬(3)`) gauge theory and non-flat `D = 2` Riemannian metric witnesses verifying
  joint non-vacuity of the covariant pairing and Levi-Civita connection identities.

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

private theorem sum_fin_nat_eq_elim0 {D n : ℕ} (hn : n = 0) (f : (Fin n → Fin D) → ℝ) :
    (∑ α : Fin n → Fin D, f α) = f (Fin.elim0 ∘ finCongr hn) := by
  subst hn
  exact Finset.sum_eq_single Fin.elim0 (fun α _ h ↦ absurd (Subsingleton.elim α Fin.elim0) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private theorem iteratedPartial_elim0_comp {D n : ℕ} (hn : n = 0)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.elim0 ∘ finCongr hn) f x = f x := by
  subst hn; rfl

private def appIdx {D a b c : ℕ} (h : a + b = c)
    (μ : Fin a → Fin D) (ν : Fin b → Fin D) : Fin c → Fin D :=
  Fin.append μ ν ∘ finCongr h.symm

private theorem appIdx_zero {D a : ℕ} (h : a + 0 = a) (μ : Fin a → Fin D) :
    appIdx h μ Fin.elim0 = μ := by
  ext ⟨k, hk⟩
  have hcast : finCongr h.symm ⟨k, hk⟩ = Fin.castAdd 0 ⟨k, hk⟩ := rfl
  simp only [appIdx, Function.comp_apply, hcast, Fin.append_left]

private theorem appIdx_one {D a : ℕ} (h : a + 1 = a + 1) (μ : Fin a → Fin D)
    (ν : Fin 1 → Fin D) : appIdx h μ ν = Fin.snoc μ (ν 0) := by
  ext i
  refine Fin.lastCases ?_ (fun b ↦ ?_) i
  · have hcast : finCongr h.symm (Fin.last a) = Fin.natAdd a (0 : Fin 1) := by ext; simp
    simp only [appIdx, Function.comp_apply, hcast, Fin.append_right, Fin.snoc_last]
  · have hcast : finCongr h.symm b.castSucc = Fin.castAdd 1 b := rfl
    simp only [appIdx, Function.comp_apply, hcast, Fin.append_left, Fin.snoc_castSucc]

private theorem appIdx_snoc {D a b c : ℕ} (h1 : a + 1 + b = c) (h2 : a + (b + 1) = c)
    (μ : Fin a → Fin D) (ν₀ : Fin D) (ν : Fin b → Fin D) :
    appIdx h1 (Fin.snoc μ ν₀) ν = appIdx h2 μ (Fin.cons ν₀ ν) := by
  ext ⟨k, hk⟩
  simp only [appIdx, Function.comp_apply, finCongr_apply]
  rcases Nat.lt_trichotomy k a with hlt | rfl | hgt
  · have hL : Fin.cast h1.symm ⟨k, hk⟩ = Fin.castAdd b (Fin.castSucc ⟨k, hlt⟩) := rfl
    have hR : Fin.cast h2.symm ⟨k, hk⟩ = Fin.castAdd (b + 1) ⟨k, hlt⟩ := rfl
    rw [hL, hR, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
  · have hL : Fin.cast h1.symm ⟨k, hk⟩ = Fin.castAdd b (Fin.last k) := by ext; simp
    have hR : Fin.cast h2.symm ⟨k, hk⟩ = Fin.natAdd k 0 := by ext; simp
    rw [hL, hR, Fin.append_left, Fin.snoc_last, Fin.append_right, Fin.cons_zero]
  · have hL : Fin.cast h1.symm ⟨k, hk⟩ = Fin.natAdd (a + 1) ⟨k - (a + 1), by omega⟩ := by
      ext; simp; omega
    have hR : Fin.cast h2.symm ⟨k, hk⟩ =
        Fin.natAdd a (⟨k - (a + 1), by omega⟩ : Fin b).succ := by ext; simp; omega
    rw [hL, hR, Fin.append_right, Fin.append_right, Fin.cons_succ]

private theorem appIdx_single {D b : ℕ} (h : 1 + b = b + 1) (μ₀ : Fin D) (ν : Fin b → Fin D) :
    appIdx h (fun _ : Fin 1 ↦ μ₀) ν = Fin.cons μ₀ ν := by
  ext ⟨k, hk⟩
  simp only [appIdx, Function.comp_apply, finCongr_apply]
  cases k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (b + 1)) = 0 := rfl
    have hL : Fin.cast h.symm 0 = Fin.castAdd b 0 := rfl
    rw [h0, hL, Fin.append_left, Fin.cons_zero]
  | succ k =>
    have hL : Fin.cast h.symm ⟨k + 1, hk⟩ = Fin.natAdd 1 ⟨k, by omega⟩ := by
      ext; change k + 1 = 1 + k; omega
    rw [hL, Fin.append_right]; rfl

private theorem cov_tensor_congr {D K : ℕ} {T : (k : Fin K) → (Fin (k.1 + 1) → Fin D) → ℝ}
    {k₁ k₂ : Fin K} (hk : k₁.1 = k₂.1) {γ₁ : Fin (k₁.1 + 1) → Fin D}
    {γ₂ : Fin (k₂.1 + 1) → Fin D} (hγ : γ₁ = γ₂ ∘ finCongr (by omega)) : T k₁ γ₁ = T k₂ γ₂ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk; subst hγ; rfl

private theorem cov_symTensor_congr {D K : ℕ} {T : (k : Fin K) → (Fin k.1 → Fin D) → ℝ}
    {k₁ k₂ : Fin K} (hk : k₁.1 = k₂.1) {γ₁ : Fin k₁.1 → Fin D} {γ₂ : Fin k₂.1 → Fin D}
    (hγ : γ₁ = γ₂ ∘ finCongr hk) : T k₁ γ₁ = T k₂ γ₂ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk; subst hγ; rfl

private theorem appIdx_snoc_congr {D a b c₁ c₂ : ℕ}
    (h1 : a + 1 + b = c₁) (h2 : a + (b + 1) = c₂) (hc : c₁ = c₂)
    (μ : Fin a → Fin D) (ν₀ : Fin D) (ν : Fin b → Fin D) :
    appIdx h1 (Fin.snoc μ ν₀) ν = appIdx h2 μ (Fin.cons ν₀ ν) ∘ finCongr hc := by
  subst hc
  rw [appIdx_snoc h1 (by omega : a + (b + 1) = c₁) μ ν₀ ν]
  ext k; simp

private theorem cov_partialDeriv_sum_rem_step {D P : ℕ}
    {T : (l : Fin (P + 1)) → (Fin (l.1 + 1) → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT_cd : ∀ l γ, ContDiff ℝ ∞ (T l γ)) {i d : ℕ} (hid : i + 1 + d ≤ P)
    (μ : Fin (i + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    -∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
        ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
          iteratedPartial ν (T ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
            (appIdx (by dsimp only; omega) (Fin.snoc μ ν₀) ν)) y) x =
      ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 2) * ∑ ν : Fin (j.1 + 2) → Fin D,
        iteratedPartial ν (T ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩
          (appIdx (by dsimp only; omega) μ ν)) x := by
  have hinner : ∀ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
        ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
          iteratedPartial ν (T ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
            (appIdx (by dsimp only; omega) (Fin.snoc μ ν₀) ν)) y) x =
      ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (T ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩
          (appIdx (by dsimp only; omega) μ (Fin.cons ν₀ ν))) x := fun ν₀ ↦ by
    rw [partialDeriv_univ ν₀ fun j ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
      contDiff_top_iteratedPartial ν (hT_cd _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_univ ν₀ fun ν ↦
      contDiff_top_iteratedPartial ν (hT_cd _ _)]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← iteratedPartial_cons]
    exact congrArg (fun g ↦ iteratedPartial (Fin.cons ν₀ ν) g x) (funext fun y ↦
      cov_tensor_congr (T := fun k γ ↦ T k γ y) (by dsimp only; omega)
        (appIdx_snoc_congr _ _ _ μ ν₀ ν))
  simp_rw [hinner, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : -((-1 : ℝ) ^ (j.1 + 1)) = (-1 : ℝ) ^ (j.1 + 2) := by rw [pow_succ]; ring
  rw [show (∑ ν₀ : Fin D, -((-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (T ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩
          (appIdx (by dsimp only; omega) μ (Fin.cons ν₀ ν))) x)) =
      (-1 : ℝ) ^ (j.1 + 2) * ∑ ν₀ : Fin D, ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (T ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩
          (appIdx (by dsimp only; omega) μ (Fin.cons ν₀ ν))) x from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν₀ _ ↦ ?_; rw [← hpow]; ring]
  congr 1; rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv eCons _ _ fun _ ↦ rfl

private theorem cov_partialDeriv_sum_eom_step {D N_m m : ℕ}
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → (k : Fin (m + 1)) → (Fin k → Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hΨ : ∀ I, ContDiff ℝ ∞ (Ψ I)) (hf : ∀ I k γ, ContDiff ℝ ∞ (f I k γ))
    {i d : ℕ} (hid : i + 1 + d ≤ m) (μ : Fin (i + 1) → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    -∑ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
        ∑ j : Fin d, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
            f I ⟨i + 1 + 1 + j.1, by have hj := j.2; omega⟩
              (appIdx rfl (Fin.snoc μ ν₀) ν) z) y) x =
      ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
        iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
          f I ⟨i + 1 + (j.1 + 1), by have hj := j.2; omega⟩
            (appIdx rfl μ ν) z) x := by
  have hinner : ∀ ν₀ : Fin D, partialDeriv ν₀ (fun y ↦
        ∑ j : Fin d, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
            f I ⟨i + 1 + 1 + j.1, by have hj := j.2; omega⟩
              (appIdx rfl (Fin.snoc μ ν₀) ν) z) y) x =
      ∑ j : Fin d, (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (fun z ↦ ∑ I : Fin N_m, Ψ I z *
          f I ⟨i + 1 + (j.1 + 1), by have hj := j.2; omega⟩
            (appIdx rfl μ (Fin.cons ν₀ ν)) z) x := fun ν₀ ↦ by
    rw [partialDeriv_univ ν₀ fun j ↦ contDiff_const.mul <| ContDiff.sum fun ν _ ↦
      contDiff_top_iteratedPartial ν <| ContDiff.sum fun I _ ↦ (hΨ I).mul (hf I _ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_const_mul, partialDeriv_univ ν₀ fun ν ↦
      contDiff_top_iteratedPartial ν <| ContDiff.sum fun I _ ↦ (hΨ I).mul (hf I _ _)]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← iteratedPartial_cons]
    refine congrArg (fun g ↦ iteratedPartial (Fin.cons ν₀ ν) g x)
      (funext fun z ↦ Finset.sum_congr rfl fun I _ ↦ congrArg _
        (cov_symTensor_congr (T := fun k γ ↦ f I k γ z) (by dsimp only; omega)
          (appIdx_snoc_congr _ _ _ μ ν₀ ν)))
  simp_rw [hinner, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : -((-1 : ℝ) ^ j.1) = (-1 : ℝ) ^ (j.1 + 1) := by rw [pow_succ]; ring
  rw [show (∑ ν₀ : Fin D, -((-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (fun z ↦ ∑ I : Fin N_m, Ψ I z *
          f I ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
            (appIdx rfl μ (Fin.cons ν₀ ν)) z) x)) =
      (-1 : ℝ) ^ (j.1 + 1) * ∑ ν₀ : Fin D, ∑ ν : Fin j.1 → Fin D,
        iteratedPartial (Fin.cons ν₀ ν) (fun z ↦ ∑ I : Fin N_m, Ψ I z *
          f I ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
            (appIdx rfl μ (Fin.cons ν₀ ν)) z) x from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν₀ _ ↦ by rw [← hpow]; ring]
  congr 1; rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv eCons _ _ fun _ ↦ rfl

private theorem cov_jetCoeff_sym_downward {D N_m A m P : ℕ} (hmP : m ≤ P)
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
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
    (a₀ : Fin A) :
    ∀ (d i : ℕ) (hi : i ≤ P) (hd : P - i = d) (μ : Fin (i + 1) → Fin D)
      (x : EuclideanSpace ℝ (Fin D)),
      symmetrizeTensor (fun γ ↦ if i = 0 then jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x -
          Jcov a₀ (γ 0) x else jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x) μ =
        (∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
          iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
            ⟨i + (j.1 + 1), by have hjt := j.2; omega⟩ δ y)
              (appIdx (by dsimp only; omega) μ ν)) x) +
        (∑ j : Fin (m - i), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
            f I a₀ ⟨i + 1 + j.1, by have hjt := j.2; omega⟩
              (appIdx rfl μ ν) z) x) := by
  let jMod : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ :=
    fun a i γ y ↦ if i.1 = 0 then jCoeff a i γ y - Jcov a (γ 0) y else jCoeff a i γ y
  have hjMod_cd : ∀ a i μ, ContDiff ℝ ∞ (jMod a i μ) := fun a i μ ↦ by
    by_cases hi : i.1 = 0 <;> simp only [jMod, hi, ↓reduceIte]
    · exact (hj a i μ).sub (hJcov a (μ 0))
    · exact hj a i μ
  have hjMod_pref : ∀ a i y, IsPrefixSymmetric (fun μ ↦ jMod a i μ y) := fun a i y σ μ ν ↦ by
    by_cases hi : i.1 = 0
    · obtain rfl : i = 0 := Fin.ext hi
      have hμ_eq : μ ∘ σ = μ := funext fun k ↦ absurd k.2 (by simp)
      rw [hμ_eq]
    · simp only [jMod, hi, ↓reduceIte]; exact hj_pref a i y σ μ ν
  intro d
  induction d with
  | zero =>
    intro i hi hd μ x
    obtain rfl : i = P := by omega
    have hje := cov_jetCoeff_sym_equation hmP hΨ hf hJcov hD hj hinv a₀ i le_rfl μ x
    simp only [lt_irrefl i, show ¬i < m by omega, ↓reduceDIte, zero_add, sub_zero] at hje
    have hm_zero : (∑ j : Fin (m - i), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
        iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
          f I a₀ ⟨i + 1 + j.1, by have hjt := j.2; omega⟩
            (appIdx rfl μ ν) z) x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
    rw [hm_zero, add_zero, Fin.sum_univ_zero]
    simpa [jMod] using hje
  | succ d ih =>
    intro i hi hd μ x
    have hi_lt : i < P := by omega
    have hje := cov_jetCoeff_sym_equation hmP hΨ hf hJcov hD hj hinv a₀ i hi μ x
    simp only [hi_lt, ↓reduceDIte] at hje
    have hleft : (fun γ : Fin (i + 1) → Fin D ↦ jMod a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x) =
        fun γ ↦ if i = 0 then jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x - Jcov a₀ (γ 0) x
          else jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x := by
      ext γ; by_cases hi0 : i = 0 <;> simp [jMod, hi0]
    have hdiv_sym : IsTotallySymmetric (fun α : Fin (i + 1) → Fin D ↦
        ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y) x) :=
      fun σ α ↦ Finset.sum_congr rfl fun ν _ ↦ by
        rw [show (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc (α ∘ σ) ν) y) =
          fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc α ν) y from
            funext fun y ↦ hjMod_pref a₀ ⟨i + 1, by omega⟩ y σ α ν]
    have heom_sym : IsTotallySymmetric (fun α : Fin (i + 1) → Fin D ↦
        if him : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ α x else 0) :=
      fun σ α ↦ by
        split_ifs with him
        · exact Finset.sum_congr rfl fun I _ ↦ congrArg _ (hf_sym I a₀ ⟨i + 1, by omega⟩ x σ α)
        · rfl
    rw [symmetrizeTensor_sub, symmetrizeTensor_add, symmetrizeTensor_eq_self hdiv_sym,
      symmetrizeTensor_eq_self heom_sym, hleft] at hje
    have hstep_eq : symmetrizeTensor (fun γ ↦
          if i = 0 then jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x - Jcov a₀ (γ 0) x
          else jCoeff a₀ ⟨i, Nat.lt_succ_of_le hi⟩ γ x) μ =
        (if him : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ μ x else 0) -
          ∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩ (Fin.snoc μ ν) y) x := by
      linarith
    have hrem_cd : ∀ (l : Fin (P + 1)) (γ : Fin (l.1 + 1) → Fin D),
        ContDiff ℝ ∞ (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀ l δ y) γ) := fun l γ ↦
      (hj a₀ l γ).sub (contDiff_const.mul <| ContDiff.sum fun σ _ ↦ hj a₀ l (γ ∘ σ))
    have hsplit_nu : (∑ ν : Fin D, partialDeriv ν (fun y ↦ jMod a₀ ⟨i + 1, by omega⟩
          (Fin.snoc μ ν) y) x) =
        (∑ ν : Fin D, partialDeriv ν (fun y ↦
          symmetrizeTensor (fun γ ↦ jMod a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x) +
        (∑ ν : Fin D, partialDeriv ν (fun y ↦
          remainderTensor (fun γ ↦ jCoeff a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      have hcd1 : ContDiff ℝ ∞ (fun y ↦
          symmetrizeTensor (fun γ ↦ jMod a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) :=
        contDiff_const.mul <| ContDiff.sum fun σ _ ↦
          hjMod_cd a₀ ⟨i + 1, by omega⟩ (Fin.snoc μ ν ∘ σ)
      rw [← partialDeriv_add ν (hcd1.differentiable (by simp) x)
        ((hrem_cd ⟨i + 1, by omega⟩ (Fin.snoc μ ν)).differentiable (by simp) x)]
      congr 1; ext y
      have hmod_succ : ∀ γ : Fin (i + 1 + 1) → Fin D,
          jMod a₀ ⟨i + 1, by omega⟩ γ y = jCoeff a₀ ⟨i + 1, by omega⟩ γ y := fun γ ↦ by
        dsimp only [jMod]
        rw [ite_eq_right_iff]; intro h0; exfalso; exact Nat.succ_ne_zero i h0
      simp_rw [hmod_succ]
      exact (symmetrizeTensor_add_remainderTensor
        (fun γ ↦ jCoeff a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)).symm
    have hih_fun : ∀ ν : Fin D,
        (fun y ↦ symmetrizeTensor (fun γ ↦ jMod a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) =
        fun y ↦
          (∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν' : Fin (j.1 + 1) → Fin D,
            iteratedPartial ν' (fun z ↦ remainderTensor (fun δ ↦ jCoeff a₀
              ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩ δ z)
                (appIdx (by dsimp only; omega) (Fin.snoc μ ν) ν')) y) +
          (∑ j : Fin (m - (i + 1)), (-1 : ℝ) ^ j.1 * ∑ ν' : Fin j.1 → Fin D,
            iteratedPartial ν' (fun z ↦ ∑ I : Fin N_m, Ψ I z *
              f I a₀ ⟨i + 1 + 1 + j.1, by have hjt := j.2; omega⟩
                (appIdx rfl (Fin.snoc μ ν) ν') z) y) :=
      fun ν ↦ funext fun y ↦ by
        have hih := ih (i + 1) (by omega) (by omega) (Fin.snoc μ ν) y
        simpa only [jMod, Nat.succ_ne_zero i, ↓reduceIte] using hih
    have hpd_sym :
        -∑ ν : Fin D, partialDeriv ν (fun y ↦
            symmetrizeTensor (fun γ ↦ jMod a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x =
          (∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 2) * ∑ ν : Fin (j.1 + 2) → Fin D,
            iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
              ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩ δ y)
                (appIdx (by dsimp only; omega) μ ν)) x) +
          (∑ j : Fin (m - (i + 1)), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
            iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
              f I a₀ ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
                (appIdx rfl μ ν) z) x) := by
      have hadd_nu : ∀ ν : Fin D, partialDeriv ν (fun y ↦
            symmetrizeTensor (fun γ ↦ jMod a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x =
          partialDeriv ν (fun y ↦ ∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν' : Fin (j.1 + 1) → Fin D,
            iteratedPartial ν' (fun z ↦ remainderTensor (fun δ ↦ jCoeff a₀
              ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩ δ z)
                (appIdx (by dsimp only; omega) (Fin.snoc μ ν) ν')) y) x +
          partialDeriv ν (fun y ↦ ∑ j : Fin (m - (i + 1)), (-1 : ℝ) ^ j.1 * ∑ ν' : Fin j.1 → Fin D,
            iteratedPartial ν' (fun z ↦ ∑ I : Fin N_m, Ψ I z *
              f I a₀ ⟨i + 1 + 1 + j.1, by have hjt := j.2; omega⟩
                (appIdx rfl (Fin.snoc μ ν) ν') z) y) x := fun ν ↦ by
        rw [hih_fun ν]
        exact partialDeriv_add ν
          ((ContDiff.sum fun j _ ↦ contDiff_const.mul <| ContDiff.sum fun ν' _ ↦
            contDiff_top_iteratedPartial ν' (hrem_cd _ _)).differentiable (by simp) x)
          ((ContDiff.sum fun j _ ↦ contDiff_const.mul <| ContDiff.sum fun ν' _ ↦
            contDiff_top_iteratedPartial ν' <| ContDiff.sum fun I _ ↦
              (hΨ I).mul (hf I a₀ _ _)).differentiable (by simp) x)
      simp_rw [hadd_nu, Finset.sum_add_distrib, neg_add]
      rw [cov_partialDeriv_sum_rem_step (T := fun l γ z ↦
            remainderTensor (fun δ ↦ jCoeff a₀ l δ z) γ) hrem_cd (by omega) μ x]
      by_cases him_le : i + 1 ≤ m
      · congr 1
        exact cov_partialDeriv_sum_eom_step hΨ (fun I k γ ↦ hf I a₀ k γ)
          (by omega : i + 1 + (m - (i + 1)) ≤ m) μ x
      · simp [show m - (i + 1) = 0 by omega]
    have hrem_join :
        (∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 2) * ∑ ν : Fin (j.1 + 2) → Fin D,
          iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
            ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩ δ y)
              (appIdx (by dsimp only; omega) μ ν)) x) -
        (∑ ν : Fin D, partialDeriv ν (fun y ↦
          remainderTensor (fun γ ↦ jCoeff a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x) =
        ∑ j : Fin (d + 1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
          iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
            ⟨i + (j.1 + 1), by have hjt := j.2; omega⟩ δ y)
              (appIdx (by dsimp only; omega) μ ν)) x := by
      let gR : ℕ → ℝ := fun k ↦ if hk : k < d + 1 then
        (-1 : ℝ) ^ (k + 1) * ∑ ν : Fin (k + 1) → Fin D, iteratedPartial ν (fun y ↦
          remainderTensor (fun δ ↦ jCoeff a₀ ⟨i + (k + 1), by omega⟩ δ y)
            (appIdx (by dsimp only; omega) μ ν)) x else 0
      have hR_rng : (∑ j : Fin (d + 1), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
            iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
              ⟨i + (j.1 + 1), by have hjt := j.2; omega⟩ δ y)
                (appIdx (by dsimp only; omega) μ ν)) x) =
          ∑ k ∈ Finset.range (d + 1), gR k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [gR, j.2, ↓reduceDIte]
      have h1 : (∑ ν : Fin D, partialDeriv ν (fun y ↦
            remainderTensor (fun γ ↦ jCoeff a₀ ⟨i + 1, by omega⟩ γ y) (Fin.snoc μ ν)) x) =
          -gR 0 := by
        simp only [gR, Nat.zero_lt_succ, ↓reduceDIte, zero_add, pow_one, neg_one_mul, neg_neg]
        let e1 : Fin D ≃ (Fin 1 → Fin D) :=
          ⟨fun ν _ ↦ ν, fun ν ↦ ν 0, fun _ ↦ rfl, fun ν ↦ funext fun a ↦ by fin_cases a; rfl⟩
        exact (Fintype.sum_equiv e1 _ _ fun ν ↦ by
          simp only [e1, Equiv.coe_fn_mk, iteratedPartial_one, appIdx_one])
      have htail : (∑ j : Fin d, (-1 : ℝ) ^ (j.1 + 2) * ∑ ν : Fin (j.1 + 2) → Fin D,
            iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a₀
              ⟨i + (j.1 + 2), by have hjt := j.2; omega⟩ δ y)
                (appIdx (by dsimp only; omega) μ ν)) x) =
          ∑ k ∈ Finset.range d, gR (k + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [gR, show j.1 + 1 < d + 1 from by omega, ↓reduceDIte]
      rw [hR_rng, Finset.sum_range_succ', h1, htail]; ring
    have heom_join :
        (if him : i < m then ∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ μ x else 0) +
          (∑ j : Fin (m - (i + 1)), (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
            iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
              f I a₀ ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
                (appIdx rfl μ ν) z) x) =
        ∑ j : Fin (m - i), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
          iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
            f I a₀ ⟨i + 1 + j.1, by have hjt := j.2; omega⟩
              (appIdx rfl μ ν) z) x := by
      by_cases him : i < m
      · simp only [him, ↓reduceDIte]
        have hm_eq : m - i = (m - (i + 1)) + 1 := by omega
        let g : ℕ → ℝ := fun k ↦ if hk : k < m - i then
          (-1 : ℝ) ^ k * ∑ ν : Fin k → Fin D, iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
            f I a₀ ⟨i + 1 + k, by omega⟩ (appIdx rfl μ ν) z) x else 0
        have hsum_rng : (∑ j : Fin (m - i), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
              iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
                f I a₀ ⟨i + 1 + j.1, by have hjt := j.2; omega⟩
                  (appIdx rfl μ ν) z) x) =
            ∑ k ∈ Finset.range (m - i), g k := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
        have hg0 : (∑ I : Fin N_m, Ψ I x * f I a₀ ⟨i + 1, by omega⟩ μ x) = g 0 := by
          simp only [g, show 0 < m - i from by omega, ↓reduceDIte, pow_zero, one_mul]
          rw [sum_fin_nat_eq_elim0 (rfl : (0 : ℕ) = 0), iteratedPartial_elim0_comp]
          refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
          exact cov_symTensor_congr (T := fun k γ ↦ f I a₀ k γ x) (by simp)
            (by rw [show (Fin.elim0 ∘ finCongr (rfl : (0 : ℕ) = 0)) = Fin.elim0 from rfl,
              appIdx_zero]; rfl)
        have hgtail : (∑ j : Fin (m - (i + 1)), (-1 : ℝ) ^ (j.1 + 1) *
              ∑ ν : Fin (j.1 + 1) → Fin D, iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
                f I a₀ ⟨i + 1 + (j.1 + 1), by have hjt := j.2; omega⟩
                  (appIdx rfl μ ν) z) x) =
            ∑ k ∈ Finset.range (m - (i + 1)), g (k + 1) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [g, show k.1 + 1 < m - i from by omega, ↓reduceDIte]
        rw [hsum_rng, hm_eq, Finset.sum_range_succ', hg0, hgtail]; ring
      · simp [him, show m - i = 0 by omega, show m - (i + 1) = 0 by omega]
    rw [hstep_eq, hsplit_nu]
    linarith [hpd_sym, hrem_join, heom_join]

/-- **Main Decomposition of Section 4 (`main.tex:274-282`, Eq. `\eqref{e41}`)**:
under matter action local invariance (Eq. 247) with `m ≤ P`, the lowest-order canonical
current coefficient decomposes as
`j_a^μ = \mathcal{J}_a^μ + Ψ_a^μ + S_a^μ`,
where `Ψ_a^μ = covariantOnShellTerm Ψ f a μ` vanishes on-shell and
`S_a^μ = covariantRemainderDivTerm jCoeff a μ` has identically vanishing off-shell divergence. -/
theorem lowest_order_current_eq_covariant_add_improper {D N_m A m P : ℕ} (hmP : m ≤ P)
    {Ψ : Fin N_m → EuclideanSpace ℝ (Fin D) → ℝ}
    {f : Fin N_m → Fin A → (k : Fin (m + 1)) → (Fin k → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
    {Jcov : Fin A → Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {D_Jcov : Fin A → EuclideanSpace ℝ (Fin D) → ℝ}
    {jCoeff : Fin A → (i : Fin (P + 1)) → (Fin (i.1 + 1) → Fin D) →
      EuclideanSpace ℝ (Fin D) → ℝ}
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
      Jcov a μ x + covariantOnShellTerm Ψ f a μ x + covariantRemainderDivTerm jCoeff a μ x := by
  have h0 := cov_jetCoeff_sym_downward hmP hΨ hf hf_sym hJcov hD hj hj_pref hinv a P 0
    (Nat.zero_le P) (Nat.sub_zero P) (fun _ ↦ μ) x
  have hsym0 : symmetrizeTensor (fun γ : Fin (0 + 1) → Fin D ↦
      if (0 : ℕ) = 0 then jCoeff a ⟨0, Nat.lt_succ_of_le (Nat.zero_le P)⟩ γ x - Jcov a (γ 0) x
      else jCoeff a ⟨0, Nat.lt_succ_of_le (Nat.zero_le P)⟩ γ x) (fun _ ↦ μ) =
      jCoeff a 0 (fun _ ↦ μ) x - Jcov a μ x := by
    rw [symmetrizeTensor_eq_self]
    · simp
    · intro σ γ
      have hγ : γ ∘ σ = γ := funext fun (i : Fin 1) ↦ congrArg γ (Fin.eq_zero (σ i) ▸
        (Fin.eq_zero i).symm)
      rw [hγ]
  have hsingle_congr : ∀ {b c : ℕ} (h : 1 + b = c) (hc : c = b + 1) (ν : Fin b → Fin D),
      appIdx h (fun _ : Fin 1 ↦ μ) ν = Fin.cons μ ν ∘ finCongr hc := fun {b c} h hc ν ↦ by
    subst hc
    rw [show h = Nat.add_comm 1 b from Subsingleton.elim _ _, appIdx_single (Nat.add_comm 1 b)]
    ext k; simp
  have hrem : (∑ j : Fin P, (-1 : ℝ) ^ (j.1 + 1) * ∑ ν : Fin (j.1 + 1) → Fin D,
      iteratedPartial ν (fun y ↦ remainderTensor (fun δ ↦ jCoeff a
        ⟨0 + (j.1 + 1), by have hjt := j.2; omega⟩ δ y)
          (appIdx (by dsimp only; omega) (fun _ : Fin 1 ↦ μ) ν)) x) =
      covariantRemainderDivTerm jCoeff a μ x := by
    rw [covariantRemainderDivTerm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun ν _ ↦
      congrArg (fun f ↦ iteratedPartial ν f x) (funext fun y ↦
        cov_tensor_congr (T := fun k γ ↦ remainderTensor (fun δ ↦ jCoeff a k δ y) γ)
          (by simp) (hsingle_congr (by dsimp only; omega) (by dsimp only; omega) ν)))
  have heom : (∑ j : Fin (m - 0), (-1 : ℝ) ^ j.1 * ∑ ν : Fin j.1 → Fin D,
      iteratedPartial ν (fun z ↦ ∑ I : Fin N_m, Ψ I z *
        f I a ⟨0 + 1 + j.1, by have hjt := j.2; omega⟩
          (appIdx rfl (fun _ : Fin 1 ↦ μ) ν) z) x) =
      covariantOnShellTerm Ψ f a μ x := by
    rw [covariantOnShellTerm_apply]
    refine Fintype.sum_equiv (finCongr (Nat.sub_zero m)) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.val_cast]
    congr 1; refine Finset.sum_congr rfl fun ν _ ↦ congrArg (fun fn ↦ iteratedPartial ν fn x)
      (funext fun z ↦ Finset.sum_congr rfl fun I _ ↦ congrArg _
        (cov_symTensor_congr (T := fun k γ ↦ f I a k γ z) (by simp; omega)
          (hsingle_congr rfl (by omega) ν)))
  rw [hsym0, hrem, heom] at h0; linarith

/-! ### 2. Smooth Non-Vacuous Gauge and Metric Witnesses -/

section CovariantWitnesses

open Matrix

/-- Smooth `D = 2` non-abelian `𝔰𝔬(3)` gauge-theory witness (`Cross.lieRing`) with nontrivial
coupling `g_coup = 1` and non-constant background fields, realizing the covariant pairing identity
and covariant conservation law simultaneously. -/
theorem so3_gauge_covariant_nonvacuous :
    ∃ (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
      (A_field : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (Jcov : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      (∀ a b c, C a b c = -C a c b) ∧ (∀ a b c, C c b a = -C a b c) ∧ C 0 1 2 ≠ 0 ∧
      gaugeCovariantDiv 1 C A_field Jcov 0 x ≠ 0 ∧
      (∑ a : Fin 3, ∑ μ : Fin 2, Jcov a μ x * gaugeCovariantDeriv 1 C A_field ε μ a x =
        spacetimeDiv (fun μ y ↦ ∑ a : Fin 3, Jcov a μ y * ε a y) x -
          ∑ a : Fin 3, gaugeCovariantDiv 1 C A_field Jcov a x * ε a x) := by
  let instLR : LieRing (Fin 3 → ℝ) := Cross.lieRing
  let instLieAlg : @LieAlgebra ℝ (Fin 3 → ℝ) _ instLR :=
    { toModule := Pi.module _ _ ℝ
      lie_smul := fun t u v ↦ LinearMap.map_smul (crossProduct u) t v }
  let C := @lieStructureConstants 3 (Fin 3 → ℝ) instLR instLieAlg (Pi.basisFun ℝ (Fin 3))
  have hskewR : ∀ a b c, C a b c = -C a c b :=
    @lieStructureConstants_skew_right 3 (Fin 3 → ℝ) instLR instLieAlg _
  have hCeval : ∀ a b c : Fin 3,
      C a b c = (Pi.single b (1 : ℝ) ⨯₃ Pi.single c (1 : ℝ)) a := fun a b c ↦ by
    dsimp only [C]
    change (Pi.basisFun ℝ (Fin 3)).repr
      (Pi.basisFun ℝ (Fin 3) b ⨯₃ Pi.basisFun ℝ (Fin 3) c) a = _
    simp [Pi.basisFun_apply, Pi.basisFun_repr]
  have hskew13 : ∀ a b c : Fin 3, C c b a = -C a b c := fun a b c ↦ by
    rw [hCeval, hCeval]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [cross_apply]
  let A_field : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a μ y ↦ if a = 1 ∧ μ = 0 then y 1 else 0
  let Jcov : Fin 3 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun a μ y ↦ if a = 2 ∧ μ = 0 then y 0 + 1 else 0
  let ε : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun a y ↦ if a = 0 then y 0 else y 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hJdiff : ∀ a μ, DifferentiableAt ℝ (Jcov a μ) x := fun a μ ↦ by
    by_cases h : a = 2 ∧ μ = 0
    · simp only [Jcov, h]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt).add (differentiableAt_const 1)
    · rw [show Jcov a μ = 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      exact differentiableAt_const 0
  have hεdiff : ∀ a, DifferentiableAt ℝ (ε a) x := fun a ↦ by
    by_cases h : a = 0
    · simp only [ε, h, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    · simp only [ε, h, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  have hC012 : C 0 1 2 = 1 := by rw [hCeval]; simp [cross_apply]
  have hDne : gaugeCovariantDiv 1 C A_field Jcov 0 x ≠ 0 := by
    rw [gaugeCovariantDiv_apply]
    have h0z : ∀ μ : Fin 2, Jcov 0 μ = 0 := fun μ ↦
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by decide)
    simp only [spacetimeDiv_apply, h0z, partialDeriv_zero, Finset.sum_const_zero, zero_sub,
      one_mul]
    rw [Finset.sum_eq_single (0 : Fin 2) (fun μ _ hμ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun c _ ↦ by simp [A_field, hμ])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (1 : Fin 3) (fun b _ hb ↦ Finset.sum_eq_zero fun c _ ↦ by
        simp [A_field, hb]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (2 : Fin 3) (fun c _ hc ↦ by simp [Jcov, hc])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hC210 : C 2 1 0 = -1 := by rw [hCeval]; simp [cross_apply]
    have hx0 : x 0 = 1 := rfl
    have hx1 : x 1 = 2 := rfl
    simp [A_field, Jcov, hC210, hx0, hx1]
  refine ⟨C, A_field, Jcov, ε, x, hskewR, hskew13, ?_, hDne,
    gauge_pairing_eq_div_sub_covariantDiv 1 C A_field Jcov ε hJdiff hεdiff⟩
  rw [hC012]; norm_num

private noncomputable def curvedMetric2D :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  fun x ↦
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)
    (1 + (x 0) ^ 2) • p0 + p1

/-- Non-flat `D = 2` Riemannian metric witness `ds^2 = (1 + x_0^2) dx_0^2 + dx_1^2`: smooth,
symmetric, positive-definite (nondegenerate), with nonzero Levi-Civita connection
`christoffelFirstKind`/`christoffelSecondKind`, satisfying `metric_pairing_eq_div_sub_covariantDiv`
and `diffeoMetricVariation_eq_neg_lieDeriv`. -/
theorem nonflat_metric_diffeo_nonvacuous :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (E_g : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (ε : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ g ∧ (∀ y, (g y).toBilinForm.IsSymm) ∧ (∀ y, (g y).toBilinForm.Nondegenerate) ∧
      TauCeti.Manifold.christoffelFirstKind g x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ≠ 0 ∧
      TauCeti.Manifold.christoffelSecondKind g x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) 0 ≠ 0 ∧
      (∑ μ : Fin 2, ∑ ν : Fin 2, E_g μ ν x * diffeoMetricVariation g ε μ ν x =
        spacetimeDiv (fun μ y ↦ ∑ χ : Fin 2, metricCovariantCurrent g E_g χ μ y * ε χ y) x -
          ∑ χ : Fin 2, tensorDensityCovariantDiv g (metricCovariantCurrent g E_g) χ x * ε χ x) := by
  have hg_eval : ∀ y u v, curvedMetric2D y u v = (1 + (y 0) ^ 2) * (u 0 * v 0) + u 1 * v 1 :=
    fun y u v ↦ by
      simp only [curvedMetric2D, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.proj_apply, smul_eq_mul]
  have hg_cd : ContDiff ℝ ∞ curvedMetric2D := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)
    let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hproj0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ q0 y) := q0.contDiff
    have hcoeff : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + (x 0) ^ 2) :=
      contDiff_const.add (hproj0.pow 2)
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + (x 0) ^ 2) • p0 + p1)
    exact (hcoeff.smul (contDiff_const (c := p0))).add (contDiff_const (c := p1))
  have hsymm : ∀ y, (curvedMetric2D y).toBilinForm.IsSymm := fun y ↦
    ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun u v ↦ by simp only [hg_eval]; ring
  have hnd : ∀ y, (curvedMetric2D y).toBilinForm.Nondegenerate := fun y ↦
    ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm.mp <|
      ContinuousLinearMap.isInvertible_of_pos fun v hv ↦ by
        rw [hg_eval]
        have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
        have hpos1 : 0 ≤ 1 + (y 0) ^ 2 := by positivity
        rcases hv01 with h0 | h1
        · have : 0 < (1 + (y 0) ^ 2) * (v 0 * v 0) :=
            mul_pos (by positivity) (mul_self_pos.mpr h0)
          linarith [mul_self_nonneg (v 1)]
        · have : 0 < v 1 * v 1 := mul_self_pos.mpr h1
          linarith [mul_nonneg hpos1 (mul_self_nonneg (v 0))]
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : x 0 = 1 := by simp [x]
  have hfderiv : fderiv ℝ curvedMetric2D x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
    have hcomp : metricComp curvedMetric2D 0 0 =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + y 0 * y 0 := by
      ext y; simp [metricComp_apply, hg_eval, sq]
    have hpd : partialDeriv 0 (metricComp curvedMetric2D 0 0) x = 2 := by
      let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
      let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := q0
      have hp0 : DifferentiableAt ℝ f0 x := q0.differentiableAt
      have hcoord : partialDeriv 0 f0 x = 1 := by simp [f0, q0, partialDeriv_coord]
      have hmul := partialDeriv_mul 0 hp0 hp0
      have hf0sq : ContDiff ℝ ∞ (fun y ↦ q0 y * q0 y) := q0.contDiff.mul q0.contDiff
      have hadd := partialDeriv_add (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ f0 y * f0 y)
        0 (differentiableAt_const (1 : ℝ)) (hf0sq.differentiable (by simp) x)
      rw [hcomp]
      change partialDeriv 0 (fun y ↦ 1 + f0 y * f0 y) x = 2
      rw [hadd, partialDeriv_const, zero_add, hmul, hcoord]
      simp [f0, q0, hx0]; norm_num
    rw [← partialDeriv_metricComp (hg_cd.differentiable (by simp) x) 0 0 0, hpd]
  have hΓ1 : TauCeti.Manifold.christoffelFirstKind curvedMetric2D x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 1 := by
    rw [TauCeti.Manifold.christoffelFirstKind_apply, hfderiv]; norm_num
  have hΓ2 : TauCeti.Manifold.christoffelSecondKind curvedMetric2D x
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) 0 = 1 / 2 := by
    have happ := TauCeti.Manifold.apply_christoffelSecondKind (hnd x)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [hΓ1, hg_eval] at happ
    have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
      simp
    have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
      simp
    rw [hs0, hs1] at happ
    linarith
  let E_g : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ y ↦ y 0 + 1
  let ε : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun χ y ↦ if χ = 0 then y 0 else y 1
  have hE_cd : ∀ μ ν, ContDiff ℝ ∞ (E_g μ ν) := fun _ _ ↦ by
    let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    exact q0.contDiff.add contDiff_const
  have hε_diff : ∀ χ, DifferentiableAt ℝ (ε χ) x := fun χ ↦ by
    by_cases h : χ = 0
    · simp only [ε, h, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    · simp only [ε, h, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
  refine ⟨curvedMetric2D, E_g, ε, x, hg_cd, hsymm, hnd, ?_, ?_,
    metric_pairing_eq_div_sub_covariantDiv E_g ε (hg_cd.differentiable (by simp) x)
      (Eventually.of_forall hsymm) (hnd x) (fun _ _ ↦ rfl)
      (fun χ μ ↦ (contDiff_top_metricCovariantCurrent hg_cd hE_cd χ μ).differentiable (by simp) x)
      hε_diff⟩
  · rw [hΓ1]; norm_num
  · rw [hΓ2]; norm_num

end CovariantWitnesses

end Papers.arxiv_2508_10540
