module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks
public import Papers.arxiv_2510_03061.HighTraceLower

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Repaired Variance Bound and Euclidean Lipschitz Constant for Even-`r` Kikuchi Matrices

This module proves the sharp Euclidean Lipschitz and variance bounds for the even-`r` Kikuchi
matrix spectral norm (`Proposition B.1` / `prop:variance-bound`, `main.tex:1015-1053`), together
with a compiling counterexample at the all-ones tensor `G = 1` showing that the `O(1)`
lower-difference claim at `main.tex:1051` fails as `ℓ → ∞`.

## Main results

* `kikuchiEven_unit_quad_sq_sum_le`: for any unit vector `u` and even `r = 2 * h`,
  `∑_S (u ⬝ᵥ (E_S *ᵥ u))² ≤ r.choose h * (ℓ.choose h)²` (independent of `n`).
* `kikuchiEven_spectralNorm_lipschitz`: `G ↦ ‖M_ℓ(G)‖_{sp}` is `L`-Euclidean-Lipschitz with
  `L = √(r.choose (r / 2)) · ℓ.choose (r / 2)`.
* `fact_efron_stein_lower_diff`: Efron–Stein lower-difference variance bound (`Fact`,
  `main.tex:1017-1024`) from `TauCeti.Probability.efronStein`.
* `prop_variance_bound_repaired`: repaired variance bound
  `Var[‖M_ℓ(G)‖_{sp}] ≤ 2 · r.choose (r / 2) · (ℓ.choose (r / 2))² = O_r(ℓ^r)`.
* `prop_variance_bound_proof_counterexample`: compiling counterexample at `G = 1` proving that
  `∑_S (v_max ⬝ᵥ (E_S *ᵥ v_max))² = (choose (n - ℓ) h · choose ℓ h)² / choose n r`, which
  diverges as `Ω_r(ℓ^r)` at `n = 2 * ℓ` (refuting `main.tex:1051`).
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff ENNReal Matrix

section LipschitzAndVariance

/-- Basis matrix `E_S` for a single hyperedge `S : SubsetIdx n r`. -/
def kikuchiBasisEven (n r ℓ : ℕ) (S : SubsetIdx n r) :
    Matrix (SubsetIdx n ℓ) (SubsetIdx n ℓ) ℝ :=
  kikuchiMatrixEven n r ℓ (Pi.single S 1)

/-- Decomposition `M_ℓ(G) = ∑_S G_S • E_S`. -/
theorem kikuchiMatrixEven_eq_sum_basis (n r ℓ : ℕ) (G : SymTensor n r) :
    kikuchiMatrixEven n r ℓ G = ∑ S : SubsetIdx n r, G S • kikuchiBasisEven n r ℓ S := by
  ext I J
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kikuchiBasisEven,
    kikuchiMatrixEven_apply]
  by_cases h : (I.1 ∆ J.1).card = r
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨I.1 ∆ J.1, h⟩ : SubsetIdx n r)]
    · simp [dite_eq_left h, Pi.single_eq_same]
    · intro S _ hne; simp [dite_eq_left h, Pi.single_eq_of_ne hne.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    exact (Finset.sum_eq_zero fun S _ ↦ by simp [dite_eq_right h]).symm

/-- **Sharp Unit-Vector Quadratic-Form Sum Bound**:
for any even `r = 2 * h` and any unit vector `u : EuclideanSpace ℝ (SubsetIdx n ℓ)` (`‖u‖ = 1`),
`∑ S : SubsetIdx n r, (u ⬝ᵥ (E_S *ᵥ u))² ≤ r.choose h * (ℓ.choose h)²`,
completely independent of `n`. -/
theorem kikuchiEven_unit_quad_sq_sum_le {n r ℓ : ℕ} (hr : Even r)
    (u : EuclideanSpace ℝ (SubsetIdx n ℓ)) (hu : ‖u‖ = 1) :
    ∑ S : SubsetIdx n r, (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) ^ 2 ≤
      (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) ^ 2 := by
  classical
  let h := r / 2
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  by_cases hℓh : h ≤ ℓ
  · let p : Finset (Fin n) → ℝ := fun A ↦
      ∑ I ∈ Finset.univ.filter (fun I : SubsetIdx n ℓ ↦ A ⊆ I.1), (u.ofLp I) ^ 2
    have hp_nn : ∀ A, 0 ≤ p A := fun A ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_p : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard h, p A) =
        (ℓ.choose h : ℝ) := by
      have hswap : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard h, p A) =
          ∑ I : SubsetIdx n ℓ, (u.ofLp I) ^ 2 * ((I.1.powersetCard h).card : ℝ) := by
        simp only [p]
        have h1 : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
            (∑ I ∈ Finset.univ.filter (fun I : SubsetIdx n ℓ ↦ A ⊆ I.1), (u.ofLp I) ^ 2) =
            ∑ I : SubsetIdx n ℓ, if A ⊆ I.1 then (u.ofLp I) ^ 2 else 0 :=
          fun A _ ↦ by rw [Finset.sum_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard h).filter (fun A ↦ A ⊆ I.1) =
            I.1.powersetCard h := by ext A; simp [Finset.mem_powersetCard, and_comm]
        rw [hfilt]
      rw [hswap]
      have hu_sq : ∑ I : SubsetIdx n ℓ, (u.ofLp I) ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq u
        rw [hu] at h1; simpa [Real.norm_eq_abs, sq_abs, sq] using h1.symm
      have hcard_I : ∀ I : SubsetIdx n ℓ, ((I.1.powersetCard h).card : ℝ) = (ℓ.choose h : ℝ) :=
        fun I ↦ by rw [Finset.card_powersetCard, I.2]
      simp_rw [hcard_I]
      rw [← Finset.sum_mul, hu_sq, one_mul]
    let Q (A B : Finset (Fin n)) : ℝ :=
      ∑ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h),
        if hAD : (A ∪ D).card = ℓ then
          if hBD : (B ∪ D).card = ℓ then
            u.ofLp ⟨A ∪ D, hAD⟩ * u.ofLp ⟨B ∪ D, hBD⟩
          else 0
        else 0
    have hquad_S : ∀ S : SubsetIdx n r,
        u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp) =
          ∑ A ∈ S.1.powersetCard h, Q A (S.1 \ A) := by
      intro S
      simp only [dotProduct, Matrix.mulVec, kikuchiBasisEven, kikuchiMatrixEven_apply]
      have hrew : (∑ I : SubsetIdx n ℓ, u.ofLp I * ∑ J : SubsetIdx n ℓ,
            (if h' : (I.1 ∆ J.1).card = r then
              Pi.single (M := fun _ ↦ ℝ) S (1 : ℝ) ⟨I.1 ∆ J.1, h'⟩ else 0) *
              u.ofLp J) =
          ∑ pIJ ∈ (Finset.univ : Finset (SubsetIdx n ℓ × SubsetIdx n ℓ)).filter
              (fun pIJ ↦ pIJ.1.1 ∆ pIJ.2.1 = S.1),
            u.ofLp pIJ.1 * u.ofLp pIJ.2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        by_cases hsd : I.1 ∆ J.1 = S.1
        · have hcard : (I.1 ∆ J.1).card = r := by rw [hsd, S.2]
          rw [ite_eq_left hsd, dite_eq_left hcard]
          have hsub : (⟨I.1 ∆ J.1, hcard⟩ : SubsetIdx n r) = S := Subtype.ext hsd
          rw [hsub, Pi.single_eq_same]; ring
        · rw [ite_eq_right hsd]
          by_cases hcard : (I.1 ∆ J.1).card = r
          · rw [dite_eq_left hcard, Pi.single_eq_of_ne (fun hc ↦ hsd (congrArg Subtype.val hc))]
            ring
          · rw [dite_eq_right hcard]; ring
      have hQ_sigma : (∑ A ∈ S.1.powersetCard h, Q A (S.1 \ A)) =
          ∑ x ∈ S.1.powersetCard h |>.sigma
              (fun A ↦ (Finset.univ \ (A ∪ (S.1 \ A))).powersetCard (ℓ - h)),
            if hAD : (x.1 ∪ x.2).card = ℓ then
              if hBD : ((S.1 \ x.1) ∪ x.2).card = ℓ then
                u.ofLp ⟨x.1 ∪ x.2, hAD⟩ * u.ofLp ⟨(S.1 \ x.1) ∪ x.2, hBD⟩
              else 0
            else 0 := by
        rw [Finset.sum_sigma]
      rw [hrew, hQ_sigma]
      refine Finset.sum_bij
        (fun pIJ _ ↦ ⟨pIJ.1.1 \ pIJ.2.1, pIJ.1.1 ∩ pIJ.2.1⟩)
        (fun pIJ hpIJ ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun pIJ hpIJ ↦ ?_)
      · have hsd : pIJ.1.1 ∆ pIJ.2.1 = S.1 := (Finset.mem_filter.mp hpIJ).2
        have hAc : (pIJ.1.1 \ pIJ.2.1).card = h := by
          have := card_symmDiff_eq_two_mul_card_sdiff (pIJ.1.2.trans pIJ.2.2.symm)
          rw [hsd, S.2] at this; omega
        have hDc : (pIJ.1.1 ∩ pIJ.2.1).card = ℓ - h := by
          have := Finset.card_sdiff_add_card_inter pIJ.1.1 pIJ.2.1
          rw [pIJ.1.2, hAc] at this; omega
        have hAsub : pIJ.1.1 \ pIJ.2.1 ⊆ S.1 := by
          rw [← hsd]; intro x hx; exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
        have hDsub : pIJ.1.1 ∩ pIJ.2.1 ⊆
            Finset.univ \ (pIJ.1.1 \ pIJ.2.1 ∪ S.1 \ (pIJ.1.1 \ pIJ.2.1)) := by
          rw [Finset.union_sdiff_of_subset hAsub, ← hsd]
          intro x hx; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.mem_symmDiff]; rintro (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact h2 (Finset.mem_inter.mp hx).2
          · exact h2 (Finset.mem_inter.mp hx).1
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAsub, hAc⟩,
          Finset.mem_powersetCard.mpr ⟨hDsub, hDc⟩⟩
      · have hsd₁ := (Finset.mem_filter.mp hp₁).2
        have hsd₂ := (Finset.mem_filter.mp hp₂).2
        have hA : p₁.1.1 \ p₁.2.1 = p₂.1.1 \ p₂.2.1 := congrArg Sigma.fst heq
        have hD : p₁.1.1 ∩ p₁.2.1 = p₂.1.1 ∩ p₂.2.1 := by simpa using congrArg Sigma.snd heq
        have hB : p₁.2.1 \ p₁.1.1 = p₂.2.1 \ p₂.1.1 := by
          have h1 : S.1 \ (p₁.1.1 \ p₁.2.1) = p₁.2.1 \ p₁.1.1 := by
            rw [← hsd₁]; ext x; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
          have h2 : S.1 \ (p₂.1.1 \ p₂.2.1) = p₂.2.1 \ p₂.1.1 := by
            rw [← hsd₂]; ext x; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
          rw [← h1, ← h2, hA]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · rw [← Finset.sdiff_union_inter p₁.1.1 p₁.2.1,
            ← Finset.sdiff_union_inter p₂.1.1 p₂.2.1, hA, hD]
        · rw [← Finset.sdiff_union_inter p₁.2.1 p₁.1.1,
            ← Finset.sdiff_union_inter p₂.2.1 p₂.1.1,
            Finset.inter_comm p₁.2.1, Finset.inter_comm p₂.2.1, hB, hD]
      · simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
        rcases hx with ⟨⟨hAsub, hAc⟩, ⟨hDsub, hDc⟩⟩
        rw [Finset.union_sdiff_of_subset hAsub] at hDsub
        have hAD_disj : Disjoint x.1 x.2 := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hDsub hz2)).2 (hAsub hz1)
        have hBD_disj : Disjoint (S.1 \ x.1) x.2 := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (hDsub hz2)).2 (Finset.mem_sdiff.mp hz1).1
        have hBc : (S.1 \ x.1).card = h := by
          rw [Finset.card_sdiff_of_subset hAsub, S.2, hAc]; omega
        have hADc : (x.1 ∪ x.2).card = ℓ := by
          rw [Finset.card_union_of_disjoint hAD_disj, hAc, hDc]; omega
        have hBDc : ((S.1 \ x.1) ∪ x.2).card = ℓ := by
          rw [Finset.card_union_of_disjoint hBD_disj, hBc, hDc]; omega
        refine ⟨(⟨x.1 ∪ x.2, hADc⟩, ⟨(S.1 \ x.1) ∪ x.2, hBDc⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext z; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨hz1 | hz2, hnot⟩ | ⟨⟨hzS, _⟩ | hz2, hnot⟩)
            · exact hAsub hz1
            · exact (hnot (Or.inr hz2)).elim
            · exact hzS
            · exact (hnot (Or.inr hz2)).elim
          · intro hzS
            by_cases hzA : z ∈ x.1
            · left; refine ⟨Or.inl hzA, ?_⟩
              rintro (⟨_, h⟩ | hz2)
              · exact h hzA
              · exact (Finset.mem_sdiff.mp (hDsub hz2)).2 hzS
            · right; refine ⟨Or.inl ⟨hzS, hzA⟩, ?_⟩
              rintro (h | hz2)
              · exact hzA h
              · exact (Finset.mem_sdiff.mp (hDsub hz2)).2 hzS
        · refine Sigma.ext ?_ (heq_of_eq ?_)
          · ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hz1 | hz2, hnot⟩
              · exact hz1
              · exact (hnot (Or.inr hz2)).elim
            · intro hz1; refine ⟨Or.inl hz1, ?_⟩
              rintro (⟨_, h⟩ | hz2)
              · exact h hz1
              · exact (Finset.mem_sdiff.mp (hDsub hz2)).2 (hAsub hz1)
          · ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hz1 | hz2, ⟨_, hnot⟩ | hz2'⟩
              · exact (hnot hz1).elim
              · exact hz2'
              · exact hz2
              · exact hz2
            · intro hz2; exact ⟨Or.inr hz2, Or.inr hz2⟩
      · have hsd : pIJ.1.1 ∆ pIJ.2.1 = S.1 := (Finset.mem_filter.mp hpIJ).2
        have hA_eq : pIJ.1.1 \ pIJ.2.1 ∪ pIJ.1.1 ∩ pIJ.2.1 = pIJ.1.1 :=
          Finset.sdiff_union_inter _ _
        have hB_eq : S.1 \ (pIJ.1.1 \ pIJ.2.1) ∪ pIJ.1.1 ∩ pIJ.2.1 = pIJ.2.1 := by
          have h1 : S.1 \ (pIJ.1.1 \ pIJ.2.1) = pIJ.2.1 \ pIJ.1.1 := by
            rw [← hsd]; ext x; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
          rw [h1, Finset.inter_comm]; exact Finset.sdiff_union_inter _ _
        have hADc : (pIJ.1.1 \ pIJ.2.1 ∪ pIJ.1.1 ∩ pIJ.2.1).card = ℓ := by
          rw [hA_eq]; exact pIJ.1.2
        have hBDc : (S.1 \ (pIJ.1.1 \ pIJ.2.1) ∪ pIJ.1.1 ∩ pIJ.2.1).card = ℓ := by
          rw [hB_eq]; exact pIJ.2.2
        simp only [dite_eq_left hADc, dite_eq_left hBDc]
        have h1 : (⟨pIJ.1.1 \ pIJ.2.1 ∪ pIJ.1.1 ∩ pIJ.2.1, hADc⟩ : SubsetIdx n ℓ) = pIJ.1 :=
          Subtype.ext hA_eq
        have h2 : (⟨S.1 \ (pIJ.1.1 \ pIJ.2.1) ∪ pIJ.1.1 ∩ pIJ.2.1, hBDc⟩ : SubsetIdx n ℓ) = pIJ.2 :=
          Subtype.ext hB_eq
        rw [h1, h2]
    have hQ_cs : ∀ (A B : Finset (Fin n)), A.card = h → B.card = h → Disjoint A B →
        (Q A B) ^ 2 ≤ p A * p B := by
      intro A B hAc hBc hAB
      dsimp only [Q]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ \ (A ∪ B)).powersetCard (ℓ - h))
        (fun D ↦ if hAD : (A ∪ D).card = ℓ then u.ofLp ⟨A ∪ D, hAD⟩ else 0)
        (fun D ↦ if hBD : (B ∪ D).card = ℓ then u.ofLp ⟨B ∪ D, hBD⟩ else 0)
      have hprod_eq : (∑ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h),
          (if hAD : (A ∪ D).card = ℓ then u.ofLp ⟨A ∪ D, hAD⟩ else 0) *
          (if hBD : (B ∪ D).card = ℓ then u.ofLp ⟨B ∪ D, hBD⟩ else 0)) =
          ∑ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h),
            if hAD : (A ∪ D).card = ℓ then if hBD : (B ∪ D).card = ℓ then
              u.ofLp ⟨A ∪ D, hAD⟩ * u.ofLp ⟨B ∪ D, hBD⟩ else 0 else 0 :=
        Finset.sum_congr rfl fun D _ ↦ by split_ifs <;> ring
      rw [hprod_eq] at hcs
      refine hcs.trans ?_
      have hbound_side : ∀ (X : Finset (Fin n)), X ⊆ A ∪ B → X.card = h →
          (∑ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h),
            (if hXD : (X ∪ D).card = ℓ then u.ofLp ⟨X ∪ D, hXD⟩ else 0) ^ 2) ≤ p X := by
        intro X hXsub hXc
        have hdisj_D : ∀ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h), Disjoint X D := by
          intro D hD
          rw [Finset.disjoint_left]; intro z hzX hzD
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD).1 hzD)).2 (hXsub hzX)
        have hcard_XD : ∀ D ∈ (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h),
            (X ∪ D).card = ℓ := fun D hD ↦ by
          rw [Finset.card_union_of_disjoint (hdisj_D D hD), hXc, (Finset.mem_powersetCard.mp hD).2]
          omega
        let Tset := (Finset.univ \ (A ∪ B)).powersetCard (ℓ - h)
        have hrew1 : (∑ D ∈ Tset,
            (if hXD : (X ∪ D).card = ℓ then u.ofLp ⟨X ∪ D, hXD⟩ else 0) ^ 2) =
            ∑ D ∈ Tset.attach, (u.ofLp ⟨X ∪ D.1, hcard_XD D.1 D.2⟩) ^ 2 := by
          rw [← Finset.sum_attach Tset]
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          rw [dite_eq_left (hcard_XD D.1 D.2)]
        rw [hrew1]
        let f : {D // D ∈ Tset} → SubsetIdx n ℓ := fun D ↦ ⟨X ∪ D.1, hcard_XD D.1 D.2⟩
        have hfinj : Function.Injective f := by
          intro D₁ D₂ heq
          apply Subtype.ext
          have hval : X ∪ D₁.1 = X ∪ D₂.1 := congrArg Subtype.val heq
          have h1 : (X ∪ D₁.1) \ X = D₁.1 := Finset.union_sdiff_cancel_left (hdisj_D D₁.1 D₁.2)
          have h2 : (X ∪ D₂.1) \ X = D₂.1 := Finset.union_sdiff_cancel_left (hdisj_D D₂.1 D₂.2)
          rw [← h1, ← h2, hval]
        rw [← Finset.sum_image (f := fun I : SubsetIdx n ℓ ↦ (u.ofLp I) ^ 2) (g := f)
          (fun _ _ _ _ h ↦ hfinj h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
        rcases Finset.mem_image.mp hI with ⟨D, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
      exact mul_le_mul (hbound_side A Finset.subset_union_left hAc)
        (hbound_side B Finset.subset_union_right hBc) (by positivity) (hp_nn A)
    -- Sum over `S` using Cauchy-Schwarz on `A ∈ S.powersetCard h`!
    calc ∑ S : SubsetIdx n r, (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) ^ 2
        = ∑ S : SubsetIdx n r, (∑ A ∈ S.1.powersetCard h, Q A (S.1 \ A)) ^ 2 :=
          Finset.sum_congr rfl fun S _ ↦ by rw [hquad_S S]
      _ ≤ ∑ S : SubsetIdx n r,
            ((S.1.powersetCard h).card : ℝ) * ∑ A ∈ S.1.powersetCard h, (Q A (S.1 \ A)) ^ 2 := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          simpa using sq_sum_le_card_mul_sum_sq (s := S.1.powersetCard h)
            (f := fun A ↦ Q A (S.1 \ A))
      _ = (r.choose h : ℝ) * ∑ S : SubsetIdx n r,
            ∑ A ∈ S.1.powersetCard h, (Q A (S.1 \ A)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.card_powersetCard, S.2]
      _ ≤ (r.choose h : ℝ) * ∑ S : SubsetIdx n r,
            ∑ A ∈ S.1.powersetCard h, p A * p (S.1 \ A) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦
            Finset.sum_le_sum fun A hA ↦ ?_) (by positivity)
          have hmem := Finset.mem_powersetCard.mp hA
          have hBc : (S.1 \ A).card = h := by
            rw [Finset.card_sdiff_of_subset hmem.1, S.2, hmem.2]; omega
          exact hQ_cs A (S.1 \ A) hmem.2 hBc disjoint_sdiff_self_right
      _ ≤ (r.choose h : ℝ) *
            ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
              ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard h, p A * p B := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hL : (∑ S : SubsetIdx n r, ∑ A ∈ S.1.powersetCard h, p A * p (S.1 \ A)) =
              ∑ x ∈ (Finset.univ : Finset (SubsetIdx n r)).sigma (fun S ↦ S.1.powersetCard h),
                p x.2 * p (x.1.1 \ x.2) :=
            (Finset.sum_sigma (Finset.univ : Finset (SubsetIdx n r))
              (fun S ↦ S.1.powersetCard h) (fun x ↦ p x.2 * p (x.1.1 \ x.2))).symm
          have hR : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard h,
              ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard h, p A * p B) =
              ∑ q ∈ (Finset.univ : Finset (Fin n)).powersetCard h ×ˢ
                (Finset.univ : Finset (Fin n)).powersetCard h, p q.1 * p q.2 := by
            rw [Finset.sum_product ((Finset.univ : Finset (Fin n)).powersetCard h)
              ((Finset.univ : Finset (Fin n)).powersetCard h) (fun q ↦ p q.1 * p q.2)]
          rw [hL, hR]
          let f : (Σ _S : SubsetIdx n r, Finset (Fin n)) → Finset (Fin n) × Finset (Fin n) :=
            fun x ↦ (x.2, x.1.1 \ x.2)
          have hfinj : Set.InjOn f
              ((Finset.univ : Finset (SubsetIdx n r)).sigma fun S ↦ S.1.powersetCard h) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
              Finset.mem_powersetCard] at hx hy
            simp only [f, Prod.mk.injEq] at hxy
            have hS : x.1 = y.1 := by
              apply Subtype.ext
              rw [← Finset.union_sdiff_of_subset hx.1, ← Finset.union_sdiff_of_subset hy.1,
                hxy.2, hxy.1]
            exact Sigma.ext hS (heq_of_eq hxy.1)
          have hsub_img :
              ((Finset.univ : Finset (SubsetIdx n r)).sigma fun S ↦ S.1.powersetCard h).image f ⊆
              (Finset.univ : Finset (Fin n)).powersetCard h ×ˢ
                (Finset.univ : Finset (Fin n)).powersetCard h := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx
            have hBc : (x.1.1 \ x.2).card = h := by
              rw [Finset.card_sdiff_of_subset hx.1, x.1.2, hx.2]; omega
            exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩⟩
          calc ∑ x ∈ (Finset.univ : Finset (SubsetIdx n r)).sigma (fun S ↦ S.1.powersetCard h),
                  p x.2 * p (x.1.1 \ x.2)
              = ∑ q ∈ ((Finset.univ : Finset (SubsetIdx n r)).sigma
                  (fun S ↦ S.1.powersetCard h)).image f, p q.1 * p q.2 := by
                rw [Finset.sum_image hfinj]
            _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin n)).powersetCard h ×ˢ
                  (Finset.univ : Finset (Fin n)).powersetCard h, p q.1 * p q.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_img
                  (fun q _ _ ↦ mul_nonneg (hp_nn q.1) (hp_nn q.2))
      _ = (r.choose h : ℝ) * (ℓ.choose h : ℝ) ^ 2 := by
          rw [← Finset.sum_mul_sum, hsum_p, sq]
  · -- When `ℓ < h`, `kikuchiBasisEven n r ℓ S = 0` for every `S`.
    have hzero : ∀ S : SubsetIdx n r, kikuchiBasisEven n r ℓ S = 0 := by
      intro S; ext I J
      simp only [kikuchiBasisEven, kikuchiMatrixEven_apply, Matrix.zero_apply]
      rw [dite_eq_right]
      have hle : (I.1 ∆ J.1).card ≤ 2 * ℓ := by
        have h1 : (I.1 ∆ J.1).card ≤ (I.1 ∪ J.1).card :=
          Finset.card_le_card (fun _ hx ↦ Finset.symmDiff_subset_union hx)
        have h2 : (I.1 ∪ J.1).card ≤ I.1.card + J.1.card := Finset.card_union_le I.1 J.1
        rw [I.2, J.2] at h2; omega
      omega
    simp_rw [hzero, Matrix.zero_mulVec, dotProduct_zero, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero]
    positivity

/-- **Sharp Euclidean Lipschitz Bound for `kikuchiMatrixEven`**:
for even `r`, `G ↦ ‖M_ℓ(G)‖_{sp}` is `L`-Euclidean-Lipschitz with
`L = √(r.choose (r / 2)) · ℓ.choose (r / 2)` (completely independent of `n`). -/
theorem kikuchiEven_spectralNorm_lipschitz {n r ℓ : ℕ} (hr : Even r) (G G' : SymTensor n r) :
    |matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G')| ≤
      Real.sqrt (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) *
        Real.sqrt (∑ S : SubsetIdx n r, (G S - G' S) ^ 2) := by
  have hdiff : kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G' =
      kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S) := by
    ext I J; simp only [Matrix.sub_apply, kikuchiMatrixEven_apply]; split_ifs <;> simp
  have htri : |matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ G')| ≤
      matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S)) := by
    rw [← hdiff]
    have h1 : matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G') ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G') := by
      have := matrixSpectralNorm_add_le (kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G')
        (kikuchiMatrixEven n r ℓ G')
      simp only [sub_add_cancel] at this; linarith
    have h2 : matrixSpectralNorm (kikuchiMatrixEven n r ℓ G') -
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G') := by
      have hneg : matrixSpectralNorm (kikuchiMatrixEven n r ℓ G' - kikuchiMatrixEven n r ℓ G) =
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G') := by
        have : kikuchiMatrixEven n r ℓ G' - kikuchiMatrixEven n r ℓ G =
            -(kikuchiMatrixEven n r ℓ G - kikuchiMatrixEven n r ℓ G') := by simp
        rw [this, matrixSpectralNorm_eq_opNorm, map_neg, norm_neg]; rfl
      have := matrixSpectralNorm_add_le (kikuchiMatrixEven n r ℓ G' - kikuchiMatrixEven n r ℓ G)
        (kikuchiMatrixEven n r ℓ G)
      simp only [sub_add_cancel] at this; linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  refine htri.trans ?_
  by_cases hne : Nonempty (SubsetIdx n ℓ)
  · have hHerm := kikuchiMatrixEven_isHermitian n r ℓ (fun S ↦ G S - G' S)
    obtain ⟨i₀, hi₀⟩ := exists_abs_eigenvalue_eq_matrixSpectralNorm hHerm
    let u : EuclideanSpace ℝ (SubsetIdx n ℓ) := hHerm.eigenvectorBasis i₀
    have hu : ‖u‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i₀
    have hquad : |u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S) *ᵥ u.ofLp)| =
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S)) := by
      have heig : u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S) *ᵥ u.ofLp) =
          hHerm.eigenvalues i₀ := by
        have := hHerm.eigenvalues_eq i₀; simpa [u] using this.symm
      rw [heig, hi₀]
    rw [← hquad, kikuchiMatrixEven_eq_sum_basis]
    have hsum_quad :
        u.ofLp ⬝ᵥ ((∑ S : SubsetIdx n r, (G S - G' S) • kikuchiBasisEven n r ℓ S) *ᵥ u.ofLp) =
        ∑ S : SubsetIdx n r, (G S - G' S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hsum_quad]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SubsetIdx n r))
      (fun S ↦ G S - G' S) (fun S ↦ u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp))
    have hsq_le : (∑ S : SubsetIdx n r,
          (G S - G' S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp))) ^ 2 ≤
        (Real.sqrt (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) *
          Real.sqrt (∑ S : SubsetIdx n r, (G S - G' S) ^ 2)) ^ 2 := by
      have hquad_le := kikuchiEven_unit_quad_sq_sum_le hr u hu
      have hrhs : (Real.sqrt (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) *
          Real.sqrt (∑ S : SubsetIdx n r, (G S - G' S) ^ 2)) ^ 2 =
          (∑ S : SubsetIdx n r, (G S - G' S) ^ 2) *
            ((r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        ring
      rw [hrhs]
      exact hcs.trans (mul_le_mul_of_nonneg_left hquad_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have habs_sq : |∑ S : SubsetIdx n r,
        (G S - G' S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp))| ^ 2 =
        (∑ S : SubsetIdx n r,
          (G S - G' S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp))) ^ 2 := sq_abs _
    rw [← habs_sq] at hsq_le
    nlinarith [abs_nonneg (∑ S : SubsetIdx n r,
      (G S - G' S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp))),
      show (0 : ℝ) ≤ Real.sqrt (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) *
        Real.sqrt (∑ S : SubsetIdx n r, (G S - G' S) ^ 2) by positivity]
  · have hzero : matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun S ↦ G S - G' S)) = 0 := by
      refine le_antisymm ?_ (matrixSpectralNorm_nonneg _)
      exact matrixSpectralNorm_le_of_forall_abs_eigenvalue_le
        (kikuchiMatrixEven_isHermitian _ _ _ _) le_rfl (fun i ↦ (hne ⟨i⟩).elim)
    rw [hzero]; positivity

/-- **Efron–Stein Lower-Difference Inequality for Rademacher Product Measures** (`Fact`,
`main.tex:1017-1024`): for any measurable function `f` on `SymTensor n r`, the variance under
`rademacherTensorMeasure n r` is bounded by half the expected sum of squared lower differences. -/
theorem fact_efron_stein_lower_diff {n r : ℕ} {f : SymTensor n r → ℝ}
    (hf : Measurable f) (hL : MemLp f 2 (rademacherTensorMeasure n r)) :
    evariance f (rademacherTensorMeasure n r) ≤
      ∑ S : SubsetIdx n r, ∫⁻ G,
        ENNReal.ofReal ((max 0 (f G - f (Function.update G S (-G S)))) ^ 2 / 2)
        ∂(rademacherTensorMeasure n r) := by
  classical
  have hES := TauCeti.Probability.efronStein (fun _ : SubsetIdx n r ↦
    TauCeti.Probability.rademacherMeasure) hf hL
  refine hES.trans ?_
  refine Finset.sum_le_sum fun S _ ↦ ?_
  -- Step 1: 1D Rademacher variance equals `ENNReal.ofReal ((g 1 - g (-1))^2 / 4)`.
  have h1d : ∀ G : SymTensor n r,
      evariance (fun y ↦ f (Function.update G S y)) TauCeti.Probability.rademacherMeasure =
        ENNReal.ofReal (((f (Function.update G S 1) - f (Function.update G S (-1))) ^ 2) / 4) := by
    intro G
    let g : ℝ → ℝ := fun y ↦ f (Function.update G S y)
    have hmean : ∫ y, g y ∂TauCeti.Probability.rademacherMeasure = (g 1 + g (-1)) / 2 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]
      simp only [smul_eq_mul]; ring
    rw [evariance_eq_lintegral_ofReal, hmean]
    have hrad_eq : TauCeti.Probability.rademacherMeasure =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      ext s; simp [ENNReal.smul_def]
    rw [hrad_eq]
    have hmg : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((g y - (g 1 + g (-1)) / 2) ^ 2)) := by
      have hupd : Measurable (fun y : ℝ ↦ Function.update G S y) := by
        refine Continuous.measurable (continuous_pi fun S' ↦ ?_)
        by_cases h : S' = S
        · subst h; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne h]; exact continuous_const
      exact ENNReal.measurable_ofReal.comp (((hf.comp hupd).sub measurable_const).pow_const 2)
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hmg, lintegral_dirac' _ hmg]
    have h1 : (g 1 - (g 1 + g (-1)) / 2) ^ 2 = (g 1 - g (-1)) ^ 2 / 4 := by ring
    have h2 : (g (-1) - (g 1 + g (-1)) / 2) ^ 2 = (g 1 - g (-1)) ^ 2 / 4 := by ring
    dsimp only [g] at h1 h2 ⊢
    rw [h1, h2]
    have hhalf : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((g 1 - g (-1)) ^ 2 / 4) +
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((g 1 - g (-1)) ^ 2 / 4) =
        ENNReal.ofReal ((g 1 - g (-1)) ^ 2 / 4) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    simpa [one_div, g] using hhalf
  simp_rw [h1d]
  -- Step 2: on the Rademacher support `G S ∈ {1, -1}`, `((g 1 - g (-1))^2) = (f G - f (flipS
  -- G))^2`.
  let flipS : SymTensor n r ≃ᵐ SymTensor n r :=
    MeasurableEquiv.piCongrRight fun S' ↦
      if S' = S then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  have hflip_eval : ∀ (G : SymTensor n r) (S' : SubsetIdx n r),
      flipS G S' = (if S' = S then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (G S') :=
    fun _ _ ↦ rfl
  have hflip_apply : ∀ G : SymTensor n r, flipS G = Function.update G S (-G S) := by
    intro G; ext S'
    by_cases h : S' = S <;> simp [hflip_eval, h, Function.update]
  have hflip_inv : ∀ G : SymTensor n r, flipS (flipS G) = G := by
    intro G; ext S'
    by_cases h : S' = S <;> simp [hflip_eval, h]
  have hrad_neg : MeasurePreserving (MeasurableEquiv.neg ℝ)
      TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure :=
    ⟨(MeasurableEquiv.neg ℝ).measurable, TauCeti.Probability.rademacherMeasure_map_neg⟩
  have hflip_mp : MeasurePreserving flipS (rademacherTensorMeasure n r)
      (rademacherTensorMeasure n r) := by
    refine MeasureTheory.measurePreserving_pi _ _ fun S' ↦ ?_
    by_cases h : S' = S
    · simpa [flipS, h] using hrad_neg
    · simpa [flipS, h] using MeasurePreserving.id _
  have hsuppS : ∀ᵐ G ∂(rademacherTensorMeasure n r), G S = 1 ∨ G S = -1 := by
    have h1 : ∀ᵐ y : ℝ ∂TauCeti.Probability.rademacherMeasure, y = 1 ∨ y = -1 := by
      rw [ae_iff, show {y : ℝ | ¬(y = 1 ∨ y = -1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ by
        ext y; simp [or_comm], TauCeti.Probability.rademacherMeasure_eq]
      simp
    exact (MeasureTheory.measurePreserving_eval (fun _ : SubsetIdx n r ↦
      TauCeti.Probability.rademacherMeasure) S).quasiMeasurePreserving.ae h1
  have hcongr :
      (∫⁻ G, ENNReal.ofReal (((f (Function.update G S 1) - f (Function.update G S (-1))) ^ 2) / 4)
        ∂(rademacherTensorMeasure n r)) =
      ∫⁻ G, ENNReal.ofReal (((f G - f (flipS G)) ^ 2) / 4) ∂(rademacherTensorMeasure n r) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsuppS] with G hG
    rw [hflip_apply G]
    rcases hG with hG | hG
    · have h1 : Function.update G S 1 = G := by rw [← hG, Function.update_eq_self]
      rw [h1, hG]
    · have h1 : Function.update G S (-1) = G := by rw [← hG, Function.update_eq_self]
      have h2 : -G S = 1 := by rw [hG]; norm_num
      rw [h1, h2]
      congr 1; ring
  change ∫⁻ G, ENNReal.ofReal (((f (Function.update G S 1) - f (Function.update G S (-1))) ^ 2) / 4)
      ∂(rademacherTensorMeasure n r) ≤ _
  rw [hcongr]
  have hsplit : ∀ G : SymTensor n r,
      ENNReal.ofReal (((f G - f (flipS G)) ^ 2) / 4) =
        ENNReal.ofReal ((max 0 (f G - f (flipS G))) ^ 2 / 4) +
        ENNReal.ofReal ((max 0 (f (flipS G) - f G)) ^ 2 / 4) := by
    intro G
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rcases le_total (f G) (f (flipS G)) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [hsplit]
  rw [lintegral_add_left (by
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.max (hf.sub (hf.comp flipS.measurable))).pow_const 2).div_const 4))]
  have hswap :
      (∫⁻ G, ENNReal.ofReal ((max 0 (f (flipS G) - f G)) ^ 2 / 4)
        ∂(rademacherTensorMeasure n r)) =
      ∫⁻ G, ENNReal.ofReal ((max 0 (f G - f (flipS G))) ^ 2 / 4)
        ∂(rademacherTensorMeasure n r) := by
    rw [← hflip_mp.lintegral_comp_emb flipS.measurableEmbedding
      (fun G ↦ ENNReal.ofReal ((max 0 (f G - f (flipS G))) ^ 2 / 4))]
    simp_rw [hflip_inv]
  rw [hswap, ← lintegral_add_left (by
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.max (hf.sub (hf.comp flipS.measurable))).pow_const 2).div_const 4))]
  refine le_of_eq (lintegral_congr fun G ↦ ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hflip_apply G]
  congr 1; ring

/-- **Repaired Variance Bound** (`Proposition B.1` / `prop:variance-bound`, `main.tex:1030-1053`):
for every even `r`, `n`, `ℓ`, the spectral norm of `kikuchiMatrixEven n r ℓ G` under the
Rademacher product measure has variance at most `2 · r.choose (r / 2) · (ℓ.choose (r / 2))²`
(hence `≤ 4 · L² = O_r(ℓ^r)`). -/
theorem prop_variance_bound_repaired {n r ℓ : ℕ} (hr : Even r) :
    let L := Real.sqrt (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ)
    evariance (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G))
      (rademacherTensorMeasure n r) ≤ ENNReal.ofReal (4 * L ^ 2) := by
  classical
  intro L
  have hmeas : Measurable (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G))
    := by
    refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
    simp only [kikuchiMatrixEven_apply]
    split_ifs <;> [exact continuous_apply _; exact continuous_const]
  have hsupp : ∀ᵐ G ∂(rademacherTensorMeasure n r), ∀ S : SubsetIdx n r, G S = 1 ∨ G S = -1 := by
    rw [ae_all_iff]
    intro S
    have h1 : ∀ᵐ y : ℝ ∂TauCeti.Probability.rademacherMeasure, y = 1 ∨ y = -1 := by
      rw [ae_iff, show {y : ℝ | ¬(y = 1 ∨ y = -1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ by
        ext y; simp [or_comm], TauCeti.Probability.rademacherMeasure_eq]
      simp
    exact (MeasureTheory.measurePreserving_eval (fun _ : SubsetIdx n r ↦
      TauCeti.Probability.rademacherMeasure) S).quasiMeasurePreserving.ae h1
  have hbdd : ∀ᵐ G ∂(rademacherTensorMeasure n r),
      ‖matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)‖ ≤ L * Real.sqrt (n.choose r : ℝ) := by
    filter_upwards [hsupp] with G hG
    have h0 := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr G 0
    have hzero : kikuchiMatrixEven n r ℓ 0 = 0 := by ext I J; simp [kikuchiMatrixEven_apply]
    rw [hzero, matrixSpectralNorm_zero, sub_zero, abs_of_nonneg (matrixSpectralNorm_nonneg _)] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixSpectralNorm_nonneg _)]
    refine h0.trans ?_
    gcongr
    have hsum : ∑ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = (n.choose r : ℝ) := by
      have hsq1 : ∀ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = 1 := fun S ↦ by
        rcases hG S with h | h <;> simp [h]
      simp_rw [hsq1]
      rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]
    rw [hsum]
  have hMemLp : MemLp (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G))
      2 (rademacherTensorMeasure n r) :=
    MemLp.of_bound hmeas.aestronglyMeasurable _ hbdd
  refine (fact_efron_stein_lower_diff hmeas hMemLp).trans ?_
  rw [← lintegral_finsetSum _ (fun S _ ↦ by
    have hflip_m : Measurable (fun G : SymTensor n r ↦ Function.update G S (-G S)) := by
      refine Continuous.measurable (continuous_pi fun S' ↦ ?_)
      by_cases h : S' = S
      · subst h; simp only [Function.update_self]; exact (continuous_apply S').neg
      · simp only [Function.update_of_ne h]; exact continuous_apply S'
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.max (hmeas.sub (hmeas.comp hflip_m))).pow_const 2).div_const 2))]
  -- Pointwise on `{±1}^N`, `∑_S (D_S^- f(G))^2 / 2 ≤ 2 * L^2 ≤ 4 * L^2`!
  have hpt : ∀ᵐ G ∂(rademacherTensorMeasure n r),
      (∑ S : SubsetIdx n r,
        ENNReal.ofReal ((max 0 (matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))))) ^ 2 / 2)) ≤
      ENNReal.ofReal (4 * L ^ 2) := by
    filter_upwards [hsupp] with G hG
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hne : Nonempty (SubsetIdx n ℓ)
    · have hHerm := kikuchiMatrixEven_isHermitian n r ℓ G
      obtain ⟨i₀, hi₀⟩ := exists_abs_eigenvalue_eq_matrixSpectralNorm hHerm
      let u : EuclideanSpace ℝ (SubsetIdx n ℓ) := hHerm.eigenvectorBasis i₀
      have hu : ‖u‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i₀
      have hu_sq : u.ofLp ⬝ᵥ u.ofLp = 1 := by
        have := EuclideanSpace.norm_sq_eq u
        rw [hu] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
      have hG_quad : |u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ u.ofLp)| =
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) := by
        have heig : u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ u.ofLp) = hHerm.eigenvalues i₀ := by
          have := hHerm.eigenvalues_eq i₀; simpa [u] using this.symm
        rw [heig, hi₀]
      have hterm : ∀ S : SubsetIdx n r,
          (max 0 (matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))))) ^ 2 ≤
          4 * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) ^ 2 := by
        intro S
        have hdiff_le : matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))) ≤
            2 * |u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)| := by
          have hlow : |u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (Function.update G S (-G S)) *ᵥ u.ofLp)| ≤
              matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))) := by
            simpa [hu_sq, mul_one] using
              abs_rayleigh_le_matrixSpectralNorm
                (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))) u.ofLp
          have hsub_mat : kikuchiMatrixEven n r ℓ G -
              kikuchiMatrixEven n r ℓ (Function.update G S (-G S)) =
              (2 * G S) • kikuchiBasisEven n r ℓ S := by
            ext I J
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, kikuchiBasisEven,
              kikuchiMatrixEven_apply]
            by_cases hcard : (I.1 ∆ J.1).card = r
            · rw [dite_eq_left hcard, dite_eq_left hcard, dite_eq_left hcard]
              by_cases hS : (⟨I.1 ∆ J.1, hcard⟩ : SubsetIdx n r) = S
              · rw [hS, Pi.single_eq_same, Function.update_self]; ring
              · rw [Pi.single_eq_of_ne hS, Function.update_of_ne hS]; ring
            · simp [hcard]
          have hsub_quad : u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ u.ofLp) -
              u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (Function.update G S (-G S)) *ᵥ u.ofLp) =
              (2 * G S) * (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) := by
            rw [← dotProduct_sub, ← Matrix.sub_mulVec, hsub_mat, Matrix.smul_mulVec,
              dotProduct_smul, smul_eq_mul]
          have hGabs : |2 * G S| = 2 := by
            rcases hG S with h | h <;> rw [h] <;> norm_num
          have htri := abs_sub_abs_le_abs_sub
            (u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ G *ᵥ u.ofLp))
            (u.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (Function.update G S (-G S)) *ᵥ u.ofLp))
          rw [hG_quad, hsub_quad, abs_mul, hGabs] at htri
          linarith
        have hmax_le : max 0 (matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S)))) ≤
            2 * |u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)| :=
          max_le (by positivity) hdiff_le
        have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
        simpa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
      have hsum_le : (∑ S : SubsetIdx n r,
          (max 0 (matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))))) ^ 2 / 2) ≤
          2 * ∑ S : SubsetIdx n r, (u.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ u.ofLp)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S _ ↦ ?_
        linarith [hterm S]
      have hL2 : L ^ 2 = (r.choose (r / 2) : ℝ) * (ℓ.choose (r / 2) : ℝ) ^ 2 := by
        dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hquad_le := kikuchiEven_unit_quad_sq_sum_le hr u hu
      nlinarith [sq_nonneg L]
    · have hzero : ∀ H : SymTensor n r,
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ H) = 0 := fun H ↦
        le_antisymm (matrixSpectralNorm_le_of_forall_abs_eigenvalue_le
          (kikuchiMatrixEven_isHermitian _ _ _ _) le_rfl (fun i ↦ (hne ⟨i⟩).elim))
          (matrixSpectralNorm_nonneg _)
      simp_rw [hzero, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), zero_div,
        Finset.sum_const_zero]
      positivity
  calc ∫⁻ G, ∑ S : SubsetIdx n r,
          ENNReal.ofReal ((max 0 (matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) -
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ (Function.update G S (-G S))))) ^ 2 / 2)
        ∂(rademacherTensorMeasure n r)
      ≤ ∫⁻ _G, ENNReal.ofReal (4 * L ^ 2) ∂(rademacherTensorMeasure n r) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (4 * L ^ 2) := by simp

/-- **Counterexample to the `O(1)` proof step at `main.tex:1051`**:
at the all-ones tensor `G = 1`, the uniform unit vector `v_max[I] = (n.choose ℓ)^{-1/2}` attains
the maximum eigenvalue `λ_max(M_ℓ(1)) = (n - ℓ).choose h * ℓ.choose h`, and the exact sum of
squared quadratic forms `∑_S (v_max ⬝ᵥ (E_S *ᵥ v_max))²` from `main.tex:1045-1051` equals
`((n - ℓ).choose h * ℓ.choose h)² / n.choose r`. At `n = 2 * ℓ`, this grows as
`≥ (ℓ / (8 * (r / 2)²))^r → ∞` as `ℓ → ∞`, refuting the `O(1)` bound at `main.tex:1051`. -/
theorem prop_variance_bound_proof_counterexample {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    {C : ℝ} :
    ∃ (n ℓ : ℕ) (v_max : EuclideanSpace ℝ (SubsetIdx n ℓ)),
      r ≤ ℓ ∧ 2 * ℓ = n ∧ ‖v_max‖ = 1 ∧
      v_max.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (fun _ ↦ 1) *ᵥ v_max.ofLp) =
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) ∧
      C < ∑ S : SubsetIdx n r, (v_max.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ v_max.ofLp)) ^ 2 := by
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let ℓ : ℕ := max r (Nat.ceil (max 0 C + 1) * (8 * h ^ 2) + 1)
  let n : ℕ := 2 * ℓ
  have hℓr : r ≤ ℓ := le_max_left _ _
  have hch_pos : 0 < n.choose ℓ := Nat.choose_pos (by omega)
  have hch_posR : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast hch_pos
  let v_max : EuclideanSpace ℝ (SubsetIdx n ℓ) :=
    WithLp.toLp 2 (fun _ : SubsetIdx n ℓ ↦ (Real.sqrt (n.choose ℓ : ℝ))⁻¹)
  have hv_norm : ‖v_max‖ = 1 := by
    have hsq : ‖v_max‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v_max, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hch_posR.le,
        Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
      exact mul_inv_cancel₀ hch_posR.ne'
    nlinarith [norm_nonneg v_max]
  refine ⟨n, ℓ, v_max, hℓr, rfl, hv_norm, ?_, ?_⟩
  · have hD_quad : v_max.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (fun _ ↦ 1) *ᵥ v_max.ofLp) =
        (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
      simp only [dotProduct, Matrix.mulVec, v_max, kikuchiMatrixEven_apply]
      have hrow : ∀ I : SubsetIdx n ℓ,
          (∑ J : SubsetIdx n ℓ,
            (if _ : (I.1 ∆ J.1).card = r then (1 : ℝ) else 0) *
              (Real.sqrt (n.choose ℓ : ℝ))⁻¹) =
          (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ := by
        intro I
        simp only [dite_eq_ite]
        rw [← Finset.sum_mul, Finset.sum_boole, card_kikuchiEven_neighbors hr I]
      simp_rw [hrow]
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
      have hsq : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hch_posR.le]
      calc (n.choose ℓ : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ *
            ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹)
          = ((n.choose ℓ : ℝ) * ((Real.sqrt (n.choose ℓ : ℝ))⁻¹ *
              (Real.sqrt (n.choose ℓ : ℝ))⁻¹)) *
            (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by ring
        _ = ((n.choose ℓ : ℝ) * (n.choose ℓ : ℝ)⁻¹) *
            (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by rw [hsq]
        _ = (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
            rw [mul_inv_cancel₀ hch_posR.ne', one_mul]
    have hsp_le : matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) ≤
        (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
      rw [matrixSpectralNorm_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      set D : ℝ := (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ)
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) x‖ ^ 2 ≤
          (D * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        have hrow_sum : ∀ I : SubsetIdx n ℓ,
            (∑ J : SubsetIdx n ℓ, if (I.1 ∆ J.1).card = r then (1 : ℝ) else 0) = D := fun I ↦ by
          rw [Finset.sum_boole, card_kikuchiEven_neighbors hr I]
        have hI_bound : ∀ I : SubsetIdx n ℓ,
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) x I) ^ 2 ≤
            D * ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = r),
              (x J) ^ 2 := by
          intro I
          have hent : Matrix.toEuclideanCLM (𝕜 := ℝ) (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) x I =
              ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = r), x J := by
            change ∑ J : SubsetIdx n ℓ, kikuchiMatrixEven n r ℓ (fun _ ↦ 1) I J * x J = _
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun J _ ↦ by simp [kikuchiMatrixEven_apply]
          rw [hent]
          simpa [card_kikuchiEven_neighbors hr I, D] using
            sq_sum_le_card_mul_sum_sq
              (s := Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = r)) (f := x)
        calc ∑ I : SubsetIdx n ℓ,
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) x I) ^ 2
            ≤ ∑ I : SubsetIdx n ℓ, D *
                ∑ J ∈ Finset.univ.filter (fun J : SubsetIdx n ℓ ↦ (I.1 ∆ J.1).card = r),
                  (x J) ^ 2 := Finset.sum_le_sum fun I _ ↦ hI_bound I
          _ = D * ∑ I : SubsetIdx n ℓ, ∑ J : SubsetIdx n ℓ,
                if (I.1 ∆ J.1).card = r then (x J) ^ 2 else 0 := by
                rw [← Finset.mul_sum]; congr 1
                refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_filter _ _
          _ = D * ∑ J : SubsetIdx n ℓ, (x J) ^ 2 *
                ∑ I : SubsetIdx n ℓ, if (I.1 ∆ J.1).card = r then (1 : ℝ) else 0 := by
                rw [Finset.sum_comm]; congr 1
                refine Finset.sum_congr rfl fun J _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> ring
          _ = D * ∑ J : SubsetIdx n ℓ, (x J) ^ 2 * D := by
                congr 1; refine Finset.sum_congr rfl fun J _ ↦ ?_
                congr 1; simp_rw [symmDiff_comm _ J.1]; exact hrow_sum J
          _ = D ^ 2 * ∑ J : SubsetIdx n ℓ, (x J) ^ 2 := by rw [← Finset.sum_mul]; ring
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) x), norm_nonneg x,
        mul_nonneg (show (0 : ℝ) ≤ D by positivity) (norm_nonneg x)]
    have hsp_ge : (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun _ ↦ 1)) := by
      have hv1 : v_max.ofLp ⬝ᵥ v_max.ofLp = 1 := by
        have := EuclideanSpace.norm_sq_eq v_max
        rw [hv_norm] at this; simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this.symm
      have h1 := rayleigh_div_le_matrixSpectralNorm (kikuchiMatrixEven n r ℓ (fun _ ↦ 1))
        (v := v_max.ofLp) (by linarith)
      rw [hD_quad, hv1, div_one] at h1; exact h1
    rw [hD_quad]; exact le_antisymm hsp_ge hsp_le
  · have hsum_eq : ∑ S : SubsetIdx n r,
        (v_max.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ v_max.ofLp)) =
        (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
      have h1 : ∑ S : SubsetIdx n r, (v_max.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ v_max.ofLp)) =
          v_max.ofLp ⬝ᵥ (kikuchiMatrixEven n r ℓ (fun _ ↦ 1) *ᵥ v_max.ofLp) := by
        rw [kikuchiMatrixEven_eq_sum_basis, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun S _ ↦ by simp
      rw [h1]
      simp only [dotProduct, Matrix.mulVec, v_max, kikuchiMatrixEven_apply]
      have hrow : ∀ I : SubsetIdx n ℓ,
          (∑ J : SubsetIdx n ℓ,
            (if _ : (I.1 ∆ J.1).card = r then (1 : ℝ) else 0) *
              (Real.sqrt (n.choose ℓ : ℝ))⁻¹) =
          (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ := fun I ↦ by
        simp only [dite_eq_ite]
        rw [← Finset.sum_mul, Finset.sum_boole, card_kikuchiEven_neighbors hr I]
      simp_rw [hrow]
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul]
      have hsq : (Real.sqrt (n.choose ℓ : ℝ))⁻¹ * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ =
          (n.choose ℓ : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hch_posR.le]
      calc (n.choose ℓ : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹ *
            ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) * (Real.sqrt (n.choose ℓ : ℝ))⁻¹)
          = ((n.choose ℓ : ℝ) * (n.choose ℓ : ℝ)⁻¹) *
            (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by rw [← hsq]; ring
        _ = (((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) := by
            rw [mul_inv_cancel₀ hch_posR.ne', one_mul]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (SubsetIdx n r)))
      (f := fun S ↦ v_max.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ v_max.ofLp))
    rw [Finset.card_univ, card_subsetIdx, hsum_eq] at hcs
    have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by
      exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
    have hlower : ((((n - ℓ).choose h * ℓ.choose h : ℕ) : ℝ) ^ 2) / (n.choose r : ℝ) ≤
        ∑ S : SubsetIdx n r, (v_max.ofLp ⬝ᵥ (kikuchiBasisEven n r ℓ S *ᵥ v_max.ofLp)) ^ 2 :=
      (div_le_iff₀ hnr_pos).mpr (by linarith)
    refine lt_of_lt_of_le ?_ hlower
    have hnℓ : n - ℓ = ℓ := by omega
    rw [hnℓ]
    have hℓ_ch : ((ℓ / h : ℕ) : ℝ) ^ h ≤ (ℓ.choose h : ℝ) := by
      have h1 : (ℓ / h) ^ h ≤ ((ℓ / h) * h).choose h := (fact_multinomial_choose_lower (by
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega))).1
      have h2 : ((ℓ / h) * h).choose h ≤ ℓ.choose h :=
        Nat.choose_le_choose h (Nat.div_mul_le_self ℓ h)
      exact_mod_cast h1.trans h2
    have hℓ_div : (ℓ : ℝ) / (2 * (h : ℝ)) ≤ ((ℓ / h : ℕ) : ℝ) := by
      have h1 : ℓ ≤ 2 * h * (ℓ / h) := by
        have hm : 1 ≤ ℓ / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt := Nat.lt_mul_div_succ ℓ (show 0 < h by omega)
        have h2 : h * (ℓ / h + 1) ≤ 2 * h * (ℓ / h) := by nlinarith
        omega
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by linarith : ℓ ≤ (ℓ / h) * (2 * h))
    have hnum : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ (4 * h) ≤ ((ℓ.choose h * ℓ.choose h : ℕ) : ℝ) ^ 2 := by
      push_cast
      have h1 : ((ℓ : ℝ) / (2 * (h : ℝ))) ^ h ≤ (ℓ.choose h : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hℓ_div h).trans hℓ_ch
      have h2 : (((ℓ : ℝ) / (2 * (h : ℝ))) ^ h) ^ 4 ≤
        ((ℓ.choose h : ℝ) * (ℓ.choose h : ℝ)) ^ 2 := by
        have hsq' : (((ℓ : ℝ) / (2 * (h : ℝ))) ^ h) ^ 2 ≤ (ℓ.choose h : ℝ) * (ℓ.choose h : ℝ) := by
          rw [sq]; exact mul_le_mul h1 h1 (by positivity) (by positivity)
        have h4 := pow_le_pow_left₀ (by positivity) hsq' 2
        rw [← pow_mul, ← pow_mul] at h4
        rw [← pow_mul]
        simpa [show h * 2 * 2 = h * 4 by ring] using h4
      simpa [← pow_mul, mul_comm h 4] using h2
    have hden : (n.choose r : ℝ) ≤ (2 * (ℓ : ℝ)) ^ (2 * h) := by
      have h1 : n.choose r ≤ n ^ r := Nat.choose_le_pow n r
      have h2 : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast h1
      simpa [n, ← hr2] using h2
    have hquot : ((ℓ : ℝ) / (8 * (h : ℝ) ^ 2)) ^ (2 * h) ≤
        ((((ℓ.choose h * ℓ.choose h : ℕ) : ℝ)) ^ 2) / (n.choose r : ℝ) := by
      calc ((ℓ : ℝ) / (8 * (h : ℝ) ^ 2)) ^ (2 * h)
          = ((ℓ : ℝ) / (2 * (h : ℝ))) ^ (4 * h) / (2 * (ℓ : ℝ)) ^ (2 * h) := by
            have hℓp : (0 : ℝ) < (ℓ : ℝ) := by positivity
            have hhp : (0 : ℝ) < (h : ℝ) := by positivity
            rw [show 4 * h = 2 * (2 * h) by ring,
              pow_mul ((ℓ : ℝ) / (2 * (h : ℝ))) 2 (2 * h), ← div_pow]
            congr 1; field_simp [hℓp.ne', hhp.ne']; ring
        _ ≤ ((((ℓ.choose h * ℓ.choose h : ℕ) : ℝ)) ^ 2) / (n.choose r : ℝ) :=
            div_le_div₀ (by positivity) hnum hnr_pos hden
    refine lt_of_lt_of_le ?_ hquot
    have hbig : (max 0 C + 1 : ℝ) < (ℓ : ℝ) / (8 * (h : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : (max 0 C + 1 : ℝ) ≤ (Nat.ceil (max 0 C + 1) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (max 0 C + 1) * (8 * h ^ 2) + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast le_max_right r _
      push_cast at h2
      have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 8 * (h : ℝ) ^ 2 by positivity)
      linarith
    have hge1 : (1 : ℝ) ≤ (max 0 C + 1 : ℝ) := by linarith [le_max_left (0 : ℝ) C]
    calc C < max 0 C + 1 := by linarith [le_max_right (0 : ℝ) C]
      _ ≤ (max 0 C + 1) ^ (2 * h) := le_self_pow₀ hge1 (by omega)
      _ < ((ℓ : ℝ) / (8 * (h : ℝ) ^ 2)) ^ (2 * h) :=
          pow_lt_pow_left₀ hbig (by positivity) (by omega)

end LipschitzAndVariance

end Papers.arxiv_2510_03061
