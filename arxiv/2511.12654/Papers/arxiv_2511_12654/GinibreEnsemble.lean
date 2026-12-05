module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.GinibreMeasure
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Determinantal Correlation Structure and Subset-Mixture Decompositions

This module formalizes the Vandermonde-squared Gaussian integral normalization, total-mass
equality, and `IsProbabilityMeasure` construction for the complex Ginibre ensemble $\mathcal{G}_N$
(Section 1, Equation (1.1) and Section 2 of Offer Kopelevitch, *The Ginibre Ensemble Conditioned on
an Overcrowding Event*, `arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 4. Andréief–Cauchy–Binet Expansion, Normalization, and Determinantal Correlations -/

/-- Rank-one column-indexed `k × k` determinant `(A a (u a) * B a (u b))_{a, b}`. -/
noncomputable def rankOneSumColDet {k N : ℕ} (A B : Fin k → Fin N → ℂ)
    (u : Fin k → Fin N) : ℂ :=
  (Matrix.of fun a b : Fin k ↦ A a (u a) * B a (u b)).det

private lemma sum_perm_rankOneSumColDet {k N : ℕ} (A B : Fin k → Fin N → ℂ)
    (u : Fin k → Fin N) :
    (∑ ρ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ a : Fin k, A a (u a) * B a (u (ρ a))) =
      rankOneSumColDet A B u := by
  dsimp only [rankOneSumColDet]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply]

/-- Vanishing of `rankOneSumColDet` when the index map `u` is not injective. -/
theorem rankOneSumColDet_eq_zero_of_not_injective {k N : ℕ} (A B : Fin k → Fin N → ℂ)
    {u : Fin k → Fin N} (hu : ¬Function.Injective u) :
    rankOneSumColDet A B u = 0 := by
  rw [Function.Injective] at hu
  push Not at hu
  obtain ⟨a₁, a₂, hval, hne⟩ := hu
  exact Matrix.det_zero_of_column_eq hne fun a ↦ by simp [hval]

/-- Cauchy–Binet expansion of a weighted sum of rank-one outer products into `rankOneSumColDet`. -/
theorem sum_fun_rankOneSumColDet_eq_det {k N : ℕ} (w : Fin N → ℂ)
    (A B : Fin k → Fin N → ℂ) (J : Finset (Fin N)) :
    (∑ u : Fin k → Fin N, (∏ a : Fin k, if u a ∈ J then w (u a) else 0) *
        rankOneSumColDet A B u) =
      (Matrix.of fun a b : Fin k ↦ ∑ j ∈ J, w j * A a j * B b j).det := by
  have hterm :
      (∑ u : Fin k → Fin N, (∏ a : Fin k, if u a ∈ J then w (u a) else 0) *
          rankOneSumColDet A B u) =
        ∑ ρ : Equiv.Perm (Fin k), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          ∑ u : Fin k → Fin N, ∏ a : Fin k,
            (if u a ∈ J then w (u a) else 0) * (A a (u a) * B (ρ⁻¹ a) (u a)) := by
    simp_rw [← sum_perm_rankOneSumColDet, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    have hB : (∏ a : Fin k, B a (u (ρ a))) = ∏ a : Fin k, B (ρ⁻¹ a) (u a) := by
      have h1 : (∏ a : Fin k, B (ρ⁻¹ a) (u a)) = ∏ a : Fin k, B (ρ⁻¹ (ρ a)) (u (ρ a)) :=
        (Equiv.prod_comp (ρ : Fin k ≃ Fin k) (fun a : Fin k ↦ B (ρ⁻¹ a) (u a))).symm
      rw [h1]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp
    simp_rw [Finset.prod_mul_distrib]
    rw [hB]
  rw [hterm, Matrix.det_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  congr 1
  have hprod :
      (∑ u : Fin k → Fin N, ∏ a : Fin k,
          (if u a ∈ J then w (u a) else 0) * (A a (u a) * B (ρ⁻¹ a) (u a))) =
        ∏ a : Fin k, ∑ j : Fin N, (if j ∈ J then w j else 0) * (A a j * B (ρ⁻¹ a) j) :=
    (Fintype.prod_sum (fun a j ↦ (if j ∈ J then w j else 0) * (A a j * B (ρ⁻¹ a) j))).symm
  rw [hprod, ← Equiv.prod_comp ρ⁻¹
    (fun a : Fin k ↦ (Matrix.of fun r c : Fin k ↦ ∑ j ∈ J, w j * A r j * B c j) (ρ a) a)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Matrix.of_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ite_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma prod_ginibre_entry_eq {N : ℕ} (w : Fin N → ℂ) (φ ψ : ℕ → ℂ → ℂ)
    (lam : Fin N → ℂ) (σ τ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ((∏ i : Fin N, w i) *
          (∏ i : Fin N, φ (σ i).1 (lam i) * starRingEnd ℂ (ψ (τ i).1 (lam i)))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin N, w i * φ (σ i).1 (lam i) * starRingEnd ℂ (ψ (τ i).1 (lam i)) := by
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

private noncomputable def permFixOutsideEquiv {N : ℕ} (R : Finset (Fin N)) :
    Equiv.Perm {x : Fin N // x ∈ R} ≃
      {σ : Equiv.Perm (Fin N) // ∀ x : Fin N, x ∉ R → σ x = x} where
  toFun ρ :=
    ⟨ρ.extendDomain (Equiv.refl {x : Fin N // x ∈ R}), fun x hx ↦
      Equiv.Perm.extendDomain_apply_not_subtype ρ (Equiv.refl _) hx⟩
  invFun σ :=
    Equiv.Perm.subtypePerm σ.1 fun x ↦ by
      constructor
      · intro hfx
        by_contra hx
        rw [σ.2 x hx] at hfx
        exact hx hfx
      · intro hx
        by_contra hfx
        have hfix : σ.1 (σ.1 x) = σ.1 x := σ.2 (σ.1 x) hfx
        exact hfx ((σ.1.injective hfix).symm ▸ hx)
  left_inv ρ := by
    ext ⟨x, hx⟩
    dsimp only [Equiv.Perm.subtypePerm_apply]
    have h := Equiv.Perm.extendDomain_apply_subtype ρ (Equiv.refl {x : Fin N // x ∈ R}) hx
    simp only [Equiv.refl_apply, Equiv.refl_symm] at h
    exact congrArg Fin.val h
  right_inv σ := by
    ext x
    dsimp only
    by_cases hx : x ∈ R
    · have h := Equiv.Perm.extendDomain_apply_subtype
        (Equiv.Perm.subtypePerm σ.1 fun y ↦ ⟨fun hfy ↦ by
            by_contra hy; rw [σ.2 y hy] at hfy; exact hy hfy,
          fun hy ↦ by
            by_contra hfy; exact hfy ((σ.1.injective (σ.2 (σ.1 y) hfy)).symm ▸ hy)⟩)
        (Equiv.refl {x : Fin N // x ∈ R}) hx
      simp only [Equiv.refl_apply, Equiv.refl_symm] at h
      exact congrArg Fin.val h
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ (Equiv.refl {x : Fin N // x ∈ R}) hx,
        σ.2 x hx]

private lemma sign_permFixOutsideEquiv {N : ℕ} (R : Finset (Fin N))
    (ρ : Equiv.Perm {x : Fin N // x ∈ R}) :
    Equiv.Perm.sign (permFixOutsideEquiv R ρ).1 = Equiv.Perm.sign ρ :=
  Equiv.Perm.sign_extendDomain ρ (Equiv.refl _)

private lemma card_perm_fix_on_emb {k N : ℕ} (ι : Fin k ↪ Fin N) :
    Fintype.card {g : Equiv.Perm (Fin N) // ∀ a : Fin k, g (ι a) = ι a} = (N - k).factorial := by
  let R : Finset (Fin N) := (Finset.univ.image ι)ᶜ
  have hR : R.card = N - k := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ ι.injective, Finset.card_fin,
      Fintype.card_fin]
  have e1 : {g : Equiv.Perm (Fin N) // ∀ a : Fin k, g (ι a) = ι a} ≃
      {g : Equiv.Perm (Fin N) // ∀ x : Fin N, x ∉ R → g x = x} :=
    { toFun := fun g ↦ ⟨g.1, fun x hx ↦ by
        have hx' : x ∈ Finset.univ.image ι := by simpa [R] using hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
        exact g.2 a⟩
      invFun := fun g ↦ ⟨g.1, fun a ↦
        g.2 (ι a) (by simp [R, Finset.mem_image_of_mem _ (Finset.mem_univ a)])⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (e1.trans (permFixOutsideEquiv R).symm), Fintype.card_perm]
  have hsub : Fintype.card {x : Fin N // x ∈ R} = R.card := Fintype.card_coe R
  rw [hsub, hR]

private noncomputable def permRestrictComplEquiv {k N : ℕ} (ι : Fin k ↪ Fin N)
    (u : Fin k → Fin N) (hu : Function.Injective u) :
    {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a} ≃
      {g : Equiv.Perm (Fin N) // ∀ a : Fin k, g (ι a) = ι a} :=
  let σ₀ := (Equiv.Perm.exists_extending_pair ι u ι.injective hu).choose
  have hσ₀ : ∀ a : Fin k, σ₀ (ι a) = u a :=
    (Equiv.Perm.exists_extending_pair ι u ι.injective hu).choose_spec
  { toFun := fun σ ↦ ⟨σ₀⁻¹ * σ.1, fun a ↦ by
      rw [Equiv.Perm.mul_apply, σ.2 a, ← hσ₀ a, Equiv.Perm.inv_def, σ₀.symm_apply_apply]⟩
    invFun := fun g ↦ ⟨σ₀ * g.1, fun a ↦ by
      rw [Equiv.Perm.mul_apply, g.2 a, hσ₀ a]⟩
    left_inv := fun σ ↦ Subtype.ext (by ext x; simp)
    right_inv := fun g ↦ Subtype.ext (by ext x; simp) }

/-- Number of permutations of `Fin N` extending a given injective map `u` on the image of `ι`. -/
theorem card_perm_extending_emb {k N : ℕ} (ι : Fin k ↪ Fin N)
    (u : Fin k → Fin N) (hu : Function.Injective u) :
    Fintype.card {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a} = (N - k).factorial := by
  rw [Fintype.card_congr (permRestrictComplEquiv ι u hu), card_perm_fix_on_emb ι]

private lemma prod_compl_factor_eq_submatrix_perm {k N : ℕ} (ι : Fin k ↪ Fin N)
    (G : Fin N → ℂ) (F : Fin k → Fin N → Fin N → ℂ) (ρ : Equiv.Perm (Fin k))
    (u : Fin k → Fin N) :
    (∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
      ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) *
        ((Equiv.Perm.sign (σ.1 *
          ((ρ.extendDomain (Function.Embedding.toEquivRange ι)))) : ℤ) : ℂ) *
        (∏ a : Fin k, F a (σ.1 (ι a)) (σ.1 (ι (ρ a)))) *
          ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j)) =
    ((Equiv.Perm.sign ρ : ℤ) : ℂ) * (∏ a : Fin k, F a (u a) (u (ρ a))) *
      ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
        ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j) := by
  have hsign : ∀ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) =
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) := fun σ ↦ by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain, Units.val_mul, Int.cast_mul,
      ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_mul]
  calc
    (∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
        ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) *
          ((Equiv.Perm.sign (σ.1 * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
          (∏ a : Fin k, F a (σ.1 (ι a)) (σ.1 (ι (ρ a)))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j))
      = ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * (∏ a : Fin k, F a (u a) (u (ρ a))) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hsign σ.1]
        congr 2
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [σ.2 a, σ.2 (ρ a)]
    _ = ((Equiv.Perm.sign ρ : ℤ) : ℂ) * (∏ a : Fin k, F a (u a) (u (ρ a))) *
          ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j) := by
        rw [← Finset.mul_sum]

private lemma prod_compl_of_σ_eq {k N : ℕ} (ι : Fin k ↪ Fin N)
    (G : Fin N → ℂ) (u : Fin k → Fin N) (hu : Function.Injective u) :
    (∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
      ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j)) =
    (((N - k).factorial : ℕ) : ℂ) * ∏ j ∈ (Finset.univ.image u)ᶜ, G j := by
  have hterm : ∀ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
      (∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j)) = ∏ j ∈ (Finset.univ.image u)ᶜ, G j := by
    intro σ
    refine Finset.prod_bij (fun j _ ↦ σ.1 j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.1.injective h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj ⊢
      intro a ha
      rw [← σ.2 a] at ha
      exact hj a (σ.1.injective ha)
    · refine ⟨σ.1.symm y, ?_, σ.1.apply_symm_apply y⟩
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy ⊢
      intro a ha
      apply hy a
      rw [← σ.2 a, ha, σ.1.apply_symm_apply y]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_perm_extending_emb ι u hu, nsmul_eq_mul]

/-- Combinatorial Andréief–Cauchy–Binet identity over pairs of permutations with a diagonal
weight matrix `G` on the complement of `ι`. -/
theorem sum_perm_factor_emb_ortho {k N : ℕ} (ι : Fin k ↪ Fin N)
    (G : Fin N → Fin N → ℂ) (hG : ∀ j₁ j₂ : Fin N, G j₁ j₂ = if j₁ = j₂ then G j₁ j₁ else 0)
    (A B : Fin k → Fin N → ℂ) (J : Finset (Fin N)) :
    (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (∏ a : Fin k,
          (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
          ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j)) =
    (((N - k).factorial : ℕ) : ℂ) *
      ∑ S : SubsetOfCard N k,
        (∏ j ∈ Finset.univ \ S.1, G j j) *
          (Matrix.of fun a b : Fin k ↦ ∑ j ∈ S.1 ∩ J, A a j * B b j).det := by
  classical
  have hprod_compl : ∀ σ τ : Equiv.Perm (Fin N),
      (∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j)) =
        if ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j then
          ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j)
        else 0 := by
    intro σ τ
    by_cases h : ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [h j hj, hG (τ j) (τ j), ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      push Not at h
      obtain ⟨j₀, hj₀, hne⟩ := h
      refine Finset.prod_eq_zero hj₀ ?_
      rw [hG, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
  have hcond_equiv : ∀ σ τ : Equiv.Perm (Fin N),
      (∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j) ↔
        ∃ ρ : Equiv.Perm (Fin k),
          τ = σ * ρ.extendDomain (Function.Embedding.toEquivRange ι) := by
    intro σ τ
    constructor
    · intro h
      have hset : ∀ x ∈ Set.range ι, σ⁻¹ (τ x) ∈ Set.range ι := by
        rintro x ⟨a, rfl⟩
        by_contra hnot
        have hx' : σ⁻¹ (τ (ι a)) ∈ (Finset.univ.image ι)ᶜ := by
          simpa [Finset.mem_compl, Finset.mem_image, Set.mem_range] using hnot
        have heq := h (σ⁻¹ (τ (ι a))) hx'
        have happly : σ (σ⁻¹ (τ (ι a))) = τ (ι a) := σ.apply_symm_apply _
        rw [happly] at heq
        have hinj : σ⁻¹ (τ (ι a)) = ι a := τ.injective heq.symm
        exact hnot ⟨a, hinj.symm⟩
      let ρ' : Equiv.Perm (Set.range ι) :=
        Equiv.Perm.subtypePerm (σ⁻¹ * τ) fun x ↦ by
          constructor
          · intro hfx
            by_contra hx
            have hx' : x ∈ (Finset.univ.image ι)ᶜ := by
              simpa [Finset.mem_compl, Finset.mem_image, Set.mem_range] using hx
            have heq := h x hx'
            have hfix : (σ⁻¹ * τ) x = x := by
              rw [Equiv.Perm.mul_apply, ← heq]
              exact σ.symm_apply_apply x
            rw [hfix] at hfx
            exact hx hfx
          · intro hx; exact hset x hx
      let e := Function.Embedding.toEquivRange ι
      let ρk : Equiv.Perm (Fin k) := (e.trans ρ').trans e.symm
      refine ⟨ρk, ?_⟩
      ext x
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hx
        have him : (ρk.extendDomain e) (ι a) = (σ⁻¹ * τ) (ι a) := by
          have h1 := Equiv.Perm.extendDomain_apply_image ρk e a
          change (ρk.extendDomain e) (e a).1 = _
          rw [h1]
          change ((e (e.symm (ρ' (e a)))) : Fin N) = _
          rw [e.apply_symm_apply]
          rfl
        rw [Equiv.Perm.mul_apply, him, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.apply_symm_apply]
      · have hx' : x ∈ (Finset.univ.image ι)ᶜ := by
          simpa [Finset.mem_compl, Finset.mem_image, Set.mem_range] using hx
        rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ e hx, h x hx']
    · rintro ⟨ρ, rfl⟩ j hj
      have hj' : j ∉ Set.range ι := by
        simpa [Finset.mem_compl, Finset.mem_image, Set.mem_range] using hj
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype ρ _ hj']
  have hinj_ext : ∀ σ : Equiv.Perm (Fin N),
      Function.Injective (fun ρ : Equiv.Perm (Fin k) ↦
        σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) := by
    intro σ ρ₁ ρ₂ h
    have h1 := mul_left_cancel h
    ext a
    have h2 : (ρ₁.extendDomain (Function.Embedding.toEquivRange ι)) (ι a) =
        (ρ₂.extendDomain (Function.Embedding.toEquivRange ι)) (ι a) :=
      congrFun (congrArg DFunLike.coe h1) (ι a)
    have ha1 := Equiv.Perm.extendDomain_apply_image ρ₁ (Function.Embedding.toEquivRange ι) a
    have ha2 := Equiv.Perm.extendDomain_apply_image ρ₂ (Function.Embedding.toEquivRange ι) a
    simp only [Function.Embedding.toEquivRange_apply] at ha1 ha2
    have hval : (⟨ι (ρ₁ a), Set.mem_range_self _⟩ : Set.range ι) =
        ⟨ι (ρ₂ a), Set.mem_range_self _⟩ :=
      Subtype.ext (ha1.symm.trans (h2.trans ha2))
    have hinj' : ι (ρ₁ a) = ι (ρ₂ a) := congrArg Subtype.val hval
    exact congrArg Fin.val (ι.injective hinj')
  have hinner_σ :
      (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j)) =
      ∑ σ : Equiv.Perm (Fin N), ∑ ρ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (σ (ι (ρ a))) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrew : ∀ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (τ j) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
            if ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j then
              ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) else 0 :=
      fun τ ↦ by rw [hprod_compl]
    simp_rw [hrew]
    have hsum_ite :
        (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
              (if ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j then
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) else 0)) =
        ∑ τ ∈ Finset.univ.image (fun ρ : Equiv.Perm (Fin k) ↦
            σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) := by
      have hset :
          Finset.univ.filter (fun τ : Equiv.Perm (Fin N) ↦
              ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j) =
            Finset.univ.image (fun ρ : Equiv.Perm (Fin k) ↦
              σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        rw [hcond_equiv]
        exact ⟨fun ⟨ρ, hρ⟩ ↦ ⟨ρ, hρ.symm⟩, fun ⟨ρ, hρ⟩ ↦ ⟨ρ, hρ.symm⟩⟩
      rw [show (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
              if ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j then
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) else 0) =
          ∑ τ : Equiv.Perm (Fin N),
            if ∀ j ∈ (Finset.univ.image ι)ᶜ, σ j = τ j then
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
                (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (τ (ι a)) else 0)) *
                  ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j) else 0 from
          Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> ring]
      rw [← Finset.sum_filter, hset]
    rw [hsum_ite, Finset.sum_image (fun _ _ _ _ h ↦ hinj_ext σ h)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have him : (ρ.extendDomain (Function.Embedding.toEquivRange ι)) (ι a) = ι (ρ a) :=
      Equiv.Perm.extendDomain_apply_image ρ (Function.Embedding.toEquivRange ι) a
    rw [Equiv.Perm.mul_apply, him]
  rw [hinner_σ, Finset.sum_comm]
  have hρ_sum : ∀ ρ : Equiv.Perm (Fin k),
      (∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (σ (ι (ρ a))) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j)) =
      (((N - k).factorial : ℕ) : ℂ) *
        ∑ u : Fin k ↪ Fin N, ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          (∏ a : Fin k, (if u a ∈ J then A a (u a) * B a (u (ρ a)) else 0)) *
            ∏ j ∈ (Finset.univ.image u)ᶜ, G j j := by
    intro ρ
    have hfib :
        (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
            (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (σ (ι (ρ a))) else 0)) *
              ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j)) =
        ∑ u : Fin k ↪ Fin N,
          ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ a : Fin k, σ (ι a) = u a},
            ((Equiv.Perm.sign σ.1 : ℤ) : ℂ) *
              ((Equiv.Perm.sign (σ.1 *
                ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
              (∏ a : Fin k, (if σ.1 (ι a) ∈ J then A a (σ.1 (ι a)) * B a (σ.1 (ι (ρ a))) else 0)) *
                ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ.1 j) (σ.1 j) := by
      have hpart := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin N)))
        (fun σ : Equiv.Perm (Fin N) ↦ (⟨fun a ↦ σ (ι a), fun a b h ↦
          ι.injective (σ.injective h)⟩ : Fin k ↪ Fin N))
        (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (σ (ι (ρ a))) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j))
      rw [← hpart]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hflt :
          (Finset.univ.filter fun i : Equiv.Perm (Fin N) ↦
            (⟨fun a ↦ i (ι a), fun a b h ↦ ι.injective (i.injective h)⟩ : Fin k ↪ Fin N) = u) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin k, σ (ι a) = u a) := by
        ext σ; simp [Finset.mem_filter, DFunLike.ext_iff]; rfl
      rw [hflt]
      exact Finset.sum_subtype
        (p := fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin k, σ (ι a) = u a)
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ ∀ a : Fin k, σ (ι a) = u a)
        (fun σ ↦ by simp [Finset.mem_filter])
        (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((Equiv.Perm.sign (σ * ρ.extendDomain (Function.Embedding.toEquivRange ι)) : ℤ) : ℂ) *
          (∏ a : Fin k, (if σ (ι a) ∈ J then A a (σ (ι a)) * B a (σ (ι (ρ a))) else 0)) *
            ∏ j ∈ (Finset.univ.image ι)ᶜ, G (σ j) (σ j))
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod_compl := prod_compl_factor_eq_submatrix_perm ι (fun j ↦ G j j)
      (fun a x y ↦ if x ∈ J then A a x * B a y else 0) ρ u
    have hcompl := prod_compl_of_σ_eq ι (fun j ↦ G j j) u u.injective
    rw [hprod_compl, hcompl]
    ring
  simp_rw [hρ_sum, ← Finset.mul_sum]
  congr 1
  have hsum_emb :
      (∑ ρ : Equiv.Perm (Fin k), ∑ u : Fin k ↪ Fin N, ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
          (∏ a : Fin k, (if u a ∈ J then A a (u a) * B a (u (ρ a)) else 0)) *
            ∏ j ∈ (Finset.univ.image u)ᶜ, G j j) =
        ∑ S : SubsetOfCard N k,
          (∏ j ∈ Finset.univ \ S.1, G j j) *
            ∑ u : Fin k → Fin N,
              (∏ a : Fin k, if u a ∈ S.1 ∩ J then (1 : ℂ) else 0) *
                rankOneSumColDet A B u := by
    rw [Finset.sum_comm]
    have h1 :
        (∑ u : Fin k ↪ Fin N, ∑ ρ : Equiv.Perm (Fin k), ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            (∏ a : Fin k, (if u a ∈ J then A a (u a) * B a (u (ρ a)) else 0)) *
              ∏ j ∈ (Finset.univ.image u)ᶜ, G j j) =
          ∑ u : Fin k ↪ Fin N, (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) *
            ((∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hJind : ∀ ρ : Equiv.Perm (Fin k),
          (∏ a : Fin k, (if u a ∈ J then A a (u a) * B a (u (ρ a)) else 0)) =
            (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) *
              (∏ a : Fin k, A a (u a) * B a (u (ρ a))) := by
        intro ρ
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        split_ifs <;> ring
      have hterm_ρ : ∀ ρ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
            (∏ a : Fin k, (if u a ∈ J then A a (u a) * B a (u (ρ a)) else 0)) *
            (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) =
          ((∏ j ∈ (Finset.univ.image u)ᶜ, G j j) * (∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0)) *
            (((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ a : Fin k, A a (u a) * B a (u (ρ a))) := by
        intro ρ; rw [hJind ρ]; ring
      simp_rw [hterm_ρ]
      rw [← Finset.mul_sum, sum_perm_rankOneSumColDet, mul_assoc]
    rw [h1]
    have hfib_S :
        (∑ u : Fin k ↪ Fin N, (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) *
            ((∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u)) =
          ∑ S : SubsetOfCard N k, (∏ j ∈ Finset.univ \ S.1, G j j) *
            ∑ u : {u : Fin k ↪ Fin N // Finset.univ.image u = S.1},
              (∏ a : Fin k, if u.1 a ∈ S.1 ∩ J then (1 : ℂ) else 0) *
                rankOneSumColDet A B u.1 := by
      let toSubEmb : (Fin k ↪ Fin N) → SubsetOfCard N k := fun u ↦
        ⟨Finset.univ.image u,
          (Finset.card_image_of_injective _ u.injective).trans (Finset.card_fin k)⟩
      have hpart := Finset.sum_fiberwise_eq_sum_filter
        (Finset.univ : Finset (Fin k ↪ Fin N)) (Finset.univ : Finset (SubsetOfCard N k))
        toSubEmb
        (fun u : Fin k ↪ Fin N ↦ (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) *
          ((∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u))
      have hpart' :
          (∑ u : Fin k ↪ Fin N, (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) *
            ((∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u)) =
          ∑ S : SubsetOfCard N k,
            ∑ u ∈ Finset.univ.filter (fun u : Fin k ↪ Fin N ↦ toSubEmb u = S),
              (∏ j ∈ (Finset.univ.image u)ᶜ, G j j) *
                ((∏ a : Fin k, if u a ∈ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) := by
        rw [hpart]
        exact Finset.sum_congr (Finset.filter_true_of_mem fun _ _ ↦ Finset.mem_univ _).symm
          (fun _ _ ↦ rfl)
      rw [hpart']
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]
      have hfilt_eq :
          (Finset.univ.filter fun u : Fin k ↪ Fin N ↦ toSubEmb u = S) =
          Finset.univ.filter fun u : Fin k ↪ Fin N ↦ Finset.univ.image u = S.1 := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      rw [hfilt_eq, ← Finset.sum_coe_sort]
      let eSub : {u // u ∈ Finset.univ.filter fun u : Fin k ↪ Fin N ↦
          Finset.univ.image u = S.1} ≃
          {u : Fin k ↪ Fin N // Finset.univ.image u = S.1} :=
        Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter]
      exact Fintype.sum_bijective eSub eSub.bijective _
        (fun u : {u : Fin k ↪ Fin N // Finset.univ.image u = S.1} ↦
          (∏ j ∈ Finset.univ \ S.1, G j j) *
            ((∏ a : Fin k, if u.1 a ∈ S.1 ∩ J then (1 : ℂ) else 0) * rankOneSumColDet A B u.1))
        (fun u ↦ by
          have hu : Finset.univ.image u.1 = S.1 := (Finset.mem_filter.mp u.2).2
          have hcompl_eq : (Finset.univ.image u.1)ᶜ = Finset.univ \ S.1 := by
            rw [hu, Finset.compl_eq_univ_sdiff]
          rw [hcompl_eq]
          congr 1; congr 1
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          have hua : u.1 a ∈ S.1 := by simp [← hu]
          change (if u.1 a ∈ J then (1 : ℂ) else 0) = if u.1 a ∈ S.1 ∩ J then 1 else 0
          simp [Finset.mem_inter, hua])
    rw [hfib_S]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    have hinj_sum :
        (∑ u : Fin k → Fin N,
          (∏ a : Fin k, if u a ∈ S.1 ∩ J then (1 : ℂ) else 0) * rankOneSumColDet A B u) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin N ↦
            Function.Injective u ∧ Finset.univ.image u = S.1),
          (∏ a : Fin k, if u a ∈ S.1 ∩ J then (1 : ℂ) else 0) * rankOneSumColDet A B u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu_not ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu_not
      by_cases hinj : Function.Injective u
      · have hne : Finset.univ.image u ≠ S.1 := hu_not hinj
        have hex : ∃ a : Fin k, u a ∉ S.1 := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ.image u ⊆ S.1 := fun x hx ↦ by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
            exact hall a
          have hcard : (Finset.univ.image u).card = S.1.card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, S.2]
          exact hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
        obtain ⟨a₀, ha₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [Finset.mem_inter, ha₀]), zero_mul]
      · rw [rankOneSumColDet_eq_zero_of_not_injective A B hinj, mul_zero]
    rw [hinj_sum]
    let eEmb : {u : Fin k ↪ Fin N // Finset.univ.image u = S.1} ≃
        {u : Fin k → Fin N // Function.Injective u ∧ Finset.univ.image u = S.1} :=
      { toFun := fun u ↦ ⟨u.1, u.1.injective, u.2⟩
        invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, u.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heq_emb :
        (∑ u : {u : Fin k ↪ Fin N // Finset.univ.image u = S.1},
          (∏ a : Fin k, if u.1 a ∈ S.1 ∩ J then (1 : ℂ) else 0) * rankOneSumColDet A B u.1) =
        ∑ u : {u : Fin k → Fin N // Function.Injective u ∧ Finset.univ.image u = S.1},
          (∏ a : Fin k, if u.1 a ∈ S.1 ∩ J then (1 : ℂ) else 0) * rankOneSumColDet A B u.1 :=
      Fintype.sum_bijective eEmb eEmb.bijective _ _ (fun _ ↦ rfl)
    rw [heq_emb]
    exact (Finset.sum_subtype
      (Finset.univ.filter fun u : Fin k → Fin N ↦ Function.Injective u ∧ Finset.univ.image u = S.1)
      (fun u ↦ by simp [Finset.mem_filter])
      (fun u ↦ (∏ a : Fin k, if u a ∈ S.1 ∩ J then (1 : ℂ) else 0) *
        rankOneSumColDet A B u)).symm
  rw [hsum_emb]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have hS_eq := sum_fun_rankOneSumColDet_eq_det (fun _ : Fin N ↦ (1 : ℂ)) A B (S.1 ∩ J)
  simpa using hS_eq

private lemma sum_perm_factor_ortho_full {N : ℕ} (G : Fin N → Fin N → ℂ)
    (hG : ∀ j₁ j₂ : Fin N, G j₁ j₂ = if j₁ = j₂ then G j₁ j₁ else 0) :
    (∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin N, G (σ i) (τ i)) =
    ((N.factorial : ℕ) : ℂ) * ∏ j : Fin N, G j j := by
  classical
  have h := sum_perm_factor_emb_ortho (Fin.castLEEmb (Nat.zero_le N)) G hG
    (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ (1 : ℂ)) ∅
  simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.image_empty, Finset.compl_empty,
    Finset.prod_empty, Finset.inter_empty, Finset.sum_empty, Matrix.det_isEmpty, mul_one] at h
  have hcard : Fintype.card (SubsetOfCard N 0) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨∅, Finset.card_empty⟩, fun S ↦ Subtype.ext (Finset.card_eq_zero.mp S.2)⟩
  have hS : ∀ S : SubsetOfCard N 0, S.1 = ∅ := fun S ↦ Finset.card_eq_zero.mp S.2
  simp_rw [hS, Finset.sdiff_empty] at h
  simpa [Finset.sum_const, hcard] using h

/-- Leibniz permutation-pair expansion of `ginibreDensity N lam`. -/
theorem ginibreDensity_complex_eq_leibniz (N : ℕ) (lam : Fin N → ℂ) :
    (ginibreDensity N lam : ℂ) =
      (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, ginibreBasis N (σ i).1 (lam i) *
              starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i)) := by
  rw [ginibreDensity_eq_inv_factorial_mul_normSq_det, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 1
  rw [← Complex.mul_conj, ← Matrix.det_transpose]
  rw [Matrix.det_apply, map_sum (starRingEnd ℂ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply, Matrix.of_apply,
    map_mul, map_intCast, map_prod]
  rw [mul_assoc, mul_left_comm (∏ i : Fin N, ginibreBasis N (σ i).1 (lam i)), ← mul_assoc,
    ← Finset.prod_mul_distrib]

private lemma integrable_prod_w_ginibreBasis {N : ℕ} (hN : 0 < N)
    (w : Fin N → ℂ → ℂ) (hw_meas : ∀ i, Measurable (w i))
    (hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C) (σ τ : Equiv.Perm (Fin N)) :
    Integrable (fun lam : Fin N → ℂ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin N, w i (lam i) * ginibreBasis N (σ i).1 (lam i) *
          starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i))) := by
  obtain ⟨C, hC⟩ := hw_bound
  refine Integrable.const_mul ?_ _
  have hfac : ∀ i : Fin N,
      Integrable (fun z : ℂ ↦ w i z * ginibreBasis N (σ i).1 z *
        starRingEnd ℂ (ginibreBasis N (τ i).1 z)) := fun i ↦ by
    have h0 := (integrable_ginibreBasis_mul_conj hN (σ i).1 (τ i).1).bdd_mul
      (hw_meas i).aestronglyMeasurable (Filter.Eventually.of_forall (hC i))
    exact h0.congr (Filter.Eventually.of_forall fun z ↦ by dsimp; ring)
  exact (MeasureTheory.Integrable.fintype_prod hfac).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma integral_prod_mul_ginibreDensity {N : ℕ} (hN : 0 < N)
    (w : Fin N → ℂ → ℂ) (hw_meas : ∀ i, Measurable (w i))
    (hw_bound : ∃ C : ℝ, ∀ i z, ‖w i z‖ ≤ C) :
    (∫ lam : Fin N → ℂ, (∏ i : Fin N, w i (lam i)) * (ginibreDensity N lam : ℂ)) =
      (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, ∫ z : ℂ, w i z * ginibreBasis N (σ i).1 z *
              starRingEnd ℂ (ginibreBasis N (τ i).1 z) := by
  classical
  have hprod_int := integrable_prod_w_ginibreBasis hN w hw_meas hw_bound
  have hcongr : (fun lam : Fin N → ℂ ↦
      (∏ i : Fin N, w i (lam i)) * (ginibreDensity N lam : ℂ)) =
      fun lam : Fin N → ℂ ↦ (((N.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin N, w i (lam i) * ginibreBasis N (σ i).1 (lam i) *
              starRingEnd ℂ (ginibreBasis N (τ i).1 (lam i)) := by
    ext lam
    rw [ginibreDensity_complex_eq_leibniz, mul_left_comm (∏ i : Fin N, w i (lam i)),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← prod_ginibre_entry_eq]; ring
  rw [hcongr, integral_const_mul,
    integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hprod_int σ τ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun τ _ ↦ hprod_int σ τ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [integral_const_mul, integral_fin_nat_prod_volume_eq_prod
    (fun i (z : ℂ) ↦ w i z * ginibreBasis N (σ i).1 z *
      starRingEnd ℂ (ginibreBasis N (τ i).1 z))]

/-- The Ginibre density integrates to $1$ over $\mathbb{C}^N$ for $N \ge 1$. -/
theorem integral_ginibreDensity_eq_one {N : ℕ} (hN : 0 < N) :
    ∫ lam : Fin N → ℂ, ginibreDensity N lam = 1 := by
  have hval_c : (∫ lam : Fin N → ℂ, (ginibreDensity N lam : ℂ)) = 1 := by
    have h := integral_prod_mul_ginibreDensity hN (fun _ _ ↦ (1 : ℂ)) (fun _ ↦ measurable_const)
      ⟨1, fun _ _ ↦ by simp⟩
    simp only [Finset.prod_const_one, one_mul] at h
    rw [h]
    let G : Fin N → Fin N → ℂ := fun j₁ j₂ ↦ if j₁ = j₂ then 1 else 0
    have hG_eq : ∀ σ τ : Equiv.Perm (Fin N),
        (∏ i : Fin N, ∫ z : ℂ, ginibreBasis N (σ i).1 z *
          starRingEnd ℂ (ginibreBasis N (τ i).1 z)) = ∏ i : Fin N, G (σ i) (τ i) := by
      intro σ τ
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [integral_ginibreBasis_mul_conj hN]
      simp [G, Fin.ext_iff]
    simp_rw [hG_eq]
    rw [sum_perm_factor_ortho_full G (fun j₁ j₂ ↦ by simp [G])]
    simp only [G, ite_eq_left rfl, Finset.prod_const_one, mul_one]
    have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hfac_ne]
  have hint_c : Integrable (fun lam : Fin N → ℂ ↦ (ginibreDensity N lam : ℂ)) :=
    Integrable.of_integral_ne_zero (hval_c ▸ one_ne_zero)
  have hre : (∫ lam : Fin N → ℂ, ginibreDensity N lam) =
      Complex.reCLM (∫ lam : Fin N → ℂ, (ginibreDensity N lam : ℂ)) := by
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  rw [hre, hval_c]
  simp

/-- Integrability of `ginibreDensity N` over $\mathbb{C}^N$ for $N \ge 1$. -/
theorem integrable_ginibreDensity {N : ℕ} (hN : 0 < N) :
    Integrable (ginibreDensity N) :=
  integrable_of_integral_eq_one (integral_ginibreDensity_eq_one hN)

/-- Measurability of `ginibreDensity N`. -/
theorem measurable_ginibreDensity (N : ℕ) : Measurable (ginibreDensity N) := by
  have h_eq : ginibreDensity N = fun lam ↦ ((N.factorial : ℝ)⁻¹) *
      Complex.normSq (Matrix.of fun i j : Fin N ↦ ginibreBasis N j.1 (lam i)).det :=
    funext (ginibreDensity_eq_inv_factorial_mul_normSq_det N)
  rw [h_eq]
  refine Measurable.const_mul (Complex.continuous_normSq.measurable.comp ?_) _
  have hdet : (fun lam : Fin N → ℂ ↦
      (Matrix.of fun i j : Fin N ↦ ginibreBasis N j.1 (lam i)).det) =
      fun lam ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ) •
        ∏ i : Fin N, ginibreBasis N i.1 (lam (σ i)) := by
    ext lam
    rw [Matrix.det_apply]
    rfl
  rw [hdet]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hbasis : Measurable fun z : ℂ ↦ ginibreBasis N i.1 z := by
    simp_rw [ginibreBasis_def]; fun_prop
  exact hbasis.comp (measurable_pi_apply (σ i))

/-- The complex Ginibre ensemble $\mathcal{G}_N$ is a probability measure on $\mathbb{C}^N$
for $N \ge 1$. -/
theorem isProbabilityMeasure_ginibreMeasure {N : ℕ} (hN : 0 < N) :
    MeasureTheory.IsProbabilityMeasure (ginibreMeasure N) := by
  refine ⟨?_⟩
  rw [ginibreMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint := integrable_ginibreDensity hN
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (ginibreDensity_nonneg N)),
    integral_ginibreDensity_eq_one hN, ENNReal.ofReal_one]

/-- Integration against `ginibreMeasure N` equals integration weighted by `ginibreDensity N`. -/
theorem integral_ginibreMeasure_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin N → ℂ) → E) :
    (∫ lam : Fin N → ℂ, f lam ∂(ginibreMeasure N)) =
      ∫ lam : Fin N → ℂ, ginibreDensity N lam • f lam := by
  rw [ginibreMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_ginibreDensity N).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ginibreDensity_nonneg N lam)]

/-- Set integration against `ginibreMeasure N` equals set integration weighted by
`ginibreDensity N`. -/
theorem setIntegral_ginibreMeasure_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set (Fin N → ℂ)} (hs : MeasurableSet s) (f : (Fin N → ℂ) → E) :
    (∫ lam in s, f lam ∂(ginibreMeasure N)) =
      ∫ lam in s, ginibreDensity N lam • f lam := by
  rw [ginibreMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_ginibreDensity N).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hs]
  refine setIntegral_congr_fun hs fun lam _ ↦ ?_
  rw [ENNReal.toReal_ofReal (ginibreDensity_nonneg N lam)]

/-- Integrability of bounded measurable `k`-tuple observables against `ginibreDensity N`. -/
theorem integrable_embed_mul_ginibreDensity {N k : ℕ} (hN : 0 < N)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (∀ ι : Fin k ↪ Fin N,
      Integrable (fun lam : Fin N → ℂ ↦ f (lam ∘ ι) * (ginibreDensity N lam : ℂ))) ∧
    Integrable (fun lam : Fin N → ℂ ↦
      (∑ ι : Fin k ↪ Fin N, f (lam ∘ ι)) * (ginibreDensity N lam : ℂ)) := by
  obtain ⟨C, hC⟩ := hf_bound
  have h1 : ∀ ι : Fin k ↪ Fin N,
      Integrable (fun lam : Fin N → ℂ ↦ f (lam ∘ ι) * (ginibreDensity N lam : ℂ)) := by
    intro ι
    have hint_c : Integrable (fun lam : Fin N → ℂ ↦ (ginibreDensity N lam : ℂ)) :=
      (integrable_ginibreDensity hN).ofReal
    have hm : Measurable (fun lam : Fin N → ℂ ↦ f (lam ∘ ι)) :=
      hf_meas.comp (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (ι a))
    exact hint_c.bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall fun lam ↦ hC _)
  refine ⟨h1, ?_⟩
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ fun ι _ ↦ h1 ι


end

end Papers.arxiv_2511_12654
