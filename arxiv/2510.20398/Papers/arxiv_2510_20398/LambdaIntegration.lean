module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_20398.ParallelTransverse

import PaperLib.Probability.StatisticalMechanics.HyperbolicSigma.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Auxiliary-Field `λ` Integration (Parallel–Transverse Splitting & Gaussian Evaluation)

Parallel–transverse splitting of `λ`, trace cancellation, diagonal telescoping, 1D and
`p * (N - p)`-D Gaussian evaluations, prefactor unification, and `stdFrame3` / `stdFrame3In4`
witnesses (`arXiv:2510.20398v1`, `§5.2`, `§6.1`, `§8.3`; `main.tex:642–771, 1015, 1022, 1514–1572`).
Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_20398
open Matrix
open scoped InnerProductSpace Kronecker

/-! ### 1. Parallel–Transverse Quadratic Splitting and Trace Cancellation -/

/-- Quadratic `λ`-action form after Gaussian `T`-integration (`eq:lambda-par-action`, L646–647). -/
def lamActionQuad {N p : ℕ} (hp : 1 ≤ p) (α : ℝ) (v lam : Fin p → EuclideanSpace ℝ (Fin N)) :
    ℝ := (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
  ((∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
      ⟪lam (f ⟨0, hp⟩), lam (f' ⟨0, hp⟩)⟫_ℝ *
      ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k)) +
    ∑ k₁ ∈ Finset.univ.erase ⟨0, hp⟩, ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
      leviCivita f * leviCivita f' * ⟪lam (f ⟨0, hp⟩), v (f' ⟨0, hp⟩)⟫_ℝ *
      ⟪v (f k₁), lam (f' k₁)⟫_ℝ *
      ∏ k ∈ (Finset.univ.erase ⟨0, hp⟩).erase k₁, gramMatrix v (f k) (f' k))

/-- Unfolding equality for `lamActionQuad`. -/
theorem lamActionQuad_def {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    (v lam : Fin p → EuclideanSpace ℝ (Fin N)) : lamActionQuad hp α v lam =
      (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
        ((∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
            ⟪lam (f ⟨0, hp⟩), lam (f' ⟨0, hp⟩)⟫_ℝ *
            ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k)) +
          ∑ k₁ ∈ Finset.univ.erase ⟨0, hp⟩, ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
            leviCivita f * leviCivita f' * ⟪lam (f ⟨0, hp⟩), v (f' ⟨0, hp⟩)⟫_ℝ *
            ⟪v (f k₁), lam (f' k₁)⟫_ℝ *
            ∏ k ∈ (Finset.univ.erase ⟨0, hp⟩).erase k₁, gramMatrix v (f k) (f' k)) := by rfl

/-- Parallel quadratic `λ`-action form in matrix coordinates `Λ` (`eq:lambda-par-action`, L653). -/
def lamParQuad {N p : ℕ} (hp : 1 ≤ p) (α : ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Λ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
    ((∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
        (Λ * gramMatrix v * Λᵀ) (f ⟨0, hp⟩) (f' ⟨0, hp⟩) *
        ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k)) +
      ∑ k₁ ∈ Finset.univ.erase ⟨0, hp⟩, ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
        leviCivita f * leviCivita f' * (Λ * gramMatrix v) (f ⟨0, hp⟩) (f' ⟨0, hp⟩) *
        (gramMatrix v * Λᵀ) (f k₁) (f' k₁) *
        ∏ k ∈ (Finset.univ.erase ⟨0, hp⟩).erase k₁, gramMatrix v (f k) (f' k))

/-- Unfolding equality for `lamParQuad`. -/
theorem lamParQuad_def {N p : ℕ} (hp : 1 ≤ p) (α : ℝ) (v : Fin p → EuclideanSpace ℝ (Fin N))
    (Λ : Matrix (Fin p) (Fin p) ℝ) : lamParQuad hp α v Λ =
      (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
        ((∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
            (Λ * gramMatrix v * Λᵀ) (f ⟨0, hp⟩) (f' ⟨0, hp⟩) *
            ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k)) +
          ∑ k₁ ∈ Finset.univ.erase ⟨0, hp⟩, ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
            leviCivita f * leviCivita f' * (Λ * gramMatrix v) (f ⟨0, hp⟩) (f' ⟨0, hp⟩) *
            (gramMatrix v * Λᵀ) (f k₁) (f' k₁) *
            ∏ k ∈ (Finset.univ.erase ⟨0, hp⟩).erase k₁, gramMatrix v (f k) (f' k)) := by rfl

/-- Transverse quadratic `λ`-action form (`eq:lambda-trans-action`, `main.tex:655`). -/
def lamPerpQuad {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    (v lamPerp : Fin p → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
    ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
      ⟪lamPerp (f ⟨0, hp⟩), lamPerp (f' ⟨0, hp⟩)⟫_ℝ *
      ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k)

/-- Unfolding equality for `lamPerpQuad`. -/
theorem lamPerpQuad_def {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    (v lamPerp : Fin p → EuclideanSpace ℝ (Fin N)) : lamPerpQuad hp α v lamPerp =
      (4 * α * (p.factorial : ℝ) * ((p - 1).factorial : ℝ))⁻¹ *
        ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
          ⟪lamPerp (f ⟨0, hp⟩), lamPerp (f' ⟨0, hp⟩)⟫_ℝ *
          ∏ k ∈ Finset.univ.erase ⟨0, hp⟩, gramMatrix v (f k) (f' k) := by rfl

/-- Parallel–transverse splitting `lamActionQuad = lamParQuad + lamPerpQuad` when
`lam i = parExpand v Λ i + lamPerp i` and `∀ i j, ⟪v j, lamPerp i⟫_ℝ = 0`. -/
theorem lamActionQuad_split {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    (v lamPerp : Fin p → EuclideanSpace ℝ (Fin N)) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (horth : ∀ i j : Fin p, ⟪v j, lamPerp i⟫_ℝ = 0) :
    lamActionQuad hp α v (fun i ↦ parExpand v Λ i + lamPerp i) =
      lamParQuad hp α v Λ + lamPerpQuad hp α v lamPerp := by
  have hpo (i j) : ⟪parExpand v Λ i, lamPerp j⟫_ℝ = 0 := by
    rw [parExpand_apply, sum_inner]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_left, horth j k, mul_zero]
  have hpp (i i') : ⟪parExpand v Λ i, parExpand v Λ i'⟫_ℝ = (Λ * gramMatrix v * Λᵀ) i i' := by
    simp only [parExpand_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Matrix.mul_apply, Matrix.transpose_apply, gramMatrix_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 (i i') : ⟪parExpand v Λ i + lamPerp i, parExpand v Λ i' + lamPerp i'⟫_ℝ =
      (Λ * gramMatrix v * Λᵀ) i i' + ⟪lamPerp i, lamPerp i'⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hpp, hpo i i',
      (real_inner_comm _ _).trans (hpo i' i), add_zero, zero_add]
  have h2 (i i') : ⟪parExpand v Λ i + lamPerp i, v i'⟫_ℝ = (Λ * gramMatrix v) i i' := by
    simp [inner_add_left, (real_inner_comm _ _).trans (horth i i'), parExpand_apply, sum_inner,
      real_inner_smul_left, Matrix.mul_apply, gramMatrix_apply]
  have h3 (i i') : ⟪v i, parExpand v Λ i' + lamPerp i'⟫_ℝ = (gramMatrix v * Λᵀ) i i' := by
    simp only [inner_add_right, horth i' i, add_zero, parExpand_apply, inner_sum,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, gramMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [lamActionQuad_def, lamParQuad_def, lamPerpQuad_def, ← mul_add]; congr 1
  simp_rw [h1, h2, h3, mul_add, add_mul, Finset.sum_add_distrib]; ring

private lemma leviCivita_comp_perm {p : ℕ} (f : Fin p → Fin p) (τ : Equiv.Perm (Fin p)) :
    leviCivita (f ∘ τ) = (Equiv.Perm.sign τ : ℝ) * leviCivita f := by
  by_cases hf : Function.Injective f
  · let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    rw [show f ∘ τ = ⇑(σ * τ) from rfl, show f = ⇑σ from rfl, leviCivita_perm, leviCivita_perm,
      map_mul, Units.val_mul, Int.cast_mul]; ring
  · rw [leviCivita_of_not_injective hf, leviCivita_of_not_injective fun h ↦ hf fun x y hxy ↦
      τ.symm.injective (h (by simpa using hxy)), mul_zero]
private lemma sum_injective_eq_sum_perm {p : ℕ} (F : (Fin p → Fin p) → ℝ) :
    (∑ f : Fin p → Fin p, if Function.Injective f then F f else 0) =
      ∑ σ : Equiv.Perm (Fin p), F σ := by
  rw [← Finset.sum_filter]; exact (Finset.sum_bij (fun (σ : Equiv.Perm (Fin p)) _ ↦ (σ : Fin p →
    Fin p)) (fun σ _ ↦ by simp [σ.injective]) (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    (fun f hf ↦ ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp
      (Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm
private lemma card_perm_apply_eq {p : ℕ} (hp : 1 ≤ p) (k₀ a₀ : Fin p) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ k₀ = a₀).card = (p - 1).factorial := by
  let F (j : Fin p) := Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ σ k₀ = j
  have hfib (j) : (F j).card = (F a₀).card := Finset.card_bij (fun σ _ ↦ Equiv.swap a₀ j * σ)
    (fun _ _ ↦ by simp_all [F]) (fun _ _ _ _ h ↦ mul_left_cancel h)
    fun σ _ ↦ ⟨Equiv.swap a₀ j * σ, by simp_all [F], by simp⟩
  have hsum : ∑ j : Fin p, (F j).card = p.factorial := by
    simpa [F, Fintype.card_perm, Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ) (t := (Finset.univ : Finset (Fin p)))
      (f := fun σ : Equiv.Perm (Fin p) ↦ σ k₀) fun _ _ ↦ Finset.mem_univ _).symm
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact Nat.eq_of_mul_eq_mul_left hp (hsum.trans (Nat.mul_factorial_pred (by omega)).symm)
private lemma card_perm_apply_two_eq {p : ℕ} (hp : 2 ≤ p) {i₀ i₁ : Fin p} (hi : i₀ ≠ i₁)
    {ab : Fin p × Fin p} (hab : ab.1 ≠ ab.2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = ab).card =
      (p - 2).factorial := by
  let S (q : Fin p × Fin p) := Finset.univ.filter fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁) = q
  have hfib (q : Fin p × Fin p) (hq : q.1 ≠ q.2) : (S q).card = (S ab).card := by
    let τ := Equiv.swap (Equiv.swap ab.1 q.1 ab.2) q.2 * Equiv.swap ab.1 q.1
    have hτ1 : τ ab.1 = q.1 := by
      have hne : Equiv.swap ab.1 q.1 ab.2 ≠ q.1 := fun h ↦ hab.symm
        ((Equiv.swap ab.1 q.1).injective (h.trans (Equiv.swap_apply_left ab.1 q.1).symm))
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne.symm hq]
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ ↦ mul_left_cancel)
      fun σ hσ ↦ ⟨τ * σ, ?_, by simp⟩ <;>
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hσ ⊢
    · exact ⟨by simp [hσ.1, τ.symm_apply_eq.mpr hτ1.symm],
        by simp [hσ.2, τ.symm_apply_eq.mpr (by simp [τ] : τ ab.2 = q.2).symm]⟩
    · exact ⟨by simp [hσ.1, hτ1], by simp [hσ.2, (by simp [τ] : τ ab.2 = q.2)]⟩
  have hsum : ∑ q ∈ (Finset.univ : Finset (Fin p)).offDiag, (S q).card = p.factorial := by
    simpa [S, Fintype.card_perm, Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ) (t := (Finset.univ : Finset (Fin p)).offDiag)
      (f := fun σ : Equiv.Perm (Fin p) ↦ (σ i₀, σ i₁)) fun σ _ ↦
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hi⟩).symm
  rw [Finset.sum_congr rfl (fun q hq ↦ hfib q (Finset.mem_offDiag.mp hq).2.2), Finset.sum_const,
    smul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hsum.trans <| by
    rw [← Nat.sub_sub p 1 1, mul_assoc, Nat.mul_factorial_pred (by omega),
      Nat.mul_factorial_pred (by omega)])
private lemma leviCivita_mul_self_of_inj {p : ℕ} {f : Fin p → Fin p} (hf : Function.Injective f) :
    leviCivita f * leviCivita f = 1 := by
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf); rw [show f = ⇑σ from rfl,
    leviCivita_perm]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
private lemma leviCivita_mul_update {p : ℕ} (f : Fin p → Fin p) (k₀ i₀ : Fin p) :
    leviCivita f * leviCivita (Function.update f k₀ i₀) =
      if Function.Injective f ∧ i₀ = f k₀ then 1 else 0 := by
  by_cases hf : Function.Injective f
  · by_cases hi : i₀ = f k₀
    · subst hi; rw [Function.update_eq_self, leviCivita_mul_self_of_inj hf]; simp [hf]
    · have hnot : ¬Function.Injective (Function.update f k₀ i₀) := fun hinj ↦ by
        obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.mp hf).2 i₀
        have hk0 : k ≠ k₀ := fun h ↦ hi (h ▸ hk).symm
        exact hk0 (hinj (by rw [Function.update_of_ne hk0, hk, Function.update_self]))
      rw [leviCivita_of_not_injective hnot, mul_zero]; simp [hi]
  · rw [leviCivita_of_not_injective hf, zero_mul]; simp [hf]
private lemma leviCivita_mul_update_two {p : ℕ} (f : Fin p → Fin p) {k₀ k₁ : Fin p}
    (hk : k₀ ≠ k₁) (i₀ i₁ : Fin p) :
    leviCivita f * leviCivita (Function.update (Function.update f k₀ i₀) k₁ i₁) =
      if Function.Injective f then (if i₀ = f k₀ ∧ i₁ = f k₁ then 1 else 0) -
        (if i₀ = f k₁ ∧ i₁ = f k₀ then 1 else 0) else 0 := by
  by_cases hf : Function.Injective f
  · simp only [hf, ↓reduceIte]; by_cases h1 : i₀ = f k₀ ∧ i₁ = f k₁
    · rcases h1 with ⟨rfl, rfl⟩; rw [Function.update_eq_self, Function.update_eq_self,
        leviCivita_mul_self_of_inj hf]; simp [hf.eq_iff, hk]
    · by_cases h2 : i₀ = f k₁ ∧ i₁ = f k₀
      · rcases h2 with ⟨rfl, rfl⟩
        have hc : Function.update (Function.update f k₀ (f k₁)) k₁ (f k₀) =
            f ∘ Equiv.swap k₀ k₁ := by
          ext k; by_cases hk1 : k = k₁; · subst hk1; simp
          · by_cases hk0 : k = k₀; · subst hk0; simp [hk1]
            · simp [hk1, hk0, Equiv.swap_apply_of_ne_of_ne]
        rw [hc, leviCivita_comp_perm, Equiv.Perm.sign_swap hk, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg, leviCivita_mul_self_of_inj hf]
        simp [hf.eq_iff, hk.symm]
      · have hnot : ¬Function.Injective (Function.update (Function.update f k₀ i₀) k₁ i₁) := by
          intro hg; let g := Function.update (Function.update f k₀ i₀) k₁ i₁
          have hg0 : g k₀ = i₀ := by dsimp [g]; rw [Function.update_of_ne hk, Function.update_self]
          have hg1 : g k₁ = i₁ := Function.update_self ..
          have hi01 : i₀ ≠ i₁ := fun h ↦ hk (hg (hg0.trans (h.trans hg1.symm)))
          obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf).2 i₀
          obtain ⟨b, hb⟩ := (Finite.injective_iff_bijective.mp hf).2 i₁
          have ha_m : a = k₀ ∨ a = k₁ := by by_contra! hne; exact hne.1 (hg
            ((by simp [g, hne.1, hne.2] : g a = f a).trans (ha.trans hg0.symm)))
          have hb_m : b = k₀ ∨ b = k₁ := by by_contra! hne; exact hne.2 (hg
            ((by simp [g, hne.1, hne.2] : g b = f b).trans (hb.trans hg1.symm)))
          rcases ha_m with rfl | rfl <;> rcases hb_m with rfl | rfl <;> first
            | exact hi01 (ha.symm.trans hb) | exact h1 ⟨ha.symm, hb.symm⟩
            | exact h2 ⟨ha.symm, hb.symm⟩
        rw [leviCivita_of_not_injective hnot, mul_zero]; simp [h1, h2]
  · rw [leviCivita_of_not_injective hf, zero_mul]; simp [hf]
private lemma sum_split_one {p : ℕ} (k₀ : Fin p) (c : Fin p → ℝ) (H : (Fin p → Fin p) → ℝ) :
    (∑ f' : Fin p → Fin p, c (f' k₀) * H f') =
      ∑ j₀ : Fin p, c j₀ * ∑ f' : Fin p → Fin p, if f' k₀ = j₀ then H f' else 0 := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f' _ ↦ Eq.symm ?_
  rw [Finset.sum_eq_single (f' k₀) (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
private lemma sum_split_two {p : ℕ} (k₀ k₁ : Fin p) (c : Fin p → Fin p → ℝ)
    (H : (Fin p → Fin p) → ℝ) : (∑ f' : Fin p → Fin p, c (f' k₀) (f' k₁) * H f') =
      ∑ j₀ : Fin p, ∑ j₁ : Fin p, c j₀ j₁ *
        ∑ f' : Fin p → Fin p, if f' k₀ = j₀ ∧ f' k₁ = j₁ then H f' else 0 := by
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f' _ ↦ Eq.symm ?_
  rw [Finset.sum_eq_single (f' k₀) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (by simp), Finset.sum_eq_single (f' k₁) (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
private lemma sum_offDiag_eq_sum_sum {p : ℕ} (F : Fin p → Fin p → ℝ) (h0 : ∀ a, F a a = 0) :
    (∑ ab ∈ (Finset.univ : Finset (Fin p)).offDiag, F ab.1 ab.2) = ∑ a₀, ∑ a₁, F a₀ a₁ := by
  rw [show (Finset.univ : Finset (Fin p)).offDiag = Finset.univ.filter
      (fun q : Fin p × Fin p ↦ q.1 ≠ q.2) from by ext ⟨a, b⟩; simp [Finset.mem_offDiag],
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  by_cases h : a₀ = a₁; · subst h; simp [h0]
  · simp [h]
private lemma sum_mul_leviCivita_mul_update {p : ℕ} {f : Fin p → Fin p}
    (hf : Function.Injective f) (k₀ : Fin p) (u : Fin p → ℝ) :
    (∑ i₀ : Fin p, u i₀ * (leviCivita f * leviCivita (Function.update f k₀ i₀))) = u (f k₀) := by
  rw [Finset.sum_eq_single (f k₀) (fun _ _ hi ↦ by rw [leviCivita_mul_update]; simp [hi])
    (by simp), Function.update_eq_self, leviCivita_mul_self_of_inj hf, mul_one]
private lemma sum_mul_leviCivita_mul_update_two {p : ℕ} {f : Fin p → Fin p}
    (hf : Function.Injective f) {k₀ k₁ : Fin p} (hk : k₀ ≠ k₁) (u v : Fin p → ℝ) :
    (∑ i₀ : Fin p, ∑ i₁ : Fin p, u i₀ * v i₁ *
        (leviCivita f * leviCivita (Function.update (Function.update f k₀ i₀) k₁ i₁))) =
      u (f k₀) * v (f k₁) - u (f k₁) * v (f k₀) := by
  have hite (i₀ i₁) : u i₀ * v i₁ * (leviCivita f * leviCivita (Function.update
      (Function.update f k₀ i₀) k₁ i₁)) = (if i₀ = f k₀ ∧ i₁ = f k₁ then u i₀ * v i₁ else 0) -
        (if i₀ = f k₁ ∧ i₁ = f k₀ then u i₀ * v i₁ else 0) := by
    rw [leviCivita_mul_update_two _ hk]; simp [hf, mul_sub]
  simp_rw [hite, Finset.sum_sub_distrib]
  congr 1 <;> [rw [Finset.sum_eq_single (f k₀) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    by simp [h]) (by simp), Finset.sum_eq_single (f k₁) (fun _ _ h ↦ by simp [h]) (by simp)];
    rw [Finset.sum_eq_single (f k₁) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
      (by simp), Finset.sum_eq_single (f k₀) (fun _ _ h ↦ by simp [h]) (by simp)]] <;> simp
private lemma leviCivita_contract_one_fun {p : ℕ} (hp : 1 ≤ p) (k₀ : Fin p)
    (g gInv : Fin p → Fin p → ℝ) (gDet : ℝ)
    (hinv : ∀ f j₀, (∑ i₀, gInv j₀ i₀ * leviCivita (Function.update f k₀ i₀) * gDet) =
      ∑ u, if u k₀ = j₀ then leviCivita u * ∏ k ∈ Finset.univ.erase k₀, g (f k) (u k) else 0)
    (A : Fin p → Fin p → ℝ) :
    ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' * A (f k₀) (f' k₀) *
        ∏ k ∈ Finset.univ.erase k₀, g (f k) (f' k) =
      ((p - 1).factorial : ℝ) * gDet * ∑ a₀, ∑ j₀, A a₀ j₀ * gInv j₀ a₀ := by
  have hsingle (f : Fin p → Fin p) : (∑ f', leviCivita f * leviCivita f' * A (f k₀) (f' k₀) *
      ∏ k ∈ Finset.univ.erase k₀, g (f k) (f' k)) =
      if Function.Injective f then gDet * ∑ j₀, A (f k₀) j₀ * gInv j₀ (f k₀) else 0 := by
    by_cases hf : Function.Injective f
    · simp only [hf, ↓reduceIte]
      rw [show (∑ f', leviCivita f * leviCivita f' * A (f k₀) (f' k₀) *
          ∏ k ∈ Finset.univ.erase k₀, g (f k) (f' k)) = ∑ f', (leviCivita f * A (f k₀) (f' k₀)) *
            (leviCivita f' * ∏ k ∈ Finset.univ.erase k₀, g (f k) (f' k)) from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_split_one k₀ (fun j₀ ↦ leviCivita f * A (f k₀) j₀)]
      simp_rw [← hinv f, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
      rw [← sum_mul_leviCivita_mul_update hf k₀ (gInv j₀), Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [leviCivita_of_not_injective hf, hf]
  simp_rw [hsingle]; rw [sum_injective_eq_sum_perm, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := (Finset.univ : Finset (Fin p)))
    (g := fun σ : Equiv.Perm (Fin p) ↦ σ k₀) fun _ _ ↦ Finset.mem_univ _]
  refine (Finset.sum_congr rfl fun a₀ _ ↦ ?_).trans (Finset.mul_sum ..).symm
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, card_perm_apply_eq hp k₀ a₀, nsmul_eq_mul]; ring
private lemma leviCivita_contract_one_eq_trace {p : ℕ} (hp : 1 ≤ p) (k₀ : Fin p)
    {g : Matrix (Fin p) (Fin p) ℝ} (hg : IsUnit g.det) (A : Matrix (Fin p) (Fin p) ℝ) :
    ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
        A (f k₀) (f' k₀) * ∏ k ∈ Finset.univ.erase k₀, g (f k) (f' k) =
      ((p - 1).factorial : ℝ) * g.det * Matrix.trace (A * g⁻¹) := by
  rw [leviCivita_contract_one_fun hp k₀ (fun i j ↦ g i j) (fun i j ↦ g⁻¹ i j) g.det
    (fun f j₀ ↦ inv_mul_leviCivita_mul_det hg f k₀ j₀) (fun i j ↦ A i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
private lemma leviCivita_contract_two_fun {p : ℕ} (hp : 2 ≤ p) {k₀ k₁ : Fin p} (hk01 : k₀ ≠ k₁)
    (g gInv : Fin p → Fin p → ℝ) (gDet : ℝ)
    (hinv : ∀ f j₀ j₁, (∑ i₀, ∑ i₁, gInv j₀ i₀ * gInv j₁ i₁ *
        leviCivita (Function.update (Function.update f k₀ i₀) k₁ i₁) * gDet) =
      ∑ u, if u k₀ = j₀ ∧ u k₁ = j₁ then
        leviCivita u * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (u k) else 0)
    (B C : Fin p → Fin p → ℝ) :
    ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
        B (f k₀) (f' k₀) * C (f k₁) (f' k₁) *
        ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (f' k) =
      ((p - 2).factorial : ℝ) * gDet *
        ((∑ a₀, ∑ j₀, B a₀ j₀ * gInv j₀ a₀) * (∑ a₁, ∑ j₁, C a₁ j₁ * gInv j₁ a₁) -
          ∑ a₀, ∑ a₁, (∑ j₀, B a₀ j₀ * gInv j₀ a₁) * (∑ j₁, C a₁ j₁ * gInv j₁ a₀)) := by
  let K (a₀ a₁ : Fin p) : ℝ := ∑ j₀, ∑ j₁, B a₀ j₀ * C a₁ j₁ *
    (gInv j₀ a₀ * gInv j₁ a₁ - gInv j₀ a₁ * gInv j₁ a₀)
  have hsingle (f : Fin p → Fin p) : (∑ f', leviCivita f * leviCivita f' * B (f k₀) (f' k₀) *
      C (f k₁) (f' k₁) * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (f' k)) =
      if Function.Injective f then gDet * K (f k₀) (f k₁) else 0 := by
    by_cases hf : Function.Injective f
    · simp only [hf, ↓reduceIte]
      rw [show (∑ f', leviCivita f * leviCivita f' * B (f k₀) (f' k₀) * C (f k₁) (f' k₁) *
          ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (f' k)) = ∑ f',
            (leviCivita f * B (f k₀) (f' k₀) * C (f k₁) (f' k₁)) *
            (leviCivita f' * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (f' k)) from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        sum_split_two k₀ k₁ (fun j₀ j₁ ↦ leviCivita f * B (f k₀) j₀ * C (f k₁) j₁)]
      simp_rw [← hinv f, Finset.mul_sum]; dsimp only [K]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← sum_mul_leviCivita_mul_update_two hf hk01 (gInv j₀) (gInv j₁),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [leviCivita_of_not_injective hf, hf]
  simp_rw [hsingle]; rw [sum_injective_eq_sum_perm, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := (Finset.univ : Finset (Fin p)).offDiag)
    (g := fun σ : Equiv.Perm (Fin p) ↦ (σ k₀, σ k₁))
    fun σ _ ↦ Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hk01⟩]
  have hfiber (ab : Fin p × Fin p) (hab : ab ∈ (Finset.univ : Finset (Fin p)).offDiag) :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) ↦ (σ k₀, σ k₁) = ab),
        gDet * K (σ k₀) (σ k₁)) = ((p - 2).factorial : ℝ) * gDet * K ab.1 ab.2 := by
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Finset.mem_filter.mp hσ).2; dsimp at h1 h2
        rw [h1, h2]),
      Finset.sum_const, card_perm_apply_two_eq hp hk01 (Finset.mem_offDiag.mp hab).2.2,
      nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hfiber, sum_offDiag_eq_sum_sum (fun a₀ a₁ ↦ ((p - 2).factorial : ℝ) *
    gDet * K a₀ a₁) fun a ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by ring)]
  simp_rw [← Finset.mul_sum]; congr 1
  have hpair (a₀ a₁) : K a₀ a₁ = (∑ j₀, B a₀ j₀ * gInv j₀ a₀) * (∑ j₁, C a₁ j₁ * gInv j₁ a₁) -
      (∑ j₀, B a₀ j₀ * gInv j₀ a₁) * (∑ j₁, C a₁ j₁ * gInv j₁ a₀) := by
    dsimp [K]; simp only [Fintype.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpair, Finset.sum_sub_distrib, ← Fintype.sum_mul_sum]
private lemma leviCivita_contract_two_eq_trace {p : ℕ} (hp : 2 ≤ p) {k₀ k₁ : Fin p}
    (hk01 : k₀ ≠ k₁) {g : Matrix (Fin p) (Fin p) ℝ} (hg : IsUnit g.det)
    (B C : Matrix (Fin p) (Fin p) ℝ) :
    ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' * B (f k₀) (f' k₀) *
        C (f k₁) (f' k₁) * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, g (f k) (f' k) =
      ((p - 2).factorial : ℝ) * g.det *
        (Matrix.trace (B * g⁻¹) * Matrix.trace (C * g⁻¹) - Matrix.trace (B * g⁻¹ * C * g⁻¹)) := by
  rw [leviCivita_contract_two_fun hp hk01 (fun i j ↦ g i j) (fun i j ↦ g⁻¹ i j) g.det
    (fun f j₀ j₁ ↦ inv_inv_mul_leviCivita_mul_det hg f hk01 j₀ j₁) (fun i j ↦ B i j)
    (fun i j ↦ C i j), show Matrix.trace (B * g⁻¹ * C * g⁻¹) = Matrix.trace ((B * g⁻¹) *
    (C * g⁻¹)) by rw [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- First term of `lamParQuad` reduces to `g.det * Matrix.trace (Λ * g * Λᵀ * g⁻¹)`. -/
theorem lamParQuad_term1_eq {N p : ℕ} (hp : 2 ≤ p) {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    ((p - 1).factorial : ℝ)⁻¹ * ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
        leviCivita f * leviCivita f' *
          (Λ * gramMatrix v * Λᵀ) (f ⟨0, by omega⟩) (f' ⟨0, by omega⟩) *
          ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩, gramMatrix v (f k) (f' k) =
      (gramMatrix v).det * Matrix.trace (Λ * gramMatrix v * Λᵀ * (gramMatrix v)⁻¹) := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv)
  rw [leviCivita_contract_one_eq_trace (by omega) ⟨0, by omega⟩ hg (Λ * gramMatrix v * Λᵀ)]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1)) : ((p - 1).factorial : ℝ) ≠ 0)]

/-- Second term of `lamParQuad` reduces to
`g.det * (Λ.trace ^ 2 - Matrix.trace (Λ * g * Λᵀ * g⁻¹))`. -/
theorem lamParQuad_term2_eq {N p : ℕ} (hp : 2 ≤ p) {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    ((p - 1).factorial : ℝ)⁻¹ * ∑ k₁ ∈ Finset.univ.erase ⟨0, by omega⟩,
        ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p, leviCivita f * leviCivita f' *
          (Λ * gramMatrix v) (f ⟨0, by omega⟩) (f' ⟨0, by omega⟩) *
          (gramMatrix v * Λᵀ) (f k₁) (f' k₁) *
          ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase k₁, gramMatrix v (f k) (f' k) =
      (gramMatrix v).det *
        (Λ.trace ^ 2 - Matrix.trace (Λ * gramMatrix v * Λᵀ * (gramMatrix v)⁻¹)) := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv)
  let g := gramMatrix v; have hk01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, hp⟩ := by simp [Fin.ext_iff]
  let F (j : Fin p) : ℝ := ∑ f : Fin p → Fin p, ∑ f' : Fin p → Fin p,
    leviCivita f * leviCivita f' * (Λ * g) (f ⟨0, by omega⟩) (f' ⟨0, by omega⟩) *
      (g * Λᵀ) (f j) (f' j) * ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j, g (f k) (f' k)
  have hswap : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin p), F j = F ⟨1, hp⟩ := fun j hj ↦ by
    let τ : Equiv.Perm (Fin p) := Equiv.swap ⟨1, hp⟩ j
    have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne hk01 (Finset.ne_of_mem_erase hj).symm
    have hτ1 : τ j = ⟨1, hp⟩ := Equiv.swap_apply_right ⟨1, hp⟩ j
    have hcomp (u : Fin p → Fin p) : Equiv.piCongrLeft' (fun _ ↦ Fin p) τ u = u ∘ τ := by
      ext x; dsimp [Equiv.piCongrLeft']; rw [Equiv.symm_swap]
    have hs : (Equiv.Perm.sign τ : ℝ) * (Equiv.Perm.sign τ : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    refine (Equiv.sum_comp (Equiv.piCongrLeft' (fun _ ↦ Fin p) τ) _).symm.trans
      (Finset.sum_congr rfl fun f _ ↦ (Equiv.sum_comp
        (Equiv.piCongrLeft' (fun _ ↦ Fin p) τ) _).symm.trans (Finset.sum_congr rfl fun f' _ ↦ ?_))
    have hprod : (∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase j, g (f (τ k)) (f' (τ k))) =
        ∏ k ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, hp⟩, g (f k) (f' k) :=
      Finset.prod_equiv τ (fun k ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rw
        [← τ.injective.ne_iff (x := k) (y := j), hτ1, ← τ.injective.ne_iff (x := k)
          (y := ⟨0, by omega⟩), hτ0]) fun _ _ ↦ rfl
    rw [hcomp f, hcomp f', leviCivita_comp_perm, leviCivita_comp_perm]
    simp only [Function.comp_apply, hτ0, hτ1] at hprod ⊢
    rw [hprod, show ((Equiv.Perm.sign τ : ℝ) * leviCivita f) *
      ((Equiv.Perm.sign τ : ℝ) * leviCivita f') = leviCivita f * leviCivita f' by
      linear_combination (leviCivita f * leviCivita f') * hs]
  change ((p - 1).factorial : ℝ)⁻¹ * ∑ k₁ ∈ Finset.univ.erase ⟨0, by omega⟩, F k₁ = _
  rw [Finset.sum_congr rfl hswap, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [F]; rw [leviCivita_contract_two_eq_trace hp hk01 hg (Λ * g) (g * Λᵀ)]
  have hmi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv _ hg
  have hfac : ((p - 1).factorial : ℝ) = ((p : ℝ) - 1) * ((p - 2).factorial : ℝ) := by
    have hnat : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      rw [show p - 2 = (p - 1) - 1 by omega, Nat.mul_factorial_pred (by omega)]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega), ← Nat.cast_mul, hnat]
  have h1 : ((p - 1).factorial : ℝ)⁻¹ * (((p : ℝ) - 1) * ((p - 2).factorial : ℝ)) = 1 := by
    rw [← hfac, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [show Matrix.trace ((Λ * g) * g⁻¹) = Λ.trace by rw [Matrix.mul_assoc, hmi, Matrix.mul_one],
    show Matrix.trace ((g * Λᵀ) * g⁻¹) = Λ.trace by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hg, Matrix.one_mul, Matrix.trace_transpose],
    show (Λ * g) * g⁻¹ * (g * Λᵀ) * g⁻¹ = Λ * g * Λᵀ * g⁻¹ by
      rw [Matrix.mul_assoc Λ g g⁻¹, hmi, Matrix.mul_one, Matrix.mul_assoc Λ g Λᵀ],
    ← sq, Nat.cast_sub (by omega), Nat.cast_one]
  linear_combination (g.det * (Λ.trace ^ 2 - Matrix.trace (Λ * g * Λᵀ * g⁻¹))) * h1

/-- Exact simplification of `lamParQuad` (`eq:lambda-par-action-simpl`, `main.tex:673`). -/
theorem lamParQuad_eq {N p : ℕ} (hp : 2 ≤ p) (α : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v)
    (Λ : Matrix (Fin p) (Fin p) ℝ) : lamParQuad (by omega) α v Λ =
      (4 * α * (p.factorial : ℝ))⁻¹ * (gramMatrix v).det * (Λ.trace) ^ 2 := by
  rw [lamParQuad_def, mul_inv, mul_assoc, mul_add, lamParQuad_term1_eq hp hv Λ,
    lamParQuad_term2_eq hp hv Λ]; ring

/-- Effective linear-phase coefficient `g^{ij} + ∑ k, upperGauge (G v) i k * g^{kj}`. -/
def lamPhaseCoeff {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ) (i j : Fin p) : ℝ :=
  gramMatrix v i j + ∑ k : Fin p, upperGauge (G v) i k * gramMatrix v k j

/-- Unfolding equality for `lamPhaseCoeff`. -/
theorem lamPhaseCoeff_def {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ) (i j : Fin p) :
    lamPhaseCoeff v G i j =
      gramMatrix v i j + ∑ k : Fin p, upperGauge (G v) i k * gramMatrix v k j := by rfl

/-- Splitting of the gauge-fixed linear `λ`-phase into diagonal and off-diagonal parts
(`eq:lambda-par-diag-action`, `eq:lambda-par-off-diag-action`, `main.tex:678–680`). -/
theorem lamLinearPhase_split {N p : ℕ} (v lamPerp : Fin p → EuclideanSpace ℝ (Fin N))
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (horth : ∀ i j : Fin p, ⟪v j, lamPerp i⟫_ℝ = 0) :
    (∑ i : Fin p, ⟪parExpand v Λ i + lamPerp i, v i⟫_ℝ) +
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, Λ i j * gramMatrix v j k * upperGauge (G v) i k =
      (∑ i : Fin p, Λ i i * lamPhaseCoeff v G i i) +
        ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, Λ i j * lamPhaseCoeff v G i j := by
  have h1 : (∑ i : Fin p, ⟪parExpand v Λ i + lamPerp i, v i⟫_ℝ) =
      ∑ i : Fin p, ∑ j : Fin p, Λ i j * gramMatrix v i j := Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_add_left, (real_inner_comm _ _).trans (horth i i), add_zero, parExpand_apply,
      sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [real_inner_smul_left, gramMatrix_apply, real_inner_comm]
  have h2 : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
        Λ i j * gramMatrix v j k * upperGauge (G v) i k) =
      ∑ i : Fin p, ∑ j : Fin p, Λ i j * ∑ k : Fin p, upperGauge (G v) i k * gramMatrix v k j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [gramMatrix_apply, real_inner_comm, ← gramMatrix_apply]; ring
  rw [h1, h2, ← Finset.sum_add_distrib, show (∑ i, ((∑ j, Λ i j * gramMatrix v i j) +
      ∑ j, Λ i j * ∑ k, upperGauge (G v) i k * gramMatrix v k j)) =
      ∑ i, ∑ j, Λ i j * lamPhaseCoeff v G i j from Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [lamPhaseCoeff_def, mul_add], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase Finset.univ
    (fun j ↦ Λ i j * lamPhaseCoeff v G i j) (Finset.mem_univ i)).symm

/-! ### 2. Off-Diagonal Triangular Elimination, Telescoping, and 1D Gaussian -/

/-- Lower-triangular back-substitution (`eq:lambda-par-makes-g-diag`, `main.tex:689–703`):
`lamPhaseCoeff v G i j = 0` for all `j < i` iff `gramMatrix v i j = 0` for all `j < i`. -/
theorem lamPhaseCoeff_lower_eq_zero_iff {N p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin N))
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ) :
    (∀ i j : Fin p, j < i → lamPhaseCoeff v G i j = 0) ↔
      (∀ i j : Fin p, j < i → gramMatrix v i j = 0) := by
  refine ⟨fun h i j hji ↦ ?_, fun h i j hji ↦ ?_⟩
  · have hdesc (d : ℕ) : ∀ i' : Fin p, p - 1 - i'.val = d →
        ∀ j' : Fin p, j' < i' → gramMatrix v i' j' = 0 := by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i' hd j' hj'i'; have hres := h i' j' hj'i'; rw [lamPhaseCoeff_def] at hres
        have hsum : ∑ k : Fin p, upperGauge (G v) i' k * gramMatrix v k j' = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            by_cases hik : i' < k
            · have _ := k.isLt; have _ : i'.val < k.val := hik
              rw [ih (p - 1 - k.val) (by omega) k rfl j' (lt_trans hj'i' hik), mul_zero]
            · rw [upperGauge_of_le (G v) (not_lt.mp hik), zero_mul]
        linarith
    exact hdesc (p - 1 - i.val) i rfl j hji
  · rw [lamPhaseCoeff_def, h i j hji, zero_add]; exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i < k; · rw [h k j (lt_trans hji hik), mul_zero]
      · rw [upperGauge_of_le (G v) (not_lt.mp hik), zero_mul]

/-- Simplification of `lamPhaseCoeff` when `gramMatrix v` is diagonal (`main.tex:706–711`). -/
theorem lamPhaseCoeff_of_diag_gramMatrix {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (hdiag : ∀ a b : Fin p, a ≠ b → gramMatrix v a b = 0) :
    (∀ i j : Fin p, i < j → lamPhaseCoeff v G i j = G v i j * gramMatrix v j j) ∧
      (∀ i j : Fin p, j < i → lamPhaseCoeff v G i j = 0) ∧
      (∀ i : Fin p, lamPhaseCoeff v G i i = gramMatrix v i i) := by
  refine ⟨fun i j hij ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [lamPhaseCoeff_def, hdiag i j hij.ne, zero_add, Finset.sum_eq_single j
      (fun k _ hkj ↦ by rw [hdiag k j hkj, mul_zero]) (by simp), upperGauge_of_lt (G v) hij]
  · exact (lamPhaseCoeff_lower_eq_zero_iff v G).mpr (fun a b hab ↦ hdiag a b hab.ne') i j hji
  · rw [lamPhaseCoeff_def, Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i; · subst hki; rw [upperGauge_of_le (G v) le_rfl, zero_mul]
      · rw [hdiag k i hki, mul_zero], add_zero]

private def padFin {p : ℕ} (μ : Fin p → ℝ) (k : ℕ) : ℝ := if h : k < p then μ ⟨k, h⟩ else 0
private lemma telescope_eq_padFin {p : ℕ} (μ : Fin p → ℝ) (j : Fin p) :
    (if h : j.val + 1 < p then μ j - μ ⟨j.val + 1, h⟩ else μ j) =
      padFin μ j.val - padFin μ (j.val + 1) := by
  by_cases hj : j.val + 1 < p <;> simp [padFin, hj, j.isLt]

/-- Telescoping diagonal linear equivalence `μ ↦ (i ↦ μ i - μ (i + 1) if i + 1 < p else μ i)`
(`main.tex:714–718`). -/
def lambdaDiagTelescopeEquiv (p : ℕ) (hp : 1 ≤ p) : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) where
  toFun μ i := if h : i.val + 1 < p then μ i - μ ⟨i.val + 1, h⟩ else μ i
  map_add' _ _ := by ext i; by_cases h : i.val + 1 < p <;> simp [h]; ring
  map_smul' _ _ := by ext i; by_cases h : i.val + 1 < p <;> simp [h]; ring
  invFun lam i := ∑ j : Fin p, if i ≤ j then lam j else 0
  left_inv μ := by
    ext i; simp_rw [telescope_eq_padFin, Fin.le_def]
    have hset : (Finset.range p).filter (fun k ↦ i.val ≤ k) = Finset.Ico i.val (p - 1 + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if i.val ≤ k then padFin μ k - padFin μ (k + 1) else 0),
      ← Finset.sum_filter, hset, Finset.sum_congr rfl fun k _ ↦ (neg_sub _ _).symm,
      Finset.sum_neg_distrib, Finset.sum_Ico_sub (padFin μ) (by have := i.isLt; omega),
      Nat.sub_add_cancel hp]; simp [padFin, i.isLt]
  right_inv lam := by
    ext i; dsimp only; by_cases hi : i.val + 1 < p
    · simp only [hi, ↓reduceDIte]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i _ (by simp)]
      · simp [(Fin.lt_def.mpr (Nat.lt_succ_self i.val) : i < ⟨i.val + 1, hi⟩).not_ge]
      · intro k _ hki; by_cases hik : i ≤ k
        · simp [hik, show (⟨i.val + 1, hi⟩ : Fin p) ≤ k from
            Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_ne hik (Fin.val_ne_of_ne hki.symm)))]
        · simp [hik, show ¬(⟨i.val + 1, hi⟩ : Fin p) ≤ k from fun h ↦
            hik (le_trans (Fin.le_def.mpr (by simp)) h)]
    · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single i (fun k _ hki ↦ by
        split_ifs with hle; · exact (hki (Fin.ext (by have := k.isLt; omega))).elim
        · rfl) (by simp)]; simp

/-- Unfolding equality for `lambdaDiagTelescopeEquiv`. -/
theorem lambdaDiagTelescopeEquiv_def (p : ℕ) (hp : 1 ≤ p) (μ : Fin p → ℝ) :
    lambdaDiagTelescopeEquiv p hp μ =
      fun i ↦ if h : i.val + 1 < p then μ i - μ ⟨i.val + 1, h⟩ else μ i := by rfl

/-- Evaluation of `lambdaDiagTelescopeEquiv` for `i.val + 1 < p`. -/
theorem lambdaDiagTelescopeEquiv_apply_lt (p : ℕ) (hp : 1 ≤ p) (μ : Fin p → ℝ) {i : Fin p}
    (hi : i.val + 1 < p) : lambdaDiagTelescopeEquiv p hp μ i = μ i - μ ⟨i.val + 1, hi⟩ := by
  rw [lambdaDiagTelescopeEquiv_def]; simp [hi]

/-- Evaluation of `lambdaDiagTelescopeEquiv` at the final index `i.val + 1 = p`. -/
theorem lambdaDiagTelescopeEquiv_apply_last (p : ℕ) (hp : 1 ≤ p) (μ : Fin p → ℝ) {i : Fin p}
    (hi : ¬ i.val + 1 < p) : lambdaDiagTelescopeEquiv p hp μ i = μ i := by
  rw [lambdaDiagTelescopeEquiv_def]; simp [hi]

/-- Determinant of `lambdaDiagTelescopeEquiv` equals `1` (`main.tex:713`). -/
theorem det_lambdaDiagTelescopeEquiv (p : ℕ) (hp : 1 ≤ p) :
    LinearMap.det (lambdaDiagTelescopeEquiv p hp : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) = 1 := by
  let b := Pi.basisFun ℝ (Fin p)
  let T : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) := lambdaDiagTelescopeEquiv p hp
  rw [← LinearMap.det_toMatrix b]
  have hM (i j : Fin p) : LinearMap.toMatrix b b T i j =
      if i = j then 1 else if j.val = i.val + 1 then -1 else 0 := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change lambdaDiagTelescopeEquiv p hp (Pi.single j 1) i = _
    rw [lambdaDiagTelescopeEquiv_def]; dsimp only
    split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff, Pi.single_apply]; omega
  have htri : (LinearMap.toMatrix b b T).BlockTriangular (Fin.val : Fin p → ℕ) := fun i j hij ↦ by
    rw [hM]; split_ifs with h1 h2 <;> [exfalso; exfalso; rfl]
    · exact (hij.ne (congrArg Fin.val h1.symm)).elim
    · have : j.val < i.val := hij; omega
  rw [Matrix.BlockTriangular.det htri]; refine Finset.prod_eq_one fun k hk ↦ ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
  let _hU : Unique { y : Fin p // y.val = x.val } := ⟨⟨⟨x, rfl⟩⟩, fun y ↦ Subtype.ext (Fin.ext y.2)⟩
  rw [Matrix.det_unique]; change (LinearMap.toMatrix b b T)
    (default : { y : Fin p // y.val = x.val }).1 _ = 1
  rw [show (default : { y : Fin p // y.val = x.val }).1 = x from
    Fin.ext (default : { y : Fin p // y.val = x.val }).2, hM]; simp

/-- Total diagonal sum under `lambdaDiagTelescopeEquiv`: `∑ i, (e μ) i = μ 0`. -/
theorem sum_lambdaDiagTelescopeEquiv (p : ℕ) (hp : 1 ≤ p) (μ : Fin p → ℝ) :
    ∑ i : Fin p, lambdaDiagTelescopeEquiv p hp μ i = μ ⟨0, hp⟩ := by
  have h0 := congrFun ((lambdaDiagTelescopeEquiv p hp).left_inv μ) ⟨0, hp⟩
  change (∑ x : Fin p, if ⟨0, hp⟩ ≤ x then lambdaDiagTelescopeEquiv p hp μ x else 0) =
    μ ⟨0, hp⟩ at h0; rw [← h0]; exact Finset.sum_congr rfl fun x _ ↦ by simp [Fin.le_def]

/-- Linear-phase telescoping identity (`main.tex:723–725`). -/
theorem sum_lambdaDiagTelescopeEquiv_mul (p : ℕ) (hp : 1 ≤ p) (μ d : Fin p → ℝ) :
    ∑ i : Fin p, lambdaDiagTelescopeEquiv p hp μ i * d i =
      μ ⟨0, hp⟩ * d ⟨0, hp⟩ +
        ∑ k : Fin (p - 1), μ (Fin.cast (Nat.sub_add_cancel hp) k.succ) *
          (d (Fin.cast (Nat.sub_add_cancel hp) k.succ) -
            d (Fin.cast (Nat.sub_add_cancel hp) k.castSucc)) := by
  have hterm (i : Fin p) : lambdaDiagTelescopeEquiv p hp μ i * d i =
      padFin μ i.val * d i - padFin μ (i.val + 1) * d i := by
    rw [lambdaDiagTelescopeEquiv_def]; dsimp only; rw [telescope_eq_padFin, sub_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]; let e := finCongr (Nat.sub_add_cancel hp)
  rw [(Equiv.sum_comp e (fun i ↦ padFin μ i.val * d i)).symm,
    (Equiv.sum_comp e (fun i ↦ padFin μ (i.val + 1) * d i)).symm,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : padFin μ (e 0).val * d (e 0) = μ ⟨0, hp⟩ * d ⟨0, hp⟩ := by
    have h0p : 0 < p := hp; rw [show e 0 = ⟨0, hp⟩ from Fin.ext rfl]; simp [padFin, h0p]
  have hlast : padFin μ ((e (Fin.last (p - 1))).val + 1) * d (e (Fin.last (p - 1))) = 0 := by
    have hge : ¬((e (Fin.last (p - 1))).val + 1 < p) := by simp [e]; omega
    simp [padFin, hge]
  have hs1 (k : Fin (p - 1)) : padFin μ (e k.succ).val * d (e k.succ) =
      μ (Fin.cast (Nat.sub_add_cancel hp) k.succ) *
        d (Fin.cast (Nat.sub_add_cancel hp) k.succ) := by
    simp only [padFin, (e k.succ).isLt, ↓reduceDIte]; rfl
  have hs2 (k : Fin (p - 1)) : padFin μ ((e k.castSucc).val + 1) * d (e k.castSucc) =
      μ (Fin.cast (Nat.sub_add_cancel hp) k.succ) *
        d (Fin.cast (Nat.sub_add_cancel hp) k.castSucc) := by
    have hk : (e k.castSucc).val + 1 < p := by simp [e]; omega
    simp only [padFin, hk, ↓reduceDIte, show (⟨(e k.castSucc).val + 1, hk⟩ : Fin p) =
      Fin.cast (Nat.sub_add_cancel hp) k.succ from Fin.ext rfl]; rfl
  simp_rw [h0, hlast, add_zero, hs1, hs2, add_sub_assoc]
  congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- One-dimensional complex Gaussian integral over `μ^0` (`eq:g-remaining-deltas-factor`, L730). -/
theorem integral_muZero_gaussian (p : ℕ) {α detG : ℝ} (hα : 0 < α) (hdetG : 0 < detG) (d0 : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ μ0 : ℝ, Complex.exp ((-(4 * α * (p.factorial : ℝ))⁻¹ *
        detG : ℝ) * (μ0 : ℂ) ^ 2 + Complex.I * (d0 : ℂ) * μ0) =
      ((Real.sqrt (α * (p.factorial : ℝ) / (Real.pi * detG)) *
        Real.exp (-(α * (p.factorial : ℝ) * d0 ^ 2 / detG)) : ℝ) : ℂ) := by
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  let K : ℝ := α * (p.factorial : ℝ); let bR : ℝ := -(4 * K)⁻¹ * detG
  have hb_eq : (-(4 * α * (p.factorial : ℝ))⁻¹ * detG : ℝ) = bR := by dsimp only [bR, K]; ring
  have hb_re : (bR : ℂ).re < 0 := by
    rw [Complex.ofReal_re]; dsimp only [bR]; rw [neg_mul, neg_lt_zero]; positivity
  have hint : (∫ μ0 : ℝ, Complex.exp ((bR : ℂ) * (μ0 : ℂ) ^ 2 + Complex.I * (d0 : ℂ) * μ0)) =
      (Real.pi / -(bR : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - (Complex.I * (d0 : ℂ)) ^ 2 / (4 * (bR : ℂ))) := by
    simpa only [add_zero] using integral_cexp_quadratic hb_re (Complex.I * (d0 : ℂ)) 0
  have hbase : Real.pi / -(bR : ℂ) = ((4 * Real.pi * K / detG : ℝ) : ℂ) := by
    dsimp only [bR, K]; push_cast; field_simp [hα.ne', hfac.ne', hdetG.ne']
  have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi * K / detG) =
      Real.sqrt (K / (Real.pi * detG)) := by
    rw [show 4 * Real.pi * K / detG = (2 * Real.pi) ^ 2 * (K / (Real.pi * detG)) from by
        field_simp [Real.pi_pos.ne', hdetG.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hexp : 0 - (Complex.I * (d0 : ℂ)) ^ 2 / (4 * (bR : ℂ)) =
      ((-(K * d0 ^ 2 / detG) : ℝ) : ℂ) := by
    dsimp only [bR, K]; rw [mul_pow, Complex.I_sq]; push_cast
    field_simp [hα.ne', hfac.ne', hdetG.ne']; ring
  rw [hb_eq, hint, hbase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, hexp, ← Complex.ofReal_exp,
    ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hsqrt, ← Complex.ofReal_mul]

/-- Specialization of `integral_muZero_gaussian` to `gramMatrix v = ν ^ 2 • 1` (`main.tex:731`). -/
theorem integral_muZero_gaussian_diag {N p : ℕ} (hp : 2 ≤ p) {α ν : ℝ} (hα : 0 < α)
    (hν : 0 < ν) {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hgram : gramMatrix v = ν ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ μ0 : ℝ, Complex.exp ((-(4 * α * (p.factorial : ℝ))⁻¹ *
        (gramMatrix v).det : ℝ) * (μ0 : ℂ) ^ 2 +
        Complex.I * (gramMatrix v ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) * μ0) =
      ((Real.sqrt (α * (p.factorial : ℝ) / (Real.pi * (ν ^ 2) ^ p)) *
        Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) : ℝ) : ℂ) := by
  have hdet : (gramMatrix v).det = (ν ^ 2) ^ p := by
    rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hd0 : gramMatrix v ⟨0, by omega⟩ ⟨0, by omega⟩ = ν ^ 2 := by
    rw [hgram, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [integral_muZero_gaussian p hα (by rw [hdet]; positivity), hdet, hd0]; congr 2; congr 1
  rw [show (ν ^ 2) ^ p = (ν ^ 2) ^ (p - 2) * (ν ^ 2) ^ 2 from by
    rw [← pow_add, show p - 2 + 2 = p by omega]]
  field_simp [pow_ne_zero 2 (pow_ne_zero 2 hν.ne')]

/-- Cancellation of parallel Jacobian, upper-gauge denominators, and 1D determinant factor at
`gramMatrix v = ν ^ 2 • 1` (`eq:lambda-par-integrated`, `main.tex:746`). -/
theorem parallel_norm_factor_cancel {N p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin N)}
    {α ν : ℝ} (hα : 0 ≤ α) (hν : 0 < ν)
    (hgram : gramMatrix v = ν ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ)) :
    |(gramMatrix v).det| ^ ((p : ℝ) / 2) * (∏ I : UpperPair p, |gramMatrix v I.1.2 I.1.2|⁻¹) *
        Real.sqrt (α * (p.factorial : ℝ) / (Real.pi * (gramMatrix v).det)) =
      Real.sqrt (α * (p.factorial : ℝ) / Real.pi) := by
  have hν2 : 0 < ν ^ 2 := pow_pos hν 2
  have hdet : (gramMatrix v).det = (ν ^ 2) ^ p := by
    rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hpow1 : |(gramMatrix v).det| ^ ((p : ℝ) / 2) = (ν ^ 2) ^ (((p : ℝ) * p) / 2) := by
    rw [abs_of_pos (by rw [hdet]; positivity), hdet, ← Real.rpow_natCast, ← Real.rpow_mul hν2.le]
    congr 1; ring
  have hprod : (∏ I : UpperPair p, |gramMatrix v I.1.2 I.1.2|⁻¹) =
      (ν ^ 2) ^ (-(((p : ℝ) * (p - 1)) / 2)) := by
    rw [Finset.prod_congr rfl (fun I _ ↦ by rw [hgram, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, abs_of_pos hν2]), Finset.prod_const, Finset.card_univ,
      card_upperPair, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hν2.le]; congr 1
    rcases p with _ | k; · simp
    · have hm : ((k + 1 : ℕ) : ℝ) * k = 2 * (((k + 1) * k / 2 : ℕ) : ℝ) := by exact_mod_cast
        (by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm :
          (k + 1) * k = 2 * ((k + 1) * k / 2))
      push_cast at hm ⊢; linarith
  have hsqrt : Real.sqrt (α * (p.factorial : ℝ) / (Real.pi * (gramMatrix v).det)) =
      Real.sqrt (α * (p.factorial : ℝ) / Real.pi) * (ν ^ 2) ^ (-(p : ℝ) / 2) := by
    rw [show α * (p.factorial : ℝ) / (Real.pi * (gramMatrix v).det) =
        (α * (p.factorial : ℝ) / Real.pi) * ((gramMatrix v).det)⁻¹ by ring,
      Real.sqrt_mul (by positivity), hdet, Real.sqrt_eq_rpow ((ν ^ 2) ^ p)⁻¹,
      ← Real.rpow_natCast, ← Real.rpow_neg hν2.le, ← Real.rpow_mul hν2.le]; congr 2; ring
  have htot : (ν ^ 2) ^ (((p : ℝ) * p) / 2) * (ν ^ 2) ^ (-(((p : ℝ) * (p - 1)) / 2)) *
      (ν ^ 2) ^ (-(p : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hν2, ← Real.rpow_add hν2,
      show ((p : ℝ) * p) / 2 + -(((p : ℝ) * (p - 1)) / 2) + -(p : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [hpow1, hprod, hsqrt]; linear_combination Real.sqrt (α * (p.factorial : ℝ) / Real.pi) * htot

/-! ### 3. Transverse `p * (N - p)`-Dimensional Gaussian Integration -/

/-- Exact inverse-Gramian simplification of `lamPerpQuad` (`main.tex:755–758`). -/
theorem lamPerpQuad_eq {N p : ℕ} (hp : 1 ≤ p) (α : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v)
    (lamPerp : Fin p → EuclideanSpace ℝ (Fin N)) :
    lamPerpQuad hp α v lamPerp = (4 * α * (p.factorial : ℝ))⁻¹ * (gramMatrix v).det *
      ∑ i : Fin p, ∑ j : Fin p, (gramMatrix v)⁻¹ i j * ⟪lamPerp i, lamPerp j⟫_ℝ := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv)
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ ⟪lamPerp i, lamPerp j⟫_ℝ
  have htr : Matrix.trace (M * (gramMatrix v)⁻¹) =
      ∑ i : Fin p, ∑ j : Fin p, (gramMatrix v)⁻¹ i j * ⟪lamPerp i, lamPerp j⟫_ℝ := by
    have hT : ((gramMatrix v)⁻¹)ᵀ = (gramMatrix v)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Matrix.transpose_apply (gramMatrix v)⁻¹ i j, hT, mul_comm]
  rw [lamPerpQuad_def, mul_inv, mul_assoc, show (∑ f, ∑ f', leviCivita f * leviCivita f' *
      ⟪lamPerp (f ⟨0, hp⟩), lamPerp (f' ⟨0, hp⟩)⟫_ℝ * ∏ k ∈ Finset.univ.erase ⟨0, hp⟩,
      gramMatrix v (f k) (f' k)) = ∑ f, ∑ f', leviCivita f * leviCivita f' *
      M (f ⟨0, hp⟩) (f' ⟨0, hp⟩) * ∏ k ∈ Finset.univ.erase ⟨0, hp⟩,
      gramMatrix v (f k) (f' k) from rfl, leviCivita_contract_one_eq_trace hp ⟨0, hp⟩ hg M, htr]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1)) : ((p - 1).factorial : ℝ) ≠ 0)]

/-- Transverse flavour-space precision matrix `(2 * α * p!)⁻¹ • (g.det • g⁻¹)` (`main.tex:759`). -/
def lamPerpMat (α : ℝ) (p : ℕ) (g : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (2 * α * (p.factorial : ℝ))⁻¹ • (g.det • g⁻¹)

/-- Unfolding equality for `lamPerpMat`. -/
theorem lamPerpMat_def (α : ℝ) (p : ℕ) (g : Matrix (Fin p) (Fin p) ℝ) :
    lamPerpMat α p g = (2 * α * (p.factorial : ℝ))⁻¹ • (g.det • g⁻¹) := by rfl

/-- Kronecker precision matrix `lamPerpMat α p g ⊗ₖ 1` on `Fin p × Fin m` (`main.tex:759`). -/
def lamPerpFullMat (α : ℝ) (p m : ℕ) (g : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p × Fin m) (Fin p × Fin m) ℝ :=
  lamPerpMat α p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Unfolding equality for `lamPerpFullMat`. -/
theorem lamPerpFullMat_def (α : ℝ) (p m : ℕ) (g : Matrix (Fin p) (Fin p) ℝ) :
    lamPerpFullMat α p m g = lamPerpMat α p g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by rfl

/-- In any orthonormal transverse basis `w`, `lamPerpQuad` equals
`(1 / 2) * dotProduct s (lamPerpFullMat α p m (gramMatrix v) *ᵥ s)`. -/
theorem lamPerpQuad_eq_half_dotProduct_lamPerpFullMat {N p m : ℕ} (hp : 1 ≤ p) (α : ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v)
    {w : Fin m → EuclideanSpace ℝ (Fin N)} (hw : Orthonormal ℝ w) (s : Fin p × Fin m → ℝ) :
    lamPerpQuad hp α v (fun i ↦ ∑ a : Fin m, s (i, a) • w a) =
      (1 / 2 : ℝ) * dotProduct s (lamPerpFullMat α p m (gramMatrix v) *ᵥ s) := by
  rw [lamPerpQuad_eq hp α hv]
  have hinner (i j) : ⟪∑ a : Fin m, s (i, a) • w a, ∑ b : Fin m, s (j, b) • w b⟫_ℝ =
      ∑ a : Fin m, s (i, a) * s (j, a) := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single a (fun b _ hba ↦ by simp [real_inner_smul_left,
      real_inner_smul_right, orthonormal_iff_ite.mp hw a b, hba.symm]) (by simp),
      real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hw a a]; simp
  let c (i j : Fin p) : ℝ :=
    (2 * α * (p.factorial : ℝ))⁻¹ * ((gramMatrix v).det * (gramMatrix v)⁻¹ i j)
  have hmat (i j : Fin p) (a b : Fin m) : lamPerpFullMat α p m (gramMatrix v) (i, a) (j, b) =
      c i j * if a = b then 1 else 0 := by
    simp [lamPerpFullMat_def, lamPerpMat_def, Matrix.one_apply, c]
  have hrhs : dotProduct s (lamPerpFullMat α p m (gramMatrix v) *ᵥ s) =
      ∑ i : Fin p, ∑ j : Fin p, c i j * ∑ a : Fin m, s (i, a) * s (j, a) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]; simp_rw [hmat]
    have hb (i : Fin p) (a : Fin m) : (∑ j : Fin p, ∑ b : Fin m,
        (c i j * if a = b then 1 else 0) * s (j, b)) = ∑ j : Fin p, c i j * s (j, a) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
    simp_rw [hb, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp only [c]; rw [show 4 * α * (p.factorial : ℝ) = 2 * (2 * α * (p.factorial : ℝ)) by ring,
    mul_inv, one_div]; ring

/-- Positive definiteness of `lamPerpMat α p (gramMatrix v)`. -/
theorem posDef_lamPerpMat {N p : ℕ} {α : ℝ} (hα : 0 < α)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    (lamPerpMat α p (gramMatrix v)).PosDef := by
  have hpd := gramMatrix_posDef_of_linearIndependent hv
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  exact (hpd.inv.smul hpd.det_pos).smul (by positivity)

/-- Positive definiteness of `lamPerpFullMat α p m (gramMatrix v)` (`main.tex:759`). -/
theorem posDef_lamPerpFullMat {N p : ℕ} (m : ℕ) {α : ℝ} (hα : 0 < α)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    (lamPerpFullMat α p m (gramMatrix v)).PosDef :=
  (posDef_lamPerpMat hα hv).kronecker Matrix.PosDef.one

/-- Determinant of `lamPerpFullMat α p m (gramMatrix v)` (`main.tex:760`). -/
theorem det_lamPerpFullMat (α : ℝ) (p m : ℕ) {N : ℕ}
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    (lamPerpFullMat α p m (gramMatrix v)).det =
      ((2 * α * (p.factorial : ℝ))⁻¹ ^ p * (gramMatrix v).det ^ (p - 1)) ^ m := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMatrix_of_linearIndependent hv)
  have hdm : (lamPerpMat α p (gramMatrix v)).det =
      (2 * α * (p.factorial : ℝ))⁻¹ ^ p * (gramMatrix v).det ^ (p - 1) := by
    rw [lamPerpMat_def, smul_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', mul_pow, mul_assoc]; congr 1
    rcases p with _ | k; · simp [Matrix.det_isEmpty]
    · rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ hg.ne_zero, mul_one]
  rw [lamPerpFullMat_def, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin, hdm]

/-- Transverse `p * m`-dimensional Gaussian integral (`eq:lambda-trans-integrated`, L760). -/
theorem integral_lamPerp_gaussian {N p : ℕ} (m : ℕ) {α : ℝ} (hα : 0 < α)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hv : LinearIndependent ℝ v) :
    ((2 * Real.pi) ^ (p * m))⁻¹ * ∫ s : (Fin p × Fin m → ℝ),
        Real.exp (-(1 / 2 : ℝ) * dotProduct s (lamPerpFullMat α p m (gramMatrix v) *ᵥ s)) =
      ((2 * Real.pi) ^ (p * m))⁻¹ * ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p /
        (gramMatrix v).det ^ (p - 1)) ^ ((m : ℝ) / 2) := by
  rw [PaperLib.ProbabilityTheory.integral_exp_neg_half_quadForm_posDef
      (posDef_lamPerpFullMat m hα hv),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, det_lamPerpFullMat α p m hv]; congr 1
  have hdet_pos : 0 < (gramMatrix v).det := (gramMatrix_posDef_of_linearIndependent hv).det_pos
  have hfac_pos : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  let A : ℝ := (2 * α * (p.factorial : ℝ))⁻¹ ^ p * (gramMatrix v).det ^ (p - 1)
  have hA : 0 < A := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (p * m), ← Real.rpow_mul (by positivity),
    show ((1 : ℝ) / 2) * ((p * m : ℕ) : ℝ) = (p : ℝ) * ((m : ℝ) / 2) by push_cast; ring,
    Real.rpow_mul (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow (A ^ m),
    ← Real.rpow_natCast A m, ← Real.rpow_mul hA.le, show (m : ℝ) * (1 / 2) = (m : ℝ) / 2 by ring,
    ← Real.div_rpow (by positivity) hA.le]; congr 1; dsimp only [A]
  rw [div_eq_mul_inv, mul_inv, ← inv_pow, inv_inv, ← mul_assoc, ← mul_pow, show 2 * Real.pi *
    (2 * α * (p.factorial : ℝ)) = 4 * Real.pi * α * (p.factorial : ℝ) by ring, div_eq_mul_inv]

/-! ### 4. Prefactor Unification (`eq:intlamslam`, `eq:unsimple-signed-distribution`) -/

/-- Exact unification of parallel and transverse `λ`-integral prefactors at
`gramMatrix v = ν ^ 2 • 1` (`eq:intlamslam`, `main.tex:1538`). -/
theorem lambdaIntegration_prefactor_eq {N p : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    Real.sqrt (α * (p.factorial : ℝ) / Real.pi) * (((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
          ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
            (((N - p : ℕ) : ℝ) / 2)) *
        Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) =
      (α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) := by
  have hfac : 0 < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  let c : ℝ := α * (p.factorial : ℝ) / Real.pi; have hc : 0 < c := by positivity
  let m : ℕ := N - p
  have h4 : 4 * Real.pi * α * (p.factorial : ℝ) = (2 * Real.pi) ^ 2 * c := by
    dsimp only [c]; field_simp [Real.pi_pos.ne']; ring
  have hpi : (2 * Real.pi) ^ (-((p * m : ℕ) : ℝ)) *
      (2 * Real.pi) ^ (((2 * p : ℕ) : ℝ) * ((m : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add (by positivity), show -((p * m : ℕ) : ℝ) + ((2 * p : ℕ) : ℝ) *
      ((m : ℝ) / 2) = 0 by push_cast; ring, Real.rpow_zero]
  have htrans : ((2 * Real.pi) ^ (p * m))⁻¹ * ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p /
        (ν ^ 2) ^ (p * (p - 1))) ^ ((m : ℝ) / 2) =
      c ^ (((p * m : ℕ) : ℝ) / 2) * ν ^ (-((p * (p - 1) * m : ℕ) : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity), h4, mul_pow ((2 * Real.pi) ^ 2) c p,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) (p * m),
      ← Real.rpow_neg (by positivity), ← pow_mul (2 * Real.pi), ← Real.rpow_natCast (2 * Real.pi),
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast c p, ← Real.rpow_mul hc.le,
      ← pow_mul ν 2, ← Real.rpow_natCast ν, ← Real.rpow_mul hν.le, div_eq_mul_inv,
      ← Real.rpow_neg hν.le, show (p : ℝ) * ((m : ℝ) / 2) = ((p * m : ℕ) : ℝ) / 2 by
        push_cast; ring, show -(((2 * (p * (p - 1)) : ℕ) : ℝ) * ((m : ℝ) / 2)) =
        -((p * (p - 1) * m : ℕ) : ℝ) by push_cast; ring]
    linear_combination (c ^ (((p * m : ℕ) : ℝ) / 2) * ν ^ (-((p * (p - 1) * m : ℕ) : ℝ))) * hpi
  change Real.sqrt c * _ * _ = _
  rw [htrans, ← pow_mul, ← mul_assoc (Real.sqrt c), Real.sqrt_eq_rpow, ← Real.rpow_add hc,
    show (1 : ℝ) / 2 + ((p * m : ℕ) : ℝ) / 2 = ((p * m + 1 : ℕ) : ℝ) / 2 by push_cast; ring]

/-- Full distribution prefactor unification with `(p - 2) * 2 ^ (p - 1)` and delta-rescaling
(`main.tex:1015, 1022, 1572`). -/
theorem distribution_prefactor_eq {N p : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * (((2 * Real.pi) ^ (p * (N - p)))⁻¹ *
          ((4 * Real.pi * α * (p.factorial : ℝ)) ^ p / (ν ^ 2) ^ (p * (p - 1))) ^
            (((N - p : ℕ) : ℝ) / 2)) * Real.sqrt (α * (p.factorial : ℝ) / Real.pi) *
        Real.exp (-(α * (p.factorial : ℝ)) / (ν ^ 2) ^ (p - 2)) *
        (ν ^ (-((p * (p - 1) : ℕ) : ℝ)) * (2 * ν) ^ (-((p - 1 : ℕ) : ℝ))) =
      ((p : ℝ) - 2) * (α * (p.factorial : ℝ) / Real.pi) ^ (((p * (N - p) + 1 : ℕ) : ℝ) / 2) *
        ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) *
        Real.exp (-(α * (p.factorial : ℝ)) / ν ^ (2 * (p - 2))) := by
  have h1 := lambdaIntegration_prefactor_eq (N := N) (p := p) hα hν
  have h2ν : (2 * ν) ^ (-((p - 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ)) * ν ^ (-((p - 1 : ℕ) : ℝ)) :=
    Real.mul_rpow (by positivity) hν.le
  have h2c : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (-((p - 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hp_sq : p * (p - 1) + (p - 1) = p ^ 2 - 1 := by
    cases p with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, show (n + 1) ^ 2 = (n + 1) * n + n + 1 by ring,
        Nat.add_sub_cancel]
  have hν_exp : ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ)) * ν ^ (-((p * (p - 1) : ℕ) : ℝ)) *
      ν ^ (-((p - 1 : ℕ) : ℝ)) =
      ν ^ (-((p * (p - 1) * (N - p) : ℕ) : ℝ) - ((p ^ 2 - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hν, ← Real.rpow_add hν]; congr 1
    have hp_sqR : ((p * (p - 1) : ℕ) : ℝ) + ((p - 1 : ℕ) : ℝ) = ((p ^ 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast hp_sq
    rw [← hp_sqR]; ring
  rw [mul_comm (Real.sqrt _)] at h1
  rw [mul_assoc (((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1)) _ (Real.sqrt _),
    mul_assoc (((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1)) _ (Real.exp _), h1, h2ν]
  have hre : ∀ A B C D E F G H : ℝ, A * B * (C * D * E) * (F * (G * H)) =
      A * C * (B * G) * (D * F * H) * E := fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hre, h2c, mul_one, hν_exp]

/-! ### 5. Non-Vacuity Witness on `stdFrame3` and Orthogonal Prefix Frame -/

/-- Orthogonal 3-frame embedded into `EuclideanSpace ℝ (Fin 4)` (`N = 4, p = 3`). -/
def stdFrame3In4 : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i.castSucc 1

/-- Unfolding equality for `stdFrame3In4`. -/
theorem stdFrame3In4_def : stdFrame3In4 = fun i : Fin 3 ↦ EuclideanSpace.single i.castSucc 1 := by
  rfl

/-- Evaluation of `stdFrame3In4` at index `i`. -/
@[simp] theorem stdFrame3In4_apply (i : Fin 3) :
    stdFrame3In4 i = EuclideanSpace.single i.castSucc (1 : ℝ) := by rfl

/-- `stdFrame3` has identity Gram matrix `1` and is linearly independent. -/
theorem stdFrame3_gramMatrix_and_linearIndependent :
    gramMatrix stdFrame3 = 1 ∧ LinearIndependent ℝ stdFrame3 := by
  refine ⟨by ext i j; simp [gramMatrix_apply, PiLp.inner_apply, Matrix.one_apply, eq_comm],
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  simpa [stdFrame3_apply, Pi.single_apply, eq_comm] using
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hc

/-- `stdFrame3In4` has identity Gram matrix `1` and is linearly independent. -/
theorem stdFrame3In4_gramMatrix_and_linearIndependent :
    gramMatrix stdFrame3In4 = 1 ∧ LinearIndependent ℝ stdFrame3In4 := by
  refine ⟨by ext i j; simp [gramMatrix_apply, PiLp.inner_apply, Matrix.one_apply,
    Fin.castSucc_inj], Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  simpa [stdFrame3In4_apply, Fin.castSucc_inj, Pi.single_apply, eq_comm] using
    congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i.castSucc) hc

/-- Explicit non-vacuity evaluation on `stdFrame3` (`p = 3, N = 3`) and `stdFrame3In4` (`N = 4`). -/
theorem stdFrame3_lambdaIntegration_witness {α : ℝ} (hα : 0 < α)
    (Λ : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ) :
    lamParQuad (by omega) α stdFrame3 Λ = (24 * α)⁻¹ * (Λ.trace) ^ 2 ∧
      (lambdaDiagTelescopeEquiv 3 (by omega) μ 0 = μ 0 - μ 1 ∧
        lambdaDiagTelescopeEquiv 3 (by omega) μ 1 = μ 1 - μ 2 ∧
        lambdaDiagTelescopeEquiv 3 (by omega) μ 2 = μ 2) ∧
      (lamPerpFullMat α 3 0 (gramMatrix stdFrame3)).PosDef ∧
      (lamPerpFullMat α 3 1 (gramMatrix stdFrame3In4)).PosDef ∧
      ((2 * Real.pi) ^ 3)⁻¹ * ∫ s : (Fin 3 × Fin 1 → ℝ), Real.exp (-(1 / 2 : ℝ) *
          dotProduct s (lamPerpFullMat α 3 1 (gramMatrix stdFrame3In4) *ᵥ s)) =
        ((2 * Real.pi) ^ 3)⁻¹ * ((24 * Real.pi * α) ^ 3) ^ ((1 : ℝ) / 2) := by
  obtain ⟨hg3, hl3⟩ := stdFrame3_gramMatrix_and_linearIndependent
  obtain ⟨hg4, hl4⟩ := stdFrame3In4_gramMatrix_and_linearIndependent
  refine ⟨by rw [lamParQuad_eq (by omega) α hl3 Λ, hg3, Matrix.det_one, mul_one,
      show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; ring,
    ⟨lambdaDiagTelescopeEquiv_apply_lt 3 (by omega) μ (by simp),
      lambdaDiagTelescopeEquiv_apply_lt 3 (by omega) μ (by simp),
      lambdaDiagTelescopeEquiv_apply_last 3 (by omega) μ (by simp)⟩,
    posDef_lamPerpFullMat 0 hα hl3, posDef_lamPerpFullMat 1 hα hl4, ?_⟩
  rw [integral_lamPerp_gaussian 1 hα hl4, hg4, Matrix.det_one]
  congr 2; · rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; ring
  · simp

end Papers.arxiv_2510_20398
