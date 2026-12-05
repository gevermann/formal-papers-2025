module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.TensorAlgebraPairs

/-!
# Minkowski Commutator Identities, Counterexamples, and Injectivity

This module proves the repaired commutator identity between `JOp` and
`symProd (minkowskiTensor n (1 / c))` (`JOp_symProd_minkowski_zero_one` and
`JOp_symProd_minkowski_commutator`), counterexamples to the un-repaired source constant `n + m - 1`,
and injectivity of `symProd (minkowskiTensor n (1 / c))` and
`symProdSub hm (minkowskiTensor n (1 / c))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace

section CommutatorAndInjectivity

private lemma fin_add_cases {m : ℕ} (i : Fin (m + 2)) :
    (∃ j : Fin m, i = Fin.castAdd 2 j) ∨ i = Fin.natAdd m 0 ∨ i = Fin.natAdd m 1 := by
  by_cases hi : i.1 < m
  · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · by_cases h0 : i.1 = m
    · exact Or.inr (Or.inl (Fin.ext (by simp [h0])))
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

private lemma castAdd_ne_natAdd {m k : ℕ} (j : Fin m) (l : Fin k) :
    Fin.castAdd k j ≠ Fin.natAdd m l := by
  intro h; have := congrArg Fin.val h; simp at this; have := j.isLt; omega

private lemma natAdd_ne_castAdd {m k : ℕ} (l : Fin k) (j : Fin m) :
    Fin.natAdd m l ≠ Fin.castAdd k j :=
  (castAdd_ne_natAdd j l).symm

private lemma snoc2_natAdd {α : Type*} {m : ℕ} (f : Fin m → α) (a : α) (k : Fin 2) :
    snoc2 f a a (Fin.natAdd m k) = a := by
  fin_cases k <;> [exact snoc2_natAdd_zero f a a; exact snoc2_natAdd_one f a a]

private lemma snoc2_comp_castAdd {α : Type*} {m : ℕ} (f : Fin m → α) (a b : α) :
    snoc2 f a b ∘ Fin.castAdd 2 = f :=
  funext (snoc2_castAdd f a b)

private lemma snoc2_injective {α : Type*} {r : ℕ} {f : Fin r → α} {a b : α}
    (hf : Function.Injective f) (hab : a ≠ b) (ha : ∀ p, f p ≠ a) (hb : ∀ p, f p ≠ b) :
    Function.Injective (snoc2 f a b) := by
  intro x y h
  rcases fin_add_cases x with ⟨ix, rfl⟩ | rfl | rfl <;>
    rcases fin_add_cases y with ⟨iy, rfl⟩ | rfl | rfl
  · rw [snoc2_castAdd, snoc2_castAdd] at h; rw [hf h]
  · rw [snoc2_castAdd, snoc2_natAdd_zero] at h; exact absurd h (ha ix)
  · rw [snoc2_castAdd, snoc2_natAdd_one] at h; exact absurd h (hb ix)
  · rw [snoc2_natAdd_zero, snoc2_castAdd] at h; exact absurd h.symm (ha iy)
  · rfl
  · rw [snoc2_natAdd_zero, snoc2_natAdd_one] at h; exact absurd h hab
  · rw [snoc2_natAdd_one, snoc2_castAdd] at h; exact absurd h.symm (hb iy)
  · rw [snoc2_natAdd_one, snoc2_natAdd_zero] at h; exact absurd h.symm hab
  · rfl

private lemma mem_range_snoc2 {α : Type*} {r : ℕ} (f : Fin r → α) (a b y : α) :
    (∃ i : Fin (r + 2), snoc2 f a b i = y) ↔ (∃ p : Fin r, f p = y) ∨ y = a ∨ y = b := by
  constructor
  · rintro ⟨i, hi⟩
    rcases fin_add_cases i with ⟨p, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨p, (snoc2_castAdd f a b p).symm.trans hi⟩
    · exact Or.inr (Or.inl ((snoc2_natAdd_zero f a b).symm.trans hi).symm)
    · exact Or.inr (Or.inr ((snoc2_natAdd_one f a b).symm.trans hi).symm)
  · rintro (⟨p, hp⟩ | hy | hy)
    · exact ⟨Fin.castAdd 2 p, (snoc2_castAdd f a b p).trans hp⟩
    · exact ⟨Fin.natAdd r 0, (snoc2_natAdd_zero f a b).trans hy.symm⟩
    · exact ⟨Fin.natAdd r 1, (snoc2_natAdd_one f a b).trans hy.symm⟩

private lemma minkowski_weight_mul_eq {n : ℕ} {c : ℝ} (hc : c ≠ 0) (a q : Fin (n + 1)) :
    (if q = 0 then -((c : ℂ) ^ 2) else 1) *
        minkowskiTensor n (1 / c)
          ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single q (1 : ℝ)] =
      if a = q then 1 else 0 := by
  rw [minkowskiTensor_basis]
  by_cases haq : a = q
  · subst haq
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte, one_div, Complex.ofReal_inv]
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      field_simp [hc']
    · simp [ha0]
  · simp [haq]

private lemma JOp_tensorComp_weighted {n m' : ℕ} (c : ℝ)
    (u : (Spacetime n) [×(m' + 2)]→L[ℝ] ℂ) (idx : Fin m' → Fin (n + 1)) :
    tensorComp (JOp n c m' u) idx =
      ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
        tensorComp u (snoc2 idx q q) := by
  rw [JOp_tensorComp_apply, Fin.sum_univ_succ, snoc2_def]
  simp [Fin.succ_ne_zero]

private lemma sum_swap_three {n m' : ℕ}
    (F : Fin (n + 1) → Fin (m' + 2) → Fin (m' + 2) → ℂ) :
    (∑ q : Fin (n + 1), ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2), F q a b) =
      ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2), ∑ q : Fin (n + 1), F q a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

private lemma sum_add_two_pairs {m' : ℕ} (G : Fin (m' + 2) → Fin (m' + 2) → ℂ) :
    (∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2), G a b) =
      (∑ j₁ : Fin m', ∑ j₂ : Fin m', G (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂)) +
      (∑ j : Fin m', ∑ k : Fin 2, G (Fin.castAdd 2 j) (Fin.natAdd m' k)) +
      (∑ k : Fin 2, ∑ j : Fin m', G (Fin.natAdd m' k) (Fin.castAdd 2 j)) +
      (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, G (Fin.natAdd m' k₁) (Fin.natAdd m' k₂)) := by
  simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  ring

private lemma JOp_symProd_minkowski_outer {n m' : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m']→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m')
    (idx : Fin m' → Fin (n + 1)) :
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
        (if Fin.natAdd m' k₁ = Fin.natAdd m' k₂ then (0 : ℂ) else
          ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
            (tensorComp f (fun j ↦ snoc2 idx q q
              (pairSwap (Fin.natAdd m' k₁) (Fin.natAdd m' k₂) (Fin.castAdd 2 j))) *
              minkowskiTensor n (1 / c)
                ![EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k₁)) (1 : ℝ),
                  EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k₂)) (1 : ℝ)])) =
      2 * (n + 1 : ℂ) * tensorComp f idx := by
  have hterm : ∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ →
      (∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
        (tensorComp f (fun j ↦ snoc2 idx q q
          (pairSwap (Fin.natAdd m' k₁) (Fin.natAdd m' k₂) (Fin.castAdd 2 j))) *
          minkowskiTensor n (1 / c)
            ![EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k₁)) (1 : ℝ),
              EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k₂)) (1 : ℝ)])) =
        (n + 1 : ℂ) * tensorComp f idx := fun k₁ k₂ hk ↦ by
    have hne : Fin.natAdd m' k₁ ≠ Fin.natAdd m' k₂ :=
      fun h ↦ hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hfc : ∀ q : Fin (n + 1),
        tensorComp f (fun j ↦ snoc2 idx q q
          (pairSwap (Fin.natAdd m' k₁) (Fin.natAdd m' k₂) (Fin.castAdd 2 j))) =
          tensorComp f idx := fun q ↦ by
      have hr := tensorComp_comp_eq_of_bij_range hf (snoc2 idx q q)
        (pairSwap_castAdd_injective (Fin.natAdd m' k₁) (Fin.natAdd m' k₂))
        (Fin.castAdd_injective m' 2) (fun i ↦ by
          rw [mem_range_pairSwap_castAdd hne i]
          constructor
          · rintro ⟨hi1, hi2⟩
            rcases fin_add_cases i with ⟨j, rfl⟩ | rfl | rfl
            · exact ⟨j, rfl⟩
            · fin_cases k₁ <;> fin_cases k₂ <;> simp at hk hi1 hi2
            · fin_cases k₁ <;> fin_cases k₂ <;> simp at hk hi1 hi2
          · rintro ⟨j, rfl⟩; exact ⟨castAdd_ne_natAdd j k₁, castAdd_ne_natAdd j k₂⟩)
      rwa [Function.comp_def, snoc2_comp_castAdd] at hr
    calc
      _ = ∑ q : Fin (n + 1),
            ((if q = 0 then -((c : ℂ) ^ 2) else 1) *
              minkowskiTensor n (1 / c)
                ![EuclideanSpace.single q (1 : ℝ), EuclideanSpace.single q (1 : ℝ)]) *
              tensorComp f idx := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hfc q, snoc2_natAdd, snoc2_natAdd]; ring
      _ = ∑ q : Fin (n + 1), (1 : ℂ) * tensorComp f idx := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [minkowski_weight_mul_eq hc q q]; simp
      _ = (n + 1 : ℂ) * tensorComp f idx := by simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [Fin.sum_univ_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hne01 : Fin.natAdd m' (0 : Fin 2) ≠ Fin.natAdd m' 1 :=
    fun h ↦ h01 (Fin.ext (by have := congrArg Fin.val h; simp at this))
  simp only [↓reduceIte, zero_add, add_zero]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne01),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne01.symm), hterm 0 1 h01, hterm 1 0 h10]
  ring

private lemma JOp_symProd_minkowski_mixed {n m' : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m']→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m')
    (idx : Fin m' → Fin (n + 1)) (j₀ : Fin m') (k : Fin 2) :
    (∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
      (tensorComp f (fun j ↦ snoc2 idx q q
        (pairSwap (Fin.castAdd 2 j₀) (Fin.natAdd m' k) (Fin.castAdd 2 j))) *
        minkowskiTensor n (1 / c)
          ![EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₀)) (1 : ℝ),
            EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k)) (1 : ℝ)])) =
      tensorComp f idx := by
  have hne : Fin.castAdd 2 j₀ ≠ Fin.natAdd m' k := castAdd_ne_natAdd j₀ k
  let k' : Fin 2 := if k = 0 then 1 else 0
  have hkk' : k ≠ k' := by fin_cases k <;> decide
  have hfc : ∀ q : Fin (n + 1),
      tensorComp f (fun j ↦ snoc2 idx q q
        (pairSwap (Fin.castAdd 2 j₀) (Fin.natAdd m' k) (Fin.castAdd 2 j))) =
        tensorComp f (Function.update idx j₀ q) := fun q ↦ by
    let e₂ : Fin m' → Fin (m' + 2) :=
      fun j ↦ if j = j₀ then Fin.natAdd m' k' else Fin.castAdd 2 j
    have he₂ : Function.Injective e₂ := fun a b h ↦ by
      by_cases ha : a = j₀ <;> by_cases hb : b = j₀
      · simp [ha, hb]
      · simp only [e₂, ha, hb, ↓reduceIte] at h; exact absurd h (natAdd_ne_castAdd k' b)
      · simp only [e₂, ha, hb, ↓reduceIte] at h; exact absurd h (castAdd_ne_natAdd a k')
      · simp only [e₂, ha, hb, ↓reduceIte] at h; exact Fin.castAdd_injective m' 2 h
    have hr := tensorComp_comp_eq_of_bij_range hf (snoc2 idx q q)
      (pairSwap_castAdd_injective (Fin.castAdd 2 j₀) (Fin.natAdd m' k)) he₂ (fun i ↦ by
        rw [mem_range_pairSwap_castAdd hne i]
        constructor
        · rintro ⟨hi1, hi2⟩
          rcases fin_add_cases i with ⟨j, rfl⟩ | rfl | rfl
          · have hij : j ≠ j₀ := fun h ↦ hi1 (congrArg (Fin.castAdd 2) h)
            exact ⟨j, by simp only [e₂, hij, ↓reduceIte]⟩
          · refine ⟨j₀, ?_⟩
            fin_cases k
            · exact absurd rfl hi2
            · simp [e₂, k']
          · refine ⟨j₀, ?_⟩
            fin_cases k
            · simp [e₂, k']
            · exact absurd rfl hi2
        · rintro ⟨j, rfl⟩
          by_cases hj : j = j₀
          · subst hj; simp only [e₂, ↓reduceIte]
            refine ⟨natAdd_ne_castAdd k' j, fun h ↦ hkk' (Fin.ext ?_)⟩
            have hv := congrArg Fin.val h; simp at hv; omega
          · simp only [e₂, hj, ↓reduceIte]
            exact ⟨fun h ↦ hj (Fin.castAdd_injective m' 2 h), castAdd_ne_natAdd j k⟩)
    have hcomp : snoc2 idx q q ∘ e₂ = Function.update idx j₀ q := funext fun j ↦ by
      rw [Function.comp_apply]; dsimp only [e₂]
      by_cases hj : j = j₀
      · subst hj; simp [snoc2_natAdd]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), snoc2_castAdd, Function.update_of_ne hj]
    rwa [Function.comp_def, hcomp] at hr
  calc
    _ = ∑ q : Fin (n + 1),
          ((if q = 0 then -((c : ℂ) ^ 2) else 1) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (idx j₀) (1 : ℝ), EuclideanSpace.single q (1 : ℝ)]) *
            tensorComp f (Function.update idx j₀ q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hfc q, snoc2_castAdd, snoc2_natAdd]; ring
    _ = ∑ q : Fin (n + 1), (if idx j₀ = q then (1 : ℂ) else 0) *
          tensorComp f (Function.update idx j₀ q) := by
        refine Finset.sum_congr rfl fun q _ ↦ by rw [minkowski_weight_mul_eq hc (idx j₀) q]
    _ = tensorComp f (Function.update idx j₀ (idx j₀)) := by
        rw [Finset.sum_eq_single (idx j₀)]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = tensorComp f idx := by simp

private lemma JOp_symProd_minkowski_mixed_rev {n m' : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m']→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m')
    (idx : Fin m' → Fin (n + 1)) (j₀ : Fin m') (k : Fin 2) :
    (∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
      (tensorComp f (fun j ↦ snoc2 idx q q
        (pairSwap (Fin.natAdd m' k) (Fin.castAdd 2 j₀) (Fin.castAdd 2 j))) *
        minkowskiTensor n (1 / c)
          ![EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k)) (1 : ℝ),
            EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₀)) (1 : ℝ)])) =
      tensorComp f idx := by
  have hne : Fin.natAdd m' k ≠ Fin.castAdd 2 j₀ := natAdd_ne_castAdd k j₀
  have hsym_pair : ∀ q : Fin (n + 1),
      tensorComp f (fun j ↦ snoc2 idx q q
        (pairSwap (Fin.natAdd m' k) (Fin.castAdd 2 j₀) (Fin.castAdd 2 j))) =
      tensorComp f (fun j ↦ snoc2 idx q q
        (pairSwap (Fin.castAdd 2 j₀) (Fin.natAdd m' k) (Fin.castAdd 2 j))) := fun q ↦
    tensorComp_comp_eq_of_bij_range hf (snoc2 idx q q)
      (pairSwap_castAdd_injective _ _) (pairSwap_castAdd_injective _ _) (fun i ↦ by
        rw [mem_range_pairSwap_castAdd hne i, mem_range_pairSwap_castAdd hne.symm i]
        exact and_comm)
  have hsym_g : ∀ a b : Fin (n + 1),
      minkowskiTensor n (1 / c)
        ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] =
      minkowskiTensor n (1 / c)
        ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single a (1 : ℝ)] := fun a b ↦ by
    rw [minkowskiTensor_basis, minkowskiTensor_basis]
    by_cases hab : a = b <;> simp [hab, Ne.symm]
  calc
    _ = ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
        (tensorComp f (fun j ↦ snoc2 idx q q
          (pairSwap (Fin.castAdd 2 j₀) (Fin.natAdd m' k) (Fin.castAdd 2 j))) *
          minkowskiTensor n (1 / c)
            ![EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₀)) (1 : ℝ),
              EuclideanSpace.single (snoc2 idx q q (Fin.natAdd m' k)) (1 : ℝ)]) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [hsym_pair q, hsym_g]
    _ = tensorComp f idx := JOp_symProd_minkowski_mixed hc hf idx j₀ k

private lemma JOp_symProd_minkowski_inner {n r : ℕ} (c : ℝ)
    {f : (Spacetime n) [×(r + 2)]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) (r + 2))
    (idx : Fin (r + 2) → Fin (n + 1)) :
    ∑ j₁ : Fin (r + 2), ∑ j₂ : Fin (r + 2),
        (if Fin.castAdd 2 j₁ = Fin.castAdd 2 j₂ then (0 : ℂ) else
          ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
            (tensorComp f (fun j ↦ snoc2 idx q q
              (pairSwap (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂) (Fin.castAdd 2 j))) *
              minkowskiTensor n (1 / c)
                ![EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₁)) (1 : ℝ),
                  EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₂)) (1 : ℝ)])) =
      ((r + 2 : ℂ) * (r + 1 : ℂ)) *
        tensorComp (symProd (minkowskiTensor n (1 / c)) (JOp n c r f)) idx := by
  have hJsym := JOp_mem_symmetricTensorSpace n c r hf
  rw [tensorComp_apply, symProd_apply_eq_sum_pairs (minkowskiTensor n (1 / c)) hJsym]
  have hr : ((r + 2 : ℂ) * (r + 1 : ℂ)) ≠ 0 := mul_ne_zero (by norm_cast) (by norm_cast)
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · have hcj : Fin.castAdd 2 j₁ ≠ Fin.castAdd 2 j₂ :=
      fun h ↦ hj (Fin.castAdd_injective (r + 2) 2 h)
    simp only [hj, hcj, ↓reduceIte]
    have hfc : ∀ q : Fin (n + 1),
        tensorComp f (fun j ↦ snoc2 idx q q
          (pairSwap (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂) (Fin.castAdd 2 j))) =
          tensorComp f (snoc2 (fun j ↦ idx (pairSwap j₁ j₂ (Fin.castAdd 2 j))) q q) := fun q ↦ by
      let eBase : Fin r → Fin (r + 4) := fun p ↦ Fin.castAdd 2 (pairSwap j₁ j₂ (Fin.castAdd 2 p))
      let e₂ : Fin (r + 2) → Fin (r + 4) :=
        snoc2 eBase (Fin.natAdd (r + 2) (0 : Fin 2) : Fin (r + 4))
          (Fin.natAdd (r + 2) (1 : Fin 2) : Fin (r + 4))
      have heBase : Function.Injective eBase := fun a b h ↦
        pairSwap_castAdd_injective j₁ j₂ (Fin.castAdd_injective (r + 2) 2 h)
      have he₂ : Function.Injective e₂ := snoc2_injective heBase (by simp [Fin.ext_iff])
        (fun p ↦ castAdd_ne_natAdd _ 0) (fun p ↦ castAdd_ne_natAdd _ 1)
      have hres := tensorComp_comp_eq_of_bij_range hf (snoc2 idx q q)
        (pairSwap_castAdd_injective (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂)) he₂ (fun i ↦ by
          rw [mem_range_pairSwap_castAdd hcj i, mem_range_snoc2]
          constructor
          · rintro ⟨hi1, hi2⟩
            rcases fin_add_cases i with ⟨i', rfl⟩ | rfl | rfl
            · left
              have hi'1 : i' ≠ j₁ := fun h ↦ hi1 (congrArg (Fin.castAdd 2) h)
              have hi'2 : i' ≠ j₂ := fun h ↦ hi2 (congrArg (Fin.castAdd 2) h)
              obtain ⟨p, hp⟩ := (mem_range_pairSwap_castAdd hj i').mpr ⟨hi'1, hi'2⟩
              exact ⟨p, by simp [eBase, hp]⟩
            · right; left; rfl
            · right; right; rfl
          · rintro (⟨p, rfl⟩ | rfl | rfl)
            · have hrng := (mem_range_pairSwap_castAdd hj
                (pairSwap j₁ j₂ (Fin.castAdd 2 p))).mp ⟨p, rfl⟩
              exact ⟨fun h ↦ hrng.1 (Fin.castAdd_injective (r + 2) 2 h),
                fun h ↦ hrng.2 (Fin.castAdd_injective (r + 2) 2 h)⟩
            · exact ⟨natAdd_ne_castAdd 0 j₁, natAdd_ne_castAdd 0 j₂⟩
            · exact ⟨natAdd_ne_castAdd 1 j₁, natAdd_ne_castAdd 1 j₂⟩)
      have hcomp : snoc2 idx q q ∘ e₂ =
          snoc2 (fun p ↦ idx (pairSwap j₁ j₂ (Fin.castAdd 2 p))) q q := funext fun a ↦ by
        rw [Function.comp_apply]; dsimp only [e₂]
        rcases fin_add_cases a with ⟨p, rfl⟩ | rfl | rfl
        · rw [snoc2_castAdd, snoc2_castAdd, snoc2_castAdd]
        · rw [snoc2_natAdd_zero, snoc2_natAdd_zero, snoc2_natAdd_zero]
        · rw [snoc2_natAdd_one, snoc2_natAdd_one, snoc2_natAdd_one]
      rwa [Function.comp_def, hcomp] at hres
    calc
      _ = (∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
            tensorComp f (snoc2 (fun p ↦ idx (pairSwap j₁ j₂ (Fin.castAdd 2 p))) q q)) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (idx j₁) (1 : ℝ),
                EuclideanSpace.single (idx j₂) (1 : ℝ)] := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hfc q, snoc2_castAdd, snoc2_castAdd]; ring
      _ = tensorComp (JOp n c r f) (fun p ↦ idx (pairSwap j₁ j₂ (Fin.castAdd 2 p))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (idx j₁) (1 : ℝ),
                EuclideanSpace.single (idx j₂) (1 : ℝ)] := by
          rw [← JOp_tensorComp_weighted]
      _ = _ := by rw [tensorComp_apply]

private lemma JOp_symProd_minkowski_split {n m' : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m']→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m')
    (idx : Fin m' → Fin (n + 1)) :
    tensorComp (JOp n c m' (symProd (minkowskiTensor n (1 / c)) f)) idx =
      (((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) *
        ((∑ j₁ : Fin m', ∑ j₂ : Fin m',
            if Fin.castAdd 2 j₁ = Fin.castAdd 2 j₂ then (0 : ℂ) else
              ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
                (tensorComp f (fun j ↦ snoc2 idx q q
                  (pairSwap (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂) (Fin.castAdd 2 j))) *
                  minkowskiTensor n (1 / c)
                    ![EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₁)) (1 : ℝ),
                      EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₂)) (1 : ℝ)])) +
          2 * (n + 2 * m' + 1 : ℂ) * tensorComp f idx) := by
  rw [JOp_tensorComp_weighted]
  simp_rw [tensorComp_apply]
  simp_rw [symProd_apply_eq_sum_pairs (minkowskiTensor n (1 / c)) hf]
  simp_rw [← tensorComp_apply]
  have hfactor : ∀ q : Fin (n + 1), ∀ S : ℂ,
      (if q = 0 then -((c : ℂ) ^ 2) else 1) * ((((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) * S) =
        (((m' + 2 : ℂ) * (m' + 1 : ℂ))⁻¹) * ((if q = 0 then -((c : ℂ) ^ 2) else 1) * S) :=
    fun q S ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_swap_three]
  let G : Fin (m' + 2) → Fin (m' + 2) → ℂ := fun a b ↦
    if a = b then (0 : ℂ) else
      ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
        (tensorComp f (fun j ↦ snoc2 idx q q (pairSwap a b (Fin.castAdd 2 j))) *
          minkowskiTensor n (1 / c)
            ![EuclideanSpace.single (snoc2 idx q q a) (1 : ℝ),
              EuclideanSpace.single (snoc2 idx q q b) (1 : ℝ)])
  have hpull : ∀ a b : Fin (m' + 2),
      (∑ q : Fin (n + 1), if a = b then (0 : ℂ) else
        (if q = 0 then -((c : ℂ) ^ 2) else 1) *
          (tensorComp f (fun j ↦ snoc2 idx q q (pairSwap a b (Fin.castAdd 2 j))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (snoc2 idx q q a) (1 : ℝ),
                EuclideanSpace.single (snoc2 idx q q b) (1 : ℝ)])) = G a b := fun a b ↦ by
    dsimp only [G]
    by_cases h : a = b <;> simp [h]
  have hpull_sum :
      (∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2), ∑ q : Fin (n + 1), if a = b then (0 : ℂ) else
        (if q = 0 then -((c : ℂ) ^ 2) else 1) *
          (tensorComp f (fun j ↦ snoc2 idx q q (pairSwap a b (Fin.castAdd 2 j))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (snoc2 idx q q a) (1 : ℝ),
                EuclideanSpace.single (snoc2 idx q q b) (1 : ℝ)])) =
        ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2), G a b :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hpull a b
  rw [hpull_sum, sum_add_two_pairs G]
  have ht1 : ∀ j₀ : Fin m', ∀ k : Fin 2,
      G (Fin.castAdd 2 j₀) (Fin.natAdd m' k) = tensorComp f idx := fun j₀ k ↦ by
    dsimp only [G]
    simp only [castAdd_ne_natAdd, ↓reduceIte]
    exact JOp_symProd_minkowski_mixed hc hf idx j₀ k
  have ht2 : ∀ k : Fin 2, ∀ j₀ : Fin m',
      G (Fin.natAdd m' k) (Fin.castAdd 2 j₀) = tensorComp f idx := fun k j₀ ↦ by
    dsimp only [G]
    simp only [natAdd_ne_castAdd, ↓reduceIte]
    exact JOp_symProd_minkowski_mixed_rev hc hf idx j₀ k
  have hm1 : (∑ j₀ : Fin m', ∑ k : Fin 2, G (Fin.castAdd 2 j₀) (Fin.natAdd m' k)) =
      (2 * m' : ℂ) * tensorComp f idx := by
    simp_rw [ht1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hm2 : (∑ k : Fin 2, ∑ j₀ : Fin m', G (Fin.natAdd m' k) (Fin.castAdd 2 j₀)) =
      (2 * m' : ℂ) * tensorComp f idx := by
    simp_rw [ht2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have houter : (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, G (Fin.natAdd m' k₁) (Fin.natAdd m' k₂)) =
      2 * (n + 1 : ℂ) * tensorComp f idx :=
    JOp_symProd_minkowski_outer hc hf idx
  rw [hm1, hm2, houter]
  dsimp only [G]
  ring

/-- Repaired commutator for ranks `m' = 0, 1` (`m = m' + 2 = 2, 3`), where `m - 2 ≤ 1`. -/
theorem JOp_symProd_minkowski_zero_one {n m' : ℕ} (hm' : m' ≤ 1) {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m']→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m') :
    JOp n c m' (symProd (minkowskiTensor n (1 / c)) f) =
      (((Nat.choose (m' + 2) 2 : ℂ)⁻¹) * (n + 2 * m' + 1 : ℂ)) • f := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  rw [JOp_symProd_minkowski_split hc hf idx]
  have hinner : (∑ j₁ : Fin m', ∑ j₂ : Fin m',
      if Fin.castAdd 2 j₁ = Fin.castAdd 2 j₂ then (0 : ℂ) else
        ∑ q : Fin (n + 1), (if q = 0 then -((c : ℂ) ^ 2) else 1) *
          (tensorComp f (fun j ↦ snoc2 idx q q
            (pairSwap (Fin.castAdd 2 j₁) (Fin.castAdd 2 j₂) (Fin.castAdd 2 j))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₁)) (1 : ℝ),
                EuclideanSpace.single (snoc2 idx q q (Fin.castAdd 2 j₂)) (1 : ℝ)])) = 0 := by
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_
    have hj : j₁ = j₂ := Fin.ext (by omega)
    simp [hj]
  rw [hinner, zero_add, tensorComp_smul, Pi.smul_apply, smul_eq_mul, choose_two_add_two_inv]
  ring

/-- Repaired commutator for ranks `m' = r + 2` (`m = r + 4`):
`J (i_{g_{1/c}} f) = C(r+4,2)^{-1} C(r+2,2) i_{g_{1/c}} (J f) + C(r+4,2)^{-1} (n + 2r + 5) f`. -/
theorem JOp_symProd_minkowski_commutator {n r : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×(r + 2)]→L[ℝ] ℂ}
    (hf : f ∈ SymmetricTensorSpace (Spacetime n) (r + 2)) :
    JOp n c (r + 2) (symProd (minkowskiTensor n (1 / c)) f) =
      ((Nat.choose (r + 4) 2 : ℂ)⁻¹ * (Nat.choose (r + 2) 2 : ℂ)) •
        symProd (minkowskiTensor n (1 / c)) (JOp n c r f) +
      ((Nat.choose (r + 4) 2 : ℂ)⁻¹ * (n + 2 * (r + 2) + 1 : ℂ)) • f := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  rw [JOp_symProd_minkowski_split hc hf idx, JOp_symProd_minkowski_inner c hf idx]
  rw [tensorComp_add, tensorComp_smul, tensorComp_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hr2 : (Nat.choose (r + 2) 2 : ℂ) = 2⁻¹ * (((r : ℂ) + 2) * ((r : ℂ) + 1)) := by
    have hinv := choose_two_add_two_inv r
    have hne : (Nat.choose (r + 2) 2 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, inv_zero] at hinv
      have hne1 : (2 : ℂ) * (((r : ℂ) + 2) * ((r : ℂ) + 1))⁻¹ ≠ 0 :=
        mul_ne_zero two_ne_zero (inv_ne_zero (mul_ne_zero (by norm_cast) (by norm_cast)))
      exact hne1 hinv.symm
    have hmul := congrArg Inv.inv hinv
    rw [inv_inv, mul_inv, inv_inv] at hmul
    exact hmul
  rw [choose_two_add_two_inv (r + 2), hr2]
  push_cast
  ring

/-- Source erratum counterexample: the literal un-repaired source constant `n + m - 1` fails at
`n = 2, m = 3, c = 1`. -/
theorem lem_commutator_literal_false :
    let f₁ : (Spacetime 2) [×1]→L[ℝ] ℂ :=
      { toFun := fun v ↦ (v 0 0 : ℂ)
        map_update_add' := fun v i x y ↦ by
          have hi : i = 0 := Fin.ext (by omega)
          subst hi; simp [Function.update_self]
        map_update_smul' := fun v i r x ↦ by
          have hi : i = 0 := Fin.ext (by omega)
          subst hi; simp [Function.update_self, Complex.real_smul]
        cont := (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 0).comp
          (continuous_apply 0))) }
    f₁ ∈ SymmetricTensorSpace (Spacetime 2) 1 ∧
      ∀ u : (Spacetime 2) [×1]→L[ℝ] ℂ,
        JOp 2 1 1 (symProd (minkowskiTensor 2 1) f₁) ≠
          ((Nat.choose 3 2 : ℂ)⁻¹ * (Nat.choose 1 2 : ℂ)) • u +
            ((Nat.choose 3 2 : ℂ)⁻¹ * (2 + 3 - 1 : ℂ)) • f₁ := by
  intro f₁
  have hsym : f₁ ∈ SymmetricTensorSpace (Spacetime 2) 1 := by
    rw [mem_symmetricTensorSpace_iff]
    intro σ v
    have h0 : σ 0 = 0 := Fin.ext (by omega)
    change (v (σ 0) 0 : ℂ) = (v 0 0 : ℂ)
    rw [h0]
  refine ⟨hsym, fun u heq ↦ ?_⟩
  have hLHS := JOp_symProd_minkowski_zero_one (n := 2) (m' := 1) (le_refl 1) (c := 1) one_ne_zero
    hsym
  simp only [one_div, inv_one] at hLHS
  rw [hLHS] at heq
  have hc12 : Nat.choose 1 2 = 0 := by decide
  have hc32 : Nat.choose 3 2 = 3 := by decide
  rw [hc12, hc32] at heq
  have heval := congrArg (fun T ↦ T ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ)]) heq
  simp only [smul_apply, smul_eq_mul, Nat.cast_zero, mul_zero, zero_smul, zero_add] at heval
  have hf1 : f₁ ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ)] = 1 := by
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 : ℂ) = 1
    simp [EuclideanSpace.single]
  rw [hf1] at heval
  norm_num at heval

/-- Source erratum counterexample at rank `m = 4` (`m - 2 = 2`, `n = 2, c = 1`), where
`J f^{(m-2)}` is defined and non-zero. -/
theorem lem_commutator_literal_false_four :
    let f₂ : (Spacetime 2) [×2]→L[ℝ] ℂ := minkowskiTensor 2 1
    f₂ ∈ SymmetricTensorSpace (Spacetime 2) 2 ∧
      JOp 2 1 2 (symProd (minkowskiTensor 2 1) f₂) ≠
        ((Nat.choose 4 2 : ℂ)⁻¹ * (Nat.choose 2 2 : ℂ)) •
          symProd (minkowskiTensor 2 1) (JOp 2 1 0 f₂) +
        ((Nat.choose 4 2 : ℂ)⁻¹ * (2 + 4 - 1 : ℂ)) • f₂ := by
  intro f₂
  have hpair : ∀ a b : Fin 3,
      (fun j : Fin 2 ↦ EuclideanSpace.single (![a, b] j) (1 : ℝ)) =
        ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] :=
    fun a b ↦ by ext j i; fin_cases j <;> rfl
  have hsym : f₂ ∈ SymmetricTensorSpace (Spacetime 2) 2 := by
    rw [tensorComp_sym_iff]
    intro σ idx
    by_cases h0 : σ 0 = 0 <;> by_cases h1 : σ 1 = 0
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · have h1' : σ 1 = 1 := Fin.ext (by omega)
      have hid : idx ∘ σ = idx := by ext j; fin_cases j <;> simp [h0, h1']
      rw [hid]
    · have h0' : σ 0 = 1 := Fin.ext (by omega)
      have hswap : idx ∘ σ = ![idx 1, idx 0] := by ext j; fin_cases j <;> simp [h0', h1]
      have hidx : idx = ![idx 0, idx 1] := by ext j; fin_cases j <;> simp
      rw [hswap]; conv_rhs => rw [hidx]
      simp only [f₂, tensorComp_apply]
      rw [hpair, hpair, minkowskiTensor_basis, minkowskiTensor_basis]
      by_cases he : idx 1 = idx 0 <;> simp [he, Ne.symm]
    · have h0' : σ 0 = 1 := Fin.ext (by omega)
      have h1' : σ 1 = 1 := Fin.ext (by omega)
      exact absurd (σ.injective (h0'.trans h1'.symm)) (by decide)
  refine ⟨hsym, fun heq ↦ ?_⟩
  have hLHS := JOp_symProd_minkowski_commutator (n := 2) (r := 0) (c := 1) one_ne_zero hsym
  simp only [one_div, inv_one] at hLHS
  rw [hLHS] at heq
  have hf2 : tensorComp f₂ (fun _ ↦ 0) = -1 := by
    rw [tensorComp_apply, show (fun _ : Fin 2 ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ)] from by ext j i; fin_cases j <;> rfl,
      minkowskiTensor_basis]
    simp
  have hJ0 : tensorComp (JOp 2 1 0 f₂) Fin.elim0 = 3 := by
    have hsnoc : ∀ k : Fin 3,
        (fun j : Fin 2 ↦ EuclideanSpace.single
          (snoc2 (Fin.elim0 : Fin 0 → Fin 3) k k j) (1 : ℝ)) =
          ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single k (1 : ℝ)] := fun k ↦ by
      ext j i; fin_cases j
      · change (EuclideanSpace.single (snoc2 (Fin.elim0 : Fin 0 → Fin 3) k k (Fin.natAdd 0 0))
          (1 : ℝ) : Spacetime 2) i = _
        rw [snoc2_natAdd_zero]; rfl
      · change (EuclideanSpace.single (snoc2 (Fin.elim0 : Fin 0 → Fin 3) k k (Fin.natAdd 0 1))
          (1 : ℝ) : Spacetime 2) i = _
        rw [snoc2_natAdd_one]; rfl
    rw [JOp_tensorComp_apply]
    simp only [f₂, tensorComp_apply, Fin.sum_univ_two]
    change -((1 : ℂ) ^ 2) * f₂ (fun j ↦ EuclideanSpace.single
        (snoc2 (Fin.elim0 : Fin 0 → Fin 3) 0 0 j) (1 : ℝ)) +
      (f₂ (fun j ↦ EuclideanSpace.single (snoc2 (Fin.elim0 : Fin 0 → Fin 3) 1 1 j) (1 : ℝ)) +
        f₂ (fun j ↦ EuclideanSpace.single (snoc2 (Fin.elim0 : Fin 0 → Fin 3) 2 2 j) (1 : ℝ))) = 3
    rw [hsnoc 0, hsnoc 1, hsnoc 2, minkowskiTensor_basis, minkowskiTensor_basis,
      minkowskiTensor_basis]
    norm_num
  have hsymJ : tensorComp (symProd (minkowskiTensor 2 1) (JOp 2 1 0 f₂)) (fun _ ↦ 0) = -3 := by
    rw [tensorComp_apply, symProd_apply]
    have hJ' : JOp 2 1 0 f₂ (fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 3 := by
      rw [show (fun _ : Fin 0 ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
          fun j ↦ EuclideanSpace.single (Fin.elim0 j) (1 : ℝ) from funext fun j ↦ Fin.elim0 j,
        ← tensorComp_apply, hJ0]
    have hg0 : minkowskiTensor 2 1 (fun _ ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = -1 := by
      rw [← tensorComp_apply]; exact hf2
    simp only [hJ', hg0, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  have heval := congrArg (fun T ↦ tensorComp T (fun _ ↦ 0)) heq
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h22 : Nat.choose 2 2 = 1 := by decide
  simp only [tensorComp_add, tensorComp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf2,
    hsymJ, h42, h22] at heval
  norm_num at heval

private lemma card_filter_snoc2_castAdd {m n : ℕ} (idx : Fin m → Fin (n + 1))
    {z : Fin (n + 1)} (hz : z ≠ 0) :
    (Finset.univ.filter fun j : Fin m ↦ idx j = z).card =
      (Finset.univ.filter fun i : Fin (m + 2) ↦ snoc2 idx 0 0 i = z).card := by
  rw [← Finset.card_image_of_injective _ (Fin.castAdd_injective m 2)]
  congr 1; ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; rwa [snoc2_castAdd]
  · intro hzi
    rcases fin_add_cases i with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨j, by rwa [snoc2_castAdd] at hzi, rfl⟩
    · rw [snoc2_natAdd_zero] at hzi; exact absurd hzi.symm hz
    · rw [snoc2_natAdd_one] at hzi; exact absurd hzi.symm hz

private lemma card_filter_snoc2_ne_zero {m n : ℕ} (idx : Fin m → Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin m ↦ idx j ≠ 0).card =
      (Finset.univ.filter fun i : Fin (m + 2) ↦ snoc2 idx 0 0 i ≠ 0).card := by
  rw [← Finset.card_image_of_injective _ (Fin.castAdd_injective m 2)]
  congr 1; ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; rwa [snoc2_castAdd]
  · intro hi0
    rcases fin_add_cases i with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨j, by rwa [snoc2_castAdd] at hi0, rfl⟩
    · rw [snoc2_natAdd_zero] at hi0; exact absurd rfl hi0
    · rw [snoc2_natAdd_one] at hi0; exact absurd rfl hi0

/-- Injectivity of `symProd (minkowskiTensor n (1 / c))` (`lem_commutator` part 2). -/
theorem eq_zero_of_symProd_minkowski_eq_zero {n m : ℕ} {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×m]→L[ℝ] ℂ} (hf : f ∈ SymmetricTensorSpace (Spacetime n) m)
    (h0 : symProd (minkowskiTensor n (1 / c)) f = 0) :
    f = 0 := by
  refine tensorComp_ext (funext fun idx ↦ ?_)
  rw [tensorComp_zero, Pi.zero_apply]
  suffices hmain : ∀ k : ℕ, ∀ idx : Fin m → Fin (n + 1),
      (Finset.univ.filter fun j : Fin m ↦ idx j ≠ 0).card = k → tensorComp f idx = 0 from
    hmain _ idx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro idx hk
    let idx' : Fin (m + 2) → Fin (n + 1) := snoc2 idx 0 0
    have hcomp0 : tensorComp (symProd (minkowskiTensor n (1 / c)) f) idx' = 0 := by
      rw [h0, tensorComp_zero]; rfl
    rw [tensorComp_apply, symProd_apply_eq_sum_pairs (minkowskiTensor n (1 / c)) hf] at hcomp0
    simp only [← tensorComp_apply] at hcomp0
    have hm12 : ((m + 2 : ℂ) * (m + 1 : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (by norm_cast) (by norm_cast))
    have hsum0 : ∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
        (if a = b then (0 : ℂ) else
          tensorComp f (fun j ↦ idx' (pairSwap a b (Fin.castAdd 2 j))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (idx' a) (1 : ℝ),
                EuclideanSpace.single (idx' b) (1 : ℝ)]) = 0 :=
      (mul_eq_zero.mp hcomp0).resolve_left hm12
    have hzero_pair : ∀ a b : Fin (m + 2), a ≠ b → idx' a = 0 → idx' b = 0 →
        tensorComp f (fun j ↦ idx' (pairSwap a b (Fin.castAdd 2 j))) = tensorComp f idx := by
      intro a b hab ha0 hb0
      refine tensorComp_eq_of_fiber_card hf fun y ↦ ?_
      have hcard_nz : ∀ z : Fin (n + 1), z ≠ 0 →
          (Finset.univ.filter fun j : Fin m ↦ idx' (pairSwap a b (Fin.castAdd 2 j)) = z).card =
            (Finset.univ.filter fun j : Fin m ↦ idx j = z).card := fun z hz ↦ by
        rw [← Finset.card_image_of_injective _ (pairSwap_castAdd_injective a b)]
        have himg₁ : (Finset.univ.filter fun j : Fin m ↦
              idx' (pairSwap a b (Fin.castAdd 2 j)) = z).image
                (fun j ↦ pairSwap a b (Fin.castAdd 2 j)) =
            Finset.univ.filter fun i : Fin (m + 2) ↦ idx' i = z := by
          ext i
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hzi
            have hia : i ≠ a := fun h ↦ hz (by simpa [h, ha0] using hzi.symm)
            have hib : i ≠ b := fun h ↦ hz (by simpa [h, hb0] using hzi.symm)
            obtain ⟨j, hj⟩ := (mem_range_pairSwap_castAdd hab i).mpr ⟨hia, hib⟩
            exact ⟨j, by simpa [hj] using hzi, hj⟩
        rw [himg₁, ← card_filter_snoc2_castAdd idx hz]
      by_cases hy : y = 0
      · subst hy
        have htot₁ : (Finset.univ.filter fun j : Fin m ↦
              idx' (pairSwap a b (Fin.castAdd 2 j)) = 0).card +
            (Finset.univ.filter fun j : Fin m ↦
              idx' (pairSwap a b (Fin.castAdd 2 j)) ≠ 0).card = m := by
          simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun j : Fin m ↦ idx' (pairSwap a b (Fin.castAdd 2 j)) = 0)
        have htot₂ : (Finset.univ.filter fun j : Fin m ↦ idx j = 0).card +
            (Finset.univ.filter fun j : Fin m ↦ idx j ≠ 0).card = m := by
          simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun j : Fin m ↦ idx j = 0)
        have hsub : ∀ f' : Fin m → Fin (n + 1),
            (Finset.univ.filter fun j : Fin m ↦ f' j ≠ 0).card =
              ∑ z ∈ Finset.univ.erase (0 : Fin (n + 1)),
                (Finset.univ.filter fun j : Fin m ↦ f' j = z).card := fun f' ↦ by
          rw [← Finset.card_biUnion]
          · congr 1; ext j; simp [Finset.mem_biUnion, Finset.mem_erase]
          · intro z₁ _ z₂ _ hz
            exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
              exact hz (hj1.symm.trans hj2)
        have hne_sum :
            (Finset.univ.filter fun j : Fin m ↦ idx' (pairSwap a b (Fin.castAdd 2 j)) ≠ 0).card =
              (Finset.univ.filter fun j : Fin m ↦ idx j ≠ 0).card := by
          rw [hsub, hsub]
          exact Finset.sum_congr rfl fun z hz ↦ hcard_nz z (Finset.ne_of_mem_erase hz)
        omega
      · exact hcard_nz y hy
    have hterm : ∀ a b : Fin (m + 2),
        (if a = b then (0 : ℂ) else
          tensorComp f (fun j ↦ idx' (pairSwap a b (Fin.castAdd 2 j))) *
            minkowskiTensor n (1 / c)
              ![EuclideanSpace.single (idx' a) (1 : ℝ),
                EuclideanSpace.single (idx' b) (1 : ℝ)]) =
          if (a ≠ b ∧ idx' a = 0 ∧ idx' b = 0) then
            -((1 / c : ℂ) ^ 2) * tensorComp f idx
          else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        by_cases hidx_eq : idx' a = idx' b
        · by_cases ha0 : idx' a = 0
          · have hb0 : idx' b = 0 := hidx_eq.symm.trans ha0
            simp only [hab, ne_eq, not_false_eq_true, ha0, hb0, and_self, ↓reduceIte]
            rw [hzero_pair a b hab ha0 hb0, minkowskiTensor_basis]
            simp [mul_comm]
          · have hb0 : idx' b ≠ 0 := by rw [← hidx_eq]; exact ha0
            simp only [hab, ne_eq, not_false_eq_true, ha0, hb0, and_false, ↓reduceIte]
            let idx'' : Fin m → Fin (n + 1) := fun j ↦ idx' (pairSwap a b (Fin.castAdd 2 j))
            have hlt_k : (Finset.univ.filter fun j : Fin m ↦ idx'' j ≠ 0).card < k := by
              have hdisj : Disjoint
                  ((Finset.univ.filter fun j : Fin m ↦ idx'' j ≠ 0).image
                    (fun j ↦ pairSwap a b (Fin.castAdd 2 j)))
                  ({a, b} : Finset (Fin (m + 2))) :=
                Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
                  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
                  rcases hi1 with ⟨j, _, rfl⟩
                  have hr := (mem_range_pairSwap_castAdd hab (pairSwap a b (Fin.castAdd 2 j))).mp
                    ⟨j, rfl⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hi2
                  rcases hi2 with h | h <;> [exact hr.1 h; exact hr.2 h]
              have hsub : (Finset.univ.filter fun j : Fin m ↦ idx'' j ≠ 0).image
                    (fun j ↦ pairSwap a b (Fin.castAdd 2 j)) ∪ {a, b} ⊆
                  Finset.univ.filter fun i : Fin (m + 2) ↦ idx' i ≠ 0 := fun i hi ↦ by
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
                rcases hi with ⟨j, hj, rfl⟩ | (rfl | rfl) <;> [exact hj; exact ha0; exact hb0]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (pairSwap_castAdd_injective a b),
                Finset.card_pair hab, ← card_filter_snoc2_ne_zero idx, hk] at hcard
              omega
            rw [ih _ hlt_k idx'' rfl, zero_mul]
        · have ha_or : ¬ (a ≠ b ∧ idx' a = 0 ∧ idx' b = 0) :=
            fun h ↦ hidx_eq (h.2.1.trans h.2.2.symm)
          simp only [ha_or, ↓reduceIte]
          rw [minkowskiTensor_basis]
          simp [hidx_eq]
    simp_rw [hterm] at hsum0
    have hcount : 0 < (Finset.univ.filter
        (fun p : Fin (m + 2) × Fin (m + 2) ↦ p.1 ≠ p.2 ∧ idx' p.1 = 0 ∧ idx' p.2 = 0)).card := by
      refine Finset.card_pos.mpr ⟨(Fin.natAdd m 0, Fin.natAdd m 1), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx', snoc2_natAdd_zero,
        snoc2_natAdd_one, and_self, and_true]
      intro h; have := congrArg Fin.val h; simp at this
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum0
    have hcoeff : ((Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) ↦
        p.1 ≠ p.2 ∧ idx' p.1 = 0 ∧ idx' p.2 = 0)).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hcount.ne'
    have hc1 : -((1 / c : ℂ) ^ 2) ≠ 0 := by
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      simp [hc']
    have hprod0 := (mul_eq_zero.mp hsum0).resolve_left hcoeff
    exact (mul_eq_zero.mp hprod0).resolve_left hc1

theorem eq_zero_of_symProdSub_minkowski_eq_zero {n m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : c ≠ 0)
    {f : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ}
    (hf : f ∈ SymmetricTensorSpace (Spacetime n) (m - 2))
    (h0 : symProdSub hm (minkowskiTensor n (1 / c)) f = 0) :
    f = 0 := by
  refine eq_zero_of_symProd_minkowski_eq_zero hc hf ?_
  ext v
  have h0v := congrArg (fun T ↦ T (v ∘ (finCongr (by omega : m - 2 + 2 = m)).symm)) h0
  rw [symProdSub_apply] at h0v
  have hcomp : (v ∘ (finCongr (by omega : m - 2 + 2 = m)).symm) ∘
      finCongr (by omega : m - 2 + 2 = m) = v :=
    funext fun i ↦ congrArg v (Fin.ext rfl)
  rw [hcomp] at h0v
  exact h0v

end CommutatorAndInjectivity

end Papers.arxiv_2510_18450
