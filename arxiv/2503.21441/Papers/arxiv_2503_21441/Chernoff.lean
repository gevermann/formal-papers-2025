module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PropertyTesting.DenseGraph.Canonical
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Powerset

/-!
# Hypergeometric Chernoff Bound and Uniform Subset Sampling Bridges

This module proves Lemma `lem:chernoff` (`main.tex:300-308`) for the hypergeometric distribution
`TauCeti.Probability.hypergeometricMeasure`, together with Hoeffding's convex domination theorem
for sampling without replacement, a Chebyshev lower-tail bound from `TauCeti`'s exact variance
formula, and the permutation-to-subset bridge for `Cslib.DenseGraphTesting.canonicalTester`.

## Main results

* `Papers.arxiv_2503_21441.sum_powersetCard_le_sum_pi_of_convex`: Hoeffding's convex domination
  comparing uniform sampling without replacement to uniform sampling with replacement.
* `Papers.arxiv_2503_21441.hypergeometric_mgf_le`: MGF upper bound
  `E[exp(t X)] ≤ exp(μ (exp t - 1))` for `X ~ H(N, K, n)`.
* `Papers.arxiv_2503_21441.hypergeometric_chernoff`: Lemma `lem:chernoff` (`main.tex:300-308`),
  `Pr[X ≥ ϑ] ≤ exp(-(ϑ - E[X])² / (ϑ + E[X]))` for all `ϑ ≥ E[X]`.
* `Papers.arxiv_2503_21441.hypergeometric_chebyshev_lower`: lower tail bound via Chebyshev's
  inequality using `TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure`.
* `Papers.arxiv_2503_21441.acceptProb_canonicalTester_eq_powersetCard`: relates the acceptance
  probability of an isomorphism-invariant `Cslib.DenseGraphTesting.canonicalTester` to uniform
  `s`-element vertex subsets.
-/

public section

namespace Papers.arxiv_2503_21441

open Finset MeasureTheory ProbabilityTheory

/-! ### Elementary Exponential/Logarithmic Rate Inequalities -/

section RateInequalities

private theorem log_ge_two_mul_div_two_add {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * δ / (2 + δ) ≤ Real.log (1 + δ) := by
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt h ((1 + x)⁻¹ - 4 / (2 + x) ^ 2) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    have hd2 := ((hasDerivAt_id x).const_mul (2 : ℝ)).div ((hasDerivAt_id x).const_add 2) h2
    have hsub := hd1.sub hd2
    have heq : 1 / (1 + x) - (2 * 1 * (2 + id x) - 2 * id x * 1) / (2 + id x) ^ 2 =
        (1 + x)⁻¹ - 4 / (2 + x) ^ 2 := by
      simp only [id_eq]
      field_simp [h1, h2]
      ring
    rw [heq] at hsub
    exact hsub
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < 2 + x := by linarith
      have hdiff : (1 + x)⁻¹ - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
        field_simp [h1.ne', h2.ne']
        ring
      rw [hdiff]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hδ hδ
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hle
  linarith

private theorem chernoff_rate_ge {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (Real.log (1 + x) - (x ^ 2 + 4 * x) / (2 + x) ^ 2) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 2 + x ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1
    have hd_mul := ((hasDerivAt_id x).const_add 1).mul hd_log
    have hd_q := (hasDerivAt_pow 2 x).div ((hasDerivAt_id x).const_add 2) h2
    have hall := (hd_mul.sub (hasDerivAt_id x)).sub hd_q
    have heq : 1 * Real.log (1 + x) + (1 + id x) * (1 / (1 + x)) - 1 -
        ((2 : ℕ) * x ^ (2 - 1) * (2 + id x) - x ^ 2 * 1) / (2 + id x) ^ 2 =
        Real.log (1 + x) - (x ^ 2 + 4 * x) / (2 + x) ^ 2 := by
      simp only [id_eq, Nat.cast_ofNat]
      field_simp [h1, h2]
      ring
    rw [heq] at hall
    exact hall
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      have hlog := log_ge_two_mul_div_two_add hx0
      have h2 : 0 < 2 + x := by linarith
      have hdiff : 2 * x / (2 + x) - (x ^ 2 + 4 * x) / (2 + x) ^ 2 = x ^ 2 / (2 + x) ^ 2 := by
        field_simp [h2.ne']
        ring
      have hnn : 0 ≤ x ^ 2 / (2 + x) ^ 2 := by positivity
      linarith
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hδ hδ
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hle
  linarith

end RateInequalities

/-! ### Hoeffding's Convex Domination for Sampling Without Replacement -/

section ConvexDomination

private theorem descFactorial_add_eq (N a b : ℕ) :
    N.descFactorial (a + b) = N.descFactorial a * (N - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : N - (a + b) = N - a - b := (Nat.sub_sub N a b).symm
    rw [hsub]
    ring

/-- Index of the first occurrence of the value `z i` in `z : Fin n → Fin N`. -/
private def firstOcc {N n : ℕ} (z : Fin n → Fin N) (i : Fin n) : Fin n :=
  (Finset.univ.filter fun j ↦ z j = z i).min' ⟨i, by simp⟩

private theorem apply_firstOcc {N n : ℕ} (z : Fin n → Fin N) (i : Fin n) :
    z (firstOcc z i) = z i := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun j ↦ z j = z i) ⟨i, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

private theorem firstOcc_eq_iff {N n : ℕ} (z : Fin n → Fin N) (i j : Fin n) :
    firstOcc z i = firstOcc z j ↔ z i = z j := by
  constructor
  · intro h
    rw [← apply_firstOcc z i, ← apply_firstOcc z j, h]
  · intro h
    simp only [firstOcc, h]

private theorem firstOcc_idem {N n : ℕ} (z : Fin n → Fin N) (i : Fin n) :
    firstOcc z (firstOcc z i) = firstOcc z i :=
  (firstOcc_eq_iff z (firstOcc z i) i).mpr (apply_firstOcc z i)

private theorem firstOcc_comp_embedding {N n : ℕ} (z : Fin n → Fin N) (φ : Fin n ↪ Fin N) :
    firstOcc (fun i ↦ φ (firstOcc z i)) = firstOcc z := by
  funext i
  change (Finset.univ.filter fun j ↦ φ (firstOcc z j) = φ (firstOcc z i)).min' _ =
    (Finset.univ.filter fun j ↦ z j = z i).min' _
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ (firstOcc_eq_iff z j i).mp (φ.injective h),
    fun h ↦ congrArg φ ((firstOcc_eq_iff z j i).mpr h)⟩

private theorem card_fiber_relabel {N n : ℕ} (g : Fin n → Fin N) :
    #((Finset.univ : Finset ((Fin n → Fin N) × (Fin n ↪ Fin N))).filter
        fun p ↦ (fun i ↦ p.2 (firstOcc p.1 i)) = g) =
      N.descFactorial n := by
  classical
  let A : Finset (Fin n) := Finset.univ.image (firstOcc g)
  let B : Finset (Fin N) := Finset.univ.image g
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun a _ ↦ g a) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_image_of_mem g (Finset.mem_univ a)
    · intro a₁ ha₁ a₂ ha₂ heq
      rcases Finset.mem_image.mp ha₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp ha₂ with ⟨i₂, _, rfl⟩
      rw [apply_firstOcc g i₁, apply_firstOcc g i₂] at heq
      exact (firstOcc_eq_iff g i₁ i₂).mpr heq
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      exact ⟨firstOcc g i, Finset.mem_image_of_mem _ (Finset.mem_univ i), apply_firstOcc g i⟩
  let fiber := (Finset.univ : Finset ((Fin n → Fin N) × (Fin n ↪ Fin N))).filter
    fun p ↦ (fun i ↦ p.2 (firstOcc p.1 i)) = g
  have hEquiv :
      {p : (Fin n → Fin N) × (Fin n ↪ Fin N) // p ∈ fiber} ≃
        ({a : Fin n // a ∈ A} ↪ Fin N) × ({a : Fin n // a ∉ A} ↪ {b : Fin N // b ∉ B}) :=
    { toFun := fun ⟨⟨z, φ⟩, hp⟩ ↦
        have hcomp : (fun i ↦ φ (firstOcc z i)) = g := (Finset.mem_filter.mp hp).2
        have hfo : firstOcc z = firstOcc g := by
          rw [← firstOcc_comp_embedding z φ, hcomp]
        have hφA : ∀ a ∈ A, φ a = g a := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          have := congrFun hcomp (firstOcc g i)
          simpa only [hfo, firstOcc_idem] using this
        ( ⟨fun a ↦ z a.1, by
            intro a₁ a₂ heq
            apply Subtype.ext
            have h1 := (firstOcc_eq_iff z a₁.1 a₂.1).mpr heq
            rw [hfo] at h1
            rcases Finset.mem_image.mp a₁.2 with ⟨i₁, _, hi₁⟩
            rcases Finset.mem_image.mp a₂.2 with ⟨i₂, _, hi₂⟩
            rw [← hi₁, ← hi₂, firstOcc_idem, firstOcc_idem] at h1
            rw [← hi₁, ← hi₂, h1]⟩,
          ⟨fun a ↦ ⟨φ a.1, by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            have hmemA : firstOcc g i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have h1 : φ (firstOcc g i) = g (firstOcc g i) := hφA _ hmemA
            rw [apply_firstOcc g i] at h1
            have heq : a.1 = firstOcc g i := φ.injective (hi.symm.trans h1.symm)
            exact a.2 (heq ▸ hmemA)⟩, by
            intro a₁ a₂ heq
            exact Subtype.ext (φ.injective (congrArg Subtype.val heq))⟩ )
      invFun := fun ⟨ψ₁, ψ₂⟩ ↦
        let z : Fin n → Fin N := fun i ↦ ψ₁ ⟨firstOcc g i, Finset.mem_image_of_mem _ (mem_univ i)⟩
        have hfo : firstOcc z = firstOcc g := by
          funext i
          simp only [firstOcc]
          congr 1
          ext j
          simp only [z, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            have hsub := ψ₁.injective h
            exact (firstOcc_eq_iff g j i).mp (congrArg Subtype.val hsub)
          · intro h
            exact congrArg ψ₁ (Subtype.ext ((firstOcc_eq_iff g j i).mpr h))
        let φ : Fin n ↪ Fin N :=
          ⟨fun i ↦ if hi : i ∈ A then g i else (ψ₂ ⟨i, hi⟩).1, by
            intro i₁ i₂ heq
            by_cases h1 : i₁ ∈ A <;> by_cases h2 : i₂ ∈ A
            · simp only [h1, h2, ↓reduceDIte] at heq
              rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
              rw [apply_firstOcc g j₁, apply_firstOcc g j₂] at heq
              exact (firstOcc_eq_iff g j₁ j₂).mpr heq
            · simp only [h1, h2, ↓reduceDIte] at heq
              exfalso
              exact (ψ₂ ⟨i₂, h2⟩).2 (heq ▸ Finset.mem_image_of_mem g (Finset.mem_univ i₁))
            · simp only [h1, h2, ↓reduceDIte] at heq
              exfalso
              exact (ψ₂ ⟨i₁, h1⟩).2 (heq.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i₂))
            · simp only [h1, h2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (ψ₂.injective (Subtype.ext heq))⟩
        ⟨(z, φ), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext i
          have hmemA : firstOcc g i ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          rw [hfo]
          change (if hi : firstOcc g i ∈ A then g (firstOcc g i) else _) = g i
          simp only [hmemA, ↓reduceDIte]
          exact apply_firstOcc g i⟩
      left_inv := by
        rintro ⟨⟨z, φ⟩, hp⟩
        have hcomp : (fun i ↦ φ (firstOcc z i)) = g := (Finset.mem_filter.mp hp).2
        have hfo : firstOcc z = firstOcc g := by
          rw [← firstOcc_comp_embedding z φ, hcomp]
        apply Subtype.ext
        apply Prod.ext
        · funext i
          change z (firstOcc g i) = z i
          rw [← hfo, apply_firstOcc z i]
        · apply Function.Embedding.ext
          intro i
          change (if hi : i ∈ A then g i else φ i) = φ i
          by_cases hi : i ∈ A
          · simp only [hi, ↓reduceDIte]
            rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
            have := congrFun hcomp (firstOcc g j)
            simpa only [hfo, firstOcc_idem] using this.symm
          · simp only [hi, ↓reduceDIte]
      right_inv := by
        rintro ⟨ψ₁, ψ₂⟩
        apply Prod.ext
        · apply Function.Embedding.ext
          rintro ⟨a, ha⟩
          change ψ₁ ⟨firstOcc g a, _⟩ = ψ₁ ⟨a, ha⟩
          congr 1
          apply Subtype.ext
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact firstOcc_idem g i
        · apply Function.Embedding.ext
          rintro ⟨a, ha⟩
          apply Subtype.ext
          change (if hi : a ∈ A then g a else (ψ₂ ⟨a, hi⟩).1) = (ψ₂ ⟨a, ha⟩).1
          simp only [ha, ↓reduceDIte] }
  have hcard_eq : fiber.card =
      Fintype.card ({a : Fin n // a ∈ A} ↪ Fin N) *
        Fintype.card ({a : Fin n // a ∉ A} ↪ {b : Fin N // b ∉ B}) := by
    rw [← Fintype.card_coe fiber, Fintype.card_congr hEquiv, Fintype.card_prod]
  rw [hcard_eq, Fintype.card_embedding_eq, Fintype.card_embedding_eq]
  have h1 : Fintype.card {a : Fin n // a ∈ A} = A.card := Fintype.card_coe A
  have h2 : Fintype.card {a : Fin n // a ∉ A} = n - A.card := by
    have := Fintype.card_coe Aᶜ
    simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin] using this
  have h3 : Fintype.card {b : Fin N // b ∉ B} = N - B.card := by
    have := Fintype.card_coe Bᶜ
    simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin] using this
  rw [h1, h2, h3, Fintype.card_fin, ← hcardAB]
  have hAn : A.card ≤ n := by
    calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hadd : A.card + (n - A.card) = n := Nat.add_sub_of_le hAn
  calc
    N.descFactorial A.card * (N - A.card).descFactorial (n - A.card)
        = N.descFactorial (A.card + (n - A.card)) :=
          (descFactorial_add_eq N A.card (n - A.card)).symm
    _ = N.descFactorial n := by rw [hadd]

private theorem sum_perm_apply {n : ℕ} (g : Fin n → ℝ) (a : Fin n) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), g (σ a) =
      (n.factorial : ℝ) * ∑ b : Fin n, g b := by
  have hconst : ∀ c : Fin n,
      ∑ σ : Equiv.Perm (Fin n), g (σ a) = ∑ σ : Equiv.Perm (Fin n), g (σ c) := by
    intro c
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap a c)
    rw [← Equiv.sum_comp e (fun σ ↦ g (σ a))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [e, Equiv.Perm.mul_apply]
  calc
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), g (σ a)
        = ∑ _c : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ a) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ c : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ c) :=
          Finset.sum_congr rfl fun c _ ↦ hconst c
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ c : Fin n, g (σ c) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n, g b :=
          Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ g
    _ = (n.factorial : ℝ) * ∑ b : Fin n, g b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem jensen_over_embeddings {N m : ℕ}
    (c : Fin N → ℝ) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (S : Finset (Fin N)) (hS : S.card = m + 1) (z : Fin (m + 1) → Fin N) :
    ((m + 1).factorial : ℝ) * f (∑ u ∈ S, c u) ≤
      ∑ φ ∈ (Finset.univ : Finset (Fin (m + 1) ↪ Fin N)).filter
          (fun φ ↦ Finset.univ.image (fun i ↦ φ i) = S),
        f (∑ i : Fin (m + 1), c (φ (firstOcc z i))) := by
  classical
  let n := m + 1
  have hn_pos : 0 < n := Nat.succ_pos m
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  let e₀ : Fin n ≃ {u : Fin N // u ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS])
  let toEmb : Equiv.Perm (Fin n) → (Fin n ↪ Fin N) :=
    fun σ ↦ ⟨fun i ↦ (e₀ (σ i)).1, fun i j h ↦ σ.injective (e₀.injective (Subtype.ext h))⟩
  have hsum_emb :
      ∑ φ ∈ (Finset.univ : Finset (Fin n ↪ Fin N)).filter
          (fun φ ↦ Finset.univ.image (fun i ↦ φ i) = S),
          f (∑ i : Fin n, c (φ (firstOcc z i))) =
        ∑ σ : Equiv.Perm (Fin n), f (∑ i : Fin n, c ((e₀ (σ (firstOcc z i))).1)) := by
    symm
    refine Finset.sum_bij (fun σ _ ↦ toEmb σ) ?_ ?_ ?_ ?_
    · intro σ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e₀ (σ i)).2
      · intro hu
        refine ⟨σ.symm (e₀.symm ⟨u, hu⟩), ?_⟩
        change (e₀ (σ (σ.symm (e₀.symm ⟨u, hu⟩)))).1 = u
        simp only [Equiv.apply_symm_apply]
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.ext
      intro i
      have h1 : (e₀ (σ₁ i)).1 = (e₀ (σ₂ i)).1 := congrArg (fun (e : Fin n ↪ Fin N) ↦ e i) heq
      exact e₀.injective (Subtype.ext h1)
    · intro φ hφ
      have himg : Finset.univ.image (fun i ↦ φ i) = S := (Finset.mem_filter.mp hφ).2
      have hmem : ∀ i : Fin n, φ i ∈ S := fun i ↦
        himg ▸ Finset.mem_image_of_mem (fun i ↦ φ i) (Finset.mem_univ i)
      let gφ : Fin n → Fin n := fun i ↦ e₀.symm ⟨φ i, hmem i⟩
      have hgφ_inj : Function.Injective gφ := fun i j h ↦
        φ.injective (congrArg Subtype.val (e₀.symm.injective h))
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective gφ (Finite.injective_iff_bijective.mp hgφ_inj)
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      ext i
      simp [toEmb, σ, gφ]
    · intro _ _
      rfl
  rw [hsum_emb]
  have havg :
      ∑ σ : Equiv.Perm (Fin n), (1 / (n.factorial : ℝ)) *
          (∑ i : Fin n, c ((e₀ (σ (firstOcc z i))).1)) =
        ∑ u ∈ S, c u := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ σ : Equiv.Perm (Fin n), c ((e₀ (σ (firstOcc z i))).1) =
          ((n.factorial : ℝ) / (n : ℝ)) * ∑ u ∈ S, c u := by
      intro i
      have h1 := sum_perm_apply (fun j ↦ c (e₀ j).1) (firstOcc z i)
      have hsumS : ∑ b : Fin n, c (e₀ b).1 = ∑ u ∈ S, c u := by
        rw [← Finset.sum_coe_sort S c]
        exact Equiv.sum_comp e₀ (fun u : {x : Fin N // x ∈ S} ↦ c u.1)
      rw [hsumS] at h1
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      field_simp [hn_ne]
      linarith
    calc
      (1 / (n.factorial : ℝ)) * ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
          c ((e₀ (σ (firstOcc z i))).1)
          = (1 / (n.factorial : ℝ)) * ∑ _i : Fin n,
              ((n.factorial : ℝ) / (n : ℝ)) * ∑ u ∈ S, c u := by
            congr 1
            exact Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = (1 / (n.factorial : ℝ)) *
            ((n : ℝ) * (((n.factorial : ℝ) / (n : ℝ)) * ∑ u ∈ S, c u)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ u ∈ S, c u := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
            field_simp [hn_ne, hfac_pos.ne']
  have hcvx := hf.map_sum_le
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (w := fun _ ↦ (1 / (n.factorial : ℝ)))
    (p := fun σ ↦ ∑ i : Fin n, c ((e₀ (σ (firstOcc z i))).1))
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]; field_simp [hfac_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hcvx
  rw [havg, ← Finset.mul_sum] at hcvx
  have hmul := mul_le_mul_of_nonneg_left hcvx hfac_pos.le
  field_simp [hfac_pos.ne'] at hmul
  exact hmul

/-- Hoeffding's (1963) convex domination theorem: for any convex `f : ℝ → ℝ` and values
`c : Fin N → ℝ`, the average of `f (∑_{u ∈ S} c u)` over uniform `n`-element subsets `S`
(sampling without replacement) is at most the average of `f (∑_i c (g i))` over uniform tuples
`g : Fin n → Fin N` (sampling with replacement). -/
theorem sum_powersetCard_le_sum_pi_of_convex {N n : ℕ}
    (c : Fin N → ℝ) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ((N ^ n : ℕ) : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, f (∑ u ∈ S, c u) ≤
      (N.choose n : ℝ) * ∑ g : Fin n → Fin N, f (∑ i : Fin n, c (g i)) := by
  classical
  cases n with
  | zero =>
    simp
  | succ m =>
    let n := m + 1
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hfib1 : ∀ z : Fin n → Fin N,
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            ∑ φ ∈ (Finset.univ : Finset (Fin n ↪ Fin N)).filter
                (fun φ ↦ Finset.univ.image (fun i ↦ φ i) = S),
              f (∑ i : Fin n, c (φ (firstOcc z i))) =
          ∑ φ : Fin n ↪ Fin N, f (∑ i : Fin n, c (φ (firstOcc z i))) := by
      intro z
      refine Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n ↪ Fin N)))
        (t := (Finset.univ : Finset (Fin N)).powersetCard n)
        (g := fun φ : Fin n ↪ Fin N ↦ Finset.univ.image (fun i ↦ φ i))
        (f := fun φ : Fin n ↪ Fin N ↦ f (∑ i : Fin n, c (φ (firstOcc z i)))) ?_
      intro φ _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
    have hfib2 :
        ∑ p : (Fin n → Fin N) × (Fin n ↪ Fin N), f (∑ i : Fin n, c (p.2 (firstOcc p.1 i))) =
          (N.descFactorial n : ℝ) * ∑ g : Fin n → Fin N, f (∑ i : Fin n, c (g i)) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset ((Fin n → Fin N) × (Fin n ↪ Fin N))))
        (t := (Finset.univ : Finset (Fin n → Fin N)))
        (g := fun p : (Fin n → Fin N) × (Fin n ↪ Fin N) ↦ fun i ↦ p.2 (firstOcc p.1 i))
        (fun _ _ ↦ Finset.mem_univ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hcongr :
          ∑ p ∈ (Finset.univ : Finset ((Fin n → Fin N) × (Fin n ↪ Fin N))).filter
              (fun p ↦ (fun i ↦ p.2 (firstOcc p.1 i)) = g),
            f (∑ i : Fin n, c (p.2 (firstOcc p.1 i))) =
          ∑ _p ∈ (Finset.univ : Finset ((Fin n → Fin N) × (Fin n ↪ Fin N))).filter
              (fun p ↦ (fun i ↦ p.2 (firstOcc p.1 i)) = g),
            f (∑ i : Fin n, c (g i)) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have heq : (fun i ↦ p.2 (firstOcc p.1 i)) = g := (Finset.mem_filter.mp hp).2
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ congrArg c (congrFun heq i)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_fiber_relabel g]
    have hsum_all :
        (n.factorial : ℝ) * (((N ^ n : ℕ) : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, f (∑ u ∈ S, c u)) ≤
          (N.descFactorial n : ℝ) * ∑ g : Fin n → Fin N, f (∑ i : Fin n, c (g i)) := by
      have hlhs :
          (n.factorial : ℝ) * (((N ^ n : ℕ) : ℝ) *
              ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, f (∑ u ∈ S, c u)) =
            ∑ z : Fin n → Fin N, ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
              (n.factorial : ℝ) * f (∑ u ∈ S, c u) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hlhs, ← hfib2, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [← hfib1 z]
      exact Finset.sum_le_sum fun S hS ↦
        jensen_over_embeddings c hf S (Finset.mem_powersetCard.mp hS).2 z
    have hdesc : (N.descFactorial n : ℝ) = (n.factorial : ℝ) * (N.choose n : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N n
    rw [hdesc, mul_assoc] at hsum_all
    exact le_of_mul_le_mul_left hsum_all hfac_pos

end ConvexDomination

/-! ### Hypergeometric MGF and Chernoff Bound (`lem:chernoff`) -/

section HypergeometricBounds

/-- MGF upper bound for the hypergeometric distribution `H(N, K, n)`:
`E[exp(t X)] ≤ exp((n K / N) * (exp t - 1))`. -/
theorem hypergeometric_mgf_le {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ)) ≤
      Real.exp (((n : ℝ) * (K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) := by
  classical
  by_cases hN0 : N = 0
  · subst hN0
    have hK0 : K = 0 := Nat.le_zero.mp hK
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hK0; subst hn0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one, zero_div, zero_mul]
    rw [TauCeti.Probability.hypergeometricWeight_of_le (le_refl 0)]
    simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hchoose_pos : (0 : ℝ) < (N.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  let M : Finset (Fin N) := Finset.univ.filter fun u : Fin N ↦ u.val < K
  have hMcard : M.card = K := by
    have hbij : M.card = (Finset.univ : Finset (Fin K)).card := by
      refine Finset.card_bij (fun u hu ↦ (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin K)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ h
        exact Fin.ext (congrArg (Fin.val (n := K)) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.2 hK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  let c : Fin N → ℝ := fun u ↦ if u ∈ M then 1 else 0
  have hsum_c : ∀ S : Finset (Fin N), ∑ u ∈ S, c u = ((S ∩ M).card : ℝ) := by
    intro S
    simp only [c, Finset.sum_boole]
    have heq : S.filter (· ∈ M) = S ∩ M := by ext u; simp [Finset.mem_inter]
    rw [heq]
  have hlhs_eq :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          Real.exp (t * ∑ u ∈ S, c u) =
        (N.choose n : ℝ) *
          ∑ k ∈ Finset.range (n + 1),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N)).powersetCard n)
      (t := Finset.range (n + 1))
      (g := fun S : Finset (Fin N) ↦ (S ∩ M).card)
      (f := fun S : Finset (Fin N) ↦ Real.exp (t * ∑ u ∈ S, c u))
      (fun S hS ↦ by
        rw [Finset.mem_range]
        have hle : (S ∩ M).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        rw [(Finset.mem_powersetCard.mp hS).2] at hle
        omega)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst :
        ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ (S ∩ M).card = k),
            Real.exp (t * ∑ u ∈ S, c u) =
          (#(((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ (S ∩ M).card = k)) :
              ℝ) * Real.exp (t * (k : ℝ)) := by
      have hcongr :
          ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ (S ∩ M).card = k),
              Real.exp (t * ∑ u ∈ S, c u) =
          ∑ _S ∈ ((Finset.univ : Finset (Fin N)).powersetCard n).filter
              (fun S ↦ (S ∩ M).card = k),
              Real.exp (t * (k : ℝ)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [hsum_c, (Finset.mem_filter.mp hS).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_inter :
        #(((Finset.univ : Finset (Fin N)).powersetCard n).filter (fun S ↦ (S ∩ M).card = k)) =
          K.choose k * (N - K).choose (n - k) := by
      have h := Finset.card_filter_powersetCard_card_inter
        (Finset.univ : Finset (Fin N)) M hk_le
      simpa only [Finset.univ_inter, hMcard, Finset.card_sdiff_of_subset (Finset.subset_univ M),
        Finset.card_univ, Fintype.card_fin] using h
    rw [hcard_inter, TauCeti.Probability.hypergeometricWeight_of_le hk_le]
    have htoReal :
        (((K.choose k : ENNReal) * ((N - K).choose (n - k) : ENNReal)) /
            (N.choose n : ENNReal)).toReal =
          ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ)) / (N.choose n : ℝ) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    rw [htoReal]
    push_cast
    field_simp [hchoose_pos.ne']
  have hrhs_eq :
      ∑ g : Fin n → Fin N, Real.exp (t * ∑ i : Fin n, c (g i)) =
        ((N - K : ℕ) + (K : ℝ) * Real.exp t) ^ n := by
    have hprod : ∀ g : Fin n → Fin N,
        Real.exp (t * ∑ i : Fin n, c (g i)) = ∏ i : Fin n, Real.exp (t * c (g i)) := by
      intro g
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (u : Fin N) ↦ Real.exp (t * c u))]
    have hsingle : ∑ u : Fin N, Real.exp (t * c u) = (N - K : ℕ) + (K : ℝ) * Real.exp t := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
      have h1 : ∑ u ∈ Finset.univ.filter (· ∈ M), Real.exp (t * c u) = (K : ℝ) * Real.exp t := by
        have hcongr : ∑ u ∈ Finset.univ.filter (· ∈ M), Real.exp (t * c u) =
            ∑ _u ∈ Finset.univ.filter (· ∈ M), Real.exp t := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp [c, (Finset.mem_filter.mp hu).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hf : (Finset.univ.filter (· ∈ M)) = M := by ext u; simp
        rw [hf, hMcard]
      have h2 : ∑ u ∈ Finset.univ.filter (· ∉ M), Real.exp (t * c u) = ((N - K : ℕ) : ℝ) := by
        have hcongr : ∑ u ∈ Finset.univ.filter (· ∉ M), Real.exp (t * c u) =
            ∑ _u ∈ Finset.univ.filter (· ∉ M), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp [c, (Finset.mem_filter.mp hu).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : (Finset.univ.filter (· ∉ M)) = Mᶜ := by ext u; simp
        rw [hf, Finset.card_compl, Fintype.card_fin, hMcard]
      rw [h1, h2, add_comm]
    simp [hsingle]
  have hcvx : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (t * x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hmul : t * (a • x + b • y) = a • (t * x) + b • (t * y) := by
      simp only [smul_eq_mul]; ring
    rw [hmul]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hdom := sum_powersetCard_le_sum_pi_of_convex (n := n) c hcvx
  rw [hlhs_eq, hrhs_eq] at hdom
  have hNpow_pos : (0 : ℝ) < ((N ^ n : ℕ) : ℝ) := by positivity
  have hbound1 :
      ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ)) ≤
        (1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) ^ n := by
    have hbase : (((N - K : ℕ) + (K : ℝ) * Real.exp t) / (N : ℝ)) =
        1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1) := by
      rw [Nat.cast_sub hK]
      field_simp [hN_real.ne']
      ring
    rw [← hbase, div_pow]
    have hmul : ((N ^ n : ℕ) : ℝ) * (N.choose n : ℝ) *
        (∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal * Real.exp (t * (k : ℝ))) ≤
        ((N ^ n : ℕ) : ℝ) * (N.choose n : ℝ) *
          (((N - K : ℕ) + (K : ℝ) * Real.exp t) ^ n / (N : ℝ) ^ n) := by
      have hcast : ((N ^ n : ℕ) : ℝ) = (N : ℝ) ^ n := by push_cast; rfl
      rw [hcast] at hdom ⊢
      have h1 : (N : ℝ) ^ n * (N.choose n : ℝ) *
          (((N - K : ℕ) + (K : ℝ) * Real.exp t) ^ n / (N : ℝ) ^ n) =
          (N.choose n : ℝ) * ((N - K : ℕ) + (K : ℝ) * Real.exp t) ^ n := by
        field_simp [hN_real.ne']
      rw [h1]
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  refine hbound1.trans ?_
  have h1le : 1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1) ≤
      Real.exp (((K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (((K : ℝ) / (N : ℝ)) * (Real.exp t - 1))]
  have hbase_nn : 0 ≤ 1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1) := by
    have hKN : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real).mpr (by exact_mod_cast hK)
    have hKN0 : 0 ≤ (K : ℝ) / (N : ℝ) := by positivity
    have hexp : 0 ≤ Real.exp t := (Real.exp_pos t).le
    nlinarith
  calc
    (1 + ((K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) ^ n
        ≤ (Real.exp (((K : ℝ) / (N : ℝ)) * (Real.exp t - 1))) ^ n :=
          pow_le_pow_left₀ hbase_nn h1le n
    _ = Real.exp ((n : ℝ) * (((K : ℝ) / (N : ℝ)) * (Real.exp t - 1))) :=
          (Real.exp_nat_mul _ n).symm
    _ = Real.exp (((n : ℝ) * (K : ℝ) / (N : ℝ)) * (Real.exp t - 1)) := by ring_nf

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- Helper: real measure of a predicate set under `hypergeometricMeasure` as a finite sum over
`Finset.range (n + 1)`. -/
theorem hypergeometricMeasure_real_set_eq_sum {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    (P : ℕ → Prop) [DecidablePred P] :
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | P k} =
      ∑ k ∈ (Finset.range (n + 1)).filter P,
        (TauCeti.Probability.hypergeometricWeight N K n k).toReal := by
  rw [Measure.real, TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac hK,
    measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : P k
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  · intro k _
    by_cases h : P k
    · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply, mul_one]
      exact TauCeti.Probability.hypergeometricWeight_ne_top N K n k hn
    · simp [Set.indicator, h]

private theorem hypergeometricMeasure_real_le_one {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    (s : Set ℕ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real s ≤ 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
    TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- **Lemma `lem:chernoff` (Chernoff's Bound for Hypergeometric Distributions,
`main.tex:300-308`)**: Let `X` be drawn from `H(N, K, n)` (`K ≤ N`, `n ≤ N`), with mean
`μ = n K / N`. Then for any `ϑ ≥ μ`,
`Pr[X ≥ ϑ] ≤ exp(-(ϑ - μ)² / (ϑ + μ))`. -/
theorem hypergeometric_chernoff {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) {ϑ : ℝ}
    (hϑ : (n : ℝ) * (K : ℝ) / (N : ℝ) ≤ ϑ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
      Real.exp (-((ϑ - (n : ℝ) * (K : ℝ) / (N : ℝ)) ^ 2 /
        (ϑ + (n : ℝ) * (K : ℝ) / (N : ℝ)))) := by
  classical
  set μ : ℝ := (n : ℝ) * (K : ℝ) / (N : ℝ)
  have hμ_nn : 0 ≤ μ := by positivity
  by_cases hμ0 : μ = 0
  · have hzero : n = 0 ∨ K = 0 := by
      by_cases hN0 : N = 0
      · left; omega
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        have hmul0 : (n : ℝ) * (K : ℝ) = 0 :=
          (div_eq_zero_iff.mp hμ0).resolve_right hN_pos.ne'
        rcases mul_eq_zero.mp hmul0 with hn0 | hK0
        · left; exact_mod_cast hn0
        · right; exact_mod_cast hK0
    by_cases hϑ0 : ϑ = 0
    · rw [hμ0, hϑ0]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_zero, neg_zero, Real.exp_zero]
      exact hypergeometricMeasure_real_le_one hK hn _
    · have hϑ_pos : 0 < ϑ := lt_of_le_of_ne (hμ0 ▸ hϑ) (Ne.symm hϑ0)
      have hprob0 : (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} =
          0 := by
        rw [hypergeometricMeasure_real_set_eq_sum hK hn (fun k : ℕ ↦ ϑ ≤ (k : ℝ))]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkle : ϑ ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
        have hkpos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
          subst hk0'
          simp only [Nat.cast_zero] at hkle
          linarith
        rcases hzero with rfl | rfl
        · have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          omega
        · rw [TauCeti.Probability.hypergeometricWeight_of_le
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))]
          rw [Nat.choose_eq_zero_of_lt hkpos]
          simp
      rw [hprob0]
      exact (Real.exp_pos _).le
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    by_cases hϑeq : ϑ = μ
    · rw [hϑeq, sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero]
      exact hypergeometricMeasure_real_le_one hK hn _
    · have hϑ_gt : μ < ϑ := lt_of_le_of_ne hϑ (Ne.symm hϑeq)
      let δ : ℝ := (ϑ - μ) / μ
      have hδ_pos : 0 < δ := div_pos (by linarith) hμ_pos
      let t : ℝ := Real.log (1 + δ)
      have ht_pos : 0 < t := Real.log_pos (by linarith)
      have h1d : 1 + δ = ϑ / μ := by
        simp only [δ]
        field_simp [hμ_pos.ne']
        ring
      have hexp_t : Real.exp t = 1 + δ := Real.exp_log (by linarith)
      have hmarkov :
          Real.exp (t * ϑ) *
              (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
            Real.exp (μ * (Real.exp t - 1)) := by
        rw [hypergeometricMeasure_real_set_eq_sum hK hn (fun k : ℕ ↦ ϑ ≤ (k : ℝ)), Finset.mul_sum]
        calc
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ ϑ ≤ (k : ℝ)),
              Real.exp (t * ϑ) * (TauCeti.Probability.hypergeometricWeight N K n k).toReal
              ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ ϑ ≤ (k : ℝ)),
                  (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
                    Real.exp (t * (k : ℝ)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkle : ϑ ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkle ht_pos.le))
                  ENNReal.toReal_nonneg
          _ ≤ ∑ k ∈ Finset.range (n + 1),
                (TauCeti.Probability.hypergeometricWeight N K n k).toReal *
                  Real.exp (t * (k : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
          _ ≤ Real.exp (μ * (Real.exp t - 1)) := hypergeometric_mgf_le hK hn t
      have hdiv :
          (TauCeti.Probability.hypergeometricMeasure N K n).real {k : ℕ | ϑ ≤ (k : ℝ)} ≤
            Real.exp (μ * (Real.exp t - 1) - t * ϑ) := by
        rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmarkov
      refine hdiv.trans (Real.exp_le_exp.mpr ?_)
      have hrate := chernoff_rate_ge hδ_pos.le
      have hϑ_eq : ϑ = (1 + δ) * μ := by
        rw [h1d]
        field_simp [hμ_pos.ne']
      have halg1 : μ * (Real.exp t - 1) - t * ϑ =
          -(μ * ((1 + δ) * Real.log (1 + δ) - δ)) := by
        rw [hexp_t, hϑ_eq]
        simp only [t]
        ring
      have halg2 : (ϑ - μ) ^ 2 / (ϑ + μ) = μ * (δ ^ 2 / (2 + δ)) := by
        rw [hϑ_eq]
        have h2d : 2 + δ ≠ 0 := by linarith
        field_simp [hμ_pos.ne', h2d]
        ring
      rw [halg1, halg2]
      nlinarith

/-- Chebyshev lower-tail bound for `H(N, K, n)`: for any `δ > 0`,
`Pr[X < μ - δ] ≤ μ / δ²`. -/
theorem hypergeometric_chebyshev_lower {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) {δ : ℝ}
    (hδ : 0 < δ) :
    (TauCeti.Probability.hypergeometricMeasure N K n).real
        {k : ℕ | (k : ℝ) < (n : ℝ) * (K : ℝ) / (N : ℝ) - δ} ≤
      ((n : ℝ) * (K : ℝ) / (N : ℝ)) / δ ^ 2 := by
  classical
  set μ : ℝ := (n : ℝ) * (K : ℝ) / (N : ℝ)
  have hvar_eq :
      ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal * ((k : ℝ) - μ) ^ 2 =
        variance id ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) := by
    let _ : IsProbabilityMeasure (TauCeti.Probability.hypergeometricMeasure N K n) :=
      TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hn
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure hK hn]
    rw [TauCeti.Probability.integral_map_cast_hypergeometricMeasure
      (fun x : ℝ ↦ (x - μ) ^ 2) hK]
    simp only [smul_eq_mul]
  have hvar_le :
      variance id ((TauCeti.Probability.hypergeometricMeasure N K n).map (Nat.cast : ℕ → ℝ)) ≤
        μ := by
    rw [TauCeti.Probability.variance_id_map_cast_hypergeometricMeasure hK hn]
    by_cases hN1 : N ≤ 1
    · have hzero : (n : ℝ) * ((K : ℝ) / (N : ℝ)) * (1 - (K : ℝ) / (N : ℝ)) *
          (((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1)) = 0 := by
        interval_cases N <;> interval_cases K <;> interval_cases n <;> norm_num
      rw [hzero]
      positivity
    · have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hKN_nn : 0 ≤ (K : ℝ) / (N : ℝ) := by positivity
      have hKN_le1 : (K : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hK)
      have h1sub : 1 - (K : ℝ) / (N : ℝ) ≤ 1 := by linarith
      have h1sub_nn : 0 ≤ 1 - (K : ℝ) / (N : ℝ) := by linarith
      by_cases hn0 : n = 0
      · subst hn0; simp [μ]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hfpc_le1 : ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        have hfpc_nn : 0 ≤ ((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1) := by
          apply div_nonneg
          · have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
            linarith
          · linarith
        have hmul1 : (n : ℝ) * ((K : ℝ) / (N : ℝ)) = μ := by
          simp only [μ]; ring
        rw [hmul1]
        have hμ_nn : 0 ≤ μ := by positivity
        calc
          μ * (1 - (K : ℝ) / (N : ℝ)) * (((N : ℝ) - (n : ℝ)) / ((N : ℝ) - 1))
              ≤ μ * 1 * 1 := by gcongr
          _ = μ := by ring
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm,
    hypergeometricMeasure_real_set_eq_sum hK hn (fun k : ℕ ↦ (k : ℝ) < μ - δ), Finset.mul_sum]
  calc
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < μ - δ),
        δ ^ 2 * (TauCeti.Probability.hypergeometricWeight N K n k).toReal
        ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < μ - δ),
            (TauCeti.Probability.hypergeometricWeight N K n k).toReal * ((k : ℝ) - μ) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hlt : (k : ℝ) < μ - δ := (Finset.mem_filter.mp hk).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (TauCeti.Probability.hypergeometricWeight N K n k).toReal * ((k : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    _ ≤ μ := hvar_eq.symm ▸ hvar_le

/-- Finset-counting form of `hypergeometric_chernoff`: fraction of `n`-subsets of `U` intersecting
`T` in at least `ϑ` vertices. -/
theorem card_filter_powersetCard_ge_le_exp {α : Type*} [DecidableEq α]
    (U T : Finset α) {n : ℕ} (hn : n ≤ U.card) {ϑ : ℝ}
    (hϑ : (n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ) ≤ ϑ) :
    (#((U.powersetCard n).filter fun W ↦ ϑ ≤ ((W ∩ T).card : ℝ)) : ℝ) / (U.card.choose n : ℝ) ≤
      Real.exp (-((ϑ - (n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ)) ^ 2 /
        (ϑ + (n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ)))) := by
  classical
  have hK : (U ∩ T).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
  have hbound := hypergeometric_chernoff hK hn hϑ
  refine le_trans ?_ hbound
  rw [hypergeometricMeasure_real_set_eq_sum hK hn (fun k : ℕ ↦ ϑ ≤ (k : ℝ))]
  have hsum :
      (#((U.powersetCard n).filter fun W ↦ ϑ ≤ ((W ∩ T).card : ℝ)) : ℝ) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ ϑ ≤ (k : ℝ)),
          (#((U.powersetCard n).filter fun W ↦ (W ∩ T).card = k) : ℝ) := by
    have hnat :
        #((U.powersetCard n).filter fun W ↦ ϑ ≤ ((W ∩ T).card : ℝ)) =
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ ϑ ≤ (k : ℝ)),
            #((U.powersetCard n).filter fun W ↦ (W ∩ T).card = k) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := fun W ↦ (W ∩ T).card)
        (t := (Finset.range (n + 1)).filter (fun k : ℕ ↦ ϑ ≤ (k : ℝ)))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.card_eq_sum_ones]
        congr 1
        ext W
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hW, _⟩, heq⟩ ↦ ⟨hW, heq⟩,
          fun ⟨hW, heq⟩ ↦ ⟨⟨hW, heq.symm ▸ (Finset.mem_filter.mp hk).2⟩, heq⟩⟩
      · intro W hW
        rw [Finset.mem_filter] at hW ⊢
        refine ⟨Finset.mem_range.mpr ?_, hW.2⟩
        have hle : (W ∩ T).card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
        rw [(Finset.mem_powersetCard.mp hW.1).2] at hle
        omega
    exact_mod_cast hnat
  rw [hsum, Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hcnt := Finset.card_filter_powersetCard_card_inter U T hk_le
  rw [hcnt, Finset.card_sdiff, Finset.inter_comm T U,
    TauCeti.Probability.hypergeometricWeight_of_le hk_le, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- Finset-counting form of `hypergeometric_chebyshev_lower`: fraction of `n`-subsets of `U`
intersecting `T` in fewer than `μ - δ` vertices. -/
theorem card_filter_powersetCard_lt_le_chebyshev {α : Type*} [DecidableEq α]
    (U T : Finset α) {n : ℕ} (hn : n ≤ U.card) {δ : ℝ} (hδ : 0 < δ) :
    (#((U.powersetCard n).filter fun W ↦
        ((W ∩ T).card : ℝ) < (n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ) - δ) : ℝ) /
        (U.card.choose n : ℝ) ≤
      ((n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ)) / δ ^ 2 := by
  classical
  have hK : (U ∩ T).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
  have hbound := hypergeometric_chebyshev_lower hK hn hδ
  refine le_trans ?_ hbound
  set μ : ℝ := (n : ℝ) * ((U ∩ T).card : ℝ) / (U.card : ℝ)
  rw [hypergeometricMeasure_real_set_eq_sum hK hn (fun k : ℕ ↦ (k : ℝ) < μ - δ)]
  have hsum :
      (#((U.powersetCard n).filter fun W ↦ ((W ∩ T).card : ℝ) < μ - δ) : ℝ) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < μ - δ),
          (#((U.powersetCard n).filter fun W ↦ (W ∩ T).card = k) : ℝ) := by
    have hnat :
        #((U.powersetCard n).filter fun W ↦ ((W ∩ T).card : ℝ) < μ - δ) =
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < μ - δ),
            #((U.powersetCard n).filter fun W ↦ (W ∩ T).card = k) := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := fun W ↦ (W ∩ T).card)
        (t := (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < μ - δ))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.card_eq_sum_ones]
        congr 1
        ext W
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hW, _⟩, heq⟩ ↦ ⟨hW, heq⟩,
          fun ⟨hW, heq⟩ ↦ ⟨⟨hW, heq.symm ▸ (Finset.mem_filter.mp hk).2⟩, heq⟩⟩
      · intro W hW
        rw [Finset.mem_filter] at hW ⊢
        refine ⟨Finset.mem_range.mpr ?_, hW.2⟩
        have hle : (W ∩ T).card ≤ W.card := Finset.card_le_card Finset.inter_subset_left
        rw [(Finset.mem_powersetCard.mp hW.1).2] at hle
        omega
    exact_mod_cast hnat
  rw [hsum, Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hcnt := Finset.card_filter_powersetCard_card_inter U T hk_le
  rw [hcnt, Finset.card_sdiff, Finset.inter_comm T U,
    TauCeti.Probability.hypergeometricWeight_of_le hk_le, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  rfl

end HypergeometricBounds

/-! ### Canonical Tester Permutation-to-Subset Bridge -/

section CanonicalBridge

private theorem card_perm_image_eq {n s : ℕ} (hs : s ≤ n) (S : Finset (Fin n)) (hS : S.card = s) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        fun σ ↦ Finset.univ.image (fun i : Fin s ↦ σ (Fin.castLE hs i)) = S) =
      s.factorial * (n - s).factorial := by
  classical
  let A : Finset (Fin n) := Finset.univ.image (Fin.castLE hs)
  have hAcard : A.card = s := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hs), Finset.card_univ,
      Fintype.card_fin]
  have hmemA : ∀ x : Fin n, x ∈ A ↔ x.val < s := by
    intro x
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun h ↦ ⟨⟨x.val, h⟩, rfl⟩⟩
  let eS : {x : Fin n // x ∈ A} ≃ {y : Fin n // y ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAcard, hS])
  let eSc : {x : Fin n // x ∉ A} ≃ {y : Fin n // y ∉ S} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : Fin n // x ∉ A} = n - s := by
        have := Fintype.card_coe Aᶜ
        simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin, hAcard] using this
      have h2 : Fintype.card {y : Fin n // y ∉ S} = n - s := by
        have := Fintype.card_coe Sᶜ
        simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin, hS] using this
      rw [h1, h2])
  let fiber := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    fun σ ↦ Finset.univ.image (fun i : Fin s ↦ σ (Fin.castLE hs i)) = S
  have hEquiv :
      {σ : Equiv.Perm (Fin n) // σ ∈ fiber} ≃
        Equiv.Perm {x : Fin n // x ∈ A} × Equiv.Perm {x : Fin n // x ∉ A} :=
    { toFun := fun ⟨σ, hσ⟩ ↦
        have himg : Finset.univ.image (fun i : Fin s ↦ σ (Fin.castLE hs i)) = S :=
          (Finset.mem_filter.mp hσ).2
        have hmaps : ∀ x : Fin n, σ x ∈ S ↔ x ∈ A := by
          intro x
          rw [← himg]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hmemA]
          constructor
          · rintro ⟨i, hi⟩
            have := σ.injective hi
            rw [← this]
            exact i.2
          · intro hx
            exact ⟨⟨x.val, hx⟩, rfl⟩
        let p₁ : Equiv.Perm {x : Fin n // x ∈ A} :=
          Equiv.ofBijective (fun x ↦ eS.symm ⟨σ x.1, (hmaps x.1).mpr x.2⟩)
            (Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦
              Subtype.ext (σ.injective (congrArg Subtype.val (eS.symm.injective h))))
        let p₂ : Equiv.Perm {x : Fin n // x ∉ A} :=
          Equiv.ofBijective (fun x ↦ eSc.symm ⟨σ x.1, fun h ↦ x.2 ((hmaps x.1).mp h)⟩)
            (Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦
              Subtype.ext (σ.injective (congrArg Subtype.val (eSc.symm.injective h))))
        (p₁, p₂)
      invFun := fun ⟨p₁, p₂⟩ ↦
        let f : Fin n → Fin n := fun x ↦
          if hx : x ∈ A then (eS (p₁ ⟨x, hx⟩)).1 else (eSc (p₂ ⟨x, hx⟩)).1
        have hfinj : Function.Injective f := by
          intro x₁ x₂ h
          by_cases hx1 : x₁ ∈ A <;> by_cases hx2 : x₂ ∈ A
          · simp only [f, hx1, hx2, ↓reduceDIte] at h
            exact congrArg Subtype.val (p₁.injective (eS.injective (Subtype.ext h)))
          · simp only [f, hx1, hx2, ↓reduceDIte] at h
            exact absurd (h ▸ (eS (p₁ ⟨x₁, hx1⟩)).2) (eSc (p₂ ⟨x₂, hx2⟩)).2
          · simp only [f, hx1, hx2, ↓reduceDIte] at h
            exact absurd (h.symm ▸ (eS (p₁ ⟨x₂, hx2⟩)).2) (eSc (p₂ ⟨x₁, hx1⟩)).2
          · simp only [f, hx1, hx2, ↓reduceDIte] at h
            exact congrArg Subtype.val (p₂.injective (eSc.injective (Subtype.ext h)))
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        ⟨σ, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, σ, Equiv.ofBijective_apply, f]
          constructor
          · rintro ⟨i, rfl⟩
            have hi : Fin.castLE hs i ∈ A := (hmemA _).mpr i.2
            simp only [hi, ↓reduceDIte]
            exact (eS _).2
          · intro hy
            let x := p₁.symm (eS.symm ⟨y, hy⟩)
            have hx : x.1.val < s := (hmemA x.1).mp x.2
            refine ⟨⟨x.1.val, hx⟩, ?_⟩
            have hcast : Fin.castLE hs ⟨x.1.val, hx⟩ = x.1 := rfl
            rw [hcast]
            simp only [x.2, ↓reduceDIte]
            have hsub : (⟨x.1, x.2⟩ : {a : Fin n // a ∈ A}) = x := Subtype.eta x x.2
            rw [hsub]
            simp [x]⟩
      left_inv := by
        rintro ⟨σ, _⟩
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ A
        · simp [Equiv.ofBijective_apply]
        · simp [Equiv.ofBijective_apply]
      right_inv := by
        rintro ⟨p₁, p₂⟩
        apply Prod.ext
        · apply Equiv.ext
          rintro ⟨x, hx⟩
          simp [Equiv.ofBijective_apply]
        · apply Equiv.ext
          rintro ⟨x, hx⟩
          simp [Equiv.ofBijective_apply, hx] }
  rw [← Fintype.card_coe fiber, Fintype.card_congr hEquiv, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_coe A, hAcard]
  have hAc : Fintype.card {x : Fin n // x ∉ A} = n - s := by
    have := Fintype.card_coe Aᶜ
    simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin, hAcard] using this
  rw [hAc]

/-- Acceptance probability of `Cslib.DenseGraphTesting.canonicalTester n s hs D` equals the
fraction of `s`-element vertex subsets `S ⊆ Fin n` satisfying `P S`, whenever `D (G.comap e) ↔
P (univ.image e)` for every embedding `e : Fin s ↪ Fin n`. -/
theorem acceptProb_canonicalTester_eq_powersetCard {n s : ℕ} (hs : s ≤ n)
    (D : SimpleGraph (Fin s) → Prop) [DecidablePred D]
    (G : SimpleGraph (Fin n)) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hDP : ∀ (e : Fin s ↪ Fin n), D (G.comap e) ↔ P (Finset.univ.image e)) :
    Cslib.DenseGraphTesting.acceptProb (Cslib.DenseGraphTesting.canonicalTester n s hs D) G =
      (#(((Finset.univ : Finset (Fin n)).powersetCard s).filter P) : ℝ) / (n.choose s : ℝ) := by
  classical
  rw [Cslib.DenseGraphTesting.acceptProb_canonicalTester,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_perm,
    Fintype.card_fin]
  have hfilt :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          σ ∈ {σ : Equiv.Perm (Fin n) | D (G.comap fun i ↦ σ (Fin.castLE hs i))}) =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun σ ↦ P (Finset.univ.image fun i : Fin s ↦ σ (Fin.castLE hs i)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact hDP ((Fin.castLEEmb hs).trans σ.toEmbedding)
  rw [hfilt]
  have hcount :
      #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          fun σ ↦ P (Finset.univ.image fun i : Fin s ↦ σ (Fin.castLE hs i))) =
        #(((Finset.univ : Finset (Fin n)).powersetCard s).filter P) *
          (s.factorial * (n - s).factorial) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin n) ↦ Finset.univ.image fun i : Fin s ↦ σ (Fin.castLE hs i))
      (t := ((Finset.univ : Finset (Fin n)).powersetCard s).filter P)]
    · have hinner : ∀ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter P,
          ∑ _σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              fun σ ↦ P (Finset.univ.image fun i : Fin s ↦ σ (Fin.castLE hs i))).filter
              (fun σ ↦ Finset.univ.image (fun i : Fin s ↦ σ (Fin.castLE hs i)) = S), 1 =
            s.factorial * (n - s).factorial := by
        intro S hS
        have hScard : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hSP : P S := (Finset.mem_filter.mp hS).2
        rw [← Finset.card_eq_sum_ones, ← card_perm_image_eq hs S hScard]
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq.symm ▸ hSP, heq⟩⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hσ.2⟩
      have hinj : Function.Injective (fun i : Fin s ↦ σ (Fin.castLE hs i)) :=
        σ.injective.comp (Fin.castLE_injective hs)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcount]
  have hfac_eq : (n.factorial : ℝ) =
      (n.choose s : ℝ) * ((s.factorial : ℝ) * ((n - s).factorial : ℝ)) := by
    have := Nat.choose_mul_factorial_mul_factorial hs
    have hcast : ((n.choose s * s.factorial * (n - s).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast this
    push_cast at hcast
    linarith
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) * ((n - s).factorial : ℝ) := by
    exact mul_pos (by exact_mod_cast Nat.factorial_pos s)
      (by exact_mod_cast Nat.factorial_pos (n - s))
  have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  push_cast
  rw [hfac_eq]
  field_simp [hfac_pos.ne', hchoose_pos.ne']

end CanonicalBridge

end Papers.arxiv_2503_21441
