module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.ComplexReflections

/-!
# Section 3.1: Recursive Formula for Unitary Weingarten Functions (`arXiv:2510.21186v1`)

This module formalizes Section 3.1 of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with
Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077):
- Class-function convolution identities on $\mathbb{C}[\mathfrak{S}_k]$
  (`permConv_eq_sum_mul_of_isClassFun`, `permConv_comm_of_isClassFun_paper`);
- **Example 3.2** (`ascensionFun_one` for the identity permutation and
  `ascensionFun_of_fixedCount_eq_zero` for derangements);
- **Lemma 3.5** (`ascensionFun_eq_sphere_moment`), expressing
  $\mathrm{as}_{k,n}(\sigma)$ as the complex unit-sphere expectation
  $\mathbb{E}[\prod_{i=1}^k (\delta_{i,\sigma(i)} - x_i \overline{x_{\sigma(i)}})]$;
- **Theorem 3.3** (`weingartenFun_eq_permConv_ascensionFun` and
  `weingartenFun_eq_permConv_ascensionFun_apply`), proving the upward
  dimension recursion $\mathrm{Wg}_{k,n} = \mathrm{as}_{k,n} * \mathrm{Wg}_{k,n-1}$ for
  $1 \le k$ and $k + 1 \le n$ via BNN Haar factorization.

## Main declarations

- `permConv_eq_sum_mul_of_isClassFun`, `permConv_comm_of_isClassFun_paper`: class-function
  convolution formulas.
- `ascensionFun_one`, `ascensionFun_of_fixedCount_eq_zero`: Example 3.2.
- `ascensionFun_eq_sphere_moment`: Lemma 3.5.
- `weingartenFun_eq_permConv_ascensionFun_apply`, `weingartenFun_eq_permConv_ascensionFun`:
  Theorem 3.3.

## Source correspondence

- `CollinsMatsumoto20251024.tex:880-890`: `permConv_eq_sum_mul_of_isClassFun`,
  `permConv_comm_of_isClassFun_paper`.
- `CollinsMatsumoto20251024.tex:907-917` (Example 3.2): `ascensionFun_one`,
  `ascensionFun_of_fixedCount_eq_zero`.
- `CollinsMatsumoto20251024.tex:930-936, 981-1046`:
  `weingartenFun_eq_permConv_ascensionFun_apply`, `weingartenFun_eq_permConv_ascensionFun`.
- `CollinsMatsumoto20251024.tex:946-978`:
  `ascensionFun_eq_sphere_moment`.

## Formalization Notes

None in Section 3.1; see `AscensionProperties.lean` and `README.md#formalization-notes` for Section
3.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Class-Function Convolution and Example 3.2 -/

/-- Any class function on $\mathfrak{S}_k$ is invariant under inversion because $\sigma$ and
$\sigma^{-1}$ share the same cycle type and are conjugate
(`CollinsMatsumoto20251024.tex:884-888`). -/
theorem permConv_eq_sum_mul_of_isClassFun {k : ℕ} {f₁ : Equiv.Perm (Fin k) → ℂ}
    (hf₁ : ∀ σ τ : Equiv.Perm (Fin k), f₁ (τ * σ * τ⁻¹) = f₁ σ)
    (f₂ : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    permConv f₁ f₂ π = ∑ σ : Equiv.Perm (Fin k), f₁ σ * f₂ (σ * π) := by
  refine permConv_eq_sum_mul_of_inv_eq (fun σ ↦ ?_) f₂ π
  have hconj : IsConj σ σ⁻¹ :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  rw [← hτ, hf₁ σ τ]

/-- Commutativity $f_1 * f_2 = f_2 * f_1$ for class functions on $\mathfrak{S}_k$
(`CollinsMatsumoto20251024.tex:889`). -/
theorem permConv_comm_of_isClassFun_paper {k : ℕ} {f₁ : Equiv.Perm (Fin k) → ℂ}
    (hf₁ : ∀ σ τ : Equiv.Perm (Fin k), f₁ (τ * σ * τ⁻¹) = f₁ σ)
    (f₂ : Equiv.Perm (Fin k) → ℂ) :
    permConv f₁ f₂ = permConv f₂ f₁ :=
  permConv_comm_of_isClassFun hf₁ f₂

/-- **Example 3.2, identity case** (`CollinsMatsumoto20251024.tex:908-912`): for the identity
permutation $e_k \in \mathfrak{S}_k$, $\mathrm{as}_{k,n}(e_k) = \sum_{j=0}^k (-1)^j
\binom{k}{j} \frac{1}{n^{\uparrow j}}$. -/
theorem ascensionFun_one (k n : ℕ) :
    ascensionFun k n (1 : Equiv.Perm (Fin k)) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (Nat.choose k j : ℂ) * (1 / risingFactorial (n : ℂ) j) := by
  rw [ascensionFun_def, fixedCount_one, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k - (k - j) = j := Nat.sub_sub_self hle
  rw [Nat.add_sub_cancel, hsub, Nat.choose_symm hle]

/-- **Example 3.2, derangement case** (`CollinsMatsumoto20251024.tex:913-916`): if $\sigma \in
\mathfrak{S}_k$ has no fixed points (`fixedCount σ = 0`), then
$\mathrm{as}_{k,n}(\sigma) = (-1)^k / n^{\uparrow k}$. -/
theorem ascensionFun_of_fixedCount_eq_zero {k : ℕ} (n : ℕ) {σ : Equiv.Perm (Fin k)}
    (hσ : fixedCount σ = 0) :
    ascensionFun k n σ = (-1 : ℂ) ^ k / risingFactorial (n : ℂ) k := by
  rw [ascensionFun_def, hσ]
  simp [div_eq_mul_inv]

/-! ### 2. Lemma 3.5: Sphere-Moment Representation of $\mathrm{as}_{k, n}$ -/

private lemma mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) =
        fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℂ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hs), ih hs]

/-- **Lemma 3.5** (`\label{lem:expression_A}`, `CollinsMatsumoto20251024.tex:946-953`): for
$1 \le n$, $k \le n$, and $\sigma \in \mathfrak{S}_k$, the ascension function equals the uniform
unit-sphere expectation $\mathbb{E}[\prod_{i=1}^k (\delta_{i,\sigma(i)} - x_i
\overline{x_{\sigma(i)}})]$. -/
theorem ascensionFun_eq_sphere_moment {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (σ : Equiv.Perm (Fin k)) :
    ascensionFun k n σ =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin k,
          ((if i = σ i then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i) *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ i)))))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  let fixSet : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ σ i = i
  let nonFixSet : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ ¬ σ i = i
  have hdisj : Disjoint fixSet nonFixSet := Finset.disjoint_filter_filter_not _ _ _
  have hunion : fixSet ∪ nonFixSet = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_fix : fixSet.card = fixedCount σ := (fixedCount_def σ).symm
  have hcard_sum : fixSet.card + nonFixSet.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hnonfix_prod : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ j ∈ nonFixSet,
        ((if j = σ j then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk j) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ j))))) =
      (-1 : ℂ) ^ nonFixSet.card *
        ∏ j ∈ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk j)‖ : ℂ) ^ 2) := by
    intro x
    have hterm : ∀ j ∈ nonFixSet,
        ((if j = σ j then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk j) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ j)))) =
        (-1 : ℂ) * ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk j) *
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ j)))) := by
      intro j hj
      have hne : j ≠ σ j := fun h ↦ (Finset.mem_filter.mp hj).2 h.symm
      rw [ite_eq_right hne]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_mul_distrib]
    congr 1
    have hbij : (∏ j ∈ nonFixSet,
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ j)))) =
        ∏ j ∈ nonFixSet,
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk j)) := by
      refine Finset.prod_bij (fun j _ ↦ σ j) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
        (fun _ _ ↦ rfl)
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, fun h ↦ hj.2 (σ.injective h)⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
        intro h
        have h' : j = σ.symm j := by simpa [σ.apply_symm_apply] using h
        exact hj.2 (by simpa [σ.apply_symm_apply] using congrArg (⇑σ) h')
    rw [hbij, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_conj_eq_norm_sq _
  have hfix_prod : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ i ∈ fixSet,
        ((if i = σ i then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ i))))) =
      (-1 : ℂ) ^ fixSet.card *
        ∑ S ∈ fixSet.powerset, (-1 : ℂ) ^ (fixSet.card - S.card) *
          ∏ i ∈ S, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2) := by
    intro x
    have hterm : ∀ i ∈ fixSet,
        ((if i = σ i then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ i)))) =
        (-1 : ℂ) * (((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2) + (-1 : ℂ)) := by
      intro i hi
      have heq : σ i = i := (Finset.mem_filter.mp hi).2
      rw [heq, ite_eq_left rfl, mul_conj_eq_norm_sq]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_add]
    congr 1
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hsub : S ⊆ fixSet := Finset.mem_powerset.mp hS
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, mul_comm]
  have hexpand : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (∏ i : Fin k,
        ((if i = σ i then (1 : ℂ) else 0) -
          (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i) *
            starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk (σ i))))) =
      ∑ S ∈ fixSet.powerset,
        (-1 : ℂ) ^ (k + (fixSet.card - S.card)) *
          ∏ i ∈ S ∪ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2) := by
    intro x
    rw [← hunion, Finset.prod_union hdisj, hfix_prod x, hnonfix_prod x]
    have hpow : (-1 : ℂ) ^ fixSet.card * (-1 : ℂ) ^ nonFixSet.card = (-1 : ℂ) ^ k := by
      rw [← pow_add, hcard_sum]
    have hcomm : ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ ↦ by ring
    rw [hcomm, hpow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hdisjS : Disjoint S nonFixSet :=
      Disjoint.mono_left (Finset.mem_powerset.mp hS) hdisj
    rw [mul_assoc, ← Finset.prod_union hdisjS, pow_add]
    ring
  simp_rw [hexpand]
  have hint : ∀ S ∈ fixSet.powerset,
      Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (-1 : ℂ) ^ (k + (fixSet.card - S.card)) *
          ∏ i ∈ S ∪ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2))
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
    intro S _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (continuous_prod_finset _ fun i _ ↦ ?_)
    have hcoord : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        (x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (Fin.castLE hk i)).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp hcoord.norm).pow 2
  rw [integral_sum_finset _ hint]
  let emb : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  have hmom : ∀ S ∈ fixSet.powerset,
      (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (-1 : ℂ) ^ (k + (fixSet.card - S.card)) *
          (∏ i ∈ S ∪ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2))
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) =
      (-1 : ℂ) ^ (k + (fixedCount σ - S.card)) *
        (1 / risingFactorial (n : ℂ) (S.card + (k - fixedCount σ))) := by
    intro S hS
    rw [integral_const_mul, hcard_fix]
    congr 1
    let T : Finset (Fin n) := (S ∪ nonFixSet).map emb
    let m : Fin n → ℕ := fun j ↦ if j ∈ T then 1 else 0
    have hprod_eq : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i ∈ S ∪ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2)) =
        ∏ j : Fin n, (((‖(x : EuclideanSpace ℂ (Fin n)) j‖ : ℂ)) ^ (2 * m j)) := by
      intro x
      have hmap : (∏ j ∈ T, ((‖(x : EuclideanSpace ℂ (Fin n)) j‖ : ℂ) ^ 2)) =
          ∏ i ∈ S ∪ nonFixSet, ((‖(x : EuclideanSpace ℂ (Fin n)) (Fin.castLE hk i)‖ : ℂ) ^ 2) :=
        Finset.prod_map (S ∪ nonFixSet) emb _
      rw [← hmap, ← Finset.prod_subset (Finset.subset_univ T)]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [m, hj]
      · intro j _ hj
        simp [m, hj]
    simp_rw [hprod_eq]
    rw [sphere_monomial_norm_sq_moment hn m]
    have hfac1 : (∏ j : Fin n, ((m j).factorial : ℂ)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by by_cases hj : j ∈ T <;> simp [m, hj]
    have hsum_m : (∑ j : Fin n, m j) = S.card + (k - fixedCount σ) := by
      have hdisjS : Disjoint S nonFixSet :=
        Disjoint.mono_left (Finset.mem_powerset.mp hS) hdisj
      have hT : (∑ j : Fin n, m j) = T.card := by
        simp [m]
      rw [hT, Finset.card_map, Finset.card_union_of_disjoint hdisjS]
      omega
    rw [hfac1, hsum_m]
  rw [Finset.sum_congr rfl hmom, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.pairwise_disjoint_powersetCard fixSet hij]
  have hgroup :
      (∑ s ∈ Finset.range (fixSet.card + 1),
        ∑ S ∈ fixSet.powersetCard s,
          (-1 : ℂ) ^ (k + (fixedCount σ - S.card)) *
            (1 / risingFactorial (n : ℂ) (S.card + (k - fixedCount σ)))) =
      ∑ s ∈ Finset.range (fixedCount σ + 1),
        (Nat.choose (fixedCount σ) s : ℂ) *
          ((-1 : ℂ) ^ (k + (fixedCount σ - s)) *
            (1 / risingFactorial (n : ℂ) (s + (k - fixedCount σ)))) := by
    rw [hcard_fix]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∀ S ∈ fixSet.powersetCard s,
        (-1 : ℂ) ^ (k + (fixedCount σ - S.card)) *
          (1 / risingFactorial (n : ℂ) (S.card + (k - fixedCount σ))) =
        (-1 : ℂ) ^ (k + (fixedCount σ - s)) *
          (1 / risingFactorial (n : ℂ) (s + (k - fixedCount σ))) := fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hcard_fix,
      nsmul_eq_mul]
  rw [hgroup, ← Finset.sum_range_reflect, ascensionFun_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htle : t ≤ fixedCount σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hfle : fixedCount σ ≤ k := fixedCount_le σ
  have hsub1 : fixedCount σ - (fixedCount σ - t) = t := Nat.sub_sub_self htle
  have hsub2 : fixedCount σ - t + (k - fixedCount σ) = k - t := by omega
  have hsign : (-1 : ℂ) ^ (k + t) = (-1 : ℂ) ^ (k - t) := by
    have hk_eq : k + t = (k - t) + 2 * t := by omega
    rw [hk_eq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [Nat.add_sub_cancel, hsub1, hsub2, Nat.choose_symm htle, hsign]
  ring

/-! ### 3. Theorem 3.3: Upward Dimension Recursion for $\mathrm{Wg}_{k, n}$ -/

private lemma reflection_row_inner_castSucc {d : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) (i j : Fin (d + 1)) :
    (∑ p : Fin d,
      Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) i p.castSucc *
        starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) j p.castSucc)) =
      (if i = j then (1 : ℂ) else 0) -
        (x : EuclideanSpace ℂ (Fin (d + 1))) i *
          starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) j) := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hU := Matrix.mem_unitaryGroup_iff.mp (Matrix.reflectionMat_mem_unitaryGroup hx)
  have hij := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ ↦ M i j) hU
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply] at hij
  rw [Fin.sum_univ_castSucc, Matrix.reflectionMat_apply_last hx i,
    Matrix.reflectionMat_apply_last hx j] at hij
  exact eq_sub_of_add_eq hij

/-- **Theorem 3.3, pointwise form** (`\label{thm:recursive}`,
`CollinsMatsumoto20251024.tex:930-936, 981-1046`): for $1 \le k$, $k + 1 \le n$, and
$\pi \in \mathfrak{S}_k$,
$\mathrm{Wg}_{k,n}(\pi) = (\mathrm{as}_{k,n} * \mathrm{Wg}_{k,n-1})(\pi)$. -/
theorem weingartenFun_eq_permConv_ascensionFun_apply {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (π : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) π =
      permConv (ascensionFun k n) (weingartenFun ((n - 1 : ℕ) : ℂ)) π := by
  have hkn_le : k ≤ n := Nat.le_of_succ_le hkn
  rw [weingarten_eq_haar_col_moment hkn_le π]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : k ≤ d := Nat.succ_le_succ_iff.mp hkn
  have hn1 : 1 ≤ d + 1 := Nat.le_succ_of_le (le_trans hk hd)
  simp only [Nat.add_sub_cancel]
  let i₀ : Fin k → Fin (d + 1) := Fin.castLE hkn_le
  have hi₀_eq : ∀ r : Fin k, i₀ r = (Fin.castLE hd r).castSucc := fun _ ↦ rfl
  have hentry : ∀ (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1)
      (V : Matrix.unitaryGroup (Fin d) ℂ) (i : Fin (d + 1)) (r : Fin k),
      (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V).1 i (i₀ r) =
        ∑ p : Fin d, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) i p.castSucc *
          V.1 p (Fin.castLE hd r) := by
    intro x V i r
    rw [hi₀_eq r]
    change (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) *
      (Matrix.unitaryBlockDiagOne V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) i
        (Fin.castLE hd r).castSucc = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.unitaryBlockDiagOne_apply_last_castSucc, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.unitaryBlockDiagOne_apply_castSucc_castSucc]
  let F : Matrix.unitaryGroup (Fin (d + 1)) ℂ → ℂ := fun U ↦
    (∏ r : Fin k, U.1 (i₀ r) (i₀ r)) *
      (∏ r : Fin k, starRingEnd ℂ (U.1 (i₀ (π r)) (i₀ r)))
  have hF_cont : Continuous F := by
    refine (continuous_prod_finset _ fun r _ ↦ ?_).mul
      (continuous_prod_finset _ fun r _ ↦ Complex.continuous_conj.comp ?_)
    · exact (continuous_apply (i₀ r)).comp ((continuous_apply (i₀ r)).comp continuous_subtype_val)
    · exact (continuous_apply (i₀ r)).comp
        ((continuous_apply (i₀ (π r))).comp continuous_subtype_val)
  have hF_int : Integrable F (haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ U, F U ∂haarProb (Matrix.unitaryGroup (Fin (d + 1)) ℂ) = _
  rw [integral_unitaryGroup_haarProb_eq_integral_integral hF_int]
  have Dinner : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1,
      (∫ V : Matrix.unitaryGroup (Fin d) ℂ,
        F (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V)
        ∂haarProb (Matrix.unitaryGroup (Fin d) ℂ)) =
      ∑ ρ : Equiv.Perm (Fin k),
        (∏ r : Fin k,
          ((if r = ρ r then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ r) *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ (ρ r))))) *
          weingartenFun (d : ℂ) (ρ⁻¹ * π) := by
    intro x
    have hexpV : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
        F (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V) =
          ∑ pq : (Fin k → Fin d) × (Fin k → Fin d),
            ((∏ r : Fin k, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (i₀ r) (pq.1 r).castSucc) *
              (∏ r : Fin k, starRingEnd ℂ
                (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                  (i₀ (π r)) (pq.2 r).castSucc))) *
            ((∏ r : Fin k, V.1 (pq.1 r) (Fin.castLE hd r)) *
              (∏ r : Fin k, starRingEnd ℂ (V.1 (pq.2 r) (Fin.castLE hd r)))) := by
      intro V
      dsimp only [F]
      simp_rw [hentry x V, map_sum, map_mul]
      rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      simp only [Finset.univ_product_univ]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    simp_rw [hexpV]
    have hintV : ∀ pq ∈ (Finset.univ : Finset ((Fin k → Fin d) × (Fin k → Fin d))),
        Integrable (fun V : Matrix.unitaryGroup (Fin d) ℂ ↦
          ((∏ r : Fin k, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (i₀ r) (pq.1 r).castSucc) *
            (∏ r : Fin k, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (i₀ (π r)) (pq.2 r).castSucc))) *
          ((∏ r : Fin k, V.1 (pq.1 r) (Fin.castLE hd r)) *
            (∏ r : Fin k, starRingEnd ℂ (V.1 (pq.2 r) (Fin.castLE hd r)))))
          (haarProb (Matrix.unitaryGroup (Fin d) ℂ)) := by
      intro pq _
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine continuous_const.mul ((continuous_prod_finset _ fun r _ ↦ ?_).mul
        (continuous_prod_finset _ fun r _ ↦ Complex.continuous_conj.comp ?_))
      · exact (continuous_apply (Fin.castLE hd r)).comp
          ((continuous_apply (pq.1 r)).comp continuous_subtype_val)
      · exact (continuous_apply (Fin.castLE hd r)).comp
          ((continuous_apply (pq.2 r)).comp continuous_subtype_val)
    rw [integral_sum_finset _ hintV]
    simp_rw [integral_const_mul, unitaryWeingarten_formula d k _ (Fin.castLE hd) _ (Fin.castLE hd)]
    have htau_collapse : ∀ (p q : Fin k → Fin d) (σ : Equiv.Perm (Fin k)),
        (∑ τ : Equiv.Perm (Fin k),
          (∏ r : Fin k, if p (σ r) = q r then (1 : ℂ) else 0) *
            (∏ r : Fin k, if Fin.castLE hd (τ r) = Fin.castLE hd r then (1 : ℂ) else 0) *
            weingartenFun (d : ℂ) (σ * τ⁻¹)) =
        (∏ r : Fin k, if p (σ r) = q r then (1 : ℂ) else 0) * weingartenFun (d : ℂ) σ := by
      intro p q σ
      rw [Finset.sum_eq_single 1]
      · simp
      · intro τ _ hτ
        have hex : ∃ r : Fin k, τ r ≠ r :=
          not_forall.mp fun hall ↦ hτ (Equiv.ext hall)
        obtain ⟨r₀, hr₀⟩ := hex
        have hzero : (∏ r : Fin k,
            if Fin.castLE hd (τ r) = Fin.castLE hd r then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀)
            (ite_eq_right fun h ↦ hr₀ (Fin.castLE_injective hd h))
        rw [hzero, mul_zero, zero_mul]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    simp_rw [htau_collapse, Finset.mul_sum]
    rw [Finset.sum_comm]
    let ePerm : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
      (Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulRight π)
    rw [← Equiv.sum_comp ePerm]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hsigma_eq : ePerm ρ = ρ⁻¹ * π := rfl
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have hq_collapse : ∀ p : Fin k → Fin d,
        (∑ q : Fin k → Fin d,
          ((∏ r : Fin k, Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (i₀ r) (p r).castSucc) *
            (∏ r : Fin k, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (i₀ (π r)) (q r).castSucc))) *
          ((∏ r : Fin k, if p (ePerm ρ r) = q r then (1 : ℂ) else 0) *
            weingartenFun (d : ℂ) (ePerm ρ))) =
        (∏ r : Fin k,
          Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ r) (p r).castSucc *
            starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
              (i₀ (ρ r)) (p r).castSucc)) *
          weingartenFun (d : ℂ) (ρ⁻¹ * π) := by
      intro p
      rw [Finset.sum_eq_single (fun r ↦ p (ePerm ρ r))]
      · have hreindex :
            (∏ r : Fin k, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (i₀ (π r)) (p (ePerm ρ r)).castSucc)) =
            ∏ s : Fin k, starRingEnd ℂ
              (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
                (i₀ (ρ s)) (p s).castSucc) := by
          refine Fintype.prod_equiv (ePerm ρ) _ _ fun r ↦ ?_
          have hπ : π r = ρ (ePerm ρ r) := by simp [ePerm, Equiv.Perm.mul_apply]
          rw [hπ]
        simp only [↓reduceIte, Finset.prod_const_one, one_mul]
        rw [hreindex, ← Finset.prod_mul_distrib, hsigma_eq]
      · intro q _ hq
        have hex : ∃ r : Fin k, p (ePerm ρ r) ≠ q r :=
          not_forall.mp fun hall ↦ hq (funext hall).symm
        obtain ⟨r₀, hr₀⟩ := hex
        have hzero : (∏ r : Fin k, if p (ePerm ρ r) = q r then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
        rw [hzero, zero_mul, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_congr rfl fun p _ ↦ hq_collapse p, ← Finset.sum_mul]
    congr 1
    refine (Fintype.prod_sum fun (r : Fin k) (p : Fin d) ↦
      Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ r) p.castSucc *
        starRingEnd ℂ (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin (d + 1)))
          (i₀ (ρ r)) p.castSucc)).symm.trans ?_
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [reflection_row_inner_castSucc x (i₀ r) (i₀ (ρ r))]
    congr 1
    exact ite_congr (propext (Fin.castLE_injective hkn_le).eq_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp_rw [Dinner]
  have hintX : ∀ ρ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (∏ r : Fin k,
          ((if r = ρ r then (1 : ℂ) else 0) -
            (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ r) *
              starRingEnd ℂ ((x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ (ρ r))))) *
          weingartenFun (d : ℂ) (ρ⁻¹ * π))
        (uniformSphereMeasure (EuclideanSpace ℂ (Fin (d + 1)))) := by
    intro ρ _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_prod_finset _ fun r _ ↦ continuous_const.sub ?_).mul continuous_const
    have hc1 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ r) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (i₀ r)).comp continuous_subtype_val
    have hc2 : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        (x : EuclideanSpace ℂ (Fin (d + 1))) (i₀ (ρ r)) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (i₀ (ρ r))).comp continuous_subtype_val
    exact hc1.mul (Complex.continuous_conj.comp hc2)
  rw [integral_sum_finset _ hintX, permConv_def]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [integral_mul_const, ← ascensionFun_eq_sphere_moment hn1 hkn_le ρ]

/-- **Theorem 3.3** (`\label{thm:recursive}`, `CollinsMatsumoto20251024.tex:930-936`): for
$1 \le k$ and $k + 1 \le n$, $\mathrm{Wg}_{k,n} = \mathrm{as}_{k,n} * \mathrm{Wg}_{k,n-1}$. -/
theorem weingartenFun_eq_permConv_ascensionFun {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    weingartenFun (k := k) (n : ℂ) =
      permConv (ascensionFun k n) (weingartenFun ((n - 1 : ℕ) : ℂ)) :=
  funext (weingartenFun_eq_permConv_ascensionFun_apply hk hkn)

end Papers.arxiv_2510_21186

end
