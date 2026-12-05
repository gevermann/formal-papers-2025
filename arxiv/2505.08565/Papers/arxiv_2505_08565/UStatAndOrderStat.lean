module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Symmetric Kernel Properties and Order-Statistic Representation

Symmetry, measurability, $L^2(\mu^{\otimes 3})$ regularity, triplet-sum expansion, and exact
order-statistic $L$-statistic representation for the degree-$3$ $U$-statistic $\widehat{\Delta}_n$
of Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`), proved under standard Lean axioms.

## Main declarations

- `isSymmetricKernel_symmetryKernel`, `measurable_symmetryKernel`, `memLp_two_symmetryKernel`:
  symmetry, Borel measurability, and $L^2(\mu^{\otimes 3})$ regularity of the degree-$3$ kernel
  $h$ (`\label{h}`).
- `symmetryUStat_eq_triplet_sum`: triplet-sum representation of $\widehat{\Delta}_n$
  (`\label{test statistic}`).
- `sum_triplet_max_eq_orderStatistic`, `sum_triplet_min_eq_orderStatistic`,
  `symmetryUStat_eq_orderStatFormula`: order-statistic expansions of the triplet extrema sums and
  the resulting exact $L$-statistic formula for $\widehat{\Delta}_n$.
- `orderStatistic_eq_of_monotone`: evaluation of `TauCeti.orderStatistic` on monotone tuples.

## Source correspondence

- `isSymmetricKernel_symmetryKernel`, `measurable_symmetryKernel`, `memLp_two_symmetryKernel`:
  Section 3 (`\label{h}`, line 334).
- `symmetryUStat_eq_triplet_sum`, `sum_triplet_max_eq_orderStatistic`,
  `sum_triplet_min_eq_orderStatistic`, `symmetryUStat_eq_orderStatFormula`: Section 3
  (`\label{test statistic}`, lines 328–360).

## Formalization notes

None for the kernel properties and order-statistic expansions in Section 3 (lines 328–360).
-/

public section

namespace Papers.arxiv_2505_08565

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Kernel Symmetry, Measurability, and $L^2$ Regularity (`\label{h}`) -/

private noncomputable def max3 (y : Fin 3 → ℝ) : ℝ := max (max (y 0) (y 1)) (y 2)
private noncomputable def min3 (y : Fin 3 → ℝ) : ℝ := min (min (y 0) (y 1)) (y 2)

private lemma max3_eq_sup' (y : Fin 3 → ℝ) :
    max3 y = Finset.univ.sup' Finset.univ_nonempty y := by
  refine le_antisymm ?_ ?_
  · exact max_le
      (max_le (Finset.le_sup' y (Finset.mem_univ 0)) (Finset.le_sup' y (Finset.mem_univ 1)))
      (Finset.le_sup' y (Finset.mem_univ 2))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _

private lemma min3_eq_inf' (y : Fin 3 → ℝ) :
    min3 y = Finset.univ.inf' Finset.univ_nonempty y := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact min_le_right _ _
  · exact le_min
      (le_min (Finset.inf'_le y (Finset.mem_univ 0)) (Finset.inf'_le y (Finset.mem_univ 1)))
      (Finset.inf'_le y (Finset.mem_univ 2))

private lemma isSymmetricKernel_max3 : IsSymmetricKernel max3 := by
  intro e y
  simp only [max3_eq_sup']
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' y (Finset.mem_univ (e i)))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have h := Finset.le_sup' (fun b ↦ y (e b)) (Finset.mem_univ (e.symm i))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

private lemma isSymmetricKernel_min3 : IsSymmetricKernel min3 := by
  intro e y
  simp only [min3_eq_inf']
  refine le_antisymm
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
    (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le y (Finset.mem_univ (e i)))
  have h := Finset.inf'_le (fun b ↦ y (e b)) (Finset.mem_univ (e.symm i))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

private lemma sum3_eq_sum (y : Fin 3 → ℝ) : y 0 + y 1 + y 2 = ∑ i : Fin 3, y i := by
  rw [Fin.sum_univ_three]

/-- The degree-$3$ kernel `symmetryKernel` is symmetric under coordinate permutations. -/
theorem isSymmetricKernel_symmetryKernel : IsSymmetricKernel symmetryKernel := by
  intro e y
  have h1 := isSymmetricKernel_max3 e y
  have h2 := isSymmetricKernel_min3 e y
  dsimp only [max3, min3, Function.comp_apply] at h1 h2
  simp only [symmetryKernel_apply, Function.comp_apply, h1, h2]
  have hsum : y (e 0) + y (e 1) + y (e 2) = y 0 + y 1 + y 2 := by
    rw [← Fin.sum_univ_three (fun i ↦ y (e i)), ← Fin.sum_univ_three y]
    exact Equiv.sum_comp e y
  rw [hsum]

/-- The degree-$3$ kernel `symmetryKernel` is Borel measurable. -/
theorem measurable_symmetryKernel : Measurable symmetryKernel := by
  rw [symmetryKernel_def]
  have hm0 : Measurable (fun x : Fin 3 → ℝ ↦ x 0) := measurable_pi_apply 0
  have hm1 : Measurable (fun x : Fin 3 → ℝ ↦ x 1) := measurable_pi_apply 1
  have hm2 : Measurable (fun x : Fin 3 → ℝ ↦ x 2) := measurable_pi_apply 2
  exact (((hm0.max hm1).max hm2).add ((hm0.min hm1).min hm2) |>.const_mul (1 / 2 : ℝ)).sub
    (((hm0.add hm1).add hm2).const_mul (1 / 3 : ℝ))

/-- If $\mathrm{id} \in L^2(\mu)$, then `symmetryKernel` belongs to $L^2(\mu^{\otimes 3})$. -/
theorem memLp_two_symmetryKernel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    MemLp symmetryKernel 2 (Measure.pi fun _ : Fin 3 ↦ μ) := by
  have h0 : MemLp (fun x : Fin 3 → ℝ ↦ x 0) 2 (Measure.pi fun _ : Fin 3 ↦ μ) :=
    hμ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 ↦ μ) 0)
  have h1 : MemLp (fun x : Fin 3 → ℝ ↦ x 1) 2 (Measure.pi fun _ : Fin 3 ↦ μ) :=
    hμ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 ↦ μ) 1)
  have h2 : MemLp (fun x : Fin 3 → ℝ ↦ x 2) 2 (Measure.pi fun _ : Fin 3 ↦ μ) :=
    hμ2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 ↦ μ) 2)
  refine ((h0.norm.add h1.norm).add h2.norm).const_mul (4 / 3 : ℝ) |>.mono'
    measurable_symmetryKernel.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmax : |max (max (x 0) (x 1)) (x 2)| ≤ |x 0| + |x 1| + |x 2| := by
    have h12 : |max (x 0) (x 1)| ≤ |x 0| + |x 1| := by
      rcases le_total (x 0) (x 1) with h | h
      · rw [max_eq_right h]; linarith [abs_nonneg (x 0)]
      · rw [max_eq_left h]; linarith [abs_nonneg (x 1)]
    rcases le_total (max (x 0) (x 1)) (x 2) with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    · rw [max_eq_left h]; linarith [abs_nonneg (x 2)]
  have hmin : |min (min (x 0) (x 1)) (x 2)| ≤ |x 0| + |x 1| + |x 2| := by
    have h12 : |min (x 0) (x 1)| ≤ |x 0| + |x 1| := by
      rcases le_total (x 0) (x 1) with h | h
      · rw [min_eq_left h]; linarith [abs_nonneg (x 1)]
      · rw [min_eq_right h]; linarith [abs_nonneg (x 0)]
    rcases le_total (min (x 0) (x 1)) (x 2) with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (x 2)]
    · rw [min_eq_right h]; linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hsum : |x 0 + x 1 + x 2| ≤ |x 0| + |x 1| + |x 2| := by
    linarith [abs_add_le (x 0 + x 1) (x 2), abs_add_le (x 0) (x 1)]
  calc ‖symmetryKernel x‖
      = |(1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)) -
          (1 / 3 : ℝ) * (x 0 + x 1 + x 2)| := by
        rw [symmetryKernel_apply, Real.norm_eq_abs]
    _ ≤ |(1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2))| +
        |(1 / 3 : ℝ) * (x 0 + x 1 + x 2)| := abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * (|max (max (x 0) (x 1)) (x 2)| + |min (min (x 0) (x 1)) (x 2)|) +
        (1 / 3 : ℝ) * |x 0 + x 1 + x 2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      gcongr
      exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ((|x 0| + |x 1| + |x 2|) + (|x 0| + |x 1| + |x 2|)) +
        (1 / 3 : ℝ) * (|x 0| + |x 1| + |x 2|) := by gcongr
    _ = (4 / 3 : ℝ) * (((fun y : Fin 3 → ℝ ↦ ‖y 0‖) + (fun y : Fin 3 → ℝ ↦ ‖y 1‖)) +
          fun y : Fin 3 → ℝ ↦ ‖y 2‖) x := by
      simp only [Pi.add_apply, Real.norm_eq_abs]; ring

/-! ### 2. Triplet Sum Representation (`\label{test statistic}`) -/

private abbrev OrderedTriplet (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.2.1 < t.1 ∧ t.2.2 < t.2.1}

private def tripletVec {n : ℕ} (t : OrderedTriplet n) : Fin 3 → Fin n :=
  ![t.1.1, t.1.2.1, t.1.2.2]

private lemma tripletVec_injective {n : ℕ} (t : OrderedTriplet n) :
    Function.Injective (tripletVec t) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab (ne_of_gt t.2.1)
    | exact absurd hab (ne_of_gt t.2.2)
    | exact absurd hab (ne_of_lt t.2.1)
    | exact absurd hab (ne_of_lt t.2.2)
    | exact absurd hab (ne_of_gt (t.2.2.trans t.2.1))
    | exact absurd hab (ne_of_lt (t.2.2.trans t.2.1))

private def tripletPermToEmb {n : ℕ} (p : OrderedTriplet n × Equiv.Perm (Fin 3)) :
    Fin 3 ↪ Fin n :=
  ⟨tripletVec p.1 ∘ p.2, (tripletVec_injective p.1).comp p.2.injective⟩

private lemma tripletPermToEmb_bijective (n : ℕ) :
    Function.Bijective (tripletPermToEmb (n := n)) := by
  constructor
  · rintro ⟨t₁, σ₁⟩ ⟨t₂, σ₂⟩ h
    have hfun : tripletVec t₁ ∘ σ₁ = tripletVec t₂ ∘ σ₂ := congrArg DFunLike.coe h
    have hrange : Set.range (tripletVec t₁) = Set.range (tripletVec t₂) := by
      rw [← σ₁.surjective.range_comp (tripletVec t₁),
        ← σ₂.surjective.range_comp (tripletVec t₂), hfun]
    have hex : ∀ (t : OrderedTriplet n) (u : Fin n),
        u ∈ Set.range (tripletVec t) ↔ u = t.1.1 ∨ u = t.1.2.1 ∨ u = t.1.2.2 := by
      intro t u
      simp only [mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, rfl⟩
        fin_cases y <;> simp [tripletVec]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hmem : ∀ u : Fin n,
        (u = t₁.1.1 ∨ u = t₁.1.2.1 ∨ u = t₁.1.2.2) ↔
          (u = t₂.1.1 ∨ u = t₂.1.2.1 ∨ u = t₂.1.2.2) := by
      intro u
      rw [← hex t₁ u, ← hex t₂ u, hrange]
    have ht1 : t₁.1.1 = t₂.1.1 := by
      have hm1 := (hmem t₁.1.1).mp (Or.inl rfl)
      have hm2 := (hmem t₂.1.1).mpr (Or.inl rfl)
      refine le_antisymm ?_ ?_
      · rcases hm1 with a | a | a
        · exact le_of_eq a
        · exact a ▸ t₂.2.1.le
        · exact a ▸ (t₂.2.2.trans t₂.2.1).le
      · rcases hm2 with a | a | a
        · exact le_of_eq a
        · exact a ▸ t₁.2.1.le
        · exact a ▸ (t₁.2.2.trans t₁.2.1).le
    have ht3 : t₁.1.2.2 = t₂.1.2.2 := by
      have hm1 := (hmem t₁.1.2.2).mp (Or.inr (Or.inr rfl))
      have hm2 := (hmem t₂.1.2.2).mpr (Or.inr (Or.inr rfl))
      refine le_antisymm ?_ ?_
      · rcases hm2 with a | a | a
        · exact a ▸ (t₁.2.2.trans t₁.2.1).le
        · exact a ▸ t₁.2.2.le
        · exact le_of_eq a.symm
      · rcases hm1 with a | a | a
        · exact a ▸ (t₂.2.2.trans t₂.2.1).le
        · exact a ▸ t₂.2.2.le
        · exact le_of_eq a.symm
    have ht2 : t₁.1.2.1 = t₂.1.2.1 := by
      rcases (hmem t₁.1.2.1).mp (Or.inr (Or.inl rfl)) with a | a | a
      · exact absurd (a.trans ht1.symm) (ne_of_lt t₁.2.1)
      · exact a
      · exact absurd (a.trans ht3.symm) (ne_of_gt t₁.2.2)
    have ht : t₁ = t₂ := Subtype.ext (Prod.ext ht1 (Prod.ext ht2 ht3))
    subst ht
    exact Prod.ext rfl (Equiv.ext fun a ↦ tripletVec_injective t₁ (congrFun hfun a))
  · intro e
    let y : Fin 3 → Fin n := fun a ↦ e a
    let s : Equiv.Perm (Fin 3) := Tuple.sort y
    have hs_strict : StrictMono (y ∘ s) :=
      (Tuple.monotone_sort y).strictMono_of_injective (e.injective.comp s.injective)
    let t : OrderedTriplet n :=
      ⟨((y ∘ s) 2, (y ∘ s) 1, (y ∘ s) 0), ⟨hs_strict (by decide), hs_strict (by decide)⟩⟩
    let σ : Equiv.Perm (Fin 3) := s.symm.trans (Equiv.swap (0 : Fin 3) 2)
    refine ⟨(t, σ), ?_⟩
    ext a
    simp only [tripletPermToEmb, Function.Embedding.coeFn_mk, Function.comp_apply, σ,
      Equiv.trans_apply]
    have hswap : ∀ b : Fin 3, tripletVec t (Equiv.swap (0 : Fin 3) 2 b) = (y ∘ s) b := by
      intro b; fin_cases b <;> rfl
    rw [hswap (s.symm a)]
    simp [y]

private lemma sum_orderedTriplet_eq {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ t : OrderedTriplet n, f t.1.1 t.1.2.1 t.1.2.2) =
      ∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            f i j k := by
  have hS : ∀ p : Fin n × Fin n × Fin n,
      p ∈ Finset.univ.filter (fun q : Fin n × Fin n × Fin n ↦ q.2.1 < q.1 ∧ q.2.2 < q.2.1) ↔
        p.2.1 < p.1 ∧ p.2.2 < p.2.1 := fun _ ↦ by simp
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin n × Fin n × Fin n ↦
    q.2.1 < q.1 ∧ q.2.2 < q.2.1) hS (fun p ↦ f p.1 p.2.1 p.2.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hji
  · simp only [hji, true_and, Finset.sum_filter]
  · simp [hji]

private lemma sum_emb_eq_six_mul_sum_triplet {n : ℕ} {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsSymmetricKernel g) (x : Fin n → ℝ) :
    (∑ e : Fin 3 ↪ Fin n, g (x ∘ e)) =
      6 * ∑ t : OrderedTriplet n, g ![x t.1.1, x t.1.2.1, x t.1.2.2] := by
  let eqv := Equiv.ofBijective (tripletPermToEmb (n := n)) (tripletPermToEmb_bijective n)
  rw [← eqv.sum_comp (fun e : Fin 3 ↪ Fin n ↦ g (x ∘ e)), Fintype.sum_prod_type]
  have hinner : ∀ t : OrderedTriplet n,
      (∑ σ : Equiv.Perm (Fin 3), g (x ∘ eqv (t, σ))) =
        6 * g ![x t.1.1, x t.1.2.1, x t.1.2.2] := by
    intro t
    have hterm : ∀ σ : Equiv.Perm (Fin 3),
        g (x ∘ eqv (t, σ)) = g ![x t.1.1, x t.1.2.1, x t.1.2.2] := by
      intro σ
      have hcomp : x ∘ eqv (t, σ) = ![x t.1.1, x t.1.2.1, x t.1.2.2] ∘ σ := by
        ext a
        simp only [Function.comp_apply, eqv, Equiv.ofBijective_apply, tripletPermToEmb,
          Function.Embedding.coeFn_mk, tripletVec]
        generalize σ a = b
        fin_cases b <;> rfl
      rw [hcomp]
      exact hg σ _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num
  simp_rw [hinner]
  rw [← Finset.mul_sum]

private lemma sum_triplet_perm_invariant {n : ℕ} {g : (Fin 3 → ℝ) → ℝ}
    (hg : IsSymmetricKernel g) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ t : OrderedTriplet n, g ![(x ∘ σ) t.1.1, (x ∘ σ) t.1.2.1, (x ∘ σ) t.1.2.2]) =
      ∑ t : OrderedTriplet n, g ![x t.1.1, x t.1.2.1, x t.1.2.2] := by
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h6
  rw [← sum_emb_eq_six_mul_sum_triplet hg (x ∘ σ), ← sum_emb_eq_six_mul_sum_triplet hg x]
  let eσ : (Fin 3 ↪ Fin n) ≃ (Fin 3 ↪ Fin n) :=
    { toFun := fun e ↦ e.trans σ.toEmbedding
      invFun := fun e ↦ e.trans σ.symm.toEmbedding
      left_inv := fun e ↦ by ext a; simp
      right_inv := fun e ↦ by ext a; simp }
  rw [← eσ.sum_comp (fun e : Fin 3 ↪ Fin n ↦ g (x ∘ e))]
  rfl

/-- Triplet sum representation of the degree-$3$ $U$-statistic $\widehat{\Delta}_n$. -/
theorem symmetryUStat_eq_triplet_sum {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    symmetryUStat x =
      ((n.choose 3 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
            ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
              symmetryKernel ![x i, x j, x k] := by
  have hchoose_ne : ((n.choose 3 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  rw [symmetryUStat_apply, orderedUStatistic_def, smul_eq_mul]
  have hcard_emb : Fintype.card (Fin 3 ↪ Fin n) = 6 * n.choose 3 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
    rfl
  rw [hcard_emb, sum_emb_eq_six_mul_sum_triplet isSymmetricKernel_symmetryKernel x,
    sum_orderedTriplet_eq (fun i j k ↦ symmetryKernel ![x i, x j, x k])]
  push_cast
  field_simp [hchoose_ne]

/-! ### 3. Order-Statistic Expansions and $L$-Statistic Representation -/

private lemma two_mul_sum_range (m : ℕ) : 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m
    · simp
    · simp; ring

private lemma card_fin_lt {n : ℕ} (j : Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ k < j)).card = (j : ℕ) := by
  rw [← Fin.card_Iio]
  congr 1
  ext k
  simp

private lemma sum_card_fin_lt {n : ℕ} (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      (Finset.univ.filter (fun k : Fin n ↦ k < j)).card) =
      ∑ a ∈ Finset.range (i : ℕ), a := by
  simp_rw [card_fin_lt]
  refine Finset.sum_bij (fun (j : Fin n) (_ : j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i)) ↦
      (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro a ha
    have hai : a < (i : ℕ) := Finset.mem_range.mp ha
    refine ⟨⟨a, hai.trans i.2⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.mk_lt_mk.mpr hai
  · intro _ _
    rfl

/-- Order-statistic expansion of the triplet maxima sum:
$\sum_{i > j > k} \max(X_i, X_j, X_k) = \frac{1}{2} \sum_{r=0}^{n-1} r(r - 1) X_{(r+1)}$. -/
theorem sum_triplet_max_eq_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          max (max (x i) (x j)) (x k) =
      (1 / 2 : ℝ) * ∑ r : Fin n, ((r : ℝ) * ((r : ℝ) - 1) * TauCeti.orderStatistic r x) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let y : Fin n → ℝ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hperm := sum_triplet_perm_invariant isSymmetricKernel_max3 x σ
  dsimp only [max3] at hperm
  have hv : ∀ (z : Fin n → ℝ) (t : OrderedTriplet n),
      max (max (![z t.1.1, z t.1.2.1, z t.1.2.2] 0) (![z t.1.1, z t.1.2.1, z t.1.2.2] 1))
        (![z t.1.1, z t.1.2.1, z t.1.2.2] 2) = max (max (z t.1.1) (z t.1.2.1)) (z t.1.2.2) :=
    fun _ _ ↦ rfl
  simp_rw [hv] at hperm
  rw [← sum_orderedTriplet_eq (fun i j k ↦ max (max (x i) (x j)) (x k)), ← hperm,
    sum_orderedTriplet_eq (fun i j k ↦ max (max (y i) (y j)) (y k))]
  have hsum :
      (∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            max (max (y i) (y j)) (y k)) =
      ∑ i : Fin n, (∑ a ∈ Finset.range (i : ℕ), (a : ℝ)) * y i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            max (max (y i) (y j)) (y k)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ((Finset.univ.filter (fun k : Fin n ↦ k < j)).card : ℝ) * y i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          max (max (y i) (y j)) (y k) = y i := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [max_eq_left (hy_mono hj.2.le), max_eq_left (hy_mono (hk.2.trans hj.2).le)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hinner, ← Finset.sum_mul, ← Nat.cast_sum, sum_card_fin_lt i, Nat.cast_sum]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hord : y r = TauCeti.orderStatistic r x := by rw [TauCeti.orderStatistic_def]; rfl
  rw [hord]
  have h2 : (2 : ℝ) * ∑ a ∈ Finset.range (r : ℕ), (a : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hnat := two_mul_sum_range (r : ℕ)
    rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hrpos
    · simp [hr0]
    · have hcast : ((2 * ∑ j ∈ Finset.range (r : ℕ), j : ℕ) : ℝ) =
          (((r : ℕ) * ((r : ℕ) - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hrpos] at hcast
      exact hcast
  rw [← h2]
  ring

/-- Order-statistic expansion of the triplet minima sum:
$\sum_{i > j > k} \min(X_i, X_j, X_k) =
\frac{1}{2} \sum_{r=0}^{n-1} (n - r - 2)(n - r - 1) X_{(r+1)}$. -/
theorem sum_triplet_min_eq_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          min (min (x i) (x j)) (x k) =
      (1 / 2 : ℝ) *
        ∑ r : Fin n,
          (((n : ℝ) - (r : ℝ) - 2) * ((n : ℝ) - (r : ℝ) - 1) * TauCeti.orderStatistic r x) := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let y : Fin n → ℝ := x ∘ σ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hperm := sum_triplet_perm_invariant isSymmetricKernel_min3 x σ
  dsimp only [min3] at hperm
  have hv : ∀ (z : Fin n → ℝ) (t : OrderedTriplet n),
      min (min (![z t.1.1, z t.1.2.1, z t.1.2.2] 0) (![z t.1.1, z t.1.2.1, z t.1.2.2] 1))
        (![z t.1.1, z t.1.2.1, z t.1.2.2] 2) = min (min (z t.1.1) (z t.1.2.1)) (z t.1.2.2) :=
    fun _ _ ↦ rfl
  simp_rw [hv] at hperm
  rw [← sum_orderedTriplet_eq (fun i j k ↦ min (min (x i) (x j)) (x k)), ← hperm]
  have hmono_eval : ∀ t : OrderedTriplet n,
      min (min (y t.1.1) (y t.1.2.1)) (y t.1.2.2) = y t.1.2.2 := fun t ↦ by
    rw [min_eq_right (hy_mono t.2.1.le), min_eq_right (hy_mono t.2.2.le)]
  refine (Finset.sum_congr rfl fun t _ ↦ hmono_eval t).trans ?_
  have hgroup : (∑ t : OrderedTriplet n, y t.1.2.2) =
      ∑ k : Fin n,
        ((Finset.univ.filter (fun t : OrderedTriplet n ↦ t.1.2.2 = k)).card : ℝ) * y k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : OrderedTriplet n ↦ t.1.2.2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hord : y r = TauCeti.orderStatistic r x := by rw [TauCeti.orderStatistic_def]; rfl
  rw [hord]
  let m := n - 1 - (r : ℕ)
  have hcard_fiber :
      (Finset.univ.filter (fun t : OrderedTriplet n ↦ t.1.2.2 = r)).card =
        ∑ a ∈ Finset.range m, a := by
    let upper : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun q : Fin m × Fin m ↦ q.2 < q.1)
    have hupper_card : upper.card = ∑ a ∈ Finset.range m, a := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hrow : ∀ a : Fin m, (∑ b : Fin m, if b < a then 1 else 0) = (a : ℕ) := by
        intro a
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one, card_fin_lt]
      simp_rw [hrow]
      exact Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ a) m
    rw [← hupper_card]
    refine Finset.card_bij
      (fun (t : OrderedTriplet n)
        (ht : t ∈ Finset.univ.filter (fun t : OrderedTriplet n ↦ t.1.2.2 = r)) ↦
        (⟨(t.1.1 : ℕ) - ((r : ℕ) + 1), by
            have hk : t.1.2.2 = r := (Finset.mem_filter.mp ht).2
            have hlt : (r : ℕ) < (t.1.1 : ℕ) := hk ▸ (t.2.2.trans t.2.1)
            have hi : (t.1.1 : ℕ) < n := t.1.1.2
            omega⟩,
         ⟨(t.1.2.1 : ℕ) - ((r : ℕ) + 1), by
            have hk : t.1.2.2 = r := (Finset.mem_filter.mp ht).2
            have hlt : (r : ℕ) < (t.1.2.1 : ℕ) := hk ▸ t.2.2
            have hj : (t.1.2.1 : ℕ) < n := t.1.2.1.2
            omega⟩)) ?_ ?_ ?_
    · intro t ht
      have hk : t.1.2.2 = r := (Finset.mem_filter.mp ht).2
      have hjr : (r : ℕ) < (t.1.2.1 : ℕ) := hk ▸ t.2.2
      have hij : (t.1.2.1 : ℕ) < (t.1.1 : ℕ) := t.2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have hk₁ : t₁.1.2.2 = r := (Finset.mem_filter.mp ht₁).2
      have hk₂ : t₂.1.2.2 = r := (Finset.mem_filter.mp ht₂).2
      have h1 : (t₁.1.1 : ℕ) - ((r : ℕ) + 1) = (t₂.1.1 : ℕ) - ((r : ℕ) + 1) :=
        congrArg (fun q : Fin m × Fin m ↦ (q.1 : ℕ)) h
      have h2 : (t₁.1.2.1 : ℕ) - ((r : ℕ) + 1) = (t₂.1.2.1 : ℕ) - ((r : ℕ) + 1) :=
        congrArg (fun q : Fin m × Fin m ↦ (q.2 : ℕ)) h
      have hlt₁ : (r : ℕ) < (t₁.1.2.1 : ℕ) := hk₁ ▸ t₁.2.2
      have hlt₂ : (r : ℕ) < (t₂.1.2.1 : ℕ) := hk₂ ▸ t₂.2.2
      have hlt₁' : (r : ℕ) < (t₁.1.1 : ℕ) := hlt₁.trans t₁.2.1
      have hlt₂' : (r : ℕ) < (t₂.1.1 : ℕ) := hlt₂.trans t₂.2.1
      exact Subtype.ext (Prod.ext (Fin.ext (by omega))
        (Prod.ext (Fin.ext (by omega)) (hk₁.trans hk₂.symm)))
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hq_lt : (q.2 : ℕ) < (q.1 : ℕ) := hq.2
      have hq1 : (q.1 : ℕ) < n - 1 - (r : ℕ) := q.1.2
      have hq2 : (q.2 : ℕ) < n - 1 - (r : ℕ) := q.2.2
      let t : OrderedTriplet n :=
        ⟨(⟨(r : ℕ) + 1 + (q.1 : ℕ), by omega⟩,
          ⟨(r : ℕ) + 1 + (q.2 : ℕ), by omega⟩,
          r),
         ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp [t]; omega)) (Fin.ext (by dsimp [t]; omega))
  have h2 : (2 : ℝ) * ((Finset.univ.filter (fun t : OrderedTriplet n ↦ t.1.2.2 = r)).card : ℝ) =
      ((n : ℝ) - (r : ℝ) - 2) * ((n : ℝ) - (r : ℝ) - 1) := by
    rw [hcard_fiber]
    have hnat := two_mul_sum_range m
    rcases le_or_gt (n - 1) (r : ℕ) with hr_top | hr_lt
    · have hm0 : m = 0 := by dsimp [m]; omega
      have hnr : (r : ℕ) = n - 1 := by omega
      have hn1 : 1 ≤ n := by omega
      have hcast_r : (r : ℝ) = (n : ℝ) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℝ) hnr
        push_cast [Nat.cast_sub hn1] at this
        exact this
      simp [hm0, hcast_r]
    · have hmpos : 1 ≤ m := by dsimp [m]; omega
      have hrn : (r : ℕ) ≤ n - 1 := hr_lt.le
      have hn1 : 1 ≤ n := by omega
      have hcast : ((2 * ∑ j ∈ Finset.range m, j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hmpos] at hcast
      have hm_cast : (m : ℝ) = (n : ℝ) - 1 - (r : ℝ) := by
        dsimp [m]
        rw [Nat.cast_sub hrn, Nat.cast_sub hn1]
        push_cast
        ring
      rw [hm_cast] at hcast
      rw [Nat.cast_sum, hcast]
      ring
  rw [← h2]
  ring

/-- Exact order-statistic $L$-statistic formula for $\widehat{\Delta}_n$. -/
theorem symmetryUStat_eq_orderStatFormula {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    symmetryUStat x = symmetryOrderStatFormula x := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdesc_cast : ((n.descFactorial 3 : ℕ) : ℝ) = 6 * ((n.choose 3 : ℕ) : ℝ) := by
    have h1 : n.descFactorial 3 = 6 * n.choose 3 := by
      simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 3
    exact_mod_cast h1
  have hchoose3 : ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
    have hdesc_val : ((n.descFactorial 3 : ℕ) : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
      have hn1' : 1 ≤ n := by omega
      have hn2' : 2 ≤ n := by omega
      push_cast [Nat.cast_sub hn1', Nat.cast_sub hn2']
      ring
    linarith
  have hlin_sum :
      (∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            (x i + x j + x k)) =
      ((n.choose 3 : ℕ) : ℝ) * (3 / (n : ℝ)) * ∑ r : Fin n, TauCeti.orderStatistic r x := by
    have hlin_sym : IsSymmetricKernel (fun y : Fin 3 → ℝ ↦ y 0 + y 1 + y 2) := by
      intro e y; simp only [sum3_eq_sum]; exact Equiv.sum_comp e y
    rw [← sum_orderedTriplet_eq (fun i j k ↦ x i + x j + x k)]
    have h6 : (6 : ℝ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h6
    have hleft := sum_emb_eq_six_mul_sum_triplet hlin_sym x
    have hcomp_eval : ∀ (e : Fin 3 ↪ Fin n),
        (x ∘ e) 0 + (x ∘ e) 1 + (x ∘ e) 2 = ∑ a : Fin 3, x (e a) := by
      intro e; rw [Fin.sum_univ_three]; rfl
    have hvec_eval : ∀ (t : OrderedTriplet n),
        ![x t.1.1, x t.1.2.1, x t.1.2.2] 0 + ![x t.1.1, x t.1.2.1, x t.1.2.2] 1 +
          ![x t.1.1, x t.1.2.1, x t.1.2.2] 2 = x t.1.1 + x t.1.2.1 + x t.1.2.2 :=
      fun _ ↦ rfl
    simp_rw [hcomp_eval, hvec_eval] at hleft
    rw [← hleft, Finset.sum_comm]
    have hswap_a : ∀ a : Fin 3,
        (∑ e : Fin 3 ↪ Fin n, x (e a)) = ∑ e : Fin 3 ↪ Fin n, x (e 0) := by
      intro a
      let ea : (Fin 3 ↪ Fin n) ≃ (Fin 3 ↪ Fin n) :=
        { toFun := fun e ↦ (Equiv.swap (0 : Fin 3) a).toEmbedding.trans e
          invFun := fun e ↦ (Equiv.swap (0 : Fin 3) a).toEmbedding.trans e
          left_inv := fun e ↦ by ext c; simp
          right_inv := fun e ↦ by ext c; simp }
      rw [← ea.sum_comp (fun e : Fin 3 ↪ Fin n ↦ x (e 0))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change x (e (Equiv.swap (0 : Fin 3) a 0)) = x (e a)
      simp
    simp_rw [hswap_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin 3 ↪ Fin n ↦ e 0)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ i : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e : Fin 3 ↪ Fin n ↦ e 0 = i), x (e 0)) =
          ((Nat.descFactorial (n - 1) 2 : ℕ) : ℝ) * x i := by
      intro i
      rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      let toRest : {e : Fin 3 ↪ Fin n // e 0 = i} → (Fin 2 ↪ {m : Fin n // m ≠ i}) :=
        fun e ↦ ⟨fun b ↦ ⟨e.1 b.succ, fun h ↦
          Fin.succ_ne_zero b (e.1.injective (h.trans e.2.symm))⟩,
          fun b₁ b₂ h ↦ Fin.succ_injective _ (e.1.injective (congrArg Subtype.val h))⟩
      have hbij_rest : Function.Bijective toRest := by
        constructor
        · intro e₁ e₂ h
          refine Subtype.ext (DFunLike.ext _ _ fun c ↦ ?_)
          refine Fin.cases (e₁.2.trans e₂.2.symm) (fun b ↦ ?_) c
          exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe h) b)
        · intro f
          let g : Fin 3 → Fin n := Fin.cons i (fun b ↦ (f b).1)
          have hg_inj : Function.Injective g := by
            intro c₁ c₂ hc
            cases c₁ using Fin.cases with
            | zero =>
              cases c₂ using Fin.cases with
              | zero => rfl
              | succ b₂ =>
                change i = (f b₂).1 at hc
                exact absurd hc.symm (f b₂).2
            | succ b₁ =>
              cases c₂ using Fin.cases with
              | zero =>
                change (f b₁).1 = i at hc
                exact absurd hc (f b₁).2
              | succ b₂ =>
                change (f b₁).1 = (f b₂).1 at hc
                exact congrArg Fin.succ (f.injective (Subtype.ext hc))
          refine ⟨⟨⟨g, hg_inj⟩, rfl⟩, ?_⟩
          ext b
          rfl
      have hcard_f : Fintype.card {e : Fin 3 ↪ Fin n // e 0 = i} =
          Nat.descFactorial (n - 1) 2 := by
        rw [Fintype.card_congr (Equiv.ofBijective toRest hbij_rest), Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [Fintype.card_subtype] at hcard_f
      exact_mod_cast hcard_f
    simp_rw [hfib, ← Finset.mul_sum]
    have hdesc3 : ((n.descFactorial 3 : ℕ) : ℝ) =
        (n : ℝ) * ((Nat.descFactorial (n - 1) 2 : ℕ) : ℝ) := by
      have hn1' : 1 ≤ n := by omega
      have hstep := Nat.succ_descFactorial_succ (n - 1) 2
      rw [Nat.sub_add_cancel hn1'] at hstep
      exact_mod_cast hstep
    have hsum_ord : ∑ i : Fin n, x i = ∑ r : Fin n, TauCeti.orderStatistic r x := by
      rw [← Equiv.sum_comp (Tuple.sort x) x]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [TauCeti.orderStatistic_def]
    have hmul : (3 : ℝ) * (((Nat.descFactorial (n - 1) 2 : ℕ) : ℝ) * ∑ i : Fin n, x i) =
        ((n.descFactorial 3 : ℕ) : ℝ) * (3 / (n : ℝ)) * ∑ i : Fin n, x i := by
      rw [hdesc3]
      field_simp [hn0]
    push_cast
    rw [hmul, hsum_ord, hdesc_cast]
    ring
  rw [symmetryUStat_eq_triplet_sum hn x, symmetryOrderStatFormula_def]
  simp_rw [symmetryKernel_apply]
  have hsplit_inner : ∀ i j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
        ((1 / 2 : ℝ) * (max (max (![x i, x j, x k] 0) (![x i, x j, x k] 1)) (![x i, x j, x k] 2) +
          min (min (![x i, x j, x k] 0) (![x i, x j, x k] 1)) (![x i, x j, x k] 2)) -
          (1 / 3 : ℝ) * (![x i, x j, x k] 0 + ![x i, x j, x k] 1 + ![x i, x j, x k] 2))) =
      (1 / 2 : ℝ) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), max (max (x i) (x j)) (x k)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), min (min (x i) (x j)) (x k))) -
        (1 / 3 : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (x i + x j + x k) := by
    intro i j
    have hv : ∀ k : Fin n,
        ((1 / 2 : ℝ) * (max (max (![x i, x j, x k] 0) (![x i, x j, x k] 1)) (![x i, x j, x k] 2) +
          min (min (![x i, x j, x k] 0) (![x i, x j, x k] 1)) (![x i, x j, x k] 2)) -
          (1 / 3 : ℝ) * (![x i, x j, x k] 0 + ![x i, x j, x k] 1 + ![x i, x j, x k] 2)) =
        (1 / 2 : ℝ) * (max (max (x i) (x j)) (x k) + min (min (x i) (x j)) (x k)) -
          (1 / 3 : ℝ) * (x i + x j + x k) := fun _ ↦ rfl
    simp_rw [hv]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [hsplit_inner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hlin_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [mul_add, sum_triplet_max_eq_orderStatistic x, sum_triplet_min_eq_orderStatistic x,
    hchoose3, mul_sub, mul_add]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  field_simp [hn0, hn1, hn2]
  ring

/-- For any monotone tuple $x : \mathrm{Fin}\, n \to \mathbb{R}$, the $r$-th order statistic
equals $x_r$. -/
theorem orderStatistic_eq_of_monotone {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) (r : Fin n) :
    TauCeti.orderStatistic r x = x r := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : Finset.Iic r ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≤ x r) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx (Finset.mem_Iic.mp hi)⟩
    have hcard : (Finset.Iic r).card ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ x r)).card :=
      Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · by_contra! hlt
    have hle := (TauCeti.orderStatistic_le_iff r x (TauCeti.orderStatistic r x)).mp le_rfl
    have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≤ TauCeti.orderStatistic r x) ⊆
        Finset.Iio r := by
      intro i hi
      have hxi : x i < x r := (Finset.mem_filter.mp hi).2.trans_lt hlt
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hri ↦ not_lt_of_ge (hx hri) hxi)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

end Papers.arxiv_2505_08565
