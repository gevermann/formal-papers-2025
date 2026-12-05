module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import Papers.arxiv_2511_02963.ConformalDefs
public import Papers.arxiv_2511_02963.RandomModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linear and $k$-Conformal Subhypergraphs of Random Uniform Hypergraphs

Formalization of Section 3 of Walner Mendonça, Meysam Miralaei, and
Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*, `arXiv:2511.02963v1`
(`https://arxiv.org/abs/2511.02963v1`), under standard Lean axioms:

1. **Overlapping-pair expectation bound**: `integral_card_overlappingEdgePairs_eq` and
   `integral_card_overlappingEdgePairs_le`.
2. **Pair-cover realization expectation bound**: `coverRealizations_eq_empty_of_lt`,
   `integral_card_coverRealizations_le`, `integral_card_coverRealizations_le_qRatio`, and
   `integral_sum_coverRealizations_le`.
3. **High-probability linear $k$-conformal pruning (`\label{k-pair-Helly}` /
   `\label{lemma:cored}`)**: `tendsto_binomialRandom_exists_linear_isCliqueConformal_of_two_le`
   (`2 ≤ s`, `3 ≤ k`) and `tendsto_binomialRandom_exists_linear_isCliqueConformal` (`3 ≤ k ≤ s`).
4. **Ramsey avoidance in primal graphs**: `lt_cliqueRamsey_self`,
   `tendsto_binomialRandom_exists_subhypergraph_not_isEdgeRamsey₂`, and the concrete `k = 3`,
   `s = 5` check `nonvacuity_conformalPrimal_three_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02963

open TauCeti TauCeti.UniformHypergraph SimpleGraph MeasureTheory ProbabilityTheory Finset
open scoped Finset SimpleGraph ProbabilityTheory unitInterval

/-! ### Private Combinatorial and Analytic Helpers -/

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (Nat.descFactorial_le_pow n k))

private lemma pow_le_two_pow_mul_factorial_mul_choose {v n : ℕ} (hvn : 2 * v ≤ n) :
    (n : ℝ) ^ v ≤ (2 : ℝ) ^ v * (v.factorial : ℝ) * (n.choose v : ℝ) := by
  have hnat : n ^ v ≤ 2 ^ v * (v.factorial * n.choose v) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    calc n ^ v = ∏ _i ∈ Finset.range v, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range v, (2 * (n - i)) :=
          Finset.prod_le_prod fun i hi ↦ by have hlt := Finset.mem_range.mp hi; omega
      _ = 2 ^ v * ∏ i ∈ Finset.range v, (n - i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  exact_mod_cast hnat.trans_eq (by ring)

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (f : ι → ℝ) : ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hx]

private lemma integral_finset_sum_binomialRandom {ι : Type*} {s n : ℕ} (p : unitInterval)
    (t : Finset ι) (f : ι → UniformHypergraph s (Fin n) → ℝ) :
    ∫ H, (∑ i ∈ t, f i H) ∂(binomialRandom s (Fin n) p) =
      ∑ i ∈ t, ∫ H, f i H ∂(binomialRandom s (Fin n) p) := by
  let μ := binomialRandom s (Fin n) p
  calc ∫ H, (∑ i ∈ t, f i H) ∂μ
      = ∑ H : UniformHypergraph s (Fin n), (μ.real {H}) • ∑ i ∈ t, f i H :=
        integral_fintype Integrable.of_finite
    _ = ∑ i ∈ t, ∑ H : UniformHypergraph s (Fin n), (μ.real {H}) • f i H := by
        simp_rw [Finset.smul_sum]; exact Finset.sum_comm
    _ = ∑ i ∈ t, ∫ H, f i H ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_fintype Integrable.of_finite).symm

private lemma integral_card_filter_subset_eq {s n m : ℕ} (p : unitInterval)
    (𝒰 : Finset (Finset (Finset (Fin n))))
    (h𝒰 : ∀ B ∈ 𝒰, B ⊆ (complete s (Fin n)).edges ∧ #B = m) :
    ∫ H, (#(𝒰.filter fun B ↦ B ⊆ H.edges) : ℝ) ∂(binomialRandom s (Fin n) p) =
      (#𝒰 : ℝ) * (p : ℝ) ^ m := by
  classical
  let μ := binomialRandom s (Fin n) p
  let ind (B : Finset (Finset (Fin n))) (H : UniformHypergraph s (Fin n)) : ℝ :=
    Set.indicator {H : UniformHypergraph s (Fin n) | B ⊆ H.edges} (fun _ ↦ 1) H
  have hpoint : ∀ H, (#(𝒰.filter fun B ↦ B ⊆ H.edges) : ℝ) = ∑ B ∈ 𝒰, ind B H := fun H ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B ⊆ H.edges
    · have hm : H ∈ {H : UniformHypergraph s (Fin n) | B ⊆ H.edges} := hB
      simp [ind, hm, ite_eq_left_iff.mpr fun h ↦ False.elim (h hB)]
    · have hm : H ∉ {H : UniformHypergraph s (Fin n) | B ⊆ H.edges} := hB
      simp [ind, hm, ite_eq_right_iff.mpr fun h ↦ False.elim (hB h)]
  have hint : ∀ B ∈ 𝒰, ∫ H, ind B H ∂μ = (p : ℝ) ^ m := fun B hB ↦ by
    rw [show ∫ H, ind B H ∂μ = μ.real {H : UniformHypergraph s (Fin n) | B ⊆ H.edges} from
      integral_indicator_one MeasurableSet.of_discrete,
      binomialRandom_real_subset p (h𝒰 B hB).1, (h𝒰 B hB).2]
  simp_rw [hpoint, integral_finset_sum_binomialRandom]
  rw [Finset.sum_congr rfl hint, Finset.sum_const, nsmul_eq_mul]

/-! ### 1. Overlapping-Pair Expectation Bound -/

private lemma overlappingEdgePairs_eq_filter {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph s V) :
    overlappingEdgePairs H =
      (overlappingEdgePairs (complete s V)).filter (fun P ↦ P ⊆ H.edges) := by
  ext P; simp only [mem_overlappingEdgePairs_iff, Finset.mem_filter]
  exact ⟨fun ⟨⟨hsub, h2⟩, hov⟩ ↦
      ⟨⟨⟨fun e he ↦ mem_edges_complete.mpr (H.edge_card e (hsub he)), h2⟩, hov⟩, hsub⟩,
    fun ⟨⟨⟨_, h2⟩, hov⟩, hsub⟩ ↦ ⟨⟨hsub, h2⟩, hov⟩⟩

private lemma card_overlappingEdgePairs_complete_le (s n : ℕ) :
    #(overlappingEdgePairs (complete s (Fin n))) ≤
      n.choose s * (s.choose 2 * (n - 2).choose (s - 2)) := by
  let 𝒰 : Finset (Finset (Finset (Fin n))) :=
    (complete s (Fin n)).edges.biUnion fun e₁ ↦
      (e₁.powersetCard 2).biUnion fun T ↦
        (((Finset.univ : Finset (Fin n)) \ T).powersetCard (s - 2)).image
          fun R ↦ ({e₁, T ∪ R} : Finset (Finset (Fin n)))
  have hsub : overlappingEdgePairs (complete s (Fin n)) ⊆ 𝒰 := fun P hP ↦ by
    obtain ⟨⟨hPsub, hP2⟩, hov⟩ := mem_overlappingEdgePairs_iff.mp hP
    obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hP2
    have he₁ : e₁ ∈ (complete s (Fin n)).edges := hPsub (Finset.mem_insert_self e₁ {e₂})
    have he₂ : e₂ ∈ (complete s (Fin n)).edges :=
      hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (hov e₁ (Finset.mem_insert_self _ _)
      e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne)
    have hTe₂ : T ⊆ e₂ := hTsub.trans Finset.inter_subset_right
    refine Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub.trans Finset.inter_subset_left, hTcard⟩,
        Finset.mem_image.mpr ⟨e₂ \ T, Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, by
            rw [Finset.card_sdiff_of_subset hTe₂, mem_edges_complete.mp he₂, hTcard]⟩,
          by rw [Finset.union_sdiff_of_subset hTe₂]⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ e₁ ∈ (complete s (Fin n)).edges,
        #((e₁.powersetCard 2).biUnion fun T ↦
          (((Finset.univ : Finset (Fin n)) \ T).powersetCard (s - 2)).image
            fun R ↦ ({e₁, T ∪ R} : Finset (Finset (Fin n))))
      ≤ ∑ e₁ ∈ (complete s (Fin n)).edges, ∑ T ∈ e₁.powersetCard 2,
          #(((Finset.univ : Finset (Fin n)) \ T).powersetCard (s - 2)) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
    _ = ∑ _e₁ ∈ (complete s (Fin n)).edges, s.choose 2 * (n - 2).choose (s - 2) :=
        Finset.sum_congr rfl fun e₁ he₁ ↦ by
          have hT : ∀ T ∈ e₁.powersetCard 2,
              #(((Finset.univ : Finset (Fin n)) \ T).powersetCard (s - 2)) =
                (n - 2).choose (s - 2) := fun T hT ↦ by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2]
          rw [Finset.sum_congr rfl hT, Finset.sum_const, Finset.card_powersetCard,
            mem_edges_complete.mp he₁, smul_eq_mul]
    _ = n.choose s * (s.choose 2 * (n - 2).choose (s - 2)) := by
        rw [Finset.sum_const, card_edges_complete, Fintype.card_fin, smul_eq_mul]

/-- Exact expected number of overlapping hyperedge pairs under `binomialRandom s (Fin n) p`. -/
theorem integral_card_overlappingEdgePairs_eq (s n : ℕ) (p : unitInterval) :
    ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂(binomialRandom s (Fin n) p) =
      (#(overlappingEdgePairs (complete s (Fin n))) : ℝ) * (p : ℝ) ^ 2 := by
  have hconv : (fun H : UniformHypergraph s (Fin n) ↦ (#(overlappingEdgePairs H) : ℝ)) =
      fun H ↦ (#((overlappingEdgePairs (complete s (Fin n))).filter fun P ↦ P ⊆ H.edges) : ℝ) :=
    funext fun H ↦ by rw [overlappingEdgePairs_eq_filter]
  rw [hconv]
  exact integral_card_filter_subset_eq p (overlappingEdgePairs (complete s (Fin n))) fun P hP ↦
    (mem_overlappingEdgePairs_iff.mp hP).1

/-- Expectation upper bound on overlapping hyperedge pairs in `binomialRandom s (Fin n) p`:
`∫ H, (#(overlappingEdgePairs H) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
  p * n.choose s * (s^2 * p * n^(s - 2))`. -/
theorem integral_card_overlappingEdgePairs_le {s n : ℕ} (p : unitInterval) :
    ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
      (p : ℝ) * (n.choose s : ℝ) * ((s : ℝ) ^ 2 * (p : ℝ) * (n : ℝ) ^ (s - 2)) := by
  rw [integral_card_overlappingEdgePairs_eq]
  have hnat : #(overlappingEdgePairs (complete s (Fin n))) ≤ n.choose s * (s ^ 2 * n ^ (s - 2)) :=
    (card_overlappingEdgePairs_complete_le s n).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (choose_le_pow_self s 2)
        ((choose_le_pow_self (n - 2) (s - 2)).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) _))))
  have hreal : (#(overlappingEdgePairs (complete s (Fin n))) : ℝ) ≤
      (n.choose s : ℝ) * ((s : ℝ) ^ 2 * (n : ℝ) ^ (s - 2)) := by exact_mod_cast hnat
  calc (#(overlappingEdgePairs (complete s (Fin n))) : ℝ) * (p : ℝ) ^ 2
      ≤ ((n.choose s : ℝ) * ((s : ℝ) ^ 2 * (n : ℝ) ^ (s - 2))) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hreal (pow_nonneg (unitInterval.nonneg p) 2)
    _ = (p : ℝ) * (n.choose s : ℝ) * ((s : ℝ) ^ 2 * (p : ℝ) * (n : ℝ) ^ (s - 2)) := by ring

/-! ### 2. Non-Trivial Pair-Cover Realizations and Exponent Bound -/

/-- If some subset `A ∈ 𝒞` has `#A > s`, then `coverRealizations H S 𝒞` is empty for every
`s`-uniform hypergraph `H`. -/
theorem coverRealizations_eq_empty_of_lt {s : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph s V} {S : Finset V} {𝒞 : Finset (Finset V)}
    (hA : ∃ A ∈ 𝒞, s < #A) : coverRealizations H S 𝒞 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun ℰ hℰ ↦ ?_
  obtain ⟨A, hAC, hsA⟩ := hA
  obtain ⟨⟨hℰH, _⟩, himg⟩ := mem_coverRealizations_iff.mp hℰ
  obtain ⟨E, hEℰ, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hAC)
  have hle : #(E ∩ S) ≤ s :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (H.edge_card E (hℰH hEℰ))
  omega

private lemma coverRealizations_eq_filter {s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph s V) (S : Finset V) (𝒞 : Finset (Finset V)) :
    coverRealizations H S 𝒞 =
      (coverRealizations (complete s V) S 𝒞).filter (fun ℰ ↦ ℰ ⊆ H.edges) := by
  ext ℰ; simp only [mem_coverRealizations_iff, Finset.mem_filter]
  exact ⟨fun ⟨⟨hsub, hcard⟩, himg⟩ ↦
      ⟨⟨⟨fun e he ↦ mem_edges_complete.mpr (H.edge_card e (hsub he)), hcard⟩, himg⟩, hsub⟩,
    fun ⟨⟨⟨_, hcard⟩, himg⟩, hsub⟩ ↦ ⟨⟨hsub, hcard⟩, himg⟩⟩

private lemma card_coverRealizations_complete_le (s n : ℕ) (S : Finset (Fin n))
    (𝒞 : Finset (Finset (Fin n))) :
    #(coverRealizations (complete s (Fin n)) S 𝒞) ≤ ∏ A ∈ 𝒞, (n - #S).choose (s - #A) := by
  classical
  let ℛ := coverRealizations (complete s (Fin n)) S 𝒞
  let F : {A // A ∈ 𝒞} → Finset (Finset (Fin n)) := fun A ↦
    ((Finset.univ : Finset (Fin n)) \ S).powersetCard (s - #A.1)
  have hEx : ∀ (ℰ : {ℰ // ℰ ∈ ℛ}) (A : {A // A ∈ 𝒞}), ∃ E ∈ ℰ.1, E ∩ S = A.1 := fun ℰ A ↦
    Finset.mem_image.mp ((mem_coverRealizations_iff.mp ℰ.2).2.symm ▸ A.2)
  let pick (ℰ : {ℰ // ℰ ∈ ℛ}) (A : {A // A ∈ 𝒞}) : Finset (Fin n) := Classical.choose (hEx ℰ A)
  have hpick_mem : ∀ ℰ A, pick ℰ A ∈ ℰ.1 := fun ℰ A ↦ (Classical.choose_spec (hEx ℰ A)).1
  have hpick_inter : ∀ ℰ A, pick ℰ A ∩ S = A.1 := fun ℰ A ↦ (Classical.choose_spec (hEx ℰ A)).2
  have hpick_img : ∀ ℰ : {ℰ // ℰ ∈ ℛ}, Finset.univ.image (pick ℰ) = ℰ.1 := fun ℰ ↦ by
    refine Finset.eq_of_subset_of_card_le
      (fun E hE ↦ by obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hE; exact hpick_mem ℰ A) ?_
    have hinj : Function.Injective (pick ℰ) := fun A B hAB ↦ Subtype.ext <| by
      rw [← hpick_inter ℰ A, ← hpick_inter ℰ B, hAB]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
      (mem_coverRealizations_iff.mp ℰ.2).1.2]
  let φ (ℰ : {ℰ // ℰ ∈ ℛ}) (A : {A // A ∈ 𝒞}) : {R // R ∈ F A} :=
    ⟨pick ℰ A \ S, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, by
        have hEcard : #(pick ℰ A) = s :=
          mem_edges_complete.mp ((mem_coverRealizations_iff.mp ℰ.2).1.1 (hpick_mem ℰ A))
        have hsdiff := Finset.card_sdiff_add_card_inter (pick ℰ A) S
        rw [hEcard, hpick_inter ℰ A] at hsdiff; omega⟩⟩
  have hφ_inj : Function.Injective φ := fun ℰ₁ ℰ₂ hEq ↦ Subtype.ext <| by
    rw [← hpick_img ℰ₁, ← hpick_img ℰ₂]
    refine Finset.image_congr fun A _ ↦ ?_
    have hdiff : pick ℰ₁ A \ S = pick ℰ₂ A \ S := congrArg Subtype.val (congrFun hEq A)
    ext x
    by_cases hx : x ∈ S
    · have h1 := hpick_inter ℰ₁ A; have h2 := hpick_inter ℰ₂ A
      exact ⟨fun h ↦ (Finset.mem_inter.mp (h2.symm ▸ (h1 ▸ Finset.mem_inter.mpr ⟨h, hx⟩))).1,
        fun h ↦ (Finset.mem_inter.mp (h1.symm ▸ (h2 ▸ Finset.mem_inter.mpr ⟨h, hx⟩))).1⟩
    · simp only [Finset.ext_iff, Finset.mem_sdiff] at hdiff
      exact ⟨fun h ↦ ((hdiff x).mp ⟨h, hx⟩).1, fun h ↦ ((hdiff x).mpr ⟨h, hx⟩).1⟩
  have hcard_le : #ℛ ≤ Fintype.card (∀ A : {A // A ∈ 𝒞}, {R // R ∈ F A}) := by
    rw [← Fintype.card_coe]; exact Fintype.card_le_of_injective φ hφ_inj
  refine hcard_le.trans_eq ?_
  rw [Fintype.card_pi]; simp only [Fintype.card_coe]
  rw [Finset.prod_coe_sort 𝒞
    fun A ↦ #(((Finset.univ : Finset (Fin n)) \ S).powersetCard (s - #A))]
  refine Finset.prod_congr rfl fun A _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

/-- Expectation upper bound on `coverRealizations H S 𝒞` under `binomialRandom s (Fin n) p`:
`∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
  ∏ A ∈ 𝒞, (p * n ^ (s - #A))`. -/
theorem integral_card_coverRealizations_le {s n : ℕ} (p : unitInterval)
    (S : Finset (Fin n)) (𝒞 : Finset (Finset (Fin n))) :
    ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
      ∏ A ∈ 𝒞, ((p : ℝ) * (n : ℝ) ^ (s - #A)) := by
  have hconv :
      (fun H : UniformHypergraph s (Fin n) ↦ (#(coverRealizations H S 𝒞) : ℝ)) =
        fun H ↦ (#((coverRealizations (complete s (Fin n)) S 𝒞).filter fun ℰ ↦ ℰ ⊆ H.edges) :
          ℝ) :=
    funext fun H ↦ by rw [coverRealizations_eq_filter]
  rw [hconv, integral_card_filter_subset_eq p (coverRealizations (complete s (Fin n)) S 𝒞)
    fun ℰ hℰ ↦ (mem_coverRealizations_iff.mp hℰ).1]
  have hcard_nat : #(coverRealizations (complete s (Fin n)) S 𝒞) ≤ ∏ A ∈ 𝒞, n ^ (s - #A) :=
    (card_coverRealizations_complete_le s n S 𝒞).trans (Finset.prod_le_prod fun A _ ↦
      (choose_le_pow_self (n - #S) (s - #A)).trans (Nat.pow_le_pow_left (Nat.sub_le n #S) _))
  have hcard_real : (#(coverRealizations (complete s (Fin n)) S 𝒞) : ℝ) ≤
      ∏ A ∈ 𝒞, (n : ℝ) ^ (s - #A) := by exact_mod_cast hcard_nat
  calc (#(coverRealizations (complete s (Fin n)) S 𝒞) : ℝ) * (p : ℝ) ^ #𝒞
      ≤ (∏ A ∈ 𝒞, (n : ℝ) ^ (s - #A)) * (p : ℝ) ^ #𝒞 :=
        mul_le_mul_of_nonneg_right hcard_real (pow_nonneg (unitInterval.nonneg p) #𝒞)
    _ = (∏ _A ∈ 𝒞, (p : ℝ)) * (∏ A ∈ 𝒞, (n : ℝ) ^ (s - #A)) := by rw [Finset.prod_const, mul_comm]
    _ = ∏ A ∈ 𝒞, ((p : ℝ) * (n : ℝ) ^ (s - #A)) := Finset.prod_mul_distrib.symm

/-- Pair-cover $2$-density exponent reduction for `integral_card_coverRealizations_le`: when
`3 ≤ k`, `1 ≤ n`, `#S = k`, `𝒞` is a non-trivial pair-cover of `S` with all parts of size `≥ 2`,
and `qRatio := p / n ^ (2 - s - 1 / m₂(K_k)) ≤ 1`, the expected realization count is at most
`qRatio * (p * n ^ s) * n ^ (-(k : ℝ))`. -/
theorem integral_card_coverRealizations_le_qRatio {s k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (p : unitInterval) {S : Finset (Fin n)} {𝒞 : Finset (Finset (Fin n))} (hSk : #S = k)
    (h𝒞_nt : IsNontrivialPairCover S 𝒞) (h𝒞_two : ∀ A ∈ 𝒞, 2 ≤ #A)
    (hq : (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity) ≤ 1) :
    ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
      ((p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity)) *
        ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ)) := by
  let m : ℝ := (⊤ : SimpleGraph (Fin k)).maximalTwoDensity
  let qRatio : ℝ := (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / m)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hq_nn : 0 ≤ qRatio := div_nonneg (unitInterval.nonneg p) (Real.rpow_nonneg hn_pos.le _)
  have hpns_nn : 0 ≤ (p : ℝ) * (n : ℝ) ^ s :=
    mul_nonneg (unitInterval.nonneg p) (pow_nonneg (Nat.cast_nonneg n) s)
  by_cases hgt : ∃ A ∈ 𝒞, s < #A
  · have hzero : (fun H : UniformHypergraph s (Fin n) ↦ (#(coverRealizations H S 𝒞) : ℝ)) =
        fun _ ↦ 0 := funext fun H ↦ by simp [coverRealizations_eq_empty_of_lt hgt]
    rw [hzero, integral_zero]
    exact mul_nonneg (mul_nonneg hq_nn hpns_nn) (Real.rpow_nonneg hn_pos.le _)
  · push Not at hgt
    have h𝒞_card : 2 ≤ #𝒞 := two_le_card_of_isNontrivialPairCover (hSk ▸ hk) h𝒞_nt
    have hα : (k : ℝ) - 2 ≤ pairCoverAlpha k 𝒞 :=
      pairCoverAlpha_ge_sub_two_of_isNontrivialPairCover h𝒞_nt hSk hk h𝒞_two
    let x : ℝ := (p : ℝ) * (n : ℝ) ^ ((s : ℝ) - 2)
    have hx_factor : ∀ A ∈ 𝒞,
        (p : ℝ) * (n : ℝ) ^ (s - #A) = x * (n : ℝ) ^ (-((#A : ℝ) - 2)) := fun A hA ↦ by
      rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_natCast (n : ℝ) (s - #A),
        Nat.cast_sub (hgt A hA)]; congr 2; ring
    have hprod_eq : ∏ A ∈ 𝒞, ((p : ℝ) * (n : ℝ) ^ (s - #A)) =
        x ^ #𝒞 * (n : ℝ) ^ (-∑ A ∈ 𝒞, ((#A : ℝ) - 2)) := by
      rw [Finset.prod_congr rfl hx_factor, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1; rw [← Finset.sum_neg_distrib, prod_rpow_eq_rpow_sum 𝒞 hn_pos]
    have hp_eq : (p : ℝ) = qRatio * (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / m) :=
      (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos _).ne').symm
    have hx_q : x = qRatio * (n : ℝ) ^ (-(1 / m)) := by
      dsimp only [x]; rw [hp_eq, mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    have hx_s : x = ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(2 : ℝ)) := by
      dsimp only [x]; rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_add hn_pos,
        sub_eq_add_neg]
    have hx_pow : x ^ (#𝒞 - 1) =
        qRatio ^ (#𝒞 - 1) * (n : ℝ) ^ (-(((#𝒞 : ℝ) - 1) / m)) := by
      rw [hx_q, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / m))) (#𝒞 - 1),
        ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 1 ≤ #𝒞), Nat.cast_one]
      congr 2; ring
    have hsplit : x ^ #𝒞 = x ^ (#𝒞 - 1) * x := by
      conv_lhs => rw [show #𝒞 = (#𝒞 - 1) + 1 by omega, pow_succ]
    have hcomb : (n : ℝ) ^ (-(((#𝒞 : ℝ) - 1) / m)) * (n : ℝ) ^ (-(2 : ℝ)) *
        (n : ℝ) ^ (-∑ A ∈ 𝒞, ((#A : ℝ) - 2)) = (n : ℝ) ^ (-(pairCoverAlpha k 𝒞 + 2)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, pairCoverAlpha_def]
      congr 2; change -(((#𝒞 : ℝ) - 1) / m) + -(2 : ℝ) + -∑ A ∈ 𝒞, ((#A : ℝ) - 2) =
        -(((#𝒞 : ℝ) - 1) / m + ∑ A ∈ 𝒞, ((#A : ℝ) - 2) + 2); ring
    have hprod_alpha : ∏ A ∈ 𝒞, ((p : ℝ) * (n : ℝ) ^ (s - #A)) =
        qRatio ^ (#𝒞 - 1) * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(pairCoverAlpha k 𝒞 + 2)) := by
      rw [hprod_eq, hsplit, hx_pow, hx_s]
      calc (qRatio ^ (#𝒞 - 1) * (n : ℝ) ^ (-(((#𝒞 : ℝ) - 1) / m))) *
            (((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(2 : ℝ))) *
            (n : ℝ) ^ (-∑ A ∈ 𝒞, ((#A : ℝ) - 2))
          = qRatio ^ (#𝒞 - 1) * ((p : ℝ) * (n : ℝ) ^ s) *
              ((n : ℝ) ^ (-(((#𝒞 : ℝ) - 1) / m)) * (n : ℝ) ^ (-(2 : ℝ)) *
                (n : ℝ) ^ (-∑ A ∈ 𝒞, ((#A : ℝ) - 2))) := by ring
        _ = _ := by rw [hcomb]
    refine (integral_card_coverRealizations_le p S 𝒞).trans (hprod_alpha ▸ ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_of_le_one hq_nn hq (by omega)) hpns_nn)
      (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
      (Real.rpow_nonneg hn_pos.le _) (mul_nonneg hq_nn hpns_nn)

/-- Summed non-trivial pair-cover realization expectation bound over all `k`-vertex subsets `S`
and all non-trivial pair-covers `𝒞` of `S` with parts of size `≥ 2`. -/
theorem integral_sum_coverRealizations_le {s k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (p : unitInterval)
    (hq : (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity) ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ 𝒞 ∈ (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter
          (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞),
        ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
      (2 : ℝ) ^ (2 ^ k) *
        ((p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
          1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity)) *
        ((p : ℝ) * (n : ℝ) ^ s) := by
  let qRatio : ℝ := (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
    1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity)
  let nt (S : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
    (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_nn : 0 ≤ qRatio := div_nonneg (unitInterval.nonneg p) (Real.rpow_nonneg hn_pos.le _)
  have hpns_nn : 0 ≤ (p : ℝ) * (n : ℝ) ^ s :=
    mul_nonneg (unitInterval.nonneg p) (pow_nonneg (Nat.cast_nonneg n) s)
  have hterm_nn : 0 ≤ qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ)) :=
    mul_nonneg (mul_nonneg hq_nn hpns_nn) (Real.rpow_nonneg hn_pos.le _)
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ 𝒞 ∈ nt S, ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p) ≤
        (2 : ℝ) ^ (2 ^ k) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ))) := by
    intro S hS
    have hSk : #S = k := (Finset.mem_powersetCard.mp hS).2
    have hcard𝒞 : (#(nt S) : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
      have hnat : #(nt S) ≤ 2 ^ (2 ^ k) := (Finset.card_filter_le _ _).trans <| by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by decide)
          ((Finset.card_filter_le _ _).trans (by rw [Finset.card_powerset, hSk]))
      exact_mod_cast hnat
    calc ∑ 𝒞 ∈ nt S, ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p)
        ≤ ∑ _𝒞 ∈ nt S, (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ))) :=
          Finset.sum_le_sum fun 𝒞 h𝒞 ↦ by
            obtain ⟨h𝒞mem, h𝒞nt⟩ := Finset.mem_filter.mp h𝒞
            exact integral_card_coverRealizations_le_qRatio hk hn p hSk h𝒞nt
              (fun A hA ↦ (Finset.mem_filter.mp (Finset.mem_powerset.mp h𝒞mem hA)).2) hq
      _ = (#(nt S) : ℝ) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 ^ k) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard𝒞 hterm_nn
  have hcardS : (#((Finset.univ : Finset (Fin n)).powersetCard k) : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : #((Finset.univ : Finset (Fin n)).powersetCard k) ≤ n ^ k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact choose_le_pow_self n k
    exact_mod_cast hnat
  have hcancel : (n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ 𝒞 ∈ nt S,
        ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂(binomialRandom s (Fin n) p)
      ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ((2 : ℝ) ^ (2 ^ k) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ)))) :=
        Finset.sum_le_sum hinner
    _ = (#((Finset.univ : Finset (Fin n)).powersetCard k) : ℝ) *
          ((2 : ℝ) ^ (2 ^ k) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ k *
          ((2 : ℝ) ^ (2 ^ k) * (qRatio * ((p : ℝ) * (n : ℝ) ^ s) * (n : ℝ) ^ (-(k : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcardS (mul_nonneg (by positivity) hterm_nn)
    _ = (2 : ℝ) ^ (2 ^ k) * qRatio * ((p : ℝ) * (n : ℝ) ^ s) *
          ((n : ℝ) ^ k * (n : ℝ) ^ (-(k : ℝ))) := by ring
    _ = (2 : ℝ) ^ (2 ^ k) * qRatio * ((p : ℝ) * (n : ℝ) ^ s) := by rw [hcancel, mul_one]

/-! ### 3. High-Probability Linear $k$-Conformal Subhypergraphs -/

private def badSubhypergraphCount (s k n : ℕ) (H : UniformHypergraph s (Fin n)) : ℕ :=
  #(overlappingEdgePairs H) +
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ∑ 𝒞 ∈ (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter
          (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞),
        #(coverRealizations H S 𝒞)

private lemma integral_badSubhypergraphCount_le {s k n : ℕ} (hs : 2 ≤ s) (hk : 3 ≤ k)
    (hn : 1 ≤ n) (p : unitInterval)
    (hq : (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
        1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity) ≤ 1) :
    ∫ H, (badSubhypergraphCount s k n H : ℝ) ∂(binomialRandom s (Fin n) p) ≤
      ((s : ℝ) ^ 2 + (2 : ℝ) ^ (2 ^ k)) *
        ((p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
          1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity)) *
        ((p : ℝ) * (n : ℝ) ^ s) := by
  let μ := binomialRandom s (Fin n) p
  let m : ℝ := (⊤ : SimpleGraph (Fin k)).maximalTwoDensity
  let qRatio : ℝ := (p : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / m)
  let nt (S : Finset (Fin n)) : Finset (Finset (Finset (Fin n))) :=
    (S.powerset.filter (fun A ↦ 2 ≤ #A)).powerset.filter (fun 𝒞 ↦ IsNontrivialPairCover S 𝒞)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_eq : m = ((k : ℝ) + 1) / 2 := by
    simpa [m] using SimpleGraph.maximalTwoDensity_top (V := Fin k) (by simpa using hk)
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hm_pos : 0 < m := by linarith
  have hpns_nn : 0 ≤ (p : ℝ) * (n : ℝ) ^ s :=
    mul_nonneg (unitInterval.nonneg p) (pow_nonneg (Nat.cast_nonneg n) s)
  have hp_eq : (p : ℝ) = qRatio * (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / m) :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn_pos _).ne').symm
  have hpn_s2 : (p : ℝ) * (n : ℝ) ^ (s - 2) ≤ qRatio := by
    have hpow : (p : ℝ) * (n : ℝ) ^ (s - 2) = qRatio * (n : ℝ) ^ (-(1 / m)) := by
      rw [hp_eq, mul_assoc, ← Real.rpow_natCast (n : ℝ) (s - 2), Nat.cast_sub hs,
        ← Real.rpow_add hn_pos]; congr 2; push_cast; ring
    have hrpow : (n : ℝ) ^ (-(1 / m)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hn_one
        (by linarith [div_pos zero_lt_one hm_pos])).trans_eq (Real.rpow_zero _)
    exact hpow.symm ▸ (mul_le_mul_of_nonneg_left hrpow
      (div_nonneg (unitInterval.nonneg p) (Real.rpow_nonneg hn_pos.le _))).trans_eq (mul_one _)
  have hY : ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂μ ≤
      (s : ℝ) ^ 2 * qRatio * ((p : ℝ) * (n : ℝ) ^ s) := by
    refine (integral_card_overlappingEdgePairs_le p).trans ?_
    have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast choose_le_pow_self n s
    calc (p : ℝ) * (n.choose s : ℝ) * ((s : ℝ) ^ 2 * (p : ℝ) * (n : ℝ) ^ (s - 2))
        ≤ (p : ℝ) * (n : ℝ) ^ s * ((s : ℝ) ^ 2 * (p : ℝ) * (n : ℝ) ^ (s - 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch (unitInterval.nonneg p))
            (mul_nonneg (mul_nonneg (by positivity) (unitInterval.nonneg p))
              (pow_nonneg (Nat.cast_nonneg n) _))
      _ = (s : ℝ) ^ 2 * ((p : ℝ) * (n : ℝ) ^ (s - 2)) * ((p : ℝ) * (n : ℝ) ^ s) := by ring
      _ ≤ (s : ℝ) ^ 2 * qRatio * ((p : ℝ) * (n : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn_s2 (by positivity)) hpns_nn
  have hX : ∫ H, (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ 𝒞 ∈ nt S, (#(coverRealizations H S 𝒞) : ℝ)) ∂μ ≤
      (2 : ℝ) ^ (2 ^ k) * qRatio * ((p : ℝ) * (n : ℝ) ^ s) := by
    have hswap : ∫ H, (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ 𝒞 ∈ nt S, (#(coverRealizations H S 𝒞) : ℝ)) ∂μ =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ 𝒞 ∈ nt S, ∫ H, (#(coverRealizations H S 𝒞) : ℝ) ∂μ := by
      rw [integral_finset_sum_binomialRandom]
      exact Finset.sum_congr rfl fun S _ ↦ integral_finset_sum_binomialRandom p _ _
    rw [hswap]
    exact integral_sum_coverRealizations_le hk hn p hq
  have hsplit : ∀ H : UniformHypergraph s (Fin n),
      (badSubhypergraphCount s k n H : ℝ) = (#(overlappingEdgePairs H) : ℝ) +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ 𝒞 ∈ nt S, (#(coverRealizations H S 𝒞) : ℝ) := fun H ↦ by
    dsimp only [badSubhypergraphCount, nt]; push_cast; rfl
  simp_rw [hsplit]
  rw [MeasureTheory.integral_add Integrable.of_finite Integrable.of_finite]
  calc ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂μ +
        ∫ H, (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ 𝒞 ∈ nt S, (#(coverRealizations H S 𝒞) : ℝ)) ∂μ
      ≤ (s : ℝ) ^ 2 * qRatio * ((p : ℝ) * (n : ℝ) ^ s) +
          (2 : ℝ) ^ (2 ^ k) * qRatio * ((p : ℝ) * (n : ℝ) ^ s) := add_le_add hY hX
    _ = ((s : ℝ) ^ 2 + (2 : ℝ) ^ (2 ^ k)) * qRatio * ((p : ℝ) * (n : ℝ) ^ s) := by ring

/-- **Probabilistic linear $k$-conformal alteration (general `2 ≤ s`, `3 ≤ k`)**: when
`n ^ (-s) ≪ p ≪ n ^ (2 - s - 1 / m₂(K_k))`, with high probability `binomialRandom s (Fin n) (p n)`
contains a linear `k`-conformal subhypergraph `H₀ ⊆ H` retaining at least `(1 - ε) * #H.edges`
hyperedges. -/
theorem tendsto_binomialRandom_exists_linear_isCliqueConformal_of_two_le {s k : ℕ}
    {p : ℕ → unitInterval} {ε : ℝ} (hs : 2 ≤ s) (hk : 3 ≤ k)
    (hp_low : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop)
    (hp_high : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) /
        (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity))
      Filter.atTop (nhds 0))
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H | ∃ H₀ : UniformHypergraph s (Fin n),
          H₀.edges ⊆ H.edges ∧ IsLinear H₀ ∧ IsCliqueConformal H₀ k ∧
          (1 - ε) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ)})
      Filter.atTop (nhds 1) := by
  let qRatio (n : ℕ) : ℝ := (p n : ℝ) / (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) -
    1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity)
  let C₀ : ℝ := (s : ℝ) ^ 2 + (2 : ℝ) ^ (2 ^ k)
  let K : ℝ := (2 : ℝ) ^ (s + 1) * (s.factorial : ℝ)
  have hK_pos : 0 < K := by positivity
  let edgeEvent (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
    {H | (1 - 1 / 2 : ℝ) * ((p n : ℝ) * (n.choose s : ℝ)) ≤ (#H.edges : ℝ) ∧
      (#H.edges : ℝ) ≤ (1 + 1 / 2 : ℝ) * ((p n : ℝ) * (n.choose s : ℝ))}
  let badEvent (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
    {H | (ε / K) * ((p n : ℝ) * (n : ℝ) ^ s) ≤ (badSubhypergraphCount s k n H : ℝ)}
  let goodEvent (n : ℕ) : Set (UniformHypergraph s (Fin n)) :=
    {H | ∃ H₀ : UniformHypergraph s (Fin n),
      H₀.edges ⊆ H.edges ∧ IsLinear H₀ ∧ IsCliqueConformal H₀ k ∧
      (1 - ε) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ)}
  have hedge_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (binomialRandom s (Fin n) (p n)).real (edgeEvent n))
      Filter.atTop (nhds 0) := by
    simpa [edgeEvent] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_binomialRandom_card_edges_approx hp_low (by norm_num : (0 : ℝ) < 1 / 2))
  have hbad_lim : Filter.Tendsto (fun n : ℕ ↦ (C₀ * K / ε) * qRatio n) Filter.atTop (nhds 0) := by
    simpa [qRatio] using (tendsto_const_nhds (x := C₀ * K / ε)).mul hp_high
  let lower (n : ℕ) : ℝ :=
    1 - ((1 - (binomialRandom s (Fin n) (p n)).real (edgeEvent n)) + (C₀ * K / ε) * qRatio n)
  have hlower_lim : Filter.Tendsto lower Filter.atTop (nhds 1) := by
    simpa [lower] using tendsto_const_nhds.sub (hedge_lim.add hbad_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hp_high.eventually (Iic_mem_nhds zero_lt_one),
    hp_low.eventually_gt_atTop 0, Filter.eventually_ge_atTop (max 1 (2 * s))]
    with n hqn hpn_pos hn
  have hn1 : 1 ≤ n := (le_max_left 1 (2 * s)).trans hn
  have hn2s : 2 * s ≤ n := (le_max_right 1 (2 * s)).trans hn
  let μ := binomialRandom s (Fin n) (p n)
  have hsub : (goodEvent n)ᶜ ⊆ (edgeEvent n)ᶜ ∪ badEvent n := fun H hHc ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨hH_edge, hH_bad⟩
    simp only [badEvent, Set.mem_ofPred_eq, not_le] at hH_bad
    have hp_edge : (p n : ℝ) * (n : ℝ) ^ s ≤ K * (#H.edges : ℝ) := by
      have h1 : (p n : ℝ) * (n : ℝ) ^ s ≤
          (2 : ℝ) ^ s * (s.factorial : ℝ) * ((p n : ℝ) * (n.choose s : ℝ)) :=
        (mul_le_mul_of_nonneg_left (pow_le_two_pow_mul_factorial_mul_choose hn2s)
          (unitInterval.nonneg (p n))).trans_eq (by ring)
      have h2 : (p n : ℝ) * (n.choose s : ℝ) ≤ 2 * (#H.edges : ℝ) := by
        have := hH_edge.1; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
        (by dsimp only [K]; rw [pow_succ]; ring))
    have hbad_le : (badSubhypergraphCount s k n H : ℝ) ≤ ε * (#H.edges : ℝ) :=
      hH_bad.le.trans ((mul_le_mul_of_nonneg_left hp_edge (div_nonneg hε.le hK_pos.le)).trans_eq
        (by field_simp [hK_pos.ne']))
    obtain ⟨H₀, hH₀sub, hH₀lin, hH₀conf, hcard⟩ :=
      exists_linear_isCliqueConformal_subhypergraph_card_ge H hk
    have hcardR : (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) + (badSubhypergraphCount s k n H : ℝ) := by
      dsimp only [badSubhypergraphCount]; exact_mod_cast (hcard.trans_eq (add_assoc _ _ _))
    exact hHc ⟨H₀, hH₀sub, hH₀lin, hH₀conf, by linarith⟩
  have hmarkov : μ.real (badEvent n) ≤ (C₀ * K / ε) * qRatio n := by
    let t : ℝ := (ε / K) * ((p n : ℝ) * (n : ℝ) ^ s)
    have ht_pos : 0 < t := mul_pos (div_pos hε hK_pos) hpn_pos
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Filter.Eventually.of_forall fun H ↦
        (Nat.cast_nonneg (badSubhypergraphCount s k n H) : (0 : ℝ) ≤ _))
      Integrable.of_finite t
    refine ((le_div_iff₀' ht_pos).mpr
      (hm.trans (integral_badSubhypergraphCount_le hs hk hn1 (p n) hqn))).trans_eq ?_
    rw [div_eq_iff ht_pos.ne']; dsimp only [t, C₀, qRatio]; field_simp [hε.ne', hK_pos.ne']
  have hcompl_good : μ.real (goodEvent n)ᶜ = 1 - μ.real (goodEvent n) :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hcompl_edge : μ.real (edgeEvent n)ᶜ = 1 - μ.real (edgeEvent n) :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hmono : μ.real (goodEvent n)ᶜ ≤ μ.real (edgeEvent n)ᶜ + μ.real (badEvent n) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  dsimp only [lower]; linarith

/-- **Probabilistic linear $k$-conformal alteration (`3 ≤ k ≤ s`)**: for `3 ≤ k ≤ s` and
`n ^ (-s) ≪ p ≪ n ^ (2 - s - 1 / m₂(K_k))`, with high probability `binomialRandom s (Fin n) (p n)`
contains a linear `k`-conformal subhypergraph `H₀ ⊆ H` with at least `(1 - ε) * #H.edges`
hyperedges. -/
theorem tendsto_binomialRandom_exists_linear_isCliqueConformal {s k : ℕ}
    {p : ℕ → unitInterval} {ε : ℝ} (hk : 3 ≤ k) (hks : k ≤ s)
    (hp_low : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop)
    (hp_high : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) /
        (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity))
      Filter.atTop (nhds 0))
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom s (Fin n) (p n)).real
        {H | ∃ H₀ : UniformHypergraph s (Fin n),
          H₀.edges ⊆ H.edges ∧ IsLinear H₀ ∧ IsCliqueConformal H₀ k ∧
          (1 - ε) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ)})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_exists_linear_isCliqueConformal_of_two_le
    (le_trans (by decide : 2 ≤ 3) (hk.trans hks)) hk hp_low hp_high hε

/-! ### 4. Ramsey Avoidance in Primal Graphs and Concrete Non-Vacuity -/

/-- For every `k ≥ 3`, the diagonal clique Ramsey number satisfies `k < cliqueRamsey k k`. -/
theorem lt_cliqueRamsey_self {k : ℕ} (hk : 3 ≤ k) : k < SimpleGraph.cliqueRamsey k k := by
  refine SimpleGraph.lt_cliqueRamsey_of_choose_mul_two_lt ?_
  rw [Nat.choose_self, one_mul]
  have hch : 3 ≤ k.choose 2 :=
    (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hk)
  exact lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hch)

/-- **Ramsey avoidance in primal graphs of random `(R(k) - 1)`-uniform hypergraphs**: for `3 ≤ k`
and `s = SimpleGraph.cliqueRamsey k k - 1`, when `n ^ (-s) ≪ p ≪ n ^ (2 - s - 1 / m₂(K_k))`,
with high probability `binomialRandom s (Fin n) (p n)` contains a subhypergraph `H₀ ⊆ H` with
`(1 - ε) * #H.edges ≤ #H₀.edges` whose primal graph is not Ramsey for `(K_k, K_k)`. -/
theorem tendsto_binomialRandom_exists_subhypergraph_not_isEdgeRamsey₂ {k : ℕ}
    {p : ℕ → unitInterval} {ε : ℝ} (hk : 3 ≤ k)
    (hp_low : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (SimpleGraph.cliqueRamsey k k - 1))
      Filter.atTop Filter.atTop)
    (hp_high : Filter.Tendsto
      (fun n : ℕ ↦ (p n : ℝ) /
        (n : ℝ) ^ ((2 : ℝ) - ((SimpleGraph.cliqueRamsey k k - 1 : ℕ) : ℝ) -
          1 / (⊤ : SimpleGraph (Fin k)).maximalTwoDensity))
      Filter.atTop (nhds 0))
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandom (SimpleGraph.cliqueRamsey k k - 1) (Fin n) (p n)).real
        {H | ∃ H₀ : UniformHypergraph (SimpleGraph.cliqueRamsey k k - 1) (Fin n),
          H₀.edges ⊆ H.edges ∧
          (1 - ε) * (#H.edges : ℝ) ≤ (#H₀.edges : ℝ) ∧
          ¬ H₀.toHypergraph.primalGraph.IsEdgeRamsey₂
            (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k))})
      Filter.atTop (nhds 1) := by
  have hlt : k < SimpleGraph.cliqueRamsey k k := lt_cliqueRamsey_self hk
  have hbase := tendsto_binomialRandom_exists_linear_isCliqueConformal hk (by omega)
    hp_low hp_high hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hbase tendsto_const_nhds
    (fun n ↦ measureReal_mono fun H ⟨H₀, hsub, hlin, hconf, hcard⟩ ↦
      ⟨H₀, hsub, hcard,
        not_isEdgeRamsey₂_diag_primalGraph_of_isLinear_of_isCliqueConformal hk hlin hconf⟩)
    (fun _ ↦ measureReal_le_one)

/-- Concrete `k = 3`, `s = 5` non-vacuity sanity check: `3 < cliqueRamsey 3 3 = 6`,
`m₂(K₃) = 2`, the expected overlapping-pair count on `Fin 5` vanishes for `s = 5`, and
`UniformHypergraph (cliqueRamsey 3 3 - 1) (Fin 5)` admits a nonempty linear `3`-conformal witness
whose primal graph avoids monochromatic `K₃`. -/
theorem nonvacuity_conformalPrimal_three_five :
    3 < SimpleGraph.cliqueRamsey 3 3 ∧
      SimpleGraph.cliqueRamsey 3 3 - 1 = 5 ∧
      (⊤ : SimpleGraph (Fin 3)).maximalTwoDensity = 2 ∧
      (let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
       ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂(binomialRandom 5 (Fin 5) p) = 0) ∧
      ∃ H : UniformHypergraph (SimpleGraph.cliqueRamsey 3 3 - 1) (Fin 5),
        H.edges.Nonempty ∧ IsLinear H ∧ IsCliqueConformal H 3 ∧
          ¬ H.toHypergraph.primalGraph.IsEdgeRamsey₂
            (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  have hs5 : SimpleGraph.cliqueRamsey 3 3 - 1 = 5 := by
    rw [SimpleGraph.cliqueRamsey_three_three]
  have hm2 : (⊤ : SimpleGraph (Fin 3)).maximalTwoDensity = 2 := by
    rw [SimpleGraph.maximalTwoDensity_top (by simp), Fintype.card_fin]; norm_num
  have hov : (let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      ∫ H, (#(overlappingEdgePairs H) : ℝ) ∂(binomialRandom 5 (Fin 5) p) = 0) := by
    dsimp only; rw [integral_card_overlappingEdgePairs_eq]
    have hempty : overlappingEdgePairs (complete 5 (Fin 5)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        have hcard : #P ≤ 1 :=
          (Finset.card_le_card (mem_overlappingEdgePairs_iff.mp hP).1.1).trans
            (by rw [card_edges_complete, Fintype.card_fin, Nat.choose_self])
        have := (mem_overlappingEdgePairs_iff.mp hP).1.2; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  refine ⟨lt_cliqueRamsey_self (by decide), hs5, hm2, hov, ?_⟩
  rw [hs5]
  exact exists_nonempty_isLinear_isCliqueConformal_fin_five

end Papers.arxiv_2511_02963

end
