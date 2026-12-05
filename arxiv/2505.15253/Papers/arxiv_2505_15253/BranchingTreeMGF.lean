module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.BranchingTree

import TauCeti.Probability.Distributions.Poisson.Transforms

/-!
# Finite-Depth Log-MGF of Multitype Poisson Galton–Watson Trees

This module defines the finite-depth log-MGF recursion `gwLogMGF` and proves
the exact finite-depth MGF identity `integral_exp_mul_ulamHarrisClippedCard_eq`
for `ulamHarrisClippedCard n (T ω)` under `IsPoissonGWTree`.

## Main declarations

- `gwLogMGF`, `gwLogMGFDiff`,
  `gwLogMGF_mono_depth`, `gwLogMGF_nonneg`,
  `gwLogMGF_le_of_nonpos`, `gwLogMGFDiff_nonneg`,
  `gwLogMGF_eq_add_sum_gwLogMGFDiff`: finite-depth log-MGF recursion and basic
  monotonicity/sign properties.
- `integrable_exp_mul_ulamHarrisClippedCard`,
  `lintegral_exp_mul_ulamHarrisClippedCard_eq`,
  `integral_exp_mul_ulamHarrisClippedCard_eq`: exact finite-depth MGF identity
  for clipped `Pois(H)`-Galton–Watson trees.

## Source correspondence

- `moment_exp_ECP_post_print.tex`:
  - , lines 425–457: `gwLogMGF`,
    `gwLogMGFDiff`,
    `integral_exp_mul_ulamHarrisClippedCard_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Finite-depth log-MGF recursion and exact MGF identity -/

section FiniteDepthMGF

/-- Finite-depth log-MGF vector `gwLogMGF H t n m`: the log-MGF at parameter `t` of the
cardinality of the `n`-clipped `Pois(H)`-Galton–Watson tree rooted at type `m`. -/
def gwLogMGF {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) : ℕ → M → ℝ
  | 0 => fun _ ↦ t
  | n + 1 => fun m ↦ t + ∑ m' : M, H m m' * (Real.exp (gwLogMGF H t n m') - 1)

/-- Difference between consecutive finite-depth log-MGFs. -/
def gwLogMGFDiff {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) (n : ℕ) (m : M) : ℝ :=
  gwLogMGF H t (n + 1) m - gwLogMGF H t n m

@[simp]
theorem gwLogMGF_zero {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) (m : M) :
    gwLogMGF H t 0 m = t := rfl

theorem gwLogMGF_succ {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) (n : ℕ) (m : M) :
    gwLogMGF H t (n + 1) m =
      t + ∑ m' : M, H m m' * (Real.exp (gwLogMGF H t n m') - 1) := rfl

theorem gwLogMGFDiff_def {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ) (n : ℕ) (m : M) :
    gwLogMGFDiff H t n m = gwLogMGF H t (n + 1) m - gwLogMGF H t n m := rfl

theorem gwLogMGF_mono_depth {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (gwLogMGF H t) := by
  have hstep : ∀ n : ℕ, ∀ m : M, gwLogMGF H t n m ≤ gwLogMGF H t (n + 1) m := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [gwLogMGF_succ, gwLogMGF_zero]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun m' _ ↦
        mul_nonneg (hH m m') (sub_nonneg.mpr (Real.one_le_exp (by simp [ht]))))
    | succ n ih =>
      intro m
      rw [gwLogMGF_succ, gwLogMGF_succ]
      refine add_le_add le_rfl (Finset.sum_le_sum fun m' _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr (ih m')) 1)
        (hH m m')
  exact monotone_nat_of_le_succ hstep

theorem gwLogMGF_nonneg {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (m : M) :
    0 ≤ gwLogMGF H t n m :=
  ht.trans (gwLogMGF_mono_depth hH ht (Nat.zero_le n) m)

theorem gwLogMGF_le_of_nonpos {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : t ≤ 0) (n : ℕ) (m : M) :
    gwLogMGF H t n m ≤ 0 := by
  induction n generalizing m with
  | zero => exact ht
  | succ n ih =>
    rw [gwLogMGF_succ]
    refine add_nonpos ht (Finset.sum_nonpos fun m' _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hH m m') (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (ih m'))))

theorem gwLogMGFDiff_nonneg {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (m : M) :
    0 ≤ gwLogMGFDiff H t n m :=
  sub_nonneg.mpr (gwLogMGF_mono_depth hH ht (Nat.le_succ n) m)

theorem gwLogMGF_eq_add_sum_gwLogMGFDiff {M : Type*} [Fintype M] (H : Matrix M M ℝ) (t : ℝ)
    (n : ℕ) (m : M) :
    gwLogMGF H t n m = t + ∑ j ∈ Finset.range n, gwLogMGFDiff H t j m := by
  induction n with
  | zero => simp [gwLogMGF_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, gwLogMGFDiff_def]
    ring

private lemma lintegral_poisson_exp {r : ℝ≥0} {x : ℝ} :
    ∫⁻ c : ℕ, ENNReal.ofReal (Real.exp (c * x)) ∂poissonMeasure r =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp x - 1))) := by
  refine TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ (Real.exp_pos _).le) r ?_
  convert (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp x)) using 1
  · ext k
    rw [← Real.exp_nat_mul, mul_comm (k : ℝ) x]
  · rw [mul_comm]

private lemma prod_tsum_ennreal {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    (∏ i : ι, ∑' n : ℕ, f i n) = ∑' c : ι → ℕ, ∏ i : ι, f i (c i) := by
  classical
  have hfin : ∀ (s : Finset ι) (g : ι → ℕ → ℝ≥0∞),
      (∏ i ∈ s, ∑' n : ℕ, g i n) =
        ∑' c : {c : ι → ℕ // ∀ i ∉ s, c i = 0}, ∏ i ∈ s, g i (c.1 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g
      simp only [Finset.prod_empty]
      let _ : Unique {c : ι → ℕ // ∀ i ∉ (∅ : Finset ι), c i = 0} :=
        ⟨⟨⟨0, fun _ _ ↦ rfl⟩⟩,
          fun ⟨c, hc⟩ ↦ Subtype.ext (funext fun i ↦ hc i (Finset.notMem_empty i))⟩
      rw [tsum_fintype]
      simp
    | @insert a s has ih =>
      intro g
      rw [Finset.prod_insert has, ih g]
      let T₁ := {c : ι → ℕ // ∀ i ∉ insert a s, c i = 0}
      let T₀ := {c : ι → ℕ // ∀ i ∉ s, c i = 0}
      let e : T₁ ≃ ℕ × T₀ :=
        { toFun := fun c ↦ (c.1 a, ⟨Function.update c.1 a 0, fun i hi ↦ by
            by_cases hia : i = a
            · subst hia; simp
            · rw [Function.update_of_ne hia]
              exact c.2 i (fun hm ↦ hi ((Finset.mem_insert.mp hm).resolve_left hia))⟩)
          invFun := fun p ↦ ⟨Function.update p.2.1 a p.1, fun i hi ↦ by
            have hne : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
            rw [Function.update_of_ne hne]
            exact p.2.2 i (fun hm ↦ hi (Finset.mem_insert_of_mem hm))⟩
          left_inv := fun c ↦ Subtype.ext (funext fun i ↦ by
            by_cases hia : i = a
            · subst hia; simp
            · simp [Function.update_of_ne hia])
          right_inv := fun p ↦ Prod.ext (by simp) (Subtype.ext (funext fun i ↦ by
            by_cases hia : i = a
            · subst hia
              change Function.update (Function.update p.2.1 i p.1) i 0 i = p.2.1 i
              simp [p.2.2 i has]
            · change Function.update (Function.update p.2.1 a p.1) a 0 i = p.2.1 i
              rw [Function.update_of_ne hia, Function.update_of_ne hia])) }
      rw [← e.symm.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun c ↦ ?_
      symm
      rw [Finset.prod_insert has]
      congr 1
      · change g a (Function.update c.1 a n a) = g a n
        simp
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ has (h ▸ hi)
        change g i (Function.update c.1 a n i) = g i (c.1 i)
        rw [Function.update_of_ne hne]
  have h := hfin Finset.univ f
  let e : (ι → ℕ) ≃ {c : ι → ℕ // ∀ i ∉ (Finset.univ : Finset ι), c i = 0} :=
    { toFun := fun c ↦ ⟨c, fun i hi ↦ False.elim (hi (Finset.mem_univ i))⟩
      invFun := fun c ↦ c.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq] at h
  exact h

private lemma ncard_level_succ_eq_sum_childCount {M : Type*} [Fintype M] {S : Set (List ℕ)}
    {tp : List ℕ → M} (hpre : ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ S → u ∈ S)
    (hfin : ∀ u ∈ S, {i : ℕ | u ++ [i] ∈ S}.Finite)
    (hfin_lvl : ∀ k : ℕ, {u ∈ S | u.length = k}.Finite) (n : ℕ) :
    {u ∈ S | u.length = n + 1}.ncard =
      ∑ u ∈ (hfin_lvl n).toFinset, ∑ m : M, ulamHarrisChildCount S tp u m := by
  classical
  have hbi : (hfin_lvl (n + 1)).toFinset =
      (hfin_lvl n).toFinset.attach.biUnion fun u ↦
        ((hfin u.1 ((hfin_lvl n).mem_toFinset.mp u.2).1).toFinset).image
          (fun i : ℕ ↦ u.1 ++ [i]) := by
    ext w
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_attach,
      Finset.mem_image, true_and, Subtype.exists]
    constructor
    · rintro ⟨hwS, hwlen⟩
      have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hpar : w.dropLast ∈ S := hpre ⟨[w.getLast hne], hdrop⟩ hwS
      have hpar_len : w.dropLast.length = n := by rw [List.length_dropLast, hwlen]; omega
      refine ⟨w.dropLast, ⟨hpar, hpar_len⟩, w.getLast hne, ?_, hdrop⟩
      simpa [hdrop] using hwS
    · rintro ⟨u, ⟨_, hulen⟩, i, hiS, rfl⟩
      exact ⟨hiS, by simpa using hulen⟩
  rw [← (hfin_lvl (n + 1)).coe_toFinset, Set.ncard_coe_finset, hbi, Finset.card_biUnion]
  · rw [← Finset.sum_attach (hfin_lvl n).toFinset
      (fun u ↦ ∑ m : M, ulamHarrisChildCount S tp u m)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ by simpa using hij)]
    let I_u := (hfin u.1 ((hfin_lvl n).mem_toFinset.mp u.2).1).toFinset
    have hcard : I_u.card = ∑ m : M, (I_u.filter fun i ↦ tp (u.1 ++ [i]) = m).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := I_u) (t := Finset.univ)
        (f := fun i ↦ tp (u.1 ++ [i])) (fun _ _ ↦ Finset.mem_univ _))
    rw [hcard]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hset : ((I_u.filter fun i ↦ tp (u.1 ++ [i]) = m : Finset ℕ) : Set ℕ) =
        {i : ℕ | u.1 ++ [i] ∈ S ∧ tp (u.1 ++ [i]) = m} := by
      ext i
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq, I_u]
    rw [← Set.ncard_coe_finset, hset, ulamHarrisChildCount_def]
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro w hw₁ hw₂
    rw [Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, _, rfl⟩
    rcases hw₂ with ⟨i₂, _, hEq⟩
    have h1 := congrArg List.dropLast hEq
    simp only [List.dropLast_concat] at h1
    exact hne (Subtype.ext h1.symm)

private lemma ulamHarrisClippedCard_succ {M : Type*} [Fintype M] {S : Set (List ℕ)}
    {tp : List ℕ → M} (hpre : ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ S → u ∈ S)
    (hfin : ∀ u ∈ S, {i : ℕ | u ++ [i] ∈ S}.Finite)
    (hfin_lvl : ∀ k : ℕ, {u ∈ S | u.length = k}.Finite) (n : ℕ) :
    ulamHarrisClippedCard (n + 1) S =
      ulamHarrisClippedCard n S +
        ∑ u ∈ (hfin_lvl n).toFinset, ∑ m : M, ulamHarrisChildCount S tp u m := by
  have hpart : ulamHarrisClippedSet (n + 1) S =
      ulamHarrisClippedSet n S ∪ {u ∈ S | u.length = n + 1} := by
    ext u
    simp only [mem_ulamHarrisClippedSet_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hle⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_succ_of_le hle)) with hlt | heq
      · exact Or.inl ⟨hu, Nat.lt_succ_iff.mp hlt⟩
      · exact Or.inr ⟨hu, heq⟩
    · rintro (⟨hu, hle⟩ | ⟨hu, heq⟩)
      · exact ⟨hu, hle.trans (Nat.le_succ n)⟩
      · exact ⟨hu, heq ▸ le_rfl⟩
  have hdisj : Disjoint (ulamHarrisClippedSet n S) {u ∈ S | u.length = n + 1} := by
    rw [Set.disjoint_left]
    rintro u ⟨_, hle⟩ ⟨_, heq⟩
    omega
  rw [ulamHarrisClippedCard_def, hpart, Set.ncard_union_eq hdisj
    (finite_ulamHarrisClippedSet_of_levels hfin_lvl n) (hfin_lvl (n + 1)),
    ulamHarrisClippedCard_def]
  exact congrArg (ulamHarrisClippedCard n S + ·)
    (ncard_level_succ_eq_sum_childCount hpre hfin hfin_lvl n)

private lemma prod_exp_sum_ofReal {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i : ι, f i)) = ∏ i : ι, ENNReal.ofReal (Real.exp (f i)) := by
  classical
  rw [Real.exp_sum]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ENNReal.ofReal_mul (Real.exp_pos _).le, ih]

/-- Exact finite-depth `lintegral` exponential moment identity for `ulamHarrisClippedCard n (T ω)`
under `IsPoissonGWTree`. -/
theorem lintegral_exp_mul_ulamHarrisClippedCard_eq {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (t : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P =
      ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀)) := by
  classical
  rcases hGW with ⟨hH, hT, htp, hae, hcyl⟩
  have htree_level_fin : ∀ᵐ ω ∂P, ∀ k : ℕ, {u ∈ T ω | u.length = k}.Finite := by
    filter_upwards [hae] with ω ⟨_, _, hpre, hfin⟩ k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) fun u ⟨_, hu⟩ ↦
        List.length_eq_zero_iff.mp hu
    | succ k ih =>
      have hsub : {u ∈ T ω | u.length = k + 1} ⊆
          ⋃ u ∈ {u ∈ T ω | u.length = k},
            (fun i : ℕ ↦ u ++ [i]) '' {i : ℕ | u ++ [i] ∈ T ω} := by
        intro w ⟨hwT, hwlen⟩
        have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdrop : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
        have hpar : w.dropLast ∈ T ω := hpre ⟨[w.getLast hne], hdrop⟩ hwT
        have hpar_len : w.dropLast.length = k := by
          rw [List.length_dropLast, hwlen]; omega
        refine mem_iUnion₂.mpr ⟨w.dropLast, ⟨hpar, hpar_len⟩, w.getLast hne, ?_, hdrop⟩
        change w.dropLast ++ [w.getLast hne] ∈ T ω
        rw [hdrop]; exact hwT
      exact Set.Finite.subset (ih.biUnion fun u hu ↦ (hfin u hu.1).image _) hsub
  let cylSet (k : ℕ) (S : Finset (List ℕ)) (τ : S → M) : Set Ω :=
    {ω | (∀ u : List ℕ, u.length ≤ k → (u ∈ T ω ↔ u ∈ S)) ∧ ∀ u : S, tp ω u.1 = τ u}
  have hcyl_meas : ∀ k S (hS : ∀ u ∈ S, u.length ≤ k) τ,
      MeasurableSet (cylSet k S τ) :=
    fun k S hS τ ↦ measurableSet_cylinder_level hT htp k S hS τ
  have hchild_meas : ∀ (k : ℕ) (S : Finset (List ℕ)) (u : {u : S // u.1.length = k}) (m : M)
      (r : ℕ), MeasurableSet {ω | ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = r} :=
    fun k S u m r ↦ measurableSet_ulamHarrisChildCount_eq htp u.1.1 m r
  let stepVec (v : M → ℝ) : M → ℝ := fun m ↦ ∑ m' : M, H m m' * (Real.exp (t + v m') - 1)
  have hstep_eq : ∀ d : ℕ, (fun m ↦ t + (stepVec^[d] (fun _ ↦ 0)) m) = gwLogMGF H t d := by
    intro d
    induction d with
    | zero => ext m; simp [gwLogMGF_zero]
    | succ d ih =>
      ext m
      rw [Function.iterate_succ_apply']
      change t + ∑ m' : M, H m m' * (Real.exp (t + (stepVec^[d] (fun _ ↦ 0)) m') - 1) = _
      have ih_m := congrFun ih
      simp_rw [ih_m]
      rw [gwLogMGF_succ]
  let Idx (k : ℕ) := Σ S : {S : Finset (List ℕ) // ∀ u ∈ S, u.length ≤ k}, (S.1 → M)
  have _ : ∀ k, Countable (Idx k) := fun k ↦ by
    dsimp only [Idx]
    infer_instance
  let E_of {k : ℕ} (idx : Idx k) : Set Ω := cylSet k idx.1.1 idx.2
  have hE_meas : ∀ k (idx : Idx k), MeasurableSet (E_of idx) :=
    fun k idx ↦ hcyl_meas k idx.1.1 idx.1.2 idx.2
  have hE_disj : ∀ k, Pairwise (fun i j : Idx k ↦ Disjoint (E_of i) (E_of j)) := by
    intro k ⟨⟨S₁, hS₁⟩, τ₁⟩ ⟨⟨S₂, hS₂⟩, τ₂⟩ hne
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    have hS_eq : S₁ = S₂ := by
      ext u
      refine ⟨fun hu ↦ (hω₂.1 u (hS₁ u hu)).mp ((hω₁.1 u (hS₁ u hu)).mpr hu),
        fun hu ↦ (hω₁.1 u (hS₂ u hu)).mp ((hω₂.1 u (hS₂ u hu)).mpr hu)⟩
    subst hS_eq
    have hτ_eq : τ₁ = τ₂ := funext fun u ↦ (hω₁.2 u).symm.trans (hω₂.2 u)
    exact hne (by subst hτ_eq; rfl)
  have hE_cover : ∀ k, ∀ᵐ ω ∂P, ω ∈ ⋃ idx : Idx k, E_of idx := by
    intro k
    filter_upwards [htree_level_fin] with ω hfin_lvl
    have hclip_fin : (ulamHarrisClippedSet k (T ω)).Finite :=
      finite_ulamHarrisClippedSet_of_levels hfin_lvl k
    let S := hclip_fin.toFinset
    have hS : ∀ u ∈ S, u.length ≤ k := fun u hu ↦ (hclip_fin.mem_toFinset.mp hu).2
    have hT_eq : ∀ u : List ℕ, u.length ≤ k → (u ∈ T ω ↔ u ∈ S) := fun u hu ↦
      ⟨fun hmem ↦ hclip_fin.mem_toFinset.mpr ⟨hmem, hu⟩,
        fun hmem ↦ (hclip_fin.mem_toFinset.mp hmem).1⟩
    let τ : S → M := fun u ↦ tp ω u.1
    exact mem_iUnion.mpr ⟨⟨⟨S, hS⟩, τ⟩, hT_eq, fun _ ↦ rfl⟩
  let levelWeight (k : ℕ) (v : M → ℝ) (ω : Ω) : ℝ≥0∞ :=
    ⨆ idx : Idx k, (E_of idx).indicator (fun _ ↦
      ENNReal.ofReal (Real.exp (t * (idx.1.1.card : ℝ) +
        ∑ u : {u : idx.1.1 // u.1.length = k}, v (idx.2 u.1)))) ω
  have hstep_lintegral : ∀ (k : ℕ) (v : M → ℝ),
      ∫⁻ ω, levelWeight (k + 1) v ω ∂P = ∫⁻ ω, levelWeight k (stepVec v) ω ∂P := by
    intro k v
    have h_part_sum : ∀ (m_idx : Idx k),
        ∫⁻ ω in E_of m_idx, levelWeight (k + 1) v ω ∂P =
          ∫⁻ ω in E_of m_idx, ENNReal.ofReal (Real.exp (t * (m_idx.1.1.card : ℝ) +
            ∑ u : {u : m_idx.1.1 // u.1.length = k},
              (stepVec v) (m_idx.2 u.1))) ∂P := by
      intro idx
      rcases idx with ⟨⟨S, hS⟩, τ⟩
      let L := {u : S // u.1.length = k}
      have hAE_eq : ∀ᵐ ω ∂P.restrict (E_of ⟨⟨S, hS⟩, τ⟩),
          levelWeight (k + 1) v ω =
            ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
              ∑ u : L, ∑ m : M,
                (ulamHarrisChildCount (T ω) (tp ω) u.1.1 m : ℝ) * (t + v m))) := by
        rw [ae_restrict_iff' (hE_meas k ⟨⟨S, hS⟩, τ⟩)]
        filter_upwards [hae, htree_level_fin, hE_cover (k + 1)] with ω ⟨_, _, hpre, hfin⟩ hfin_lvl
          hcov hEω
        rcases mem_iUnion.mp hcov with ⟨⟨⟨S', hS'⟩, τ'⟩, hE'ω⟩
        have hLw : levelWeight (k + 1) v ω =
            ENNReal.ofReal (Real.exp (t * (S'.card : ℝ) +
              ∑ w : {w : S' // w.1.length = k + 1}, v (τ' w.1))) := by
          refine le_antisymm ?_ ?_
          · refine iSup_le fun idx' ↦ ?_
            by_cases hmem : ω ∈ E_of idx'
            · have heq : idx' = ⟨⟨S', hS'⟩, τ'⟩ := by
                by_contra hne
                exact Set.disjoint_left.mp (hE_disj (k + 1) hne) hmem hE'ω
              subst heq
              simp only [indicator_of_mem hE'ω, le_rfl]
            · simp [indicator_of_notMem hmem]
          · refine le_iSup_of_le ⟨⟨S', hS'⟩, τ'⟩ ?_
            simp [indicator_of_mem hE'ω]
        have hS_eq : (S : Set (List ℕ)) = ulamHarrisClippedSet k (T ω) := by
          ext u
          simp only [Finset.mem_coe, mem_ulamHarrisClippedSet_iff]
          exact ⟨fun hu ↦ ⟨(hEω.1 u (hS u hu)).mpr hu, hS u hu⟩,
            fun ⟨huT, hulen⟩ ↦ (hEω.1 u hulen).mp huT⟩
        have hS'_eq : (S' : Set (List ℕ)) = ulamHarrisClippedSet (k + 1) (T ω) := by
          ext u
          simp only [Finset.mem_coe, mem_ulamHarrisClippedSet_iff]
          exact ⟨fun hu ↦ ⟨(hE'ω.1 u (hS' u hu)).mpr hu, hS' u hu⟩,
            fun ⟨huT, hulen⟩ ↦ (hE'ω.1 u hulen).mp huT⟩
        have hS_lvl : (hfin_lvl k).toFinset = S.filter (fun u ↦ u.length = k) := by
          ext u
          rw [Set.Finite.mem_toFinset, Finset.mem_filter, mem_ofPred_eq]
          exact ⟨fun ⟨huT, hulen⟩ ↦ ⟨(hEω.1 u (le_of_eq hulen)).mp huT, hulen⟩,
            fun ⟨huS, hulen⟩ ↦ ⟨(hEω.1 u (hS u huS)).mpr huS, hulen⟩⟩
        have hcard_succ : S'.card = S.card +
            ∑ u : L, ∑ m : M, ulamHarrisChildCount (T ω) (tp ω) u.1.1 m := by
          have h1 := ulamHarrisClippedCard_succ (tp := tp ω) hpre hfin hfin_lvl k
          rw [ulamHarrisClippedCard_def, ← hS'_eq, Set.ncard_coe_finset] at h1
          rw [ulamHarrisClippedCard_def, ← hS_eq, Set.ncard_coe_finset] at h1
          rw [h1, hS_lvl]
          congr 1
          let eL : L ≃ {u // u ∈ S.filter (fun u ↦ u.length = k)} :=
            { toFun := fun u ↦ ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩
              invFun := fun u ↦ ⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩,
                (Finset.mem_filter.mp u.2).2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          rw [← Finset.sum_coe_sort (S.filter (fun u ↦ u.length = k))]
          exact (Fintype.sum_equiv eL _ _ fun _ ↦ rfl).symm
        have hsum_w : ∑ w : {w : S' // w.1.length = k + 1}, v (τ' w.1) =
            ∑ u : L, ∑ m : M,
              (ulamHarrisChildCount (T ω) (tp ω) u.1.1 m : ℝ) * v m := by
          have hS'_lvl : (hfin_lvl (k + 1)).toFinset = S'.filter (fun w ↦ w.length = k + 1) := by
            ext w
            rw [Set.Finite.mem_toFinset, Finset.mem_filter, mem_ofPred_eq]
            exact ⟨fun ⟨hwT, hwlen⟩ ↦ ⟨(hE'ω.1 w (le_of_eq hwlen)).mp hwT, hwlen⟩,
              fun ⟨hwS', hwlen⟩ ↦ ⟨(hE'ω.1 w (hS' w hwS')).mpr hwS', hwlen⟩⟩
          let eW : {w : S' // w.1.length = k + 1} ≃
              {w // w ∈ S'.filter (fun w ↦ w.length = k + 1)} :=
            { toFun := fun w ↦ ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, w.2⟩⟩
              invFun := fun w ↦ ⟨⟨w.1, (Finset.mem_filter.mp w.2).1⟩,
                (Finset.mem_filter.mp w.2).2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          have hW_eq : ∑ w : {w : S' // w.1.length = k + 1}, v (τ' w.1) =
              ∑ w ∈ S'.filter (fun w ↦ w.length = k + 1), v (tp ω w) := by
            rw [← Finset.sum_coe_sort (S'.filter (fun w ↦ w.length = k + 1))]
            refine Fintype.sum_equiv eW _ _ fun w ↦ ?_
            exact congrArg v (hE'ω.2 w.1).symm
          rw [hW_eq, ← hS'_lvl]
          have hfib : ∑ w ∈ (hfin_lvl (k + 1)).toFinset, v (tp ω w) =
              ∑ u : L, ∑ i ∈ (hfin u.1.1 ((hEω.1 u.1.1 (hS u.1.1 u.1.2)).mpr u.1.2)).toFinset,
                v (tp ω (u.1.1 ++ [i])) := by
            have hbi : (hfin_lvl (k + 1)).toFinset =
                (Finset.univ : Finset L).biUnion fun u : L ↦
                  ((hfin u.1.1 ((hEω.1 u.1.1 (hS u.1.1 u.1.2)).mpr u.1.2)).toFinset).image
                    (fun i : ℕ ↦ u.1.1 ++ [i]) := by
              ext w
              simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion,
                Finset.mem_univ, Finset.mem_image, true_and]
              constructor
              · rintro ⟨hwT, hwlen⟩
                have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hdrop : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
                have hpar : w.dropLast ∈ T ω := hpre ⟨[w.getLast hne], hdrop⟩ hwT
                have hpar_len : w.dropLast.length = k := by
                  rw [List.length_dropLast, hwlen]; omega
                have hparS : w.dropLast ∈ S := (hEω.1 w.dropLast (le_of_eq hpar_len)).mp hpar
                refine ⟨⟨⟨w.dropLast, hparS⟩, hpar_len⟩, w.getLast hne, ?_, hdrop⟩
                change w.dropLast ++ [w.getLast hne] ∈ T ω
                rw [hdrop]; exact hwT
              · rintro ⟨u, i, hiT, rfl⟩
                exact ⟨hiT, by simp [u.2]⟩
            rw [hbi, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_image]
              intro i₁ _ i₂ _ hij
              simpa using hij
            · intro u₁ _ u₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]
              rintro w hw₁ hw₂
              rw [Finset.mem_image] at hw₁ hw₂
              rcases hw₁ with ⟨i₁, _, rfl⟩
              rcases hw₂ with ⟨i₂, _, hEq⟩
              have h1 := congrArg List.dropLast hEq
              simp only [List.dropLast_concat] at h1
              exact hne (Subtype.ext (Subtype.ext h1.symm))
          rw [hfib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          let I_u := (hfin u.1.1 ((hEω.1 u.1.1 (hS u.1.1 u.1.2)).mpr u.1.2)).toFinset
          have hfiber : ∑ i ∈ I_u, v (tp ω (u.1.1 ++ [i])) =
              ∑ m : M, ∑ i ∈ I_u with tp ω (u.1.1 ++ [i]) = m, v (tp ω (u.1.1 ++ [i])) := by
            rw [← Finset.sum_fiberwise I_u (fun i ↦ tp ω (u.1.1 ++ [i]))
              (fun i ↦ v (tp ω (u.1.1 ++ [i])))]
          rw [hfiber]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hcongr_m : ∑ j ∈ I_u with tp ω (u.1.1 ++ [j]) = m, v (tp ω (u.1.1 ++ [j])) =
              ∑ _j ∈ I_u with tp ω (u.1.1 ++ [_j]) = m, v m :=
            Finset.sum_congr rfl fun j hj ↦ by
              have him : tp ω (u.1.1 ++ [j]) = m := (Finset.mem_filter.mp hj).2
              rw [him]
          rw [hcongr_m, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have hset_eq : ((I_u.filter fun j ↦ tp ω (u.1.1 ++ [j]) = m : Finset ℕ) : Set ℕ) =
              {j : ℕ | u.1.1 ++ [j] ∈ T ω ∧ tp ω (u.1.1 ++ [j]) = m} := by
            ext j
            simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq,
              I_u]
          rw [← Set.ncard_coe_finset, hset_eq, ulamHarrisChildCount_def]
        rw [hLw, hcard_succ, Nat.cast_add, mul_add, hsum_w]
        congr 2
        push_cast
        rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [lintegral_congr_ae hAE_eq]
      let C_type := L → M → ℕ
      have _ : Countable C_type := inferInstance
      let F_c : C_type → Set Ω := fun c ↦
        {ω | ∀ (u : L) (m : M), ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m}
      have hF_meas : ∀ c, MeasurableSet (F_c c) := fun c ↦ by
        have hEq : F_c c = ⋂ u : L, ⋂ m : M,
            {ω | ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m} := by
          ext ω; simp [F_c]
        rw [hEq]
        exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun m ↦ hchild_meas k S u m (c u m)
      have hF_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (F_c c₁) (F_c c₂)) := by
        intro c₁ c₂ hne
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        apply hne
        funext u m
        exact (h₁ u m).symm.trans (h₂ u m)
      have hF_cover : ⋃ c : C_type, F_c c = Set.univ := by
        ext ω
        simp only [mem_iUnion, mem_univ, iff_true]
        exact ⟨fun u m ↦ ulamHarrisChildCount (T ω) (tp ω) u.1.1 m, fun _ _ ↦ rfl⟩
      have hrestrict_sum : ∫⁻ ω in E_of ⟨⟨S, hS⟩, τ⟩,
            ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
              ∑ u : L, ∑ m : M,
                (ulamHarrisChildCount (T ω) (tp ω) u.1.1 m : ℝ) * (t + v m))) ∂P =
          ∑' c : C_type, ∫⁻ ω in F_c c,
            ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
              ∑ u : L, ∑ m : M, (c u m : ℝ) * (t + v m)))
            ∂(P.restrict (E_of ⟨⟨S, hS⟩, τ⟩)) := by
        have hlhs : ∫⁻ ω in E_of ⟨⟨S, hS⟩, τ⟩,
              ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
                ∑ u : L, ∑ m : M,
                  (ulamHarrisChildCount (T ω) (tp ω) u.1.1 m : ℝ) * (t + v m))) ∂P =
            ∫⁻ ω in ⋃ c : C_type, F_c c,
              ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
                ∑ u : L, ∑ m : M,
                  (ulamHarrisChildCount (T ω) (tp ω) u.1.1 m : ℝ) * (t + v m)))
              ∂(P.restrict (E_of ⟨⟨S, hS⟩, τ⟩)) := by
          rw [hF_cover, setLIntegral_univ]
        rw [hlhs, lintegral_iUnion hF_meas hF_disj]
        refine tsum_congr fun c ↦ ?_
        refine setLIntegral_congr_fun (hF_meas c) fun ω hω ↦ ?_
        congr 3
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hω u m]
      rw [hrestrict_sum]
      have hterm_eq : ∀ c : C_type,
          ∫⁻ ω in F_c c, ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
            ∑ u : L, ∑ m : M, (c u m : ℝ) * (t + v m)))
            ∂(P.restrict (E_of ⟨⟨S, hS⟩, τ⟩)) =
          P (E_of ⟨⟨S, hS⟩, τ⟩) * ENNReal.ofReal (Real.exp (t * (S.card : ℝ))) *
            ∏ u : L, ∏ m : M,
              (poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m} *
                ENNReal.ofReal (Real.exp ((c u m : ℝ) * (t + v m)))) := by
        intro c
        rw [setLIntegral_const, Measure.restrict_apply (hF_meas c), Set.inter_comm]
        have hcyl_c := hcyl k S hS τ c
        change P (E_of ⟨⟨S, hS⟩, τ⟩ ∩ F_c c) = _ at hcyl_c
        rw [hcyl_c, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [prod_exp_sum_ofReal]
        simp_rw [prod_exp_sum_ofReal]
        have hprod_mul : (∏ x : L, ∏ i : M,
              (poissonMeasure (Real.toNNReal (H (τ x.1) i)) {c x i} *
                ENNReal.ofReal (Real.exp ((c x i : ℝ) * (t + v i))))) =
            (∏ u : L, ∏ m : M, poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m}) *
              (∏ u : L, ∏ m : M, ENNReal.ofReal (Real.exp ((c u m : ℝ) * (t + v m)))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [← Finset.prod_mul_distrib]
        rw [hprod_mul]
        ring
      simp_rw [hterm_eq, ENNReal.tsum_mul_left]
      have hfactor : (∑' c : C_type, ∏ u : L, ∏ m : M,
            (poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m} *
              ENNReal.ofReal (Real.exp ((c u m : ℝ) * (t + v m))))) =
          ∏ u : L, ∏ m : M, ENNReal.ofReal (Real.exp (H (τ u.1) m * (Real.exp (t + v m) - 1))) := by
        let eC : C_type ≃ ((L × M) → ℕ) :=
          { toFun := fun c p ↦ c p.1 p.2
            invFun := fun f u m ↦ f (u, m)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← eC.symm.tsum_eq]
        have hsum_eq : (∑' f : (L × M) → ℕ, ∏ u : L, ∏ m : M,
              (poissonMeasure (Real.toNNReal (H (τ u.1) m)) {eC.symm f u m} *
                ENNReal.ofReal (Real.exp ((eC.symm f u m : ℝ) * (t + v m))))) =
            ∑' f : (L × M) → ℕ, ∏ p : L × M,
              (poissonMeasure (Real.toNNReal (H (τ p.1.1) p.2)) {f p} *
                ENNReal.ofReal (Real.exp ((f p : ℝ) * (t + v p.2)))) := by
          refine tsum_congr fun f ↦ ?_
          symm
          exact Fintype.prod_prod_type (fun p : L × M ↦
            poissonMeasure (Real.toNNReal (H (τ p.1.1) p.2)) {f p} *
              ENNReal.ofReal (Real.exp ((f p : ℝ) * (t + v p.2))))
        rw [hsum_eq, ← prod_tsum_ennreal (fun (p : L × M) (r : ℕ) ↦
            poissonMeasure (Real.toNNReal (H (τ p.1.1) p.2)) {r} *
              ENNReal.ofReal (Real.exp ((r : ℝ) * (t + v p.2)))), Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
        have hl : (∑' r : ℕ, poissonMeasure (Real.toNNReal (H (τ u.1) m)) {r} *
              ENNReal.ofReal (Real.exp ((r : ℝ) * (t + v m)))) =
            ENNReal.ofReal (Real.exp ((Real.toNNReal (H (τ u.1) m) : ℝ) *
              (Real.exp (t + v m) - 1))) := by
          have hl1 := lintegral_poisson_exp (r := Real.toNNReal (H (τ u.1) m)) (x := t + v m)
          rw [lintegral_countable'] at hl1
          · simpa [mul_comm] using hl1
        rw [hl, Real.coe_toNNReal _ (hH (τ u.1) m)]
      rw [hfactor]
      have hsum_step : ∑ u : L, (stepVec v) (τ u.1) =
          ∑ u : L, ∑ m : M, H (τ u.1) m * (Real.exp (t + v m) - 1) := rfl
      have hprod_step : (∏ u : L, ∏ m : M,
            ENNReal.ofReal (Real.exp (H (τ u.1) m * (Real.exp (t + v m) - 1)))) =
          ENNReal.ofReal (Real.exp (∑ u : L, (stepVec v) (τ u.1))) := by
        rw [hsum_step, prod_exp_sum_ofReal]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [prod_exp_sum_ofReal]
      rw [hprod_step, setLIntegral_const, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, mul_comm]
    have hcover_lhs : ∫⁻ ω, levelWeight (k + 1) v ω ∂P =
        ∑' idx : Idx k, ∫⁻ ω in E_of idx, levelWeight (k + 1) v ω ∂P := by
      have hl : ∫⁻ ω, levelWeight (k + 1) v ω ∂P =
          ∫⁻ ω in ⋃ idx : Idx k, E_of idx, levelWeight (k + 1) v ω ∂P := by
        rw [← setLIntegral_univ]
        symm
        exact setLIntegral_congr (ae_eq_univ.mpr (hE_cover k))
      rw [hl, lintegral_iUnion (hE_meas k) (hE_disj k)]
    have hcover_rhs : ∫⁻ ω, levelWeight k (stepVec v) ω ∂P =
        ∑' idx : Idx k, ∫⁻ ω in E_of idx, ENNReal.ofReal (Real.exp (t * (idx.1.1.card : ℝ) +
          ∑ u : {u : idx.1.1 // u.1.length = k}, (stepVec v) (idx.2 u.1))) ∂P := by
      have hl : ∫⁻ ω, levelWeight k (stepVec v) ω ∂P =
          ∫⁻ ω in ⋃ idx : Idx k, E_of idx, levelWeight k (stepVec v) ω ∂P := by
        rw [← setLIntegral_univ]
        symm
        exact setLIntegral_congr (ae_eq_univ.mpr (hE_cover k))
      rw [hl, lintegral_iUnion (hE_meas k) (hE_disj k)]
      refine tsum_congr fun idx ↦ ?_
      refine setLIntegral_congr_fun (hE_meas k idx) fun ω hω ↦ ?_
      refine le_antisymm ?_ ?_
      · refine iSup_le fun idx' ↦ ?_
        by_cases hmem : ω ∈ E_of idx'
        · have heq : idx' = idx := by
            by_contra hne
            exact Set.disjoint_left.mp (hE_disj k hne) hmem hω
          subst heq
          simp only [indicator_of_mem hω, le_rfl]
        · simp [indicator_of_notMem hmem]
      · exact le_iSup_of_le idx (by simp [indicator_of_mem hω])
    rw [hcover_lhs, hcover_rhs]
    exact tsum_congr h_part_sum
  have hbase_lhs : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) ∂P =
      ∫⁻ ω, levelWeight n (fun _ ↦ 0) ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [htree_level_fin, hE_cover n] with ω hfin_lvl hcov
    rcases mem_iUnion.mp hcov with ⟨⟨⟨S, hS⟩, τ⟩, hEω⟩
    have hLw : levelWeight n (fun _ ↦ 0) ω =
        ENNReal.ofReal (Real.exp (t * (S.card : ℝ))) := by
      have h0 : ∑ u : {u : S // u.1.length = n}, (0 : ℝ) = 0 := Finset.sum_const_zero
      refine le_antisymm ?_ ?_
      · refine iSup_le fun idx' ↦ ?_
        by_cases hmem : ω ∈ E_of idx'
        · have heq : idx' = ⟨⟨S, hS⟩, τ⟩ := by
            by_contra hne
            exact Set.disjoint_left.mp (hE_disj n hne) hmem hEω
          subst heq
          simp only [indicator_of_mem hEω, h0, add_zero, le_rfl]
        · simp [indicator_of_notMem hmem]
      · refine le_iSup_of_le ⟨⟨S, hS⟩, τ⟩ ?_
        simp [indicator_of_mem hEω]
    have hS_eq : (S : Set (List ℕ)) = ulamHarrisClippedSet n (T ω) := by
      ext u
      simp only [Finset.mem_coe, mem_ulamHarrisClippedSet_iff]
      exact ⟨fun hu ↦ ⟨(hEω.1 u (hS u hu)).mpr hu, hS u hu⟩,
        fun ⟨huT, hulen⟩ ↦ (hEω.1 u hulen).mp huT⟩
    rw [hLw, ulamHarrisClippedCard_def, ← hS_eq, Set.ncard_coe_finset]
  have hwalk : ∀ d : ℕ, ∀ v : M → ℝ,
      ∫⁻ ω, levelWeight d v ω ∂P = ∫⁻ ω, levelWeight 0 (stepVec^[d] v) ω ∂P := by
    intro d
    induction d with
    | zero => intro v; rfl
    | succ d ih =>
      intro v
      rw [hstep_lintegral d v, ih (stepVec v), Function.iterate_succ_apply]
  have hzero : ∀ v : M → ℝ,
      ∫⁻ ω, levelWeight 0 v ω ∂P = ENNReal.ofReal (Real.exp (t + v m₀)) := by
    intro v
    have hAE0 : ∀ᵐ ω ∂P, levelWeight 0 v ω = ENNReal.ofReal (Real.exp (t + v m₀)) := by
      filter_upwards [hae, htree_level_fin, hE_cover 0] with ω ⟨hroot, htp0, _, _⟩ _ hcov
      rcases mem_iUnion.mp hcov with ⟨⟨⟨S, hS⟩, τ⟩, hEω⟩
      have hS_sing : S = {[]} := by
        ext u
        simp only [Finset.mem_singleton]
        refine ⟨fun hu ↦ List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hS u hu)), ?_⟩
        rintro rfl
        exact (hEω.1 [] (le_refl 0)).mp hroot
      have hLw : levelWeight 0 v ω =
          ENNReal.ofReal (Real.exp (t * (S.card : ℝ) +
            ∑ u : {u : S // u.1.length = 0}, v (τ u.1))) := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun idx' ↦ ?_
          by_cases hmem : ω ∈ E_of idx'
          · have heq : idx' = ⟨⟨S, hS⟩, τ⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (hE_disj 0 hne) hmem hEω
            subst heq
            simp only [indicator_of_mem hEω, le_rfl]
          · simp [indicator_of_notMem hmem]
        · exact le_iSup_of_le ⟨⟨S, hS⟩, τ⟩ (by simp [indicator_of_mem hEω])
      have hcard1 : S.card = 1 := by simp [hS_sing]
      have hmem0 : [] ∈ S := hS_sing ▸ Finset.mem_singleton_self []
      let u0 : {u : S // u.1.length = 0} := ⟨⟨[], hmem0⟩, rfl⟩
      have _ : Subsingleton {u : S // u.1.length = 0} :=
        ⟨fun ⟨⟨a, _⟩, ha⟩ ⟨⟨b, _⟩, hb⟩ ↦ Subtype.ext (Subtype.ext
          ((List.length_eq_zero_iff.mp ha).trans (List.length_eq_zero_iff.mp hb).symm))⟩
      have hsum_v : ∑ u : {u : S // u.1.length = 0}, v (τ u.1) = v m₀ := by
        rw [Fintype.sum_eq_single u0 (fun u hu ↦ False.elim (hu (Subsingleton.elim u u0)))]
        exact (congrArg v (hEω.2 ⟨[], hmem0⟩).symm).trans (congrArg v htp0)
      rw [hLw, hcard1, Nat.cast_one, mul_one, hsum_v]
    rw [lintegral_congr_ae hAE0, lintegral_const, measure_univ, mul_one]
  rw [hbase_lhs, hwalk n (fun _ ↦ 0), hzero, congrFun (hstep_eq n) m₀]

/-- Integrability of `exp (t * ulamHarrisClippedCard n (T ω))` for every depth `n` and `t`. -/
theorem integrable_exp_mul_ulamHarrisClippedCard {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (t : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) P := by
  have hmeas : AEMeasurable (fun ω ↦ Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) P :=
    (measurable_of_countable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))).comp_aemeasurable
      (aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree hGW n)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hEq : (fun ω ↦ ‖Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))‖ₑ) =
      fun ω ↦ ENNReal.ofReal (Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ))) := by
    ext ω
    exact Real.eNorm_eq_ofReal (Real.exp_pos _).le
  rw [hEq, lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n]
  exact ENNReal.ofReal_lt_top

/-- Exact finite-depth MGF identity for `ulamHarrisClippedCard n (T ω)` under `IsPoissonGWTree`. -/
theorem integral_exp_mul_ulamHarrisClippedCard_eq {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Matrix M M ℝ} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp)
    (t : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)) ∂P =
      Real.exp (gwLogMGF H t n m₀) := by
  have hint := integrable_exp_mul_ulamHarrisClippedCard hGW t n
  have hofReal : ENNReal.ofReal (∫ ω, Real.exp (t * (ulamHarrisClippedCard n (T ω) : ℝ)) ∂P) =
      ENNReal.ofReal (Real.exp (gwLogMGF H t n m₀)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      lintegral_exp_mul_ulamHarrisClippedCard_eq hGW t n]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp hofReal

end FiniteDepthMGF

end Papers.arxiv_2505_15253
