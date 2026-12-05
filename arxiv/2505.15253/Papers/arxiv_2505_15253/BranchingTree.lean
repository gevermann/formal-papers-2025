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

public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Multitype Poisson Galton–Watson Trees and Canonical Realization

This module develops multitype Ulam–Harris trees, the general `Pois(H)`-Galton–Watson tree law
predicate (`IsPoissonGWTree`), and its canonical `Measure.infinitePi`
realization (`poissonGWMeasure`, `canonicalGWTree`,
`canonicalGWType`).

## Main declarations

- `ulamHarrisChildCount`, `ulamHarrisClippedSet`,
  `ulamHarrisClippedCard`: multitype offspring counts and clipped Ulam–Harris
  tree cardinalities with monotonicity, eventual constancy, and divergence lemmas.
- `IsPoissonGWTree`, `IsPoissonGWTree.comp_measurePreserving`,
  `IsPoissonGWTree.of_map_eq`: cylinder-level multitype `Pois(H)`-Galton–Watson
  tree predicate and transfer along measure-preserving maps and pushforwards.
- `PoissonGWSample`, `poissonGWMeasure`,
  `canonicalGWTree`, `canonicalGWType`,
  `isPoissonGWTree_canonical`: canonical product realization via
  `Measure.infinitePi`.

## Source correspondence

- `moment_exp_ECP_post_print.tex`:
  - Section 2, lines 202–203: `IsPoissonGWTree`,
    `PoissonGWSample`, `poissonGWMeasure`,
    `canonicalGWTree`, `canonicalGWType`,
    `isPoissonGWTree_canonical`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Ulam–Harris multitype tree combinatorics -/

section UlamHarrisCombinatorics

/-- Number of children of `u` in `S` having type `m` under type assignment `tp`. -/
def ulamHarrisChildCount {M : Type*} (S : Set (List ℕ)) (tp : List ℕ → M)
    (u : List ℕ) (m : M) : ℕ :=
  {i : ℕ | u ++ [i] ∈ S ∧ tp (u ++ [i]) = m}.ncard

/-- Definitional unfolding of `ulamHarrisChildCount`. -/
theorem ulamHarrisChildCount_def {M : Type*} (S : Set (List ℕ)) (tp : List ℕ → M)
    (u : List ℕ) (m : M) :
    ulamHarrisChildCount S tp u m = {i : ℕ | u ++ [i] ∈ S ∧ tp (u ++ [i]) = m}.ncard := rfl

/-- Subset of words in `S` of length at most `n`. -/
def ulamHarrisClippedSet (n : ℕ) (S : Set (List ℕ)) : Set (List ℕ) :=
  {u ∈ S | u.length ≤ n}

/-- Definitional unfolding of `ulamHarrisClippedSet`. -/
theorem ulamHarrisClippedSet_def (n : ℕ) (S : Set (List ℕ)) :
    ulamHarrisClippedSet n S = {u ∈ S | u.length ≤ n} := rfl

@[simp, grind =]
theorem mem_ulamHarrisClippedSet_iff {n : ℕ} {S : Set (List ℕ)} {u : List ℕ} :
    u ∈ ulamHarrisClippedSet n S ↔ u ∈ S ∧ u.length ≤ n := Iff.rfl

/-- Cardinality of the clipped set `ulamHarrisClippedSet n S`. -/
def ulamHarrisClippedCard (n : ℕ) (S : Set (List ℕ)) : ℕ :=
  (ulamHarrisClippedSet n S).ncard

/-- Definitional unfolding of `ulamHarrisClippedCard`. -/
theorem ulamHarrisClippedCard_def (n : ℕ) (S : Set (List ℕ)) :
    ulamHarrisClippedCard n S = (ulamHarrisClippedSet n S).ncard := rfl

theorem ulamHarrisClippedSet_mono {m n : ℕ} (hmn : m ≤ n) (S : Set (List ℕ)) :
    ulamHarrisClippedSet m S ⊆ ulamHarrisClippedSet n S :=
  fun _ ⟨hu, hlen⟩ ↦ ⟨hu, hlen.trans hmn⟩

theorem iUnion_ulamHarrisClippedSet (S : Set (List ℕ)) :
    (⋃ n : ℕ, ulamHarrisClippedSet n S) = S := by
  ext u
  simp only [mem_iUnion, mem_ulamHarrisClippedSet_iff]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨u.length, hu, le_rfl⟩⟩

/-- Finiteness of `ulamHarrisClippedSet n S` when every depth level of `S` is finite. -/
theorem finite_ulamHarrisClippedSet_of_levels {S : Set (List ℕ)}
    (hfin : ∀ k : ℕ, {u ∈ S | u.length = k}.Finite) (n : ℕ) :
    (ulamHarrisClippedSet n S).Finite := by
  have hEq : ulamHarrisClippedSet n S = ⋃ k ∈ Finset.range (n + 1), {u ∈ S | u.length = k} := by
    ext u
    simp only [mem_ulamHarrisClippedSet_iff, mem_iUnion, Finset.mem_range, mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨hu, hlen⟩ ↦ ⟨u.length, Nat.lt_succ_of_le hlen, hu, rfl⟩,
      fun ⟨k, hk, hu, hlen⟩ ↦ ⟨hu, hlen ▸ Nat.lt_succ_iff.mp hk⟩⟩
  rw [hEq]
  exact (Finset.finite_toSet _).biUnion fun k _ ↦ hfin k

/-- Monotonicity of `ulamHarrisClippedCard` when every level of `S` is finite. -/
theorem ulamHarrisClippedCard_mono {m n : ℕ} (hmn : m ≤ n) {S : Set (List ℕ)}
    (hn : (ulamHarrisClippedSet n S).Finite) :
    ulamHarrisClippedCard m S ≤ ulamHarrisClippedCard n S :=
  Set.ncard_le_ncard (ulamHarrisClippedSet_mono hmn S) hn

/-- Eventual constancy of `ulamHarrisClippedCard` for finite sets `S`. -/
theorem ulamHarrisClippedCard_eq_ncard_of_finite {S : Set (List ℕ)} (hS : S.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, ulamHarrisClippedCard n S = S.ncard := by
  classical
  let N := hS.toFinset.sup List.length
  refine ⟨N, fun n hn ↦ ?_⟩
  have hEq : ulamHarrisClippedSet n S = S := by
    ext u
    simp only [mem_ulamHarrisClippedSet_iff, and_iff_left_iff_imp]
    intro hu
    exact (Finset.le_sup (f := List.length) (hS.mem_toFinset.mpr hu)).trans hn
  rw [ulamHarrisClippedCard_def, hEq]

/-- Divergence of `ulamHarrisClippedCard` when `S` is infinite and every level is finite. -/
theorem tendsto_ulamHarrisClippedCard_atTop_of_infinite {S : Set (List ℕ)}
    (hinf : S.Infinite) (hfin : ∀ k : ℕ, {u ∈ S | u.length = k}.Finite) :
    Tendsto (fun n ↦ ulamHarrisClippedCard n S) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq b
  let N := t.sup List.length
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : (t : Set (List ℕ)) ⊆ ulamHarrisClippedSet n S := fun u hu ↦
    ⟨ht_sub hu, (Finset.le_sup (f := List.length) hu).trans hn⟩
  calc
    b = t.card := ht_card.symm
    _ = (t : Set (List ℕ)).ncard := (Set.ncard_coe_finset t).symm
    _ ≤ ulamHarrisClippedCard n S :=
      Set.ncard_le_ncard hsub (finite_ulamHarrisClippedSet_of_levels hfin n)

end UlamHarrisCombinatorics

/-! ### 2. General `Pois(H)`-Galton–Watson tree predicate -/

section IsPoissonGWTree

/-- Predicate characterizing a multitype Galton–Watson tree `(T, tp)` rooted at `[]` of type `m₀`
with independent Poisson offspring matrix `H` on a measure space `(Ω, P)`. -/
def IsPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] (P : Measure Ω)
    (H : Matrix M M ℝ) (m₀ : M) (T : Ω → Set (List ℕ)) (tp : Ω → List ℕ → M) : Prop :=
  (∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) ∧
  (∀ u : List ℕ, MeasurableSet {ω | u ∈ T ω}) ∧
  (∀ (u : List ℕ) (m : M), MeasurableSet {ω | u ∈ T ω ∧ tp ω u = m}) ∧
  (∀ᵐ ω ∂P, [] ∈ T ω ∧ tp ω [] = m₀ ∧
    (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T ω → u ∈ T ω) ∧
    (∀ u ∈ T ω, {i : ℕ | u ++ [i] ∈ T ω}.Finite)) ∧
  (∀ (n : ℕ) (S : Finset (List ℕ)), (∀ u ∈ S, u.length ≤ n) →
    ∀ (τ : S → M) (c : {u : S // u.1.length = n} → M → ℕ),
      let E : Set Ω :=
        {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧ ∀ u : S, tp ω u.1 = τ u}
      P (E ∩ {ω | ∀ (u : {u : S // u.1.length = n}) (m : M),
          ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m}) =
        P E * ∏ u : {u : S // u.1.length = n}, ∏ m : M,
          poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m})

/-- Definitional unfolding of `IsPoissonGWTree`. -/
theorem isPoissonGWTree_def {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] (P : Measure Ω)
    (H : Matrix M M ℝ) (m₀ : M) (T : Ω → Set (List ℕ)) (tp : Ω → List ℕ → M) :
    IsPoissonGWTree P H m₀ T tp ↔
      (∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) ∧
      (∀ u : List ℕ, MeasurableSet {ω | u ∈ T ω}) ∧
      (∀ (u : List ℕ) (m : M), MeasurableSet {ω | u ∈ T ω ∧ tp ω u = m}) ∧
      (∀ᵐ ω ∂P, [] ∈ T ω ∧ tp ω [] = m₀ ∧
        (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T ω → u ∈ T ω) ∧
        (∀ u ∈ T ω, {i : ℕ | u ++ [i] ∈ T ω}.Finite)) ∧
      (∀ (n : ℕ) (S : Finset (List ℕ)), (∀ u ∈ S, u.length ≤ n) →
        ∀ (τ : S → M) (c : {u : S // u.1.length = n} → M → ℕ),
          let E : Set Ω :=
            {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧ ∀ u : S, tp ω u.1 = τ u}
          P (E ∩ {ω | ∀ (u : {u : S // u.1.length = n}) (m : M),
              ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m}) =
            P E * ∏ u : {u : S // u.1.length = n}, ∏ m : M,
              poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m}) := Iff.rfl

/-- Measurability of finite-depth Ulam–Harris tree and type cylinders. -/
theorem measurableSet_cylinder_level {Ω M : Type*} [MeasurableSpace Ω]
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M}
    (hT : ∀ u : List ℕ, MeasurableSet {ω | u ∈ T ω})
    (htp : ∀ (u : List ℕ) (m : M), MeasurableSet {ω | u ∈ T ω ∧ tp ω u = m})
    (n : ℕ) (S : Finset (List ℕ)) (hS : ∀ u ∈ S, u.length ≤ n) (τ : S → M) :
    MeasurableSet {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
      ∀ u : S, tp ω u.1 = τ u} := by
  classical
  have h1 : MeasurableSet {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} := by
    have hEq : {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} =
        ⋂ u : {u : List ℕ // u.length ≤ n},
          if u.1 ∈ S then {ω | u.1 ∈ T ω} else {ω | u.1 ∉ T ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
      refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
      · split_ifs with hus
        · exact (h u hu).mpr hus
        · exact fun hmem ↦ hus ((h u hu).mp hmem)
      · specialize h u hu
        split_ifs at h with hus
        · exact ⟨fun _ ↦ hus, fun _ ↦ h⟩
        · exact ⟨fun hmem ↦ False.elim (h hmem), fun hmem ↦ False.elim (hus hmem)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun u ↦ ?_
    split_ifs
    · exact hT u.1
    · exact (hT u.1).compl
  have hEq2 : {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
        ∀ u : S, tp ω u.1 = τ u} =
      {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} ∩
        ⋂ u : S, {ω | u.1 ∈ T ω ∧ tp ω u.1 = τ u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
    refine ⟨fun ⟨hTω, hτ⟩ ↦ ⟨hTω, fun u hu ↦ ⟨(hTω u (hS u hu)).mpr hu, hτ u hu⟩⟩,
      fun ⟨hTω, h⟩ ↦ ⟨hTω, fun u hu ↦ (h u hu).2⟩⟩
  rw [hEq2]
  exact h1.inter (MeasurableSet.iInter fun u ↦ htp u.1 (τ u))

/-- Measurability of level sets of `ulamHarrisChildCount (T ω) (tp ω) u m`. -/
theorem measurableSet_ulamHarrisChildCount_eq {Ω M : Type*} [MeasurableSpace Ω]
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M}
    (htp : ∀ (u : List ℕ) (m : M), MeasurableSet {ω | u ∈ T ω ∧ tp ω u = m})
    (u : List ℕ) (m : M) (k : ℕ) :
    MeasurableSet {ω | ulamHarrisChildCount (T ω) (tp ω) u m = k} := by
  classical
  let P_i : ℕ → Set Ω := fun i ↦ {ω | u ++ [i] ∈ T ω ∧ tp ω (u ++ [i]) = m}
  have hP_meas : ∀ i, MeasurableSet (P_i i) := fun i ↦ htp (u ++ [i]) m
  have hEq : {ω | ulamHarrisChildCount (T ω) (tp ω) u m = k} =
      (⋃ N : ℕ, (⋂ i ≥ N, (P_i i)ᶜ) ∩
        ⋃ F ∈ (Finset.range N).powersetCard k,
          (⋂ i ∈ F, P_i i) ∩ (⋂ i ∈ Finset.range N \ F, (P_i i)ᶜ)) ∪
      (if k = 0 then (⋂ N : ℕ, ⋃ i ≥ N, P_i i) else ∅) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
      mem_compl_iff, Finset.mem_powersetCard, Finset.mem_sdiff, Finset.mem_range, exists_prop]
    let A : Set ℕ := {i : ℕ | ω ∈ P_i i}
    have hA_eq : ulamHarrisChildCount (T ω) (tp ω) u m = A.ncard := rfl
    rcases A.finite_or_infinite with hfin | hinf
    · have hnot : ¬ (∀ N : ℕ, ∃ i ≥ N, ω ∈ P_i i) := by
        rw [Set.finite_iff_bddAbove] at hfin
        obtain ⟨N, hN⟩ := hfin
        push Not
        exact ⟨N + 1, fun i hi hmem ↦ by have := hN hmem; omega⟩
      have hor_false : ω ∉ (if k = 0 then ⋂ N : ℕ, ⋃ i ≥ N, P_i i else ∅) := by
        split_ifs
        · simp only [mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists]
          simpa [not_forall, not_exists] using hnot
        · exact notMem_empty ω
      rw [or_iff_left hor_false, hA_eq]
      constructor
      · intro hncard
        have hbdd : BddAbove A := Set.finite_iff_bddAbove.mp hfin
        obtain ⟨M_bd, hM_bd⟩ := hbdd
        refine ⟨M_bd + 1, fun i hi hmem ↦ by have := hM_bd hmem; omega,
          hfin.toFinset, ⟨⟨fun i hi ↦ ?_, ?_⟩, fun i hi ↦ (hfin.mem_toFinset.mp hi),
            fun i hi hmem ↦ hi.2 (hfin.mem_toFinset.mpr hmem)⟩⟩
        · have hiA : i ∈ A := hfin.mem_toFinset.mp hi
          have hle := hM_bd hiA
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
          exact hncard
      · rintro ⟨N, htail, F, ⟨hF_sub, hF_card⟩, hF_in, hF_out⟩
        have hEqA : A = (F : Set ℕ) := by
          ext i
          refine ⟨fun hi ↦ ?_, fun hi ↦ hF_in i hi⟩
          have hiN : i < N := by
            by_contra hge
            exact htail i (Nat.le_of_not_lt hge) hi
          by_contra hiF
          exact hF_out i ⟨hiN, hiF⟩ hi
        rw [hEqA, Set.ncard_coe_finset, hF_card]
    · have hnc0 : ulamHarrisChildCount (T ω) (tp ω) u m = 0 := hinf.ncard
      have hall : ∀ N : ℕ, ∃ i ≥ N, ω ∈ P_i i := by
        intro N
        by_contra hnone
        push Not at hnone
        exact hinf (Set.finite_iff_bddAbove.mpr ⟨N, fun i hi ↦ by
          by_contra hlt
          exact hnone i (Nat.le_of_not_lt (fun h ↦ hlt (by omega))) hi⟩)
      have hleft_false : ¬ ∃ N : ℕ, (∀ i ≥ N, ω ∉ P_i i) ∧
          ∃ F, (F ⊆ Finset.range N ∧ F.card = k) ∧
            (∀ i ∈ F, ω ∈ P_i i) ∧ ∀ i, i < N ∧ i ∉ F → ω ∉ P_i i := by
        rintro ⟨N, htail, _⟩
        obtain ⟨i, hi, hmem⟩ := hall N
        exact htail i hi hmem
      rw [or_iff_right hleft_false, hnc0]
      split_ifs with hk
      · subst hk
        simp only [mem_iInter, mem_iUnion, exists_prop]
        exact ⟨fun _ ↦ hall, fun _ ↦ trivial⟩
      · simp only [mem_empty_iff_false, iff_false]
        exact fun h ↦ hk h.symm
  rw [hEq]
  refine (MeasurableSet.iUnion fun N ↦ (MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦ (hP_meas i).compl).inter
    (MeasurableSet.iUnion fun F ↦ MeasurableSet.iUnion fun _ ↦
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hP_meas i).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hP_meas i).compl))).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hP_meas i
  · exact MeasurableSet.empty

/-- Transfer of `IsPoissonGWTree` along a pushforward measure `P = Q.map φ`. -/
theorem IsPoissonGWTree.of_map_eq {Ω Ω' M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype M] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω' → Ω} (hφ : Measurable φ)
    (hmap : Q.map φ = P) {H : Matrix M M ℝ} {m₀ : M} {T : Ω → Set (List ℕ)}
    {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp) :
    IsPoissonGWTree Q H m₀ (fun ω' ↦ T (φ ω')) (fun ω' ↦ tp (φ ω')) := by
  classical
  rcases hGW with ⟨hH, hT, htp, hae, hcyl⟩
  refine ⟨hH, fun u ↦ (hT u).preimage hφ, fun u m ↦ (htp u m).preimage hφ, ?_, ?_⟩
  · have htree_meas : MeasurableSet {ω | [] ∈ T ω ∧ tp ω [] = m₀ ∧
        (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T ω → u ∈ T ω) ∧
        (∀ u ∈ T ω, {i : ℕ | u ++ [i] ∈ T ω}.Finite)} := by
      have hset : {ω | [] ∈ T ω ∧ tp ω [] = m₀ ∧
            (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T ω → u ∈ T ω) ∧
            (∀ u ∈ T ω, {i : ℕ | u ++ [i] ∈ T ω}.Finite)} =
          {ω | [] ∈ T ω ∧ tp ω [] = m₀} ∩
            (⋂ u : List ℕ, ⋂ v : List ℕ, if u <+: v then {ω | v ∈ T ω}ᶜ ∪ {ω | u ∈ T ω}
              else univ) ∩
            (⋂ u : List ℕ, {ω | u ∈ T ω}ᶜ ∪
              ⋃ N : ℕ, ⋂ i : ℕ, ⋂ (_ : N ≤ i), {ω | u ++ [i] ∈ T ω}ᶜ) := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
          mem_iUnion]
        constructor
        · rintro ⟨h0, htp0, hpre, hfin⟩
          refine ⟨⟨⟨h0, htp0⟩, fun u v ↦ ?_⟩, fun u ↦ ?_⟩
          · split_ifs with huv
            · exact Classical.or_iff_not_imp_left.mpr fun hv ↦ hpre huv (not_not.mp hv)
            · trivial
          · by_cases hu : u ∈ T ω
            · refine Or.inr ?_
              obtain ⟨N, hN⟩ := Set.finite_iff_bddAbove.mp (hfin u hu)
              exact ⟨N + 1, fun i hi hmem ↦ by have := hN hmem; omega⟩
            · exact Or.inl hu
        · rintro ⟨⟨⟨h0, htp0⟩, hpre⟩, hfin⟩
          refine ⟨h0, htp0, fun u v huv hv ↦ ?_, fun u hu ↦ ?_⟩
          · have h := hpre u v
            rw [ite_eq_left huv] at h
            exact h.resolve_left (not_not_intro hv)
          · obtain ⟨N, hN⟩ := (hfin u).resolve_left (not_not_intro hu)
            refine Set.finite_iff_bddAbove.mpr ⟨N, fun i hi ↦ ?_⟩
            by_contra hgt
            exact hN i (by omega) hi
      rw [hset]
      refine ((htp [] m₀).inter (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_)
        ).inter (MeasurableSet.iInter fun u ↦ (hT u).compl.union (MeasurableSet.iUnion fun N ↦
          MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hT (u ++ [i])).compl))
      split_ifs
      · exact (hT v).compl.union (hT u)
      · exact MeasurableSet.univ
    have hae' : ∀ᵐ ω ∂Q.map φ, [] ∈ T ω ∧ tp ω [] = m₀ ∧
        (∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T ω → u ∈ T ω) ∧
        (∀ u ∈ T ω, {i : ℕ | u ++ [i] ∈ T ω}.Finite) := hmap.symm ▸ hae
    exact ae_of_ae_map hφ.aemeasurable hae'
  · intro n S hS τ c
    let E : Set Ω :=
      {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧ ∀ u : S, tp ω u.1 = τ u}
    let C : Set Ω := {ω | ∀ (u : {u : S // u.1.length = n}) (m : M),
      ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m}
    have hE_meas : MeasurableSet E := measurableSet_cylinder_level hT htp n S hS τ
    have hC_meas : MeasurableSet C := by
      have hEq : C = ⋂ u : {u : S // u.1.length = n}, ⋂ m : M,
          {ω | ulamHarrisChildCount (T ω) (tp ω) u.1.1 m = c u m} := by
        ext ω; simp [C]
      rw [hEq]
      exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun m ↦
        measurableSet_ulamHarrisChildCount_eq htp u.1.1 m (c u m)
    have hpreE : φ ⁻¹' E = {ω' | (∀ u : List ℕ, u.length ≤ n → (u ∈ T (φ ω') ↔ u ∈ S)) ∧
        ∀ u : S, tp (φ ω') u.1 = τ u} := rfl
    have hpreC : φ ⁻¹' C = {ω' | ∀ (u : {u : S // u.1.length = n}) (m : M),
        ulamHarrisChildCount (T (φ ω')) (tp (φ ω')) u.1.1 m = c u m} := rfl
    dsimp only
    rw [← hpreE, ← hpreC, ← Set.preimage_inter, ← Measure.map_apply hφ (hE_meas.inter hC_meas),
      ← Measure.map_apply hφ hE_meas, hmap]
    exact hcyl n S hS τ c

/-- Transfer of `IsPoissonGWTree` along a `MeasurePreserving` map. -/
theorem IsPoissonGWTree.comp_measurePreserving {Ω Ω' M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [Fintype M] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω' → Ω}
    (hφ : MeasurePreserving φ Q P) {H : Matrix M M ℝ} {m₀ : M} {T : Ω → Set (List ℕ)}
    {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp) :
    IsPoissonGWTree Q H m₀ (fun ω' ↦ T (φ ω')) (fun ω' ↦ tp (φ ω')) :=
  hGW.of_map_eq hφ.measurable hφ.map_eq

/-- Measurability of `ω ↦ ulamHarrisClippedCard n (T ω)` modulo a `P`-null set when
`(T, tp)` satisfies `IsPoissonGWTree`. -/
theorem aemeasurable_ulamHarrisClippedCard_of_isPoissonGWTree {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} {H : Matrix M M ℝ} {m₀ : M} {T : Ω → Set (List ℕ)}
    {tp : Ω → List ℕ → M} (hGW : IsPoissonGWTree P H m₀ T tp) (n : ℕ) :
    AEMeasurable (fun ω ↦ ulamHarrisClippedCard n (T ω)) P := by
  classical
  rcases hGW with ⟨_, hT, _, hae, _⟩
  let g : Ω → ℕ := fun ω ↦
    if h : ∃ S : Finset (List ℕ), (∀ u ∈ S, u.length ≤ n) ∧
        ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S) then
      h.choose.card
    else 0
  have hS_uniq : ∀ (ω : Ω) (S₁ S₂ : Finset (List ℕ)),
      (∀ u ∈ S₁, u.length ≤ n) → (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S₁)) →
      (∀ u ∈ S₂, u.length ≤ n) → (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S₂)) →
      S₁ = S₂ := by
    intro ω S₁ S₂ hlen₁ h₁ hlen₂ h₂
    ext u
    refine ⟨fun hu ↦ (h₂ u (hlen₁ u hu)).mp ((h₁ u (hlen₁ u hu)).mpr hu),
      fun hu ↦ (h₁ u (hlen₂ u hu)).mp ((h₂ u (hlen₂ u hu)).mpr hu)⟩
  have hS_meas : ∀ S : Finset (List ℕ),
      MeasurableSet {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} := by
    intro S
    have hEq : {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} =
        ⋂ u : {u : List ℕ // u.length ≤ n},
          if u.1 ∈ S then {ω | u.1 ∈ T ω} else {ω | u.1 ∉ T ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
      refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
      · split_ifs with hus
        · exact (h u hu).mpr hus
        · exact fun hmem ↦ hus ((h u hu).mp hmem)
      · specialize h u hu
        split_ifs at h with hus
        · exact ⟨fun _ ↦ hus, fun _ ↦ h⟩
        · exact ⟨fun hmem ↦ False.elim (h hmem), fun hmem ↦ False.elim (hus hmem)⟩
    rw [hEq]
    refine MeasurableSet.iInter fun u ↦ ?_
    split_ifs
    · exact hT u.1
    · exact (hT u.1).compl
  let good : Set Ω := ⋃ S : Finset (List ℕ),
    if (∀ u ∈ S, u.length ≤ n) then {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} else ∅
  have hgood_meas : MeasurableSet good := MeasurableSet.iUnion fun S ↦ by
    split_ifs
    · exact hS_meas S
    · exact MeasurableSet.empty
  have hg_meas : Measurable g := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : g ⁻¹' {k} =
        (if k = 0 then goodᶜ else ∅) ∪
          ⋃ S : Finset (List ℕ),
            if (∀ u ∈ S, u.length ≤ n) ∧ S.card = k then
              {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)}
            else ∅ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion]
      by_cases hex : ∃ S : Finset (List ℕ), (∀ u ∈ S, u.length ≤ n) ∧
          ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)
      · have hgω : g ω = hex.choose.card := dite_eq_left hex
        have hgood : ω ∈ good := by
          rcases hex with ⟨S, hlen, hS⟩
          refine mem_iUnion.mpr ⟨S, ?_⟩
          rw [ite_eq_left hlen]
          exact hS
        have hnot_left : ω ∉ (if k = 0 then goodᶜ else ∅) := by
          split_ifs
          · exact not_not_intro hgood
          · exact notMem_empty ω
        rw [or_iff_right hnot_left, hgω]
        constructor
        · intro hk
          refine ⟨hex.choose, ?_⟩
          rw [ite_eq_left ⟨hex.choose_spec.1, hk⟩]
          exact hex.choose_spec.2
        · rintro ⟨S, hS⟩
          by_cases hcond : (∀ u ∈ S, u.length ≤ n) ∧ S.card = k
          · rw [ite_eq_left hcond] at hS
            rw [← hS_uniq ω S hex.choose hcond.1 hS hex.choose_spec.1 hex.choose_spec.2]
            exact hcond.2
          · rw [ite_eq_right hcond] at hS
            exact False.elim hS
      · have hgω : g ω = 0 := dite_eq_right hex
        have hnot_good : ω ∉ good := by
          intro hg
          rcases mem_iUnion.mp hg with ⟨S, hS⟩
          by_cases hlen : ∀ u ∈ S, u.length ≤ n
          · rw [ite_eq_left hlen] at hS
            exact hex ⟨S, hlen, hS⟩
          · rw [ite_eq_right hlen] at hS
            exact hS
        have hnot_right : ¬ ∃ S : Finset (List ℕ),
            ω ∈ if (∀ u ∈ S, u.length ≤ n) ∧ S.card = k then
              {ω | ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)} else ∅ := by
          rintro ⟨S, hS⟩
          by_cases hcond : (∀ u ∈ S, u.length ≤ n) ∧ S.card = k
          · rw [ite_eq_left hcond] at hS
            exact hex ⟨S, hcond.1, hS⟩
          · rw [ite_eq_right hcond] at hS
            exact hS
        rw [or_iff_left hnot_right, hgω]
        split_ifs with hk
        · subst hk; exact ⟨fun _ ↦ hnot_good, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ False.elim (hk h.symm), fun h ↦ False.elim h⟩
    rw [hpre]
    refine (MeasurableSet.union ?_ (MeasurableSet.iUnion fun S ↦ ?_))
    · split_ifs
      · exact hgood_meas.compl
      · exact MeasurableSet.empty
    · split_ifs
      · exact hS_meas S
      · exact MeasurableSet.empty
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [hae] with ω hω
  rcases hω with ⟨hroot, _, hpre, hfin⟩
  have hfin_levels : ∀ k : ℕ, {u ∈ T ω | u.length = k}.Finite := by
    intro k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton []) fun u ⟨_, hu⟩ ↦ ?_
      exact List.length_eq_zero_iff.mp hu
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
      refine Set.Finite.subset (ih.biUnion fun u hu ↦ (hfin u hu.1).image _) hsub
  have hclip_fin : (ulamHarrisClippedSet n (T ω)).Finite :=
    finite_ulamHarrisClippedSet_of_levels hfin_levels n
  have hex : ∃ S : Finset (List ℕ), (∀ u ∈ S, u.length ≤ n) ∧
      ∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S) :=
    ⟨hclip_fin.toFinset, fun u hu ↦ (hclip_fin.mem_toFinset.mp hu).2,
      fun u hu ↦ ⟨fun hT ↦ hclip_fin.mem_toFinset.mpr ⟨hT, hu⟩,
        fun hmem ↦ (hclip_fin.mem_toFinset.mp hmem).1⟩⟩
  have hchoose_eq : hex.choose = hclip_fin.toFinset :=
    hS_uniq ω hex.choose hclip_fin.toFinset hex.choose_spec.1 hex.choose_spec.2
      (fun u hu ↦ (hclip_fin.mem_toFinset.mp hu).2)
      (fun u hu ↦ ⟨fun hT ↦ hclip_fin.mem_toFinset.mpr ⟨hT, hu⟩,
        fun hmem ↦ (hclip_fin.mem_toFinset.mp hmem).1⟩)
  change ulamHarrisClippedCard n (T ω) = g ω
  rw [ulamHarrisClippedCard_def, ← hclip_fin.coe_toFinset, Set.ncard_coe_finset]
  dsimp only [g]
  rw [dite_eq_left hex, hchoose_eq]

end IsPoissonGWTree

/-! ### 3. Canonical `Measure.infinitePi` realization of `IsPoissonGWTree` -/

section CanonicalRealization

/-- Sample space for the canonical multitype Galton–Watson tree: for each Ulam–Harris word
`u`, parent type `m₁`, and child type `m₂`, the number of `m₂`-children of `u` when `u`
has type `m₁`. -/
abbrev PoissonGWSample (M : Type*) : Type _ := List ℕ → M → M → ℕ

/-- Canonical product probability measure on `PoissonGWSample M` for offspring matrix `H`. -/
def poissonGWMeasure {M : Type*} [Fintype M] (H : Matrix M M ℝ) :
    Measure (PoissonGWSample M) :=
  Measure.infinitePi fun _ : List ℕ ↦ Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
    poissonMeasure (Real.toNNReal (H m₁ m₂))

/-- Definitional unfolding of `poissonGWMeasure`. -/
theorem poissonGWMeasure_def {M : Type*} [Fintype M] (H : Matrix M M ℝ) :
    poissonGWMeasure H =
      Measure.infinitePi fun _ : List ℕ ↦ Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
        poissonMeasure (Real.toNNReal (H m₁ m₂)) := rfl

instance instIsProbabilityMeasurePoissonGWMeasure {M : Type*} [Fintype M]
    (H : Matrix M M ℝ) : IsProbabilityMeasure (poissonGWMeasure H) := by
  rw [poissonGWMeasure_def]
  infer_instance

private def blockSumTo {M : Type*} [Fintype M] (c : M → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    if h : j < Fintype.card M then c ((Fintype.equivFin M).symm ⟨j, h⟩) else 0

private lemma blockSumTo_zero {M : Type*} [Fintype M] (c : M → ℕ) :
    blockSumTo c 0 = 0 := rfl

private lemma blockSumTo_succ {M : Type*} [Fintype M] (c : M → ℕ) (k : ℕ) :
    blockSumTo c (k + 1) = blockSumTo c k +
      if h : k < Fintype.card M then c ((Fintype.equivFin M).symm ⟨k, h⟩) else 0 :=
  Finset.sum_range_succ _ k

private lemma blockSumTo_mono {M : Type*} [Fintype M] (c : M → ℕ) {a b : ℕ} (hab : a ≤ b) :
    blockSumTo c a ≤ blockSumTo c b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private lemma blockSumTo_card_eq {M : Type*} [Fintype M] (c : M → ℕ) :
    blockSumTo c (Fintype.card M) = ∑ m : M, c m := by
  classical
  rw [blockSumTo]
  have h1 : ∑ j ∈ Finset.range (Fintype.card M),
      (if h : j < Fintype.card M then c ((Fintype.equivFin M).symm ⟨j, h⟩) else 0) =
      ∑ j : Fin (Fintype.card M), c ((Fintype.equivFin M).symm j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦
      if h : j < Fintype.card M then c ((Fintype.equivFin M).symm ⟨j, h⟩) else 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.isLt]
  rw [h1]
  exact Fintype.sum_equiv (Fintype.equivFin M).symm _ _ fun _ ↦ rfl

private def canonicalChildTypeAux {M : Type*} [Fintype M] (m₀ : M) (c : M → ℕ) (i : ℕ) : M :=
  if h : ∃ k : Fin (Fintype.card M),
      blockSumTo c k.1 ≤ i ∧ i < blockSumTo c (k.1 + 1) then
    (Fintype.equivFin M).symm h.choose
  else m₀

private lemma canonicalChildTypeAux_eq {M : Type*} [Fintype M] (m₀ : M) (c : M → ℕ)
    {k : Fin (Fintype.card M)} {i : ℕ}
    (hlo : blockSumTo c k.1 ≤ i) (hhi : i < blockSumTo c (k.1 + 1)) :
    canonicalChildTypeAux m₀ c i = (Fintype.equivFin M).symm k := by
  have hex : ∃ k' : Fin (Fintype.card M),
      blockSumTo c k'.1 ≤ i ∧ i < blockSumTo c (k'.1 + 1) := ⟨k, hlo, hhi⟩
  have huniq : hex.choose = k := by
    rcases hex.choose_spec with ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : blockSumTo c (hex.choose.1 + 1) ≤ blockSumTo c k.1 :=
        blockSumTo_mono c hlt
      omega
    · have hle : blockSumTo c (k.1 + 1) ≤ blockSumTo c hex.choose.1 :=
        blockSumTo_mono c hgt
      omega
  rw [canonicalChildTypeAux, dite_eq_left hex, huniq]

private lemma lt_sum_iff_exists_block {M : Type*} [Fintype M] (c : M → ℕ) {i : ℕ} :
    i < ∑ m : M, c m ↔
      ∃ k : Fin (Fintype.card M), blockSumTo c k.1 ≤ i ∧ i < blockSumTo c (k.1 + 1) := by
  rw [← blockSumTo_card_eq c]
  constructor
  · intro hi
    rcases Nat.eq_zero_or_pos (Fintype.card M) with hd | hd
    · rw [hd, blockSumTo_zero] at hi
      exact False.elim (Nat.not_lt_zero i hi)
    · let S := (Finset.univ : Finset (Fin (Fintype.card M))).filter
        fun k ↦ i < blockSumTo c (k.1 + 1)
      have hS_ne : S.Nonempty := by
        refine ⟨⟨Fintype.card M - 1, Nat.sub_lt hd Nat.zero_lt_one⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [Nat.sub_add_cancel hd]
        exact hi
      let kmin := S.min' hS_ne
      have hk_hi : i < blockSumTo c (kmin.1 + 1) := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
      have hk_lo : blockSumTo c kmin.1 ≤ i := by
        rcases Nat.eq_zero_or_pos kmin.1 with hz | hpos
        · rw [hz, blockSumTo_zero]; exact Nat.zero_le i
        · let kprev : Fin (Fintype.card M) := ⟨kmin.1 - 1, by omega⟩
          have hnot : kprev ∉ S := fun hmem ↦ by
            have hle := S.min'_le kprev hmem
            change kmin.1 ≤ kprev.1 at hle
            dsimp [kprev] at hle
            omega
          rw [Finset.mem_filter, not_and] at hnot
          have hnot_lt := hnot (Finset.mem_univ _)
          have hle := Nat.le_of_not_lt hnot_lt
          rwa [show kprev.1 + 1 = kmin.1 by dsimp [kprev]; omega] at hle
      exact ⟨kmin, hk_lo, hk_hi⟩
  · rintro ⟨k, _, hhi⟩
    exact hhi.trans_le (blockSumTo_mono c k.isLt)

private def canonicalGWState {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) : List ℕ → Bool × M
  | [] => (true, m₀)
  | a :: w =>
    let u := a :: w
    have hne : u ≠ [] := List.cons_ne_nil a w
    let par := canonicalGWState m₀ ω u.dropLast
    let i := u.getLast hne
    let c := ω u.dropLast par.2
    (par.1 && decide (i < ∑ m : M, c m), canonicalChildTypeAux m₀ c i)
termination_by u => u.length
decreasing_by
  simp only [List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
  exact Nat.lt_succ_self w.length

private lemma canonicalGWState_nil {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M) :
    canonicalGWState m₀ ω [] = (true, m₀) := by
  rw [canonicalGWState]

private lemma canonicalGWState_snoc {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M)
    (u : List ℕ) (i : ℕ) :
    canonicalGWState m₀ ω (u ++ [i]) =
      let par := canonicalGWState m₀ ω u
      let c := ω u par.2
      (par.1 && decide (i < ∑ m : M, c m), canonicalChildTypeAux m₀ c i) := by
  cases h : u ++ [i] with
  | nil => exact False.elim (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil i []) h)
  | cons a w =>
    have hne : a :: w ≠ [] := List.cons_ne_nil a w
    have hdrop : (a :: w).dropLast = u := by
      rw [← h, List.dropLast_concat]
    have hlast : (a :: w).getLast hne = i := by
      simp [← h]
    conv_lhs => rw [canonicalGWState]
    dsimp only
    rw [hdrop, hlast]

/-- Canonical Galton–Watson tree set on `PoissonGWSample M`. -/
@[no_expose] def canonicalGWTree {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M) :
    Set (List ℕ) :=
  {u | (canonicalGWState m₀ ω u).1 = true}

/-- Canonical Galton–Watson type assignment on `PoissonGWSample M`. -/
@[no_expose] def canonicalGWType {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M)
    (u : List ℕ) : M :=
  (canonicalGWState m₀ ω u).2

@[simp]
theorem nil_mem_canonicalGWTree {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M) :
    [] ∈ canonicalGWTree m₀ ω := by
  simp [canonicalGWTree, canonicalGWState_nil]

@[simp]
theorem canonicalGWType_nil {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M) :
    canonicalGWType m₀ ω [] = m₀ := by
  simp [canonicalGWType, canonicalGWState_nil]

theorem mem_canonicalGWTree_snoc_iff {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M)
    (u : List ℕ) (i : ℕ) :
    u ++ [i] ∈ canonicalGWTree m₀ ω ↔
      u ∈ canonicalGWTree m₀ ω ∧ i < ∑ m : M, ω u (canonicalGWType m₀ ω u) m := by
  simp [canonicalGWTree, canonicalGWType, canonicalGWState_snoc, Bool.and_eq_true]

private lemma canonicalGWType_snoc {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M)
    (u : List ℕ) (i : ℕ) :
    canonicalGWType m₀ ω (u ++ [i]) =
      canonicalChildTypeAux m₀ (ω u (canonicalGWType m₀ ω u)) i := by
  simp [canonicalGWType, canonicalGWState_snoc]

/-- The type of the `i`-th root child `[i]` depends on `ω` only through the root offspring vector
`ω [] m₀`. -/
theorem canonicalGWType_singleton_congr {M : Type*} [Fintype M] (m₀ : M)
    {ω₁ ω₂ : PoissonGWSample M} (h : ω₁ [] m₀ = ω₂ [] m₀) (i : ℕ) :
    canonicalGWType m₀ ω₁ [i] = canonicalGWType m₀ ω₂ [i] := by
  have h1 := canonicalGWType_snoc m₀ ω₁ [] i
  have h2 := canonicalGWType_snoc m₀ ω₂ [] i
  simp only [List.nil_append, canonicalGWType_nil] at h1 h2
  rw [h1, h2, h]

private lemma mem_canonicalGWTree_cons_iff_and_type {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) {i : ℕ} (hi : i < ∑ m : M, ω [] m₀ m) (w : List ℕ) :
    ([i] ++ w ∈ canonicalGWTree m₀ ω ↔
        w ∈ canonicalGWTree (canonicalGWType m₀ ω [i]) (fun v ↦ ω ([i] ++ v))) ∧
      ([i] ++ w ∈ canonicalGWTree m₀ ω →
        canonicalGWType m₀ ω ([i] ++ w) =
          canonicalGWType (canonicalGWType m₀ ω [i]) (fun v ↦ ω ([i] ++ v)) w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hi_mem : [i] ∈ canonicalGWTree m₀ ω := by
      simpa only [List.nil_append, canonicalGWType_nil] using
        (mem_canonicalGWTree_snoc_iff m₀ ω [] i).mpr
          ⟨nil_mem_canonicalGWTree m₀ ω, by simpa only [canonicalGWType_nil] using hi⟩
    simp [hi_mem]
  | append_singleton v j ih =>
    rcases ih with ⟨ih_mem, ih_tp⟩
    rw [← List.append_assoc, mem_canonicalGWTree_snoc_iff, mem_canonicalGWTree_snoc_iff]
    have hmem :
        ([i] ++ v ∈ canonicalGWTree m₀ ω ∧
            j < ∑ m : M, ω ([i] ++ v) (canonicalGWType m₀ ω ([i] ++ v)) m) ↔
          v ∈ canonicalGWTree (canonicalGWType m₀ ω [i]) (fun z ↦ ω ([i] ++ z)) ∧
            j < ∑ m : M, ω ([i] ++ v)
              (canonicalGWType (canonicalGWType m₀ ω [i]) (fun z ↦ ω ([i] ++ z)) v) m := by
      constructor
      · rintro ⟨hv, hj⟩
        rw [ih_tp hv] at hj
        exact ⟨ih_mem.mp hv, hj⟩
      · rintro ⟨hv, hj⟩
        have hv' : [i] ++ v ∈ canonicalGWTree m₀ ω := ih_mem.mpr hv
        rw [← ih_tp hv'] at hj
        exact ⟨hv', hj⟩
    refine ⟨hmem, fun hmem_snoc ↦ ?_⟩
    rcases hmem_snoc with ⟨hv, hj⟩
    rw [canonicalGWType_snoc, canonicalGWType_snoc, ih_tp hv]
    rw [ih_tp hv] at hj
    obtain ⟨k, hlo, hhi⟩ := (lt_sum_iff_exists_block _).mp hj
    rw [canonicalChildTypeAux_eq _ _ hlo hhi, canonicalChildTypeAux_eq _ _ hlo hhi]

/-- Subtree-shift membership characterization: `[i] ++ w` lies in `canonicalGWTree m₀ ω` if and
only if `[i] ∈ canonicalGWTree m₀ ω` and `w` lies in the shifted tree rooted at
`canonicalGWType m₀ ω [i]`. -/
theorem mem_canonicalGWTree_cons_iff {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) (i : ℕ) (w : List ℕ) :
    [i] ++ w ∈ canonicalGWTree m₀ ω ↔
      [i] ∈ canonicalGWTree m₀ ω ∧
        w ∈ canonicalGWTree (canonicalGWType m₀ ω [i]) (fun v ↦ ω ([i] ++ v)) := by
  have hpref : ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ canonicalGWTree m₀ ω →
      u ∈ canonicalGWTree m₀ ω := by
    intro u v huv hv
    rcases huv with ⟨z, rfl⟩
    induction z using List.reverseRecOn with
    | nil => simpa using hv
    | append_singleton x k ih =>
      rw [← List.append_assoc, mem_canonicalGWTree_snoc_iff] at hv
      exact ih hv.1
  constructor
  · intro hmem
    have hi_mem : [i] ∈ canonicalGWTree m₀ ω := hpref (List.prefix_append [i] w) hmem
    have hi : i < ∑ m : M, ω [] m₀ m := by
      simpa using ((mem_canonicalGWTree_snoc_iff m₀ ω [] i).mp hi_mem).2
    exact ⟨hi_mem, (mem_canonicalGWTree_cons_iff_and_type m₀ ω hi w).1.mp hmem⟩
  · rintro ⟨hi_mem, hw⟩
    have hi : i < ∑ m : M, ω [] m₀ m := by
      simpa using ((mem_canonicalGWTree_snoc_iff m₀ ω [] i).mp hi_mem).2
    exact (mem_canonicalGWTree_cons_iff_and_type m₀ ω hi w).1.mpr hw

/-- Subtree-shift type preservation: whenever `[i] ++ w ∈ canonicalGWTree m₀ ω`, its type equals
the type of `w` in the shifted tree rooted at `canonicalGWType m₀ ω [i]`. -/
theorem canonicalGWType_cons_of_mem {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) {i : ℕ} {w : List ℕ} (hmem : [i] ++ w ∈ canonicalGWTree m₀ ω) :
    canonicalGWType m₀ ω ([i] ++ w) =
      canonicalGWType (canonicalGWType m₀ ω [i]) (fun v ↦ ω ([i] ++ v)) w := by
  have hi_mem : [i] ∈ canonicalGWTree m₀ ω := ((mem_canonicalGWTree_cons_iff m₀ ω i w).mp hmem).1
  have hi : i < ∑ m : M, ω [] m₀ m := by
    simpa using ((mem_canonicalGWTree_snoc_iff m₀ ω [] i).mp hi_mem).2
  exact (mem_canonicalGWTree_cons_iff_and_type m₀ ω hi w).2 hmem

theorem ulamHarrisChildCount_canonical {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) {u : List ℕ} (hu : u ∈ canonicalGWTree m₀ ω) (m : M) :
    ulamHarrisChildCount (canonicalGWTree m₀ ω) (canonicalGWType m₀ ω) u m =
      ω u (canonicalGWType m₀ ω u) m := by
  classical
  let c := ω u (canonicalGWType m₀ ω u)
  let k : Fin (Fintype.card M) := Fintype.equivFin M m
  have hm_eq : (Fintype.equivFin M).symm k = m := (Fintype.equivFin M).symm_apply_apply m
  have hc_k : c m = if h : k.1 < Fintype.card M then c ((Fintype.equivFin M).symm ⟨k.1, h⟩)
      else 0 := by
    rw [dite_eq_left k.isLt]
    simp [k, hm_eq]
  have hblk_succ : blockSumTo c (k.1 + 1) = blockSumTo c k.1 + c m := by
    rw [blockSumTo_succ, hc_k]
  let A := Finset.Ico (blockSumTo c k.1) (blockSumTo c (k.1 + 1))
  have hEq : {i : ℕ | u ++ [i] ∈ canonicalGWTree m₀ ω ∧
      canonicalGWType m₀ ω (u ++ [i]) = m} = (A : Set ℕ) := by
    ext i
    simp only [mem_ofPred_eq, mem_canonicalGWTree_snoc_iff, canonicalGWType_snoc,
      Finset.coe_Ico, mem_Ico, A]
    constructor
    · rintro ⟨⟨_, hi⟩, htp⟩
      obtain ⟨k', hlo, hhi⟩ := (lt_sum_iff_exists_block c).mp hi
      have htype := canonicalChildTypeAux_eq m₀ c hlo hhi
      change canonicalChildTypeAux m₀ c i = m at htp
      rw [htype] at htp
      have hk'_eq : k' = k := by
        apply (Fintype.equivFin M).symm.injective
        exact htp.trans hm_eq.symm
      rw [hk'_eq] at hlo hhi
      exact ⟨hlo, hhi⟩
    · rintro ⟨hlo, hhi⟩
      have hhi_sum : i < ∑ m' : M, c m' :=
        (lt_sum_iff_exists_block c).mpr ⟨k, hlo, hhi⟩
      refine ⟨⟨hu, hhi_sum⟩, ?_⟩
      change canonicalChildTypeAux m₀ c i = m
      rw [canonicalChildTypeAux_eq m₀ c hlo hhi, hm_eq]
  rw [ulamHarrisChildCount_def, hEq, Set.ncard_coe_finset, Nat.card_Ico, hblk_succ,
    Nat.add_sub_cancel_left]

private lemma canonicalGWTree_prefix {M : Type*} [Fintype M] (m₀ : M) (ω : PoissonGWSample M)
    {u v : List ℕ} (huv : u <+: v) (hv : v ∈ canonicalGWTree m₀ ω) :
    u ∈ canonicalGWTree m₀ ω := by
  rcases huv with ⟨w, rfl⟩
  induction w using List.reverseRecOn with
  | nil => simpa using hv
  | append_singleton x i ih =>
    rw [← List.append_assoc, mem_canonicalGWTree_snoc_iff] at hv
    exact ih hv.1

private lemma canonicalGWTree_children_finite {M : Type*} [Fintype M] (m₀ : M)
    (ω : PoissonGWSample M) (u : List ℕ) :
    {i : ℕ | u ++ [i] ∈ canonicalGWTree m₀ ω}.Finite := by
  refine Set.Finite.subset
    (Finset.finite_toSet (Finset.range (∑ m : M, ω u (canonicalGWType m₀ ω u) m))) ?_
  intro i hi
  rw [mem_ofPred_eq, mem_canonicalGWTree_snoc_iff] at hi
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)

private lemma canonicalGWState_congr_of_length_lt {M : Type*} [Fintype M] (m₀ : M)
    {ω₁ ω₂ : PoissonGWSample M} {u : List ℕ}
    (h : ∀ w : List ℕ, w.length < u.length → ω₁ w = ω₂ w) :
    canonicalGWState m₀ ω₁ u = canonicalGWState m₀ ω₂ u := by
  induction u using List.reverseRecOn with
  | nil => rw [canonicalGWState_nil, canonicalGWState_nil]
  | append_singleton v i ih =>
    rw [canonicalGWState_snoc, canonicalGWState_snoc]
    have hv : canonicalGWState m₀ ω₁ v = canonicalGWState m₀ ω₂ v :=
      ih fun w hw ↦ h w (hw.trans (by simp))
    have hω : ω₁ v = ω₂ v := h v (by simp)
    rw [hv, hω]

private lemma measurable_canonicalGWState {M : Type*} [Fintype M] (m₀ : M) (u : List ℕ) :
    let _ : MeasurableSpace M := ⊤
    Measurable (fun ω : PoissonGWSample M ↦ canonicalGWState m₀ ω u) := by
  classical
  let _ : MeasurableSpace M := ⊤
  let _ : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  induction u using List.reverseRecOn with
  | nil =>
    simp_rw [canonicalGWState_nil]
    exact measurable_const
  | append_singleton v i ih =>
    simp_rw [canonicalGWState_snoc]
    have hpar_eval : Measurable (fun ω : PoissonGWSample M ↦ ω v (canonicalGWState m₀ ω v).2) := by
      refine measurable_pi_iff.mpr fun m₂ ↦ ?_
      refine measurable_to_countable' fun k ↦ ?_
      have hpre : (fun ω : PoissonGWSample M ↦ ω v (canonicalGWState m₀ ω v).2 m₂) ⁻¹' {k} =
          ⋃ m₁ : M, {ω | (canonicalGWState m₀ ω v).2 = m₁} ∩ {ω | ω v m₁ m₂ = k} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨m₁, hm₁, hk⟩ ↦ hm₁ ▸ hk⟩
      rw [hpre]
      refine MeasurableSet.iUnion fun m₁ ↦ MeasurableSet.inter ?_ ?_
      · exact (measurable_snd.comp ih) (measurableSet_singleton m₁)
      · exact ((measurable_pi_apply (X := fun _ : M ↦ ℕ) m₂).comp
          ((measurable_pi_apply (X := fun _ : M ↦ M → ℕ) m₁).comp
            (measurable_pi_apply (X := fun _ : List ℕ ↦ M → M → ℕ) v)))
          (measurableSet_singleton k)
    have h1 : Measurable (fun ω : PoissonGWSample M ↦
        (canonicalGWState m₀ ω v).1 &&
          decide (i < ∑ m : M, ω v (canonicalGWState m₀ ω v).2 m)) :=
      (measurable_of_countable (fun p : Bool × (M → ℕ) ↦
        p.1 && decide (i < ∑ m : M, p.2 m))).comp ((measurable_fst.comp ih).prodMk hpar_eval)
    have h2 : Measurable (fun ω : PoissonGWSample M ↦
        canonicalChildTypeAux m₀ (ω v (canonicalGWState m₀ ω v).2) i) :=
      (measurable_of_countable (fun c : M → ℕ ↦ canonicalChildTypeAux m₀ c i)).comp hpar_eval
    exact h1.prodMk h2

private lemma measurableSet_canonicalGWTree {M : Type*} [Fintype M] (m₀ : M) (u : List ℕ) :
    MeasurableSet {ω : PoissonGWSample M | u ∈ canonicalGWTree m₀ ω} := by
  let _ : MeasurableSpace M := ⊤
  exact (measurable_fst.comp (measurable_canonicalGWState m₀ u)) (measurableSet_singleton true)

private lemma measurableSet_canonicalGWTree_type {M : Type*} [Fintype M] (m₀ : M)
    (u : List ℕ) (m : M) :
    MeasurableSet {ω : PoissonGWSample M |
      u ∈ canonicalGWTree m₀ ω ∧ canonicalGWType m₀ ω u = m} := by
  let _ : MeasurableSpace M := ⊤
  let _ : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  exact (measurableSet_canonicalGWTree m₀ u).inter
    ((measurable_snd.comp (measurable_canonicalGWState m₀ u)) (measurableSet_singleton m))

/-- The canonical product realization `(canonicalGWTree m₀, canonicalGWType m₀)` under
`poissonGWMeasure H` is a `Pois(H)`-Galton–Watson tree. -/
theorem isPoissonGWTree_canonical {M : Type*} [Fintype M] {H : Matrix M M ℝ}
    (hH : ∀ m₁ m₂ : M, 0 ≤ H m₁ m₂) (m₀ : M) :
    IsPoissonGWTree (poissonGWMeasure H) H m₀ (canonicalGWTree m₀) (canonicalGWType m₀) := by
  classical
  refine ⟨hH, measurableSet_canonicalGWTree m₀, measurableSet_canonicalGWTree_type m₀, ?_, ?_⟩
  · exact Eventually.of_forall fun ω ↦
      ⟨nil_mem_canonicalGWTree m₀ ω, canonicalGWType_nil m₀ ω,
        fun _ _ huv hv ↦ canonicalGWTree_prefix m₀ ω huv hv,
        fun u _ ↦ canonicalGWTree_children_finite m₀ ω u⟩
  · intro n S hS τ c
    let E : Set (PoissonGWSample M) :=
      {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ canonicalGWTree m₀ ω ↔ u ∈ S)) ∧
        ∀ u : S, canonicalGWType m₀ ω u.1 = τ u}
    let C : Set (PoissonGWSample M) :=
      {ω | ∀ (u : {u : S // u.1.length = n}) (m : M),
        ulamHarrisChildCount (canonicalGWTree m₀ ω) (canonicalGWType m₀ ω) u.1.1 m = c u m}
    have hE_meas : MeasurableSet E :=
      measurableSet_cylinder_level (measurableSet_canonicalGWTree m₀)
        (measurableSet_canonicalGWTree_type m₀) n S hS τ
    let S_n : Finset (List ℕ) := S.filter fun u ↦ u.length = n
    let μ_word : Measure (M → M → ℕ) :=
      Measure.pi fun m₁ : M ↦ Measure.pi fun m₂ : M ↦
        poissonMeasure (Real.toNNReal (H m₁ m₂))
    have _ : IsProbabilityMeasure μ_word := inferInstance
    let X_lt : PoissonGWSample M → ({w : List ℕ // w.length < n} → M → M → ℕ) :=
      fun ω w ↦ ω w.1
    let X_eq : PoissonGWSample M → (S_n → M → M → ℕ) :=
      fun ω u ↦ ω u.1
    have hind : IndepFun X_lt X_eq (poissonGWMeasure H) := by
      have hind_all : iIndepFun (fun (w : List ℕ) (ω : PoissonGWSample M) ↦ ω w)
          (poissonGWMeasure H) :=
        iIndepFun_infinitePi (P := fun _ : List ℕ ↦ μ_word) (X := fun _ k ↦ k)
          (fun _ ↦ measurable_id)
      have hdisj : Disjoint {w : List ℕ | w.length < n} (S_n : Set (List ℕ)) := by
        rw [Set.disjoint_left]
        intro w hw hws
        rw [Finset.mem_coe, Finset.mem_filter] at hws
        rw [mem_ofPred_eq] at hw
        omega
      exact hind_all.indepFun_set {w : List ℕ | w.length < n} (S_n : Set (List ℕ)) hdisj
        (fun w ↦ measurable_pi_apply w)
    have hE_dep : ∃ E₀ : Set ({w : List ℕ // w.length < n} → M → M → ℕ),
        MeasurableSet E₀ ∧ E = X_lt ⁻¹' E₀ := by
      let φ : ({w : List ℕ // w.length < n} → M → M → ℕ) → PoissonGWSample M :=
        fun f w ↦ if hw : w.length < n then f ⟨w, hw⟩ else fun _ _ ↦ 0
      have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun w ↦ by
        dsimp only [φ]
        split_ifs with hw
        · exact measurable_pi_apply (⟨w, hw⟩ : {w : List ℕ // w.length < n})
        · exact measurable_const
      refine ⟨φ ⁻¹' E, hE_meas.preimage hφ_meas, ?_⟩
      ext ω
      simp only [mem_preimage]
      have hstate_congr : ∀ u : List ℕ, u.length ≤ n →
          canonicalGWState m₀ (φ (X_lt ω)) u = canonicalGWState m₀ ω u := by
        intro u hu
        refine canonicalGWState_congr_of_length_lt m₀ fun w hw ↦ ?_
        dsimp only [φ, X_lt]
        rw [dite_eq_left (hw.trans_le hu)]
      simp only [E, mem_ofPred_eq, canonicalGWTree, canonicalGWType]
      refine and_congr (forall₂_congr fun u hu ↦ ?_) (forall_congr' fun u ↦ ?_)
      · rw [hstate_congr u hu]
      · rw [hstate_congr u.1 (hS u.1 u.2)]
    rcases hE_dep with ⟨E₀, hE₀_meas, hE_eq⟩
    let C₀ : Set (S_n → M → M → ℕ) :=
      {f | ∀ (u : {u : S // u.1.length = n}) (m : M),
        f ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩ (τ u.1) m = c u m}
    have hC₀_meas : MeasurableSet C₀ := by
      have hEq : C₀ = ⋂ u : {u : S // u.1.length = n}, ⋂ m : M,
          (fun f : S_n → M → M → ℕ ↦
            f ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩ (τ u.1) m) ⁻¹' {c u m} := by
        ext f
        simp [C₀]
      rw [hEq]
      exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun m ↦
        ((measurable_pi_apply m).comp ((measurable_pi_apply (τ u.1)).comp
          (measurable_pi_apply _))) (measurableSet_singleton _)
    have hEC_eq : E ∩ C = E ∩ X_eq ⁻¹' C₀ := by
      ext ω
      refine ⟨fun ⟨hE, hC⟩ ↦ ⟨hE, fun u m ↦ ?_⟩, fun ⟨hE, hC₀⟩ ↦ ⟨hE, fun u m ↦ ?_⟩⟩
      · have huT : u.1.1 ∈ canonicalGWTree m₀ ω :=
          (hE.1 u.1.1 (hS u.1.1 u.1.2)).mpr u.1.2
        have huτ : canonicalGWType m₀ ω u.1.1 = τ u.1 := hE.2 u.1
        have hcount := ulamHarrisChildCount_canonical m₀ ω huT m
        dsimp only [X_eq]
        rw [← huτ, ← hcount]
        exact hC u m
      · have huT : u.1.1 ∈ canonicalGWTree m₀ ω :=
          (hE.1 u.1.1 (hS u.1.1 u.1.2)).mpr u.1.2
        have huτ : canonicalGWType m₀ ω u.1.1 = τ u.1 := hE.2 u.1
        rw [ulamHarrisChildCount_canonical m₀ ω huT m, huτ]
        exact hC₀ u m
    have hC₀_prob : (poissonGWMeasure H) (X_eq ⁻¹' C₀) =
        ∏ u : {u : S // u.1.length = n}, ∏ m : M,
          poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m} := by
      have hmap_eq : (poissonGWMeasure H).map X_eq = Measure.pi (fun _ : S_n ↦ μ_word) := by
        have hcomp : X_eq = S_n.restrict ∘ (id : PoissonGWSample M → PoissonGWSample M) := rfl
        rw [hcomp, ← Measure.map_map (Finset.measurable_restrict S_n) measurable_id, Measure.map_id,
          poissonGWMeasure_def, Measure.infinitePi_map_restrict]
      rw [← Measure.map_apply (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hC₀_meas,
        hmap_eq]
      let eSn : S_n ≃ {u : S // u.1.length = n} :=
        { toFun := fun u ↦ ⟨⟨u.1, (Finset.mem_filter.mp u.2).1⟩, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u ↦ ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      have hbox : C₀ = Set.univ.pi fun v : S_n ↦
          {g : M → M → ℕ | ∀ m : M, g (τ (eSn v).1) m = c (eSn v) m} := by
        ext f
        simp only [C₀, Set.mem_pi, Set.mem_univ, forall_const, mem_ofPred_eq]
        refine ⟨fun h v m ↦ by simpa [eSn] using h (eSn v) m, fun h u m ↦ ?_⟩
        simpa [eSn] using h (eSn.symm u) m
      rw [hbox, Measure.pi_pi]
      rw [← Fintype.prod_equiv eSn.symm
        (fun u ↦ μ_word {g : M → M → ℕ | ∀ m : M, g (τ u.1) m = c u m})
        (fun v ↦ μ_word {g : M → M → ℕ | ∀ m : M, g (τ (eSn v).1) m = c (eSn v) m})
        (fun u ↦ by simp [eSn])]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      have hbox_word : {g : M → M → ℕ | ∀ m : M, g (τ u.1) m = c u m} =
          Set.univ.pi fun m₁ : M ↦
            if h : m₁ = τ u.1 then {f : M → ℕ | ∀ m₂ : M, f m₂ = c u m₂} else Set.univ := by
        ext g
        simp only [mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · intro h m₁
          split_ifs with hm
          · subst hm; exact h
          · trivial
        · intro h m₂
          have h1 := h (τ u.1)
          rw [dite_eq_left rfl] at h1
          exact h1 m₂
      rw [hbox_word, Measure.pi_pi]
      rw [Finset.prod_eq_single (τ u.1) (fun m₁ _ hm₁ ↦ by
        rw [dite_eq_right hm₁, measure_univ]) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
      rw [dite_eq_left rfl]
      have hbox_row : {f : M → ℕ | ∀ m₂ : M, f m₂ = c u m₂} =
          Set.univ.pi fun m₂ : M ↦ {c u m₂} := by
        ext f; simp [Set.mem_pi]
      rw [hbox_row, Measure.pi_pi]
    dsimp only
    change (poissonGWMeasure H) (E ∩ C) =
      (poissonGWMeasure H) E * ∏ u : {u : S // u.1.length = n}, ∏ m : M,
        poissonMeasure (Real.toNNReal (H (τ u.1) m)) {c u m}
    rw [hEC_eq, hE_eq, hind.measure_inter_preimage_eq_mul E₀ C₀ hE₀_meas hC₀_meas, hC₀_prob]

end CanonicalRealization

end Papers.arxiv_2505_15253
