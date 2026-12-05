module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Lemmas for Cycle Bounds and Hamming Cubes

Standalone combinatorial tools used in the formalization of V. Manuilov,
*Paths in graphs: bounded geometry and property A* (`arXiv:2511.15855`), proved under
standard Lean axioms:

1. `card_le_of_strict_unimodal`: cardinality bound for strictly unimodal sequences in `[1, D]`.
2. `erdos_szekeres`: the Erdős–Szekeres monotonic subsequence theorem for injective sequences.
3. `exists_pairwise_not_rel_card_ge`: greedy independent set extraction in bounded-degree graphs.
4. `card_le_of_bounded_depth_parent`: vertex bound for rooted trees of bounded depth and branching.
5. `exists_disjoint_of_pairwise_disjoint`: block pigeonhole for pairwise disjoint finsets.
6. `symmDiff_biUnion_pairwiseDisjoint` and `card_symmDiff_biUnion_bounds`: symmetric-difference
   cancellation and bilipschitz bounds for Hamming cubes mapped via pairwise disjoint blocks.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff

/-! ## Section 1: Strict Unimodality Cardinality Bound -/

section StrictUnimodal

/-- If a sequence `ℓ : Fin m → ℕ` takes values in `[1, D]` and satisfies the strict unimodality
condition `min (ℓ a) (ℓ c) + 1 ≤ ℓ b` whenever `a < b < c`, then `m ≤ 2 * D`. -/
theorem card_le_of_strict_unimodal {m D : ℕ} {ℓ : Fin m → ℕ}
    (hpos : ∀ i, 1 ≤ ℓ i) (hbd : ∀ i, ℓ i ≤ D)
    (huni : ∀ a b c : Fin m, a < b → b < c → min (ℓ a) (ℓ c) + 1 ≤ ℓ b) :
    m ≤ 2 * D := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    refine ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hmax⟩ := Finset.exists_max_image Finset.univ ℓ hne
  set M := ℓ j₀ with hM_def
  have hM_le : M ≤ D := hbd j₀
  have hM_pos : 1 ≤ M := hpos j₀
  have hmax' : ∀ i : Fin m, ℓ i ≤ M := fun i ↦ hmax i (Finset.mem_univ i)
  set L : Finset (Fin m) := Finset.univ.filter fun i ↦ i < j₀
  set R : Finset (Fin m) := Finset.univ.filter fun i ↦ j₀ < i
  have hdisjLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiR
    exact lt_asymm hiL hiR
  have hj₀_not_mem : j₀ ∉ L ∪ R := by
    simp [L, R]
  have huniv : (Finset.univ : Finset (Fin m)) = insert j₀ (L ∪ R) := by
    ext i
    simp only [L, R, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j₀ with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hcard_m : m = L.card + R.card + 1 := by
    have h1 : (Finset.univ : Finset (Fin m)).card = m := by simp
    have h2 : (Finset.univ : Finset (Fin m)).card = L.card + R.card + 1 := by
      rw [huniv, Finset.card_insert_of_notMem hj₀_not_mem, Finset.card_union_of_disjoint hdisjLR]
    omega
  have hinjL : Set.InjOn ℓ L := by
    intro a ha b hb hab
    simp only [L, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have h1 := huni a b j₀ hlt hb
      have h2 : min (ℓ a) (ℓ j₀) = ℓ a := min_eq_left (hmax' a)
      omega
    · exact heq
    · have h1 := huni b a j₀ hgt ha
      have h2 : min (ℓ b) (ℓ j₀) = ℓ b := min_eq_left (hmax' b)
      omega
  have hinjR : Set.InjOn ℓ R := by
    intro a ha b hb hab
    simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have h1 := huni j₀ a b ha hlt
      have h2 : min (ℓ j₀) (ℓ b) = ℓ b := min_eq_right (hmax' b)
      omega
    · exact heq
    · have h1 := huni j₀ b a hb hgt
      have h2 : min (ℓ j₀) (ℓ a) = ℓ a := min_eq_right (hmax' a)
      omega
  have hL_le : L.card ≤ M := by
    have hsub : L.image ℓ ⊆ Finset.Icc 1 M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hpos i, hmax' i⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjL, Nat.card_Icc] at h1
    omega
  have hR_le : R.card ≤ M := by
    have hsub : R.image ℓ ⊆ Finset.Icc 1 M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      exact Finset.mem_Icc.mpr ⟨hpos i, hmax' i⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjR, Nat.card_Icc] at h1
    omega
  have hnot_both : ¬ ((∃ a ∈ L, ℓ a = M) ∧ (∃ c ∈ R, ℓ c = M)) := by
    rintro ⟨⟨a, haL, haM⟩, ⟨c, hcR, hcM⟩⟩
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at haL hcR
    have h1 := huni a j₀ c haL hcR
    rw [haM, hcM, min_self] at h1
    omega
  by_cases hL_hit : ∃ a ∈ L, ℓ a = M
  · have hR_lt : ∀ c ∈ R, ℓ c < M := by
      intro c hcR
      have hneM : ℓ c ≠ M := fun heq ↦ hnot_both ⟨hL_hit, ⟨c, hcR, heq⟩⟩
      exact lt_of_le_of_ne (hmax' c) hneM
    have hsub : R.image ℓ ⊆ Finset.Ico 1 M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hcR, rfl⟩
      exact Finset.mem_Ico.mpr ⟨hpos c, hR_lt c hcR⟩
    have hR_strict := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjR, Nat.card_Ico] at hR_strict
    omega
  · have hL_lt : ∀ a ∈ L, ℓ a < M := by
      intro a haL
      have hneM : ℓ a ≠ M := fun heq ↦ hL_hit ⟨a, haL, heq⟩
      exact lt_of_le_of_ne (hmax' a) hneM
    have hsub : L.image ℓ ⊆ Finset.Ico 1 M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, haL, rfl⟩
      exact Finset.mem_Ico.mpr ⟨hpos a, hL_lt a haL⟩
    have hL_strict := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjL, Nat.card_Ico] at hL_strict
    omega

end StrictUnimodal

/-! ## Section 2: Erdős–Szekeres Monotonic Subsequence Theorem -/

section ErdosSzekeres

private def IsRelChainEndingAt {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) (S : Finset (Fin R)) : Prop :=
  i ∈ S ∧ (∀ x ∈ S, x ≤ i) ∧ (∀ x ∈ S, ∀ y ∈ S, x < y → rel (f x) (f y))

private noncomputable def relChainSets {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) : Finset (Finset (Fin R)) := by
  classical
  exact Finset.univ.filter (IsRelChainEndingAt f rel i)

private lemma singleton_mem_relChainSets {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) : ({i} : Finset (Fin R)) ∈ relChainSets f rel i := by
  classical
  rw [relChainSets, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Finset.mem_singleton_self i, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
  · intro x hx y hy hlt
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hlt
    exact (lt_irrefl i hlt).elim

private lemma relChainSets_nonempty {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) : (relChainSets f rel i).Nonempty :=
  ⟨{i}, singleton_mem_relChainSets f rel i⟩

private noncomputable def maxRelChainLen {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) : ℕ :=
  ((relChainSets f rel i).image Finset.card).max'
    ((relChainSets_nonempty f rel i).image Finset.card)

private lemma one_le_maxRelChainLen {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) : 1 ≤ maxRelChainLen f rel i := by
  have hmem : (1 : ℕ) ∈ (relChainSets f rel i).image Finset.card :=
    Finset.mem_image.mpr ⟨{i}, singleton_mem_relChainSets f rel i, Finset.card_singleton i⟩
  exact Finset.le_max' _ _ hmem

private lemma exists_maxRelChain {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (i : Fin R) :
    ∃ S : Finset (Fin R), IsRelChainEndingAt f rel i S ∧ S.card = maxRelChainLen f rel i := by
  classical
  have hmem := Finset.max'_mem ((relChainSets f rel i).image Finset.card)
    ((relChainSets_nonempty f rel i).image Finset.card)
  rcases Finset.mem_image.mp hmem with ⟨S, hSmem, hScard⟩
  rw [relChainSets, Finset.mem_filter] at hSmem
  exact ⟨S, hSmem.2, hScard⟩

private lemma maxRelChainLen_add_one_le {R : ℕ} (f : Fin R → ℕ) (rel : ℕ → ℕ → Prop)
    (htrans : ∀ a b c, rel a b → rel b c → rel a c)
    {i j : Fin R} (hij : i < j) (hrel : rel (f i) (f j)) :
    maxRelChainLen f rel i + 1 ≤ maxRelChainLen f rel j := by
  classical
  obtain ⟨S, ⟨hiS, hle, hchain⟩, hScard⟩ := exists_maxRelChain f rel i
  have hj_not_mem : j ∉ S := fun hjS ↦ not_le_of_gt hij (hle j hjS)
  have hS'_mem : insert j S ∈ relChainSets f rel j := by
    rw [relChainSets, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_insert_self j S, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact le_trans (hle x hxS) (le_of_lt hij)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact (lt_irrefl _ hxy).elim
        · exact (not_lt_of_ge (le_trans (hle y hyS) (le_of_lt hij)) hxy).elim
      · rcases Finset.mem_insert.mp hy with rfl | hyS
        · rcases lt_or_eq_of_le (hle x hxS) with hxi | rfl
          · exact htrans _ _ _ (hchain x hxS i hiS hxi) hrel
          · exact hrel
        · exact hchain x hxS y hyS hxy
  have hcard_mem : (insert j S).card ∈ (relChainSets f rel j).image Finset.card :=
    Finset.mem_image.mpr ⟨insert j S, hS'_mem, rfl⟩
  have hle_max : (insert j S).card ≤ maxRelChainLen f rel j := Finset.le_max' _ _ hcard_mem
  have hcard_eq : (insert j S).card = maxRelChainLen f rel i + 1 := by
    rw [Finset.card_insert_of_notMem hj_not_mem, hScard]
  omega

private lemma exists_orderEmb_of_le_maxRelChainLen {R k : ℕ} (f : Fin R → ℕ)
    (rel : ℕ → ℕ → Prop) (i : Fin R) (hk : k ≤ maxRelChainLen f rel i) :
    ∃ g : Fin k ↪o Fin R, ∀ u v : Fin k, u < v → rel (f (g u)) (f (g v)) := by
  obtain ⟨S, ⟨-, -, hchain⟩, hScard⟩ := exists_maxRelChain f rel i
  let g : Fin k ↪o Fin R :=
    (Fin.castLEOrderEmb (hScard.symm ▸ hk)).trans (S.orderEmbOfFin rfl)
  refine ⟨g, fun u v huv ↦ ?_⟩
  have hgu : g u ∈ S := Finset.orderEmbOfFin_mem S rfl _
  have hgv : g v ∈ S := Finset.orderEmbOfFin_mem S rfl _
  exact hchain (g u) hgu (g v) hgv (g.strictMono huv)

/-- The Erdős–Szekeres theorem: any injective sequence `f : Fin R → ℕ` with
`(a - 1) * (b - 1) < R` (where `1 ≤ a` and `1 ≤ b`) admits either a strictly increasing
subsequence of length `a` or a strictly decreasing subsequence of length `b`. -/
theorem erdos_szekeres {R a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hR : (a - 1) * (b - 1) < R) {f : Fin R → ℕ} (hf : Function.Injective f) :
    (∃ g : Fin a ↪o Fin R, StrictMono (f ∘ g)) ∨
      (∃ g : Fin b ↪o Fin R, StrictAnti (f ∘ g)) := by
  by_cases hinc : ∃ i : Fin R, a ≤ maxRelChainLen f (· < ·) i
  · obtain ⟨i, hi⟩ := hinc
    obtain ⟨g, hg⟩ := exists_orderEmb_of_le_maxRelChainLen f (· < ·) i hi
    exact Or.inl ⟨g, fun u v huv ↦ hg u v huv⟩
  by_cases hdec : ∃ i : Fin R, b ≤ maxRelChainLen f (· > ·) i
  · obtain ⟨i, hi⟩ := hdec
    obtain ⟨g, hg⟩ := exists_orderEmb_of_le_maxRelChainLen f (· > ·) i hi
    exact Or.inr ⟨g, fun u v huv ↦ hg u v huv⟩
  exfalso
  push Not at hinc hdec
  let φ : Fin R → Fin (a - 1) × Fin (b - 1) := fun i ↦
    (⟨maxRelChainLen f (· < ·) i - 1, by
        have h1 := one_le_maxRelChainLen f (· < ·) i
        have h2 := hinc i
        omega⟩,
     ⟨maxRelChainLen f (· > ·) i - 1, by
        have h1 := one_le_maxRelChainLen f (· > ·) i
        have h2 := hdec i
        omega⟩)
  have hcard_lt : Fintype.card (Fin (a - 1) × Fin (b - 1)) < Fintype.card (Fin R) := by
    simp [hR]
  obtain ⟨i, j, hij_ne, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  have hstep : ∀ {u v : Fin R}, u < v → φ u = φ v → False := by
    intro u v huv hφuv
    have h1u := one_le_maxRelChainLen f (· < ·) u
    have h1v := one_le_maxRelChainLen f (· < ·) v
    have h2u := one_le_maxRelChainLen f (· > ·) u
    have h2v := one_le_maxRelChainLen f (· > ·) v
    have hinc_eq : maxRelChainLen f (· < ·) u = maxRelChainLen f (· < ·) v := by
      have hfst := congrArg (fun p ↦ p.1.val) hφuv
      dsimp [φ] at hfst
      omega
    have hdec_eq : maxRelChainLen f (· > ·) u = maxRelChainLen f (· > ·) v := by
      have hsnd := congrArg (fun p ↦ p.2.val) hφuv
      dsimp [φ] at hsnd
      omega
    have hne_f : f u ≠ f v := hf.ne (ne_of_lt huv)
    rcases lt_or_gt_of_ne hne_f with hlt | hgt
    · have hle := maxRelChainLen_add_one_le f (· < ·) (fun _ _ _ ↦ lt_trans) huv hlt
      omega
    · have hle := maxRelChainLen_add_one_le f (· > ·) (fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁) huv hgt
      omega
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact hstep hlt hφ
  · exact hstep hgt hφ.symm

end ErdosSzekeres

/-! ## Section 3: Greedy Independent Set Extraction -/

section GreedyIndependentSet

/-- Greedy independent set bound: if a symmetric relation `rel` has degree at most `B` inside a
finset `S`, then `S` contains a `rel`-independent subset `I` satisfying
`S.card ≤ (B + 1) * I.card`. -/
theorem exists_pairwise_not_rel_card_ge {α : Type*} [DecidableEq α]
    (S : Finset α) (rel : α → α → Prop) [DecidableRel rel]
    (hsym : ∀ x y, rel x y → rel y x) (B : ℕ)
    (hdeg : ∀ x ∈ S, (S.filter fun y ↦ y ≠ x ∧ rel x y).card ≤ B) :
    ∃ I : Finset α, I ⊆ S ∧ (I : Set α).Pairwise (fun x y ↦ ¬ rel x y) ∧
      S.card ≤ (B + 1) * I.card := by
  suffices h : ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      (∀ x ∈ S, (S.filter fun y ↦ y ≠ x ∧ rel x y).card ≤ B) →
      ∃ I : Finset α, I ⊆ S ∧ (I : Set α).Pairwise (fun x y ↦ ¬ rel x y) ∧
        S.card ≤ (B + 1) * I.card from
    h S.card S rfl hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hdegS
    by_cases hS : S = ∅
    · subst hS
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    set S' : Finset α := S.filter fun y ↦ y ≠ x ∧ ¬ rel x y
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
    have hx_not_S' : x ∉ S' := by
      simp [S']
    have hS'_lt : S'.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun heq ↦
        hx_not_S' (heq ▸ hxS)⟩)
    have hdegS' : ∀ z ∈ S', (S'.filter fun y ↦ y ≠ z ∧ rel z y).card ≤ B := by
      intro z hz
      have hsub : (S'.filter fun y ↦ y ≠ z ∧ rel z y) ⊆ S.filter fun y ↦ y ≠ z ∧ rel z y := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hS'_sub hy.1, hy.2⟩
      exact le_trans (Finset.card_le_card hsub) (hdegS z (hS'_sub hz))
    obtain ⟨I', hI'_sub, hI'_pair, hI'_card⟩ := ih S'.card hS'_lt S' rfl hdegS'
    refine ⟨insert x I', ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyI'
      · exact hxS
      · exact hS'_sub (hI'_sub hyI')
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
      rcases hu with rfl | huI'
      · rcases hv with rfl | hvI'
        · exact (huv rfl).elim
        · exact (Finset.mem_filter.mp (hI'_sub hvI')).2.2
      · rcases hv with rfl | hvI'
        · intro hrel
          exact (Finset.mem_filter.mp (hI'_sub huI')).2.2 (hsym u v hrel)
        · exact hI'_pair huI' hvI' huv
    · have hx_not_I' : x ∉ I' := fun hxI' ↦ hx_not_S' (hI'_sub hxI')
      have hcover : S ⊆ insert x ((S.filter fun y ↦ y ≠ x ∧ rel x y) ∪ S') := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_union]
          by_cases hrel : rel x y
          · exact Or.inl (Finset.mem_filter.mpr ⟨hy, hyx, hrel⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hy, hyx, hrel⟩)
      have h1 : S.card ≤ (insert x ((S.filter fun y ↦ y ≠ x ∧ rel x y) ∪ S')).card :=
        Finset.card_le_card hcover
      have h2 : (insert x ((S.filter fun y ↦ y ≠ x ∧ rel x y) ∪ S')).card ≤
          ((S.filter fun y ↦ y ≠ x ∧ rel x y) ∪ S').card + 1 :=
        Finset.card_insert_le _ _
      have h3 : ((S.filter fun y ↦ y ≠ x ∧ rel x y) ∪ S').card ≤
          (S.filter fun y ↦ y ≠ x ∧ rel x y).card + S'.card :=
        Finset.card_union_le _ _
      have h4 : (S.filter fun y ↦ y ≠ x ∧ rel x y).card ≤ B := hdegS x hxS
      rw [Finset.card_insert_of_notMem hx_not_I']
      linarith

end GreedyIndependentSet

/-! ## Section 4: Bounded-Depth Parent Tree Cardinality Bound -/

section BoundedDepthTree

private lemma sum_pow_le_succ_pow (B d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), B ^ k ≤ (B + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hpow : B ^ (d + 1) ≤ (B + 1) ^ d * B := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right B (Nat.pow_le_pow_left (Nat.le_succ B) d)
    have hstep : (B + 1) ^ (d + 1) = (B + 1) ^ d + (B + 1) ^ d * B := by
      rw [pow_succ]
      ring
    omega

/-- A finite set of vertices equipped with a root `r` of depth `0`, depths at most `D`, and a
parent map decreasing depth by `1` with at most `B` children per vertex has at most `(B + 1) ^ D`
vertices. -/
theorem card_le_of_bounded_depth_parent {α : Type*} [DecidableEq α]
    (V_fin : Finset α) (r : α) (hr : r ∈ V_fin) (dep : α → ℕ) (par : α → α)
    (D B : ℕ) (hdep_r : dep r = 0) (hdep_le : ∀ v ∈ V_fin, dep v ≤ D)
    (hpar : ∀ v ∈ V_fin, v ≠ r → par v ∈ V_fin ∧ dep (par v) + 1 = dep v)
    (hchild : ∀ u ∈ V_fin, (V_fin.filter fun v ↦ v ≠ r ∧ par v = u).card ≤ B) :
    V_fin.card ≤ (B + 1) ^ D := by
  have hlevel : ∀ k : ℕ, (V_fin.filter fun v ↦ dep v = k).card ≤ B ^ k := by
    intro k
    induction k with
    | zero =>
      have hEq : (V_fin.filter fun v ↦ dep v = 0) = {r} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, hdv⟩
          by_contra hne
          have h1 := (hpar v hv hne).2
          omega
        · rintro rfl
          exact ⟨hr, hdep_r⟩
      rw [hEq, Finset.card_singleton, pow_zero]
    | succ k ih =>
      have hsub : (V_fin.filter fun v ↦ dep v = k + 1) ⊆
          (V_fin.filter fun u ↦ dep u = k).biUnion
            (fun u ↦ V_fin.filter fun v ↦ v ≠ r ∧ par v = u) := by
        intro v hv
        simp only [Finset.mem_filter] at hv
        have hne : v ≠ r := by
          rintro rfl
          omega
        obtain ⟨hpar_mem, hpar_dep⟩ := hpar v hv.1 hne
        rw [Finset.mem_biUnion]
        refine ⟨par v, Finset.mem_filter.mpr ⟨hpar_mem, by omega⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hv.1, hne, rfl⟩
      calc
        (V_fin.filter fun v ↦ dep v = k + 1).card
          ≤ ((V_fin.filter fun u ↦ dep u = k).biUnion
              (fun u ↦ V_fin.filter fun v ↦ v ≠ r ∧ par v = u)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ V_fin.filter (fun u ↦ dep u = k),
              (V_fin.filter fun v ↦ v ≠ r ∧ par v = u).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ V_fin.filter (fun u ↦ dep u = k), B := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact hchild u (Finset.mem_filter.mp hu).1
        _ = (V_fin.filter fun u ↦ dep u = k).card * B := by
            simp
        _ ≤ B ^ k * B := Nat.mul_le_mul_right B ih
        _ = B ^ (k + 1) := by rw [pow_succ]
  have hcover : V_fin ⊆
      (Finset.range (D + 1)).biUnion (fun k ↦ V_fin.filter fun v ↦ dep v = k) := by
    intro v hv
    rw [Finset.mem_biUnion]
    refine ⟨dep v, Finset.mem_range.mpr (Nat.lt_succ_of_le (hdep_le v hv)), ?_⟩
    exact Finset.mem_filter.mpr ⟨hv, rfl⟩
  calc
    V_fin.card
      ≤ ((Finset.range (D + 1)).biUnion (fun k ↦ V_fin.filter fun v ↦ dep v = k)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ k ∈ Finset.range (D + 1), (V_fin.filter fun v ↦ dep v = k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (D + 1), B ^ k :=
        Finset.sum_le_sum fun k _ ↦ hlevel k
    _ ≤ (B + 1) ^ D := sum_pow_le_succ_pow B D

end BoundedDepthTree

/-! ## Section 5: Block Pigeonhole -/

section BlockPigeonhole

/-- If `blocks : Fin N → Finset α` are pairwise disjoint and `A.card < N`, then at least one
block is disjoint from `A`. -/
theorem exists_disjoint_of_pairwise_disjoint {α : Type*} {N : ℕ}
    (blocks : Fin N → Finset α)
    (hdisj : Pairwise fun i j ↦ Disjoint (blocks i) (blocks j))
    (A : Finset α) (hA : A.card < N) :
    ∃ r : Fin N, Disjoint A (blocks r) := by
  classical
  by_contra h
  push Not at h
  have hpos : ∀ r : Fin N, 1 ≤ (A ∩ blocks r).card := by
    intro r
    have hne : (A ∩ blocks r).Nonempty := by
      rcases Finset.not_disjoint_iff.mp (h r) with ⟨a, haA, haB⟩
      exact ⟨a, Finset.mem_inter.mpr ⟨haA, haB⟩⟩
    exact Finset.Nonempty.card_pos hne
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (fun r ↦ A ∩ blocks r) := by
    intro i _ j _ hij
    exact (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hsub : (Finset.univ.biUnion fun r : Fin N ↦ A ∩ blocks r) ⊆ A := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨r, -, har⟩
    exact (Finset.mem_inter.mp har).1
  have hle : N ≤ A.card := by
    calc
      N = ∑ _r : Fin N, 1 := by simp
      _ ≤ ∑ r : Fin N, (A ∩ blocks r).card := Finset.sum_le_sum fun r _ ↦ hpos r
      _ = (Finset.univ.biUnion fun r : Fin N ↦ A ∩ blocks r).card :=
          (Finset.card_biUnion hpair).symm
      _ ≤ A.card := Finset.card_le_card hsub
  omega

end BlockPigeonhole

/-! ## Section 6: Hamming Cube Symmetric-Difference Bilipschitz Bounds -/

section HammingCube

private lemma zmod2_ne_iff_xor_ne_zero (a b : ZMod 2) :
    a ≠ b ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by
  revert a b; decide

/-- Symmetric difference of two shifted disjoint unions indexed by vertices of the binary
Hamming cube `{0, 1}^k` cancels the base set `E₀` and equals the union over the differing
coordinates. -/
theorem symmDiff_biUnion_pairwiseDisjoint {E : Type*} [DecidableEq E] {k : ℕ}
    (E₀ : Finset E) (C : Fin k → Finset E)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (x y : Hamming (fun _ : Fin k ↦ ZMod 2)) :
    (E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ 0).biUnion C) ∆
      (E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming y i ≠ 0).biUnion C) =
      (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ Hamming.ofHamming y i).biUnion C := by
  set Sx : Finset E := (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ 0).biUnion C
  set Sy : Finset E := (Finset.univ.filter fun i ↦ Hamming.ofHamming y i ≠ 0).biUnion C
  have hcancel : (E₀ ∆ Sx) ∆ (E₀ ∆ Sy) = Sx ∆ Sy := by
    ext e
    simp only [Finset.mem_symmDiff]
    tauto
  rw [hcancel]
  ext e
  simp only [Sx, Sy, Finset.mem_symmDiff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨i, hxi, hei⟩, hnot⟩ | ⟨⟨i, hyi, hei⟩, hnot⟩)
    · refine ⟨i, ?_, hei⟩
      have hy0 : Hamming.ofHamming y i = 0 := by
        by_contra hyne
        exact hnot ⟨i, hyne, hei⟩
      rw [hy0]
      exact hxi
    · refine ⟨i, ?_, hei⟩
      have hx0 : Hamming.ofHamming x i = 0 := by
        by_contra hxne
        exact hnot ⟨i, hxne, hei⟩
      rw [hx0]
      exact hyi.symm
  · rintro ⟨i, hne, hei⟩
    rcases (zmod2_ne_iff_xor_ne_zero (Hamming.ofHamming x i) (Hamming.ofHamming y i)).mp hne with
      ⟨hxi, hy0⟩ | ⟨hyi, hx0⟩
    · refine Or.inl ⟨⟨i, hxi, hei⟩, ?_⟩
      rintro ⟨j, hyj, hej⟩
      have hij : i ≠ j := by
        rintro rfl
        exact hyj hy0
      exact Finset.disjoint_left.mp (hdisj hij) hei hej
    · refine Or.inr ⟨⟨i, hyi, hei⟩, ?_⟩
      rintro ⟨j, hxj, hej⟩
      have hij : i ≠ j := by
        rintro rfl
        exact hxj hx0
      exact Finset.disjoint_left.mp (hdisj hij) hei hej

/-- Bilipschitz bounds for the symmetric-difference distance on subsets of `E` obtained by
toggling pairwise disjoint blocks `C i` of cardinality in `[2, n]`. -/
theorem card_symmDiff_biUnion_bounds {E : Type*} [DecidableEq E] {k n : ℕ}
    (E₀ : Finset E) (C : Fin k → Finset E)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hcard : ∀ i, 2 ≤ (C i).card ∧ (C i).card ≤ n)
    (x y : Hamming (fun _ : Fin k ↦ ZMod 2)) :
    2 * dist x y ≤
        (((E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ 0).biUnion C) ∆
          (E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming y i ≠ 0).biUnion C)).card : ℝ) ∧
      (((E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ 0).biUnion C) ∆
        (E₀ ∆ (Finset.univ.filter fun i ↦ Hamming.ofHamming y i ≠ 0).biUnion C)).card : ℝ) ≤
        (n : ℝ) * dist x y := by
  rw [symmDiff_biUnion_pairwiseDisjoint E₀ C hdisj x y, Hamming.dist_eq_hammingDist]
  set I : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ Hamming.ofHamming x i ≠ Hamming.ofHamming y i
  have hpair : Set.PairwiseDisjoint (I : Set (Fin k)) C := fun i _ j _ hij ↦ hdisj hij
  have hbiUnion : (I.biUnion C).card = ∑ i ∈ I, (C i).card := Finset.card_biUnion hpair
  have hdist : hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) = I.card := rfl
  have hlow_nat : 2 * I.card ≤ (I.biUnion C).card := by
    rw [hbiUnion]
    calc
      2 * I.card = ∑ _i ∈ I, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ I, (C i).card := Finset.sum_le_sum fun i _ ↦ (hcard i).1
  have hhigh_nat : (I.biUnion C).card ≤ n * I.card := by
    rw [hbiUnion]
    calc
      ∑ i ∈ I, (C i).card ≤ ∑ _i ∈ I, n := Finset.sum_le_sum fun i _ ↦ (hcard i).2
      _ = n * I.card := by simp [Nat.mul_comm]
  rw [hdist]
  constructor
  · exact_mod_cast hlow_nat
  · exact_mod_cast hhigh_nat

end HammingCube

end Papers.arxiv_2511_15855
