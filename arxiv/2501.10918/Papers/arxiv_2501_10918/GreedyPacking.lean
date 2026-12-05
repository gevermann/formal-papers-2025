module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Siyue Liu, R. Ravi,
   "A Min–Max Relation on Dicuts and Dijoins in Weighted Chordal Digraphs", arXiv:2501.10918,
   https://arxiv.org/abs/2501.10918, DOI: https://doi.org/10.1002/jgt.70076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10918.WeightTransfer

/-!
# Lifting Dijoin Packings Across Simplicial Vertex Deletion (`Algorithm 2` & `Theorem 5`)

This module formalizes Section 2.3 and Algorithm 2 (`alg:support`) of Cornuéjols, Liu, and Ravi,
*"Packing Dijoins in Weighted Chordal Digraphs"* (`arXiv:2501.10918`):

- Greedy arc rerouting and augmentation operators (`rerouteStep`, `augmentStep`) preserving total
  multiplicity, capacity bounds, dijoin invariants, and the `+1` per saturated transfer support
  bound.
- **Algorithm 2 (`mappingBack`, `alg:support`)**: reconstructs a compact dijoin packing `(𝒥, λ)`
  of total multiplicity `τ` on `(D, w)` from any compact dijoin packing `(𝒥', λ')` of total
  multiplicity `τ` on `(deleteVertex D v, transferWeight D w hacyc hv)` with
  `𝒥.card ≤ 𝒥'.card + (nbhdCard D v - 1)`.
- **Theorem 5 (`exists_isCompactDijoinPacking_of_transferWeight`,
  `exists_isDijoinPacking_of_transferWeight`, `thm:map_back`)**.

## Source correspondence

- `main.tex`:
  - Theorem 5 (`thm:map_back`): `exists_isCompactDijoinPacking_of_transferWeight`,
    `exists_isDijoinPacking_of_transferWeight`.
  - Algorithm 2 (`alg:support`): `mappingBack`, `mappingBack_spec`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_10918

/-! ### 1. Greedy Arc Rerouting and Augmentation Operators -/

section GreedyOperators

variable {V : Type*}

/-- Total multiplicity assigned by `(𝒥, lam)` to sets containing arc `a`. -/
noncomputable def arcUsage (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (a : V × V) : ℕ :=
  ∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) a

lemma arcUsage_def (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (a : V × V) :
    arcUsage 𝒥 lam a = ∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) a := rfl

theorem arcUsage_eq_sum_sup {𝒥 𝒥_sup : Finset (Set (V × V))} {lam : Set (V × V) → ℕ}
    (hsub : 𝒥 ⊆ 𝒥_sup) (hzero : ∀ S ∉ 𝒥, lam S = 0) (a : V × V) :
    arcUsage 𝒥 lam a = ∑ J ∈ 𝒥_sup, Set.indicator J (fun _ ↦ lam J) a := by
  refine Finset.sum_subset hsub fun S _ hS ↦ ?_
  simp [hzero S hS]

private theorem sum_eq_sum_sup {𝒥 𝒥_sup : Finset (Set (V × V))} {lam : Set (V × V) → ℕ}
    (hsub : 𝒥 ⊆ 𝒥_sup) (hzero : ∀ S ∉ 𝒥, lam S = 0) :
    ∑ J ∈ 𝒥, lam J = ∑ J ∈ 𝒥_sup, lam J :=
  Finset.sum_subset hsub fun S _ hS ↦ hzero S hS

/-- Single greedy loop (`Algorithm 2`, lines 3–10) transferring up to `rem` units of multiplicity
from sets `J ∈ L` containing `e_old` to `(J \ {e_old}) ∪ R_new`. -/
noncomputable def rerouteStep (e_old : V × V) (R_new : Set (V × V)) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) × ℕ →
    List (Set (V × V)) →
    Finset (Set (V × V)) × (Set (V × V) → ℕ) × ℕ
  | state, [] => state
  | (𝒥, lam, rem), J :: rest => by
    classical
    exact if rem = 0 ∨ e_old ∉ J ∨ J ∉ 𝒥 then
      rerouteStep e_old R_new (𝒥, lam, rem) rest
    else
      let δ := min (lam J) rem
      let J_new := (J \ {e_old}) ∪ R_new
      let lam₁ : Set (V × V) → ℕ := fun S ↦
        (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
      let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
      rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest

theorem rerouteStep_cons (e_old : V × V) (R_new : Set (V × V))
    (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (rem : ℕ)
    (J : Set (V × V)) (rest : List (Set (V × V))) :
    rerouteStep e_old R_new (𝒥, lam, rem) (J :: rest) = by
      classical
      exact if rem = 0 ∨ e_old ∉ J ∨ J ∉ 𝒥 then
        rerouteStep e_old R_new (𝒥, lam, rem) rest
      else
        let δ := min (lam J) rem
        let J_new := (J \ {e_old}) ∪ R_new
        let lam₁ : Set (V × V) → ℕ := fun S ↦
          (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
        let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
        rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest := rfl

@[simp] theorem rerouteStep_zero (e_old : V × V) (R_new : Set (V × V))
    (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (L : List (Set (V × V))) :
    rerouteStep e_old R_new (𝒥, lam, 0) L = (𝒥, lam, 0) := by
  induction L with
  | nil => rfl
  | cons J rest ih => simp [rerouteStep, ih]

/-- Comprehensive invariant bundle for `rerouteStep` over a duplicate-free list `L` covering all
sets in `𝒥` containing `e_old`. -/
theorem rerouteStep_spec {e_old : V × V} {R_new : Set (V × V)} (hold_not : e_old ∉ R_new)
    {P : Set (V × V) → Prop}
    (hP_step : ∀ S, P S → e_old ∈ S → P ((S \ {e_old}) ∪ R_new)) :
    ∀ (L : List (Set (V × V))) (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (rem : ℕ),
      L.Nodup →
      (∀ S ∉ 𝒥, lam S = 0) →
      (∀ S ∈ 𝒥, 0 < lam S) →
      (∀ S ∈ 𝒥, P S) →
      (∀ S ∈ 𝒥, e_old ∈ S → S ∈ L) →
      let res := rerouteStep e_old R_new (𝒥, lam, rem) L
      (∀ S ∉ res.1, res.2.1 S = 0) ∧
      (∀ S ∈ res.1, 0 < res.2.1 S) ∧
      (∑ S ∈ res.1, res.2.1 S = ∑ S ∈ 𝒥, lam S) ∧
      (∀ S ∈ res.1, P S) ∧
      (∀ S ∈ res.1, S ∈ 𝒥 ∨ ∃ J ∈ 𝒥, e_old ∈ J ∧ S = (J \ {e_old}) ∪ R_new) ∧
      res.2.2 ≤ rem ∧
      (arcUsage res.1 res.2.1 e_old + (rem - res.2.2) = arcUsage 𝒥 lam e_old) ∧
      (res.2.2 = 0 ∨ ∀ S ∈ res.1, e_old ∉ S) ∧
      (∀ a ∈ R_new, arcUsage res.1 res.2.1 a ≤ arcUsage 𝒥 lam a + (rem - res.2.2)) ∧
      (∀ a ∉ R_new, a ≠ e_old → arcUsage res.1 res.2.1 a = arcUsage 𝒥 lam a) ∧
      res.1.card ≤ 𝒥.card + (if rem = 0 then 0 else 1) := by
  classical
  intro L
  induction L with
  | nil =>
    intro 𝒥 lam rem _ hzero hpos hP hcov
    dsimp only [rerouteStep]
    refine ⟨hzero, hpos, rfl, hP, fun S hS ↦ .inl hS, le_rfl, by simp, ?_,
      fun a _ ↦ by simp, fun _ _ _ ↦ rfl, by simp⟩
    exact .inr fun S hS hold ↦ by simpa using hcov S hS hold
  | cons J rest ih =>
    intro 𝒥 lam rem hnodup hzero hpos hP hcov
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [rerouteStep_zero]
      exact ⟨hzero, hpos, rfl, hP, fun S hS ↦ .inl hS, le_rfl, by simp, .inl rfl,
        fun a _ ↦ by simp, fun _ _ _ ↦ rfl, by simp⟩
    · rw [List.nodup_cons] at hnodup
      obtain ⟨hJ_not_rest, hrest_nodup⟩ := hnodup
      dsimp only [rerouteStep]
      by_cases hskip : e_old ∉ J ∨ J ∉ 𝒥
      · rw [ite_eq_left_iff.mpr (by tauto)]
        have hcov' : ∀ S ∈ 𝒥, e_old ∈ S → S ∈ rest := by
          intro S hS hold
          rcases List.mem_cons.mp (hcov S hS hold) with rfl | hmem
          · rcases hskip with h1 | h2
            · exact (h1 hold).elim
            · exact (h2 hS).elim
          · exact hmem
        exact ih 𝒥 lam rem hrest_nodup hzero hpos hP hcov'
      · push Not at hskip
        obtain ⟨hold_J, hJ_mem⟩ := hskip
        let δ := min (lam J) rem
        let J_new := (J \ {e_old}) ∪ R_new
        let lam₁ : Set (V × V) → ℕ := fun S ↦
          (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
        let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
        have hstep_eq :
            (if rem = 0 ∨ e_old ∉ J ∨ J ∉ 𝒥 then rerouteStep e_old R_new (𝒥, lam, rem) rest
             else rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest) =
            rerouteStep e_old R_new (𝒥₁, lam₁, rem - δ) rest :=
          ite_eq_right_iff.mpr (by tauto)
        rw [hstep_eq]
        have hδ_pos : 0 < δ := Nat.lt_min.mpr ⟨hpos J hJ_mem, Nat.pos_of_ne_zero hrem0⟩
        have hhold_not_new : e_old ∉ J_new := fun h ↦
          (Set.mem_union _ _ _).mp h |>.elim (fun h1 ↦ h1.2 rfl) hold_not
        have hJ_ne_new : J ≠ J_new := fun h ↦ hhold_not_new (h ▸ hold_J)
        have h𝒥₁_def : 𝒥₁ = (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ {J_new} := by
          simp [𝒥₁, hδ_pos]
        have hmem₁ : ∀ S ∈ 𝒥₁, S ∈ 𝒥 ∨ S = J_new := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
          rcases hS with hS1 | rfl
          · left
            split_ifs at hS1
            · exact Finset.mem_of_mem_erase hS1
            · exact hS1
          · exact .inr rfl
        have hzero₁ : ∀ S ∉ 𝒥₁, lam₁ S = 0 := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton, not_or] at hS
          obtain ⟨hS1, hSne_new⟩ := hS
          dsimp only [lam₁]
          rw [ite_eq_right_iff.mpr fun h ↦ (hSne_new h).elim, add_zero]
          by_cases hSJ : S = J
          · subst hSJ
            split_ifs at hS1 with h0
            · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
              exact h0
            · exact (hS1 hJ_mem).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
            apply hzero
            intro hS𝒥
            apply hS1
            split_ifs
            · exact Finset.mem_erase.mpr ⟨hSJ, hS𝒥⟩
            · exact hS𝒥
        have hpos₁ : ∀ S ∈ 𝒥₁, 0 < lam₁ S := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
          dsimp only [lam₁]
          rcases hS with hS1 | rfl
          · by_cases hSJ : S = J
            · subst hSJ
              split_ifs at hS1 with h0
              · exact (Finset.notMem_erase _ _ hS1).elim
              · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
                have : 0 < lam S - δ := Nat.pos_of_ne_zero h0
                omega
            · have hS𝒥 : S ∈ 𝒥 := by
                split_ifs at hS1
                · exact Finset.mem_of_mem_erase hS1
                · exact hS1
              have : 0 < lam S := hpos S hS𝒥
              rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
              omega
          · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            omega
        have hP₁ : ∀ S ∈ 𝒥₁, P S := by
          intro S hS
          rcases hmem₁ S hS with hS𝒥 | rfl
          · exact hP S hS𝒥
          · exact hP_step J (hP J hJ_mem) hold_J
        let 𝒥_sup : Finset (Set (V × V)) := insert J_new 𝒥
        have hsub₀ : 𝒥 ⊆ 𝒥_sup := Finset.subset_insert _ _
        have hsub₁ : 𝒥₁ ⊆ 𝒥_sup := by
          intro S hS
          rcases hmem₁ S hS with hS𝒥 | rfl
          · exact Finset.mem_insert_of_mem hS𝒥
          · exact Finset.mem_insert_self _ _
        have hsum₁ : ∑ S ∈ 𝒥₁, lam₁ S = ∑ S ∈ 𝒥, lam S := by
          rw [sum_eq_sum_sup hsub₁ hzero₁, sum_eq_sum_sup hsub₀ hzero]
          have hJ_sup : J ∈ 𝒥_sup := Finset.mem_insert_of_mem hJ_mem
          have hnew_sup : J_new ∈ 𝒥_sup := Finset.mem_insert_self _ _
          have hδ_le : δ ≤ lam J := min_le_left _ _
          calc
            ∑ S ∈ 𝒥_sup, lam₁ S
                = (∑ S ∈ 𝒥_sup, if S = J then lam J - δ else lam S) +
                  (∑ S ∈ 𝒥_sup, if S = J_new then δ else 0) := Finset.sum_add_distrib
            _ = ((∑ S ∈ 𝒥_sup.erase J, lam S) + (lam J - δ)) + δ := by
                congr 1
                · rw [← Finset.add_sum_erase _ _ hJ_sup, add_comm]
                  simp only [↓reduceIte]
                  congr 1
                  refine Finset.sum_congr rfl fun S hS ↦ ?_
                  exact ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hS) h).elim
                · rw [← Finset.add_sum_erase _ _ hnew_sup]
                  simp only [↓reduceIte]
                  have h0 : ∑ S ∈ 𝒥_sup.erase J_new, (if S = J_new then δ else 0) = 0 :=
                    Finset.sum_eq_zero fun S hS ↦
                      ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hS) h).elim
                  rw [h0, add_zero]
            _ = (∑ S ∈ 𝒥_sup.erase J, lam S) + lam J := by omega
            _ = ∑ S ∈ 𝒥_sup, lam S := by rw [← Finset.add_sum_erase _ _ hJ_sup, add_comm]
        have husage₁ : ∀ a : V × V,
            arcUsage 𝒥₁ lam₁ a + (if a ∈ J then δ else 0) =
              arcUsage 𝒥 lam a + (if a ∈ J_new then δ else 0) := by
          intro a
          rw [arcUsage_eq_sum_sup hsub₁ hzero₁, arcUsage_eq_sum_sup hsub₀ hzero]
          have hJ_sup : J ∈ 𝒥_sup := Finset.mem_insert_of_mem hJ_mem
          have hnew_sup : J_new ∈ 𝒥_sup := Finset.mem_insert_self _ _
          have hδ_le : δ ≤ lam J := min_le_left _ _
          have hsplit_lam₁ : (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ lam₁ S) a) =
              (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a) +
              (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases haS : a ∈ S <;> simp [haS, lam₁]
          have hterm1 : (∑ S ∈ 𝒥_sup,
                Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a) +
                (if a ∈ J then δ else 0) =
              ∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ lam S) a := by
            rw [← Finset.add_sum_erase _ _ hJ_sup, ← Finset.add_sum_erase _ _ hJ_sup]
            have herase : ∑ S ∈ 𝒥_sup.erase J,
                  Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a =
                ∑ S ∈ 𝒥_sup.erase J, Set.indicator S (fun _ ↦ lam S) a := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              have hne := Finset.ne_of_mem_erase hS
              simp [hne]
            rw [herase]
            simp only [↓reduceIte, Set.indicator_apply]
            split_ifs <;> omega
          have hterm2 : (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a) =
              if a ∈ J_new then δ else 0 := by
            rw [← Finset.add_sum_erase _ _ hnew_sup]
            have herase : ∑ S ∈ 𝒥_sup.erase J_new,
                  Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a = 0 :=
              Finset.sum_eq_zero fun S hS ↦ by
                have hne := Finset.ne_of_mem_erase hS
                simp [hne]
            rw [herase, add_zero]
            simp [Set.indicator_apply]
          rw [hsplit_lam₁, hterm2]
          omega
        have husage_old : arcUsage 𝒥₁ lam₁ e_old + δ = arcUsage 𝒥 lam e_old := by
          have h := husage₁ e_old
          rw [ite_eq_left_iff.mpr fun h' ↦ (h' hold_J).elim,
            ite_eq_right_iff.mpr fun h' ↦ (hhold_not_new h').elim, add_zero] at h
          exact h
        have husage_new : ∀ a ∈ R_new, arcUsage 𝒥₁ lam₁ a ≤ arcUsage 𝒥 lam a + δ := by
          intro a ha
          have h := husage₁ a
          rw [ite_eq_left_iff.mpr fun h' ↦ (h' (Set.mem_union_right _ ha)).elim] at h
          omega
        have husage_other : ∀ a ∉ R_new, a ≠ e_old → arcUsage 𝒥₁ lam₁ a = arcUsage 𝒥 lam a := by
          intro a haR hae
          have h := husage₁ a
          have hiff : a ∈ J_new ↔ a ∈ J := by
            simp only [J_new, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun h' ↦ h'.elim (fun h1 ↦ h1.1) (fun h1 ↦ (haR h1).elim),
              fun h' ↦ .inl ⟨h', hae⟩⟩
          by_cases haJ : a ∈ J
          · rw [ite_eq_left_iff.mpr fun h' ↦ (h' haJ).elim,
              ite_eq_left_iff.mpr fun h' ↦ (h' (hiff.mpr haJ)).elim] at h
            omega
          · rw [ite_eq_right_iff.mpr fun h' ↦ (haJ h').elim,
              ite_eq_right_iff.mpr fun h' ↦ (haJ (hiff.mp h')).elim] at h
            omega
        have hcard_one : 𝒥₁.card ≤ 𝒥.card + 1 := by
          rw [h𝒥₁_def]
          calc
            ((if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ {J_new}).card
                ≤ (if lam J - δ = 0 then 𝒥.erase J else 𝒥).card + ({J_new} : Finset _).card :=
                  Finset.card_union_le _ _
            _ ≤ 𝒥.card + 1 := by
                rw [Finset.card_singleton]
                split_ifs
                · exact Nat.add_le_add_right (Finset.card_erase_le) 1
                · exact le_rfl
        have hcard_zero_of_le : lam J ≤ rem → 𝒥₁.card ≤ 𝒥.card := by
          intro hle
          have hδ_eq : δ = lam J := min_eq_left hle
          have hsub0 : lam J - δ = 0 := by omega
          rw [h𝒥₁_def, ite_eq_left_iff.mpr fun h ↦ (h hsub0).elim]
          have hpos_card : 1 ≤ 𝒥.card := Finset.card_pos.mpr ⟨J, hJ_mem⟩
          calc
            (𝒥.erase J ∪ {J_new}).card ≤ (𝒥.erase J).card + 1 := by
              simpa using Finset.card_union_le (𝒥.erase J) {J_new}
            _ = (𝒥.card - 1) + 1 := by rw [Finset.card_erase_of_mem hJ_mem]
            _ = 𝒥.card := by omega
        by_cases hrem_le : rem ≤ lam J
        · have hδ_eq : δ = rem := min_eq_right hrem_le
          have hrem_zero : rem - δ = 0 := by omega
          rw [hrem_zero, rerouteStep_zero]
          dsimp only
          refine ⟨hzero₁, hpos₁, hsum₁, hP₁, ?_, by omega, by omega, .inl rfl,
            fun a ha ↦ by have := husage_new a ha; omega, husage_other, ?_⟩
          · intro S hS
            rcases hmem₁ S hS with hS𝒥 | rfl
            · exact .inl hS𝒥
            · exact .inr ⟨J, hJ_mem, hold_J, rfl⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ (hrem0 h).elim]
            exact hcard_one
        · have hlam_lt : lam J < rem := Nat.lt_of_not_ge hrem_le
          have hcard_step : 𝒥₁.card ≤ 𝒥.card := hcard_zero_of_le (le_of_lt hlam_lt)
          have hcov₁ : ∀ S ∈ 𝒥₁, e_old ∈ S → S ∈ rest := by
            intro S hS hold
            rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
            rcases hS with hS1 | rfl
            · have hδ_eq : δ = lam J := min_eq_left (le_of_lt hlam_lt)
              have hsub0 : lam J - δ = 0 := by omega
              rw [ite_eq_left_iff.mpr fun h ↦ (h hsub0).elim, Finset.mem_erase] at hS1
              rcases List.mem_cons.mp (hcov S hS1.2 hold) with rfl | hmem
              · exact (hS1.1 rfl).elim
              · exact hmem
            · exact (hhold_not_new hold).elim
          obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9, ih10, ih11⟩ :=
            ih 𝒥₁ lam₁ (rem - δ) hrest_nodup hzero₁ hpos₁ hP₁ hcov₁
          have hδ_le_rem : δ ≤ rem := min_le_right _ _
          refine ⟨ih1, ih2, ih3.trans hsum₁, ih4, ?_, by omega, by omega, ih8,
            fun a ha ↦ by have := ih9 a ha; have := husage_new a ha; omega,
            fun a haR hae ↦ (ih10 a haR hae).trans (husage_other a haR hae), ?_⟩
          · intro S hS
            rcases ih5 S hS with hS₁ | ⟨K, hK₁, holdK, rfl⟩
            · rcases hmem₁ S hS₁ with hS𝒥 | rfl
              · exact .inl hS𝒥
              · exact .inr ⟨J, hJ_mem, hold_J, rfl⟩
            · rcases hmem₁ K hK₁ with hK | rfl
              · exact .inr ⟨K, hK, holdK, rfl⟩
              · exact (hhold_not_new holdK).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hrem0 h).elim]
            split_ifs at ih11 <;> omega

/-- Greedy augmentation loop (`Algorithm 2`, lines 12–17) adding arc `e_add` to sets `J ∈ L`
with `Disjoint J incV` up to `rem` units of multiplicity. -/
noncomputable def augmentStep (e_add : V × V) (incV : Set (V × V)) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) × ℕ →
    List (Set (V × V)) →
    Finset (Set (V × V)) × (Set (V × V) → ℕ) × ℕ
  | state, [] => state
  | (𝒥, lam, rem), J :: rest => by
    classical
    exact if rem = 0 ∨ ¬ Disjoint J incV ∨ J ∉ 𝒥 then
      augmentStep e_add incV (𝒥, lam, rem) rest
    else
      let δ := min (lam J) rem
      let J_new := insert e_add J
      let lam₁ : Set (V × V) → ℕ := fun S ↦
        (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
      let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
      augmentStep e_add incV (𝒥₁, lam₁, rem - δ) rest

@[simp] theorem augmentStep_zero (e_add : V × V) (incV : Set (V × V))
    (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (L : List (Set (V × V))) :
    augmentStep e_add incV (𝒥, lam, 0) L = (𝒥, lam, 0) := by
  induction L with
  | nil => rfl
  | cons J rest ih => simp [augmentStep, ih]

/-- Comprehensive invariant bundle for `augmentStep` over a duplicate-free list `L` covering all
sets in `𝒥` disjoint from `incV`. -/
theorem augmentStep_spec {e_add : V × V} {incV : Set (V × V)} (he_inc : e_add ∈ incV)
    {P : Set (V × V) → Prop} (hP_step : ∀ S, P S → P (insert e_add S)) :
    ∀ (L : List (Set (V × V))) (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) (rem : ℕ),
      L.Nodup →
      (∀ S ∉ 𝒥, lam S = 0) →
      (∀ S ∈ 𝒥, 0 < lam S) →
      (∀ S ∈ 𝒥, P S) →
      (∀ S ∈ 𝒥, Disjoint S incV → S ∈ L) →
      let res := augmentStep e_add incV (𝒥, lam, rem) L
      (∀ S ∉ res.1, res.2.1 S = 0) ∧
      (∀ S ∈ res.1, 0 < res.2.1 S) ∧
      (∑ S ∈ res.1, res.2.1 S = ∑ S ∈ 𝒥, lam S) ∧
      (∀ S ∈ res.1, P S) ∧
      (∀ S ∈ res.1, S ∈ 𝒥 ∨ ∃ J ∈ 𝒥, Disjoint J incV ∧ S = insert e_add J) ∧
      res.2.2 ≤ rem ∧
      (arcUsage res.1 res.2.1 e_add = arcUsage 𝒥 lam e_add + (rem - res.2.2)) ∧
      (res.2.2 = 0 ∨ ∀ S ∈ res.1, ¬ Disjoint S incV) ∧
      (∀ a ≠ e_add, arcUsage res.1 res.2.1 a = arcUsage 𝒥 lam a) ∧
      res.1.card ≤ 𝒥.card + (if rem = 0 then 0 else 1) := by
  classical
  intro L
  induction L with
  | nil =>
    intro 𝒥 lam rem _ hzero hpos hP hcov
    dsimp only [augmentStep]
    refine ⟨hzero, hpos, rfl, hP, fun S hS ↦ .inl hS, le_rfl, by rw [Nat.sub_self, add_zero], ?_,
      fun _ _ ↦ rfl, by simp⟩
    exact .inr fun S hS hdisj ↦ by simpa using hcov S hS hdisj
  | cons J rest ih =>
    intro 𝒥 lam rem hnodup hzero hpos hP hcov
    by_cases hrem0 : rem = 0
    · subst hrem0
      rw [augmentStep_zero]
      exact ⟨hzero, hpos, rfl, hP, fun S hS ↦ .inl hS, le_rfl, by rw [Nat.sub_self, add_zero],
        .inl rfl, fun _ _ ↦ rfl, by simp⟩
    · rw [List.nodup_cons] at hnodup
      obtain ⟨hJ_not_rest, hrest_nodup⟩ := hnodup
      dsimp only [augmentStep]
      by_cases hskip : ¬ Disjoint J incV ∨ J ∉ 𝒥
      · rw [ite_eq_left_iff.mpr (by tauto)]
        have hcov' : ∀ S ∈ 𝒥, Disjoint S incV → S ∈ rest := by
          intro S hS hdisj
          rcases List.mem_cons.mp (hcov S hS hdisj) with rfl | hmem
          · rcases hskip with h1 | h2
            · exact (h1 hdisj).elim
            · exact (h2 hS).elim
          · exact hmem
        exact ih 𝒥 lam rem hrest_nodup hzero hpos hP hcov'
      · push Not at hskip
        obtain ⟨hdisj_J, hJ_mem⟩ := hskip
        let δ := min (lam J) rem
        let J_new := insert e_add J
        let lam₁ : Set (V × V) → ℕ := fun S ↦
          (if S = J then lam J - δ else lam S) + (if S = J_new then δ else 0)
        let 𝒥₁ := (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ (if 0 < δ then {J_new} else ∅)
        have hstep_eq :
            (if rem = 0 ∨ ¬ Disjoint J incV ∨ J ∉ 𝒥 then augmentStep e_add incV (𝒥, lam, rem) rest
             else augmentStep e_add incV (𝒥₁, lam₁, rem - δ) rest) =
            augmentStep e_add incV (𝒥₁, lam₁, rem - δ) rest :=
          ite_eq_right_iff.mpr (by tauto)
        rw [hstep_eq]
        have hδ_pos : 0 < δ := Nat.lt_min.mpr ⟨hpos J hJ_mem, Nat.pos_of_ne_zero hrem0⟩
        have he_not_J : e_add ∉ J := fun he ↦ Set.disjoint_left.mp hdisj_J he he_inc
        have hJ_ne_new : J ≠ J_new := fun h ↦ he_not_J (h ▸ Set.mem_insert _ _)
        have hnot_disj_new : ¬ Disjoint J_new incV := fun hd ↦
          Set.disjoint_left.mp hd (Set.mem_insert _ _) he_inc
        have h𝒥₁_def : 𝒥₁ = (if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ {J_new} := by
          simp [𝒥₁, hδ_pos]
        have hmem₁ : ∀ S ∈ 𝒥₁, S ∈ 𝒥 ∨ S = J_new := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
          rcases hS with hS1 | rfl
          · left
            split_ifs at hS1
            · exact Finset.mem_of_mem_erase hS1
            · exact hS1
          · exact .inr rfl
        have hzero₁ : ∀ S ∉ 𝒥₁, lam₁ S = 0 := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton, not_or] at hS
          obtain ⟨hS1, hSne_new⟩ := hS
          dsimp only [lam₁]
          rw [ite_eq_right_iff.mpr fun h ↦ (hSne_new h).elim, add_zero]
          by_cases hSJ : S = J
          · subst hSJ
            split_ifs at hS1 with h0
            · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
              exact h0
            · exact (hS1 hJ_mem).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
            apply hzero
            intro hS𝒥
            apply hS1
            split_ifs
            · exact Finset.mem_erase.mpr ⟨hSJ, hS𝒥⟩
            · exact hS𝒥
        have hpos₁ : ∀ S ∈ 𝒥₁, 0 < lam₁ S := by
          intro S hS
          rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
          dsimp only [lam₁]
          rcases hS with hS1 | rfl
          · by_cases hSJ : S = J
            · subst hSJ
              split_ifs at hS1 with h0
              · exact (Finset.notMem_erase _ _ hS1).elim
              · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
                have : 0 < lam S - δ := Nat.pos_of_ne_zero h0
                omega
            · have hS𝒥 : S ∈ 𝒥 := by
                split_ifs at hS1
                · exact Finset.mem_of_mem_erase hS1
                · exact hS1
              have : 0 < lam S := hpos S hS𝒥
              rw [ite_eq_right_iff.mpr fun h ↦ (hSJ h).elim]
              omega
          · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            omega
        have hP₁ : ∀ S ∈ 𝒥₁, P S := by
          intro S hS
          rcases hmem₁ S hS with hS𝒥 | rfl
          · exact hP S hS𝒥
          · exact hP_step J (hP J hJ_mem)
        let 𝒥_sup : Finset (Set (V × V)) := insert J_new 𝒥
        have hsub₀ : 𝒥 ⊆ 𝒥_sup := Finset.subset_insert _ _
        have hsub₁ : 𝒥₁ ⊆ 𝒥_sup := by
          intro S hS
          rcases hmem₁ S hS with hS𝒥 | rfl
          · exact Finset.mem_insert_of_mem hS𝒥
          · exact Finset.mem_insert_self _ _
        have hsum₁ : ∑ S ∈ 𝒥₁, lam₁ S = ∑ S ∈ 𝒥, lam S := by
          rw [sum_eq_sum_sup hsub₁ hzero₁, sum_eq_sum_sup hsub₀ hzero]
          have hJ_sup : J ∈ 𝒥_sup := Finset.mem_insert_of_mem hJ_mem
          have hnew_sup : J_new ∈ 𝒥_sup := Finset.mem_insert_self _ _
          have hδ_le : δ ≤ lam J := min_le_left _ _
          calc
            ∑ S ∈ 𝒥_sup, lam₁ S
                = (∑ S ∈ 𝒥_sup, if S = J then lam J - δ else lam S) +
                  (∑ S ∈ 𝒥_sup, if S = J_new then δ else 0) := Finset.sum_add_distrib
            _ = ((∑ S ∈ 𝒥_sup.erase J, lam S) + (lam J - δ)) + δ := by
                congr 1
                · rw [← Finset.add_sum_erase _ _ hJ_sup, add_comm]
                  simp only [↓reduceIte]
                  congr 1
                  refine Finset.sum_congr rfl fun S hS ↦ ?_
                  exact ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hS) h).elim
                · rw [← Finset.add_sum_erase _ _ hnew_sup]
                  simp only [↓reduceIte]
                  have h0 : ∑ S ∈ 𝒥_sup.erase J_new, (if S = J_new then δ else 0) = 0 :=
                    Finset.sum_eq_zero fun S hS ↦
                      ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hS) h).elim
                  rw [h0, add_zero]
            _ = (∑ S ∈ 𝒥_sup.erase J, lam S) + lam J := by omega
            _ = ∑ S ∈ 𝒥_sup, lam S := by rw [← Finset.add_sum_erase _ _ hJ_sup, add_comm]
        have husage₁ : ∀ a : V × V,
            arcUsage 𝒥₁ lam₁ a + (if a ∈ J then δ else 0) =
              arcUsage 𝒥 lam a + (if a ∈ J_new then δ else 0) := by
          intro a
          rw [arcUsage_eq_sum_sup hsub₁ hzero₁, arcUsage_eq_sum_sup hsub₀ hzero]
          have hJ_sup : J ∈ 𝒥_sup := Finset.mem_insert_of_mem hJ_mem
          have hnew_sup : J_new ∈ 𝒥_sup := Finset.mem_insert_self _ _
          have hδ_le : δ ≤ lam J := min_le_left _ _
          have hsplit_lam₁ : (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ lam₁ S) a) =
              (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a) +
              (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases haS : a ∈ S <;> simp [haS, lam₁]
          have hterm1 : (∑ S ∈ 𝒥_sup,
                Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a) +
                (if a ∈ J then δ else 0) =
              ∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ lam S) a := by
            rw [← Finset.add_sum_erase _ _ hJ_sup, ← Finset.add_sum_erase _ _ hJ_sup]
            have herase : ∑ S ∈ 𝒥_sup.erase J,
                  Set.indicator S (fun _ ↦ if S = J then lam J - δ else lam S) a =
                ∑ S ∈ 𝒥_sup.erase J, Set.indicator S (fun _ ↦ lam S) a := by
              refine Finset.sum_congr rfl fun S hS ↦ ?_
              have hne := Finset.ne_of_mem_erase hS
              simp [hne]
            rw [herase]
            simp only [↓reduceIte, Set.indicator_apply]
            split_ifs <;> omega
          have hterm2 : (∑ S ∈ 𝒥_sup, Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a) =
              if a ∈ J_new then δ else 0 := by
            rw [← Finset.add_sum_erase _ _ hnew_sup]
            have herase : ∑ S ∈ 𝒥_sup.erase J_new,
                  Set.indicator S (fun _ ↦ if S = J_new then δ else 0) a = 0 :=
              Finset.sum_eq_zero fun S hS ↦ by
                have hne := Finset.ne_of_mem_erase hS
                simp [hne]
            rw [herase, add_zero]
            simp [Set.indicator_apply]
          rw [hsplit_lam₁, hterm2]
          omega
        have husage_add : arcUsage 𝒥₁ lam₁ e_add = arcUsage 𝒥 lam e_add + δ := by
          have h := husage₁ e_add
          rw [ite_eq_right_iff.mpr fun h' ↦ (he_not_J h').elim,
            ite_eq_left_iff.mpr fun h' ↦ (h' (Set.mem_insert _ _)).elim, add_zero] at h
          exact h
        have husage_other : ∀ a ≠ e_add, arcUsage 𝒥₁ lam₁ a = arcUsage 𝒥 lam a := by
          intro a hae
          have h := husage₁ a
          have hiff : a ∈ J_new ↔ a ∈ J := Set.mem_insert_iff.trans (or_iff_right hae)
          by_cases haJ : a ∈ J
          · rw [ite_eq_left_iff.mpr fun h' ↦ (h' haJ).elim,
              ite_eq_left_iff.mpr fun h' ↦ (h' (hiff.mpr haJ)).elim] at h
            omega
          · rw [ite_eq_right_iff.mpr fun h' ↦ (haJ h').elim,
              ite_eq_right_iff.mpr fun h' ↦ (haJ (hiff.mp h')).elim] at h
            omega
        have hcard_one : 𝒥₁.card ≤ 𝒥.card + 1 := by
          rw [h𝒥₁_def]
          calc
            ((if lam J - δ = 0 then 𝒥.erase J else 𝒥) ∪ {J_new}).card
                ≤ (if lam J - δ = 0 then 𝒥.erase J else 𝒥).card + ({J_new} : Finset _).card :=
                  Finset.card_union_le _ _
            _ ≤ 𝒥.card + 1 := by
                rw [Finset.card_singleton]
                split_ifs
                · exact Nat.add_le_add_right (Finset.card_erase_le) 1
                · exact le_rfl
        have hcard_zero_of_le : lam J ≤ rem → 𝒥₁.card ≤ 𝒥.card := by
          intro hle
          have hδ_eq : δ = lam J := min_eq_left hle
          have hsub0 : lam J - δ = 0 := by omega
          rw [h𝒥₁_def, ite_eq_left_iff.mpr fun h ↦ (h hsub0).elim]
          have hpos_card : 1 ≤ 𝒥.card := Finset.card_pos.mpr ⟨J, hJ_mem⟩
          calc
            (𝒥.erase J ∪ {J_new}).card ≤ (𝒥.erase J).card + 1 := by
              simpa using Finset.card_union_le (𝒥.erase J) {J_new}
            _ = (𝒥.card - 1) + 1 := by rw [Finset.card_erase_of_mem hJ_mem]
            _ = 𝒥.card := by omega
        by_cases hrem_le : rem ≤ lam J
        · have hδ_eq : δ = rem := min_eq_right hrem_le
          have hrem_zero : rem - δ = 0 := by omega
          rw [hrem_zero, augmentStep_zero]
          dsimp only
          refine ⟨hzero₁, hpos₁, hsum₁, hP₁, ?_, by omega, by omega, .inl rfl,
            husage_other, ?_⟩
          · intro S hS
            rcases hmem₁ S hS with hS𝒥 | rfl
            · exact .inl hS𝒥
            · exact .inr ⟨J, hJ_mem, hdisj_J, rfl⟩
          · rw [ite_eq_right_iff.mpr fun h ↦ (hrem0 h).elim]
            exact hcard_one
        · have hlam_lt : lam J < rem := Nat.lt_of_not_ge hrem_le
          have hcard_step : 𝒥₁.card ≤ 𝒥.card := hcard_zero_of_le (le_of_lt hlam_lt)
          have hcov₁ : ∀ S ∈ 𝒥₁, Disjoint S incV → S ∈ rest := by
            intro S hS hdisj
            rw [h𝒥₁_def, Finset.mem_union, Finset.mem_singleton] at hS
            rcases hS with hS1 | rfl
            · have hδ_eq : δ = lam J := min_eq_left (le_of_lt hlam_lt)
              have hsub0 : lam J - δ = 0 := by omega
              rw [ite_eq_left_iff.mpr fun h ↦ (h hsub0).elim, Finset.mem_erase] at hS1
              rcases List.mem_cons.mp (hcov S hS1.2 hdisj) with rfl | hmem
              · exact (hS1.1 rfl).elim
              · exact hmem
            · exact (hnot_disj_new hdisj).elim
          obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8, ih9, ih10⟩ :=
            ih 𝒥₁ lam₁ (rem - δ) hrest_nodup hzero₁ hpos₁ hP₁ hcov₁
          have hδ_le_rem : δ ≤ rem := min_le_right _ _
          refine ⟨ih1, ih2, ih3.trans hsum₁, ih4, ?_, by omega, by omega, ih8,
            fun a hae ↦ (ih9 a hae).trans (husage_other a hae), ?_⟩
          · intro S hS
            rcases ih5 S hS with hS₁ | ⟨K, hK₁, hdisjK, rfl⟩
            · rcases hmem₁ S hS₁ with hS𝒥 | rfl
              · exact .inl hS𝒥
              · exact .inr ⟨J, hJ_mem, hdisj_J, rfl⟩
            · rcases hmem₁ K hK₁ with hK | rfl
              · exact .inr ⟨K, hK, hdisjK, rfl⟩
              · exact (hnot_disj_new hdisjK).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hrem0 h).elim]
            split_ifs at ih10 <;> omega

end GreedyOperators

/-! ### 2. Lifted Packings, Dicut-Bridge Invariants, and `mappingBack` -/

section MappingBackHelpers

variable {V : Type*}

/-- Arcs incident to `v`. -/
def incArcs (v : V) : Set (V × V) := {e | e.1 = v ∨ e.2 = v}

lemma incArcs_def (v : V) : incArcs v = {e | e.1 = v ∨ e.2 = v} := rfl

theorem liftArc_injective (v : V) : Function.Injective (liftArc v) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  cases Prod.mk.inj h with
  | intro ha hb => exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

theorem liftArcSet_injective (v : V) : Function.Injective (liftArcSet v) :=
  Set.image_injective.mpr (liftArc_injective v)

theorem disjoint_liftArcSet_incArcs (v : V)
    (J' : Set (DeletedVertex V v × DeletedVertex V v)) :
    Disjoint (liftArcSet v J') (incArcs v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e', _, rfl⟩ (h1 | h2)
  · exact e'.1.2 h1
  · exact e'.2.2 h2

/-- Lift a compact dijoin packing `(𝒥', lam')` on `deleteVertex D v` into `(V × V)` with positive
multiplicities pruned. -/
noncomputable def liftPacking (v : V)
    (𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v)))
    (lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) := by
  classical
  let 𝒥pos := 𝒥'.filter fun J' ↦ 0 < lam' J'
  exact (𝒥pos.image (liftArcSet v),
    fun J ↦ ∑ J' ∈ 𝒥pos with liftArcSet v J' = J, lam' J')

theorem liftPacking_spec {D : Digraph V} {v : V} {w' : DeletedVertex V v × DeletedVertex V v → ℕ}
    {τ : ℕ} {𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v))}
    {lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ}
    (hpack' : (deleteVertex D v).IsCompactDijoinPacking w' τ 𝒥' lam') :
    let res := liftPacking v 𝒥' lam'
    (∀ J ∉ res.1, res.2 J = 0) ∧
    (∀ J ∈ res.1, 0 < res.2 J) ∧
    (∑ J ∈ res.1, res.2 J = τ) ∧
    (∀ J ∈ res.1, ∃ J' ∈ 𝒥', (deleteVertex D v).IsDijoin J' ∧ J = liftArcSet v J') ∧
    (∀ e' : DeletedVertex V v × DeletedVertex V v,
      arcUsage res.1 res.2 (liftArc v e') ≤ w' e') ∧
    (∀ e ∈ incArcs v, arcUsage res.1 res.2 e = 0) ∧
    res.1.card ≤ 𝒥'.card := by
  classical
  dsimp only [liftPacking]
  set 𝒥pos := 𝒥'.filter fun J' ↦ 0 < lam' J'
  have hval : ∀ J' ∈ 𝒥pos,
      (∑ K' ∈ 𝒥pos with liftArcSet v K' = liftArcSet v J', lam' K') = lam' J' := by
    intro J' hJ'
    rw [Finset.sum_eq_single J']
    · intro K' hK' hne
      have heq : liftArcSet v K' = liftArcSet v J' := (Finset.mem_filter.mp hK').2
      exact False.elim (hne (liftArcSet_injective v heq))
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨hJ', rfl⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    refine Finset.sum_eq_zero fun J' hJ' ↦ ?_
    obtain ⟨hJ'_pos, heq⟩ := Finset.mem_filter.mp hJ'
    exact False.elim (hJ (Finset.mem_image.mpr ⟨J', hJ'_pos, heq⟩))
  · intro J hJ
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hJ
    rw [hval J' hJ']
    exact (Finset.mem_filter.mp hJ').2
  · rw [Finset.sum_image (fun J₁ _ J₂ _ h ↦ liftArcSet_injective v h)]
    have hsum1 : ∑ J' ∈ 𝒥pos,
        (∑ K' ∈ 𝒥pos with liftArcSet v K' = liftArcSet v J', lam' K') =
        ∑ J' ∈ 𝒥pos, lam' J' :=
      Finset.sum_congr rfl fun J' hJ' ↦ hval J' hJ'
    have hpos_eq : 𝒥pos = 𝒥'.filter (fun J' ↦ lam' J' ≠ 0) := by
      ext J'
      simp only [𝒥pos, Finset.mem_filter, Nat.pos_iff_ne_zero]
    rw [hsum1, hpos_eq, Finset.sum_filter_of_ne (fun _ _ h ↦ h)]
    exact hpack'.2.1
  · intro J hJ
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hJ
    have hJ'mem : J' ∈ 𝒥' := (Finset.mem_filter.mp hJ').1
    exact ⟨J', hJ'mem, hpack'.1 J' hJ'mem, rfl⟩
  · intro e'
    unfold arcUsage
    rw [Finset.sum_image (fun J₁ _ J₂ _ h ↦ liftArcSet_injective v h)]
    have hsum1 : ∑ J' ∈ 𝒥pos,
        Set.indicator (liftArcSet v J')
          (fun _ ↦ ∑ K' ∈ 𝒥pos with liftArcSet v K' = liftArcSet v J', lam' K')
          (liftArc v e') =
        ∑ J' ∈ 𝒥pos, Set.indicator J' (fun _ ↦ lam' J') e' := by
      refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
      rw [hval J' hJ']
      have hiff : liftArc v e' ∈ liftArcSet v J' ↔ e' ∈ J' :=
        ⟨fun ⟨a', ha', heq⟩ ↦ liftArc_injective v heq ▸ ha', fun h ↦ ⟨e', h, rfl⟩⟩
      simp [Set.indicator_apply, hiff]
    rw [hsum1]
    by_cases he'_arc : e' ∈ (deleteVertex D v).arcSet
    · calc
        ∑ J' ∈ 𝒥pos, Set.indicator J' (fun _ ↦ lam' J') e'
            ≤ ∑ J' ∈ 𝒥', Set.indicator J' (fun _ ↦ lam' J') e' :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ w' e' := hpack'.2.2 e' he'_arc
    · have h0 : ∑ J' ∈ 𝒥pos, Set.indicator J' (fun _ ↦ lam' J') e' = 0 := by
        refine Finset.sum_eq_zero fun J' hJ' ↦ ?_
        have hJ'mem : J' ∈ 𝒥' := (Finset.mem_filter.mp hJ').1
        have hnot : e' ∉ J' := fun h ↦ he'_arc (hpack'.1 J' hJ'mem |>.1 h)
        simp [hnot]
      omega
  · intro e he
    unfold arcUsage
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    obtain ⟨J', _, rfl⟩ := Finset.mem_image.mp hJ
    have hnot : e ∉ liftArcSet v J' := fun h ↦
      Set.disjoint_left.mp (disjoint_liftArcSet_incArcs v J') h he
    simp [hnot]
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Canonical vertex subset of `V` lifted from `U' ⊆ V \ {v}` by adjoining `v` iff `U'` contains
an out-neighbor of `v` in `nbhdOrder`. -/
noncomputable def liftedCutSet [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (U' : Set (DeletedVertex V v)) : Set V := by
  classical
  exact if ∃ i : Fin (nbhdCard D v),
      splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U' then
    insert v (Subtype.val '' U')
  else
    Subtype.val '' U'

/-- Invariant satisfied by candidate sets `S ⊆ D.arcSet` throughout Case 1 of `mappingBack`. -/
def ValidCase1Set [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (S : Set (V × V)) : Prop :=
  S ⊆ D.arcSet ∧
  (∀ i : Fin (nbhdCard D v), i.1 < splitIndex D hacyc hv →
    ((nbhdOrder D hacyc hv i).1, v) ∈ S →
    ∃ j : Fin (nbhdCard D v), splitIndex D hacyc hv ≤ j.1 ∧
      (v, (nbhdOrder D hacyc hv j).1) ∈ S) ∧
  ∀ U' : Set (DeletedVertex V v), (deleteVertex D v).IsDicutOf U' →
    (S ∩ D.outArcSet (liftedCutSet D hacyc hv U')).Nonempty

theorem validCase1Set_of_lift [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {J' : Set (DeletedVertex V v × DeletedVertex V v)} (hJ' : (deleteVertex D v).IsDijoin J') :
    ValidCase1Set D hacyc hv (liftArcSet v J') := by
  classical
  refine ⟨liftArcSet_subset_arcSet hJ'.1, ?_, fun U' hU' ↦ ?_⟩
  · intro i _ hmem
    exact False.elim (Set.disjoint_left.mp (disjoint_liftArcSet_incArcs v J') hmem (.inr rfl))
  · obtain ⟨e', he'J', he'Out⟩ := hJ'.2 hU'
    have hlift := ((isDicutOf_deleteVertex_lift hacyc hv hU').2 e').mp he'Out
    dsimp only [liftedCutSet]
    split_ifs at hlift ⊢ <;> exact ⟨liftArc v e', ⟨e', he'J', rfl⟩, hlift⟩

theorem validCase1Set_reroute_pair [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {i j : Fin (nbhdCard D v)} (his : i.1 < splitIndex D hacyc hv)
    (hsj : splitIndex D hacyc hv ≤ j.1) {S : Set (V × V)}
    (hS : ValidCase1Set D hacyc hv S) :
    ValidCase1Set D hacyc hv
      ((S \ {((nbhdOrder D hacyc hv i).1, (nbhdOrder D hacyc hv j).1)}) ∪
        {((nbhdOrder D hacyc hv i).1, v), (v, (nbhdOrder D hacyc hv j).1)}) := by
  classical
  have hiv : D.Adj (nbhdOrder D hacyc hv i).1 v := (lt_splitIndex_iff hacyc hv i).mp his
  have hvj : D.Adj v (nbhdOrder D hacyc hv j).1 := (splitIndex_le_iff hacyc hv j).mp hsj
  refine ⟨?_, ?_, fun U' hU' ↦ ?_⟩
  · rintro e (⟨heS, _⟩ | heR)
    · exact hS.1 heS
    · rcases Set.mem_insert_iff.mp heR with rfl | heR'
      · exact hiv
      · rw [Set.mem_singleton_iff] at heR'
        exact heR' ▸ hvj
  · intro i' hi's hmem
    rcases Set.mem_union _ _ _ |>.mp hmem with ⟨hmemS, _⟩ | hmemR
    · obtain ⟨j', hsj', hj'S⟩ := hS.2.1 i' hi's hmemS
      exact ⟨j', hsj', .inl ⟨hj'S, fun heq ↦ (nbhdOrder D hacyc hv i).2 (Prod.mk.inj heq).1.symm⟩⟩
    · refine ⟨j, hsj, .inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · obtain ⟨e, heS, heOut⟩ := hS.2.2 U' hU'
    by_cases heq : e = ((nbhdOrder D hacyc hv i).1, (nbhdOrder D hacyc hv j).1)
    · subst heq
      set U := liftedCutSet D hacyc hv U'
      obtain ⟨_, hviU, hvjU⟩ := heOut
      by_cases hvU : v ∈ U
      · refine ⟨(v, (nbhdOrder D hacyc hv j).1),
          .inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)), ⟨hvj, hvU, hvjU⟩⟩
      · refine ⟨((nbhdOrder D hacyc hv i).1, v),
          .inr (Set.mem_insert _ _), ⟨hiv, hviU, hvU⟩⟩
    · exact ⟨e, .inl ⟨heS, heq⟩, heOut⟩

theorem validCase1Set_reroute_excess [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {is j : Fin (nbhdCard D v)} (his : is.1 = splitIndex D hacyc hv)
    (hsj : splitIndex D hacyc hv < j.1) {S : Set (V × V)}
    (hS : ValidCase1Set D hacyc hv S) :
    ValidCase1Set D hacyc hv
      ((S \ {((nbhdOrder D hacyc hv is).1, (nbhdOrder D hacyc hv j).1)}) ∪
        {(v, (nbhdOrder D hacyc hv j).1)}) := by
  classical
  have hvj : D.Adj v (nbhdOrder D hacyc hv j).1 :=
    (splitIndex_le_iff hacyc hv j).mp (by omega)
  refine ⟨?_, ?_, fun U' hU' ↦ ?_⟩
  · rintro e (⟨heS, _⟩ | heR)
    · exact hS.1 heS
    · rw [Set.mem_singleton_iff] at heR
      exact heR ▸ hvj
  · intro i' hi's hmem
    rcases Set.mem_union _ _ _ |>.mp hmem with ⟨hmemS, _⟩ | hmemR
    · obtain ⟨j', hsj', hj'S⟩ := hS.2.1 i' hi's hmemS
      exact ⟨j', hsj', .inl ⟨hj'S, fun heq ↦ (nbhdOrder D hacyc hv is).2 (Prod.mk.inj heq).1.symm⟩⟩
    · rw [Set.mem_singleton_iff] at hmemR
      exact False.elim ((nbhdOrder D hacyc hv i').2 (Prod.mk.inj hmemR).1)
  · obtain ⟨e, heS, heOut⟩ := hS.2.2 U' hU'
    by_cases heq : e = ((nbhdOrder D hacyc hv is).1, (nbhdOrder D hacyc hv j).1)
    · subst heq
      have hex : ∃ i' : Fin (nbhdCard D v),
          splitIndex D hacyc hv ≤ i'.1 ∧ nbhdOrder D hacyc hv i' ∈ U' := by
        obtain ⟨_, hvisU, _⟩ := heOut
        dsimp only [liftedCutSet] at hvisU
        split_ifs at hvisU with hex0
        · exact hex0
        · obtain ⟨z', hz'U', heqz⟩ := hvisU
          refine ⟨is, by omega, ?_⟩
          have : nbhdOrder D hacyc hv is = z' := Subtype.ext heqz.symm
          rwa [this]
      set U := liftedCutSet D hacyc hv U'
      have hvU : v ∈ U := by
        dsimp only [U, liftedCutSet]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
        exact .inl rfl
      obtain ⟨_, _, hvjU⟩ := heOut
      refine ⟨(v, (nbhdOrder D hacyc hv j).1), .inr (Set.mem_singleton _), ⟨hvj, hvU, hvjU⟩⟩
    · exact ⟨e, .inl ⟨heS, heq⟩, heOut⟩

/-- In Case 1 (`¬ D.IsDicutOf {v}` and `¬ D.IsDicutOf {v}ᶜ`), every set satisfying `ValidCase1Set`
is a dijoin of `D`. -/
theorem ValidCase1Set.isDijoin [Fintype V] {D : Digraph V} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hnot1 : ¬ D.IsDicutOf {v}) (hnot2 : ¬ D.IsDicutOf {v}ᶜ)
    {S : Set (V × V)} (hS : ValidCase1Set D hacyc hv S) : D.IsDijoin S := by
  classical
  refine ⟨hS.1, fun U hU ↦ ?_⟩
  obtain ⟨⟨y0, hy0⟩, ⟨z0, hz0⟩, _⟩ := Digraph.isDicutOf_iff_forall_not_adj.mp hU
  let U' : Set (DeletedVertex V v) := {x | x.1 ∈ U}
  have hU'_ne : U'.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq : U = {v} := by
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hxv ↦ ?_⟩
      · by_contra hxv
        have : (⟨x, hxv⟩ : DeletedVertex V v) ∈ U' := hx
        rw [hemp] at this
        exact this
      · have hyv : y0 = v := by
          by_contra hyv
          have : (⟨y0, hyv⟩ : DeletedVertex V v) ∈ U' := hy0
          rw [hemp] at this
          exact this
        rwa [hxv, ← hyv]
    exact hnot1 (heq ▸ hU)
  have hU'_compl_ne : U'ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have heq : U = {v}ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hx hxv ↦ ?_, fun hxv ↦ ?_⟩
      · have hyv : z0 = v := by
          by_contra hyv
          have : (⟨z0, hyv⟩ : DeletedVertex V v) ∈ U'ᶜ := hz0
          rw [hemp] at this
          exact this
        rw [hxv, ← hyv] at hx
        exact hz0 hx
      · by_contra hxU
        have : (⟨x, hxv⟩ : DeletedVertex V v) ∈ U'ᶜ := hxU
        rw [hemp] at this
        exact this
    exact hnot2 (heq ▸ hU)
  have hU'_dicut : (deleteVertex D v).IsDicutOf U' := by
    rw [Digraph.isDicutOf_iff_forall_not_adj] at hU ⊢
    obtain ⟨_, _, hnot_adj⟩ := hU
    exact ⟨hU'_ne, hU'_compl_ne, fun a' b' ha' hb' hadj ↦
      hnot_adj ha' hb' ((deleteVertex_adj D v a' b').mp hadj)⟩
  obtain ⟨e, heS, heOut⟩ := hS.2.2 U' hU'_dicut
  set U_lift : Set V := liftedCutSet D hacyc hv U'
  have hagree : ∀ x ≠ v, x ∈ U_lift ↔ x ∈ U := by
    intro x hxv
    dsimp only [U_lift, liftedCutSet]
    split_ifs
    · simp [U', hxv]
    · simp [U', hxv]
  by_cases hv_iff : v ∈ U_lift ↔ v ∈ U
  · have heqU : U_lift = U := by
      ext x
      by_cases hxv : x = v
      · exact hxv ▸ hv_iff
      · exact hagree x hxv
    exact ⟨e, heS, heqU ▸ heOut⟩
  · have hv_cases : (v ∈ U_lift ∧ v ∉ U) ∨ (v ∉ U_lift ∧ v ∈ U) := by tauto
    rcases hv_cases with ⟨hv_in, hv_not⟩ | ⟨hv_not, hv_in⟩
    · exfalso
      dsimp only [U_lift, liftedCutSet] at hv_in
      split_ifs at hv_in with hex
      · obtain ⟨i, his, hiU'⟩ := hex
        exact hU.not_adj_of_notMem_mem hv_not hiU' ((splitIndex_le_iff hacyc hv i).mp his)
      · rcases hv_in with ⟨z', _, heqz⟩
        exact z'.2 heqz
    · have hex_false : ¬ ∃ i : Fin (nbhdCard D v),
          splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U' := by
        intro hex
        apply hv_not
        dsimp only [U_lift, liftedCutSet]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
        exact .inl rfl
      by_cases he2 : e.2 = v
      · obtain ⟨hadj, he1_in, _⟩ := heOut
        rw [he2] at hadj
        have he1_ne : e.1 ≠ v := fun h ↦ by rw [h] at hadj; exact hacyc v (.single hadj)
        have hnb : D.toSimpleGraphInclusive.Adj v e.1 := by
          simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
          exact ⟨he1_ne.symm, .inr hadj⟩
        obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
        have his : i.1 < splitIndex D hacyc hv := by
          rw [lt_splitIndex_iff]
          rwa [hi]
        have he_eq : ((nbhdOrder D hacyc hv i).1, v) = e := Prod.ext hi he2.symm
        obtain ⟨j, hsj, hjS⟩ := hS.2.1 i his (he_eq ▸ heS)
        have hj_not_U : (nbhdOrder D hacyc hv j).1 ∉ U := by
          intro hjU
          exact hex_false ⟨j, hsj, hjU⟩
        exact ⟨(v, (nbhdOrder D hacyc hv j).1), hjS,
          ⟨(splitIndex_le_iff hacyc hv j).mp hsj, hv_in, hj_not_U⟩⟩
      · obtain ⟨hadj, he1_in, he2_not⟩ := heOut
        have he1_ne : e.1 ≠ v := fun h ↦ hv_not (h ▸ he1_in)
        exact ⟨e, heS, ⟨hadj, (hagree e.1 he1_ne).mp he1_in,
          fun h2U ↦ he2_not ((hagree e.2 he2).mpr h2U)⟩⟩

/-- When `D.IsDicutOf {v}` and `D.IsAcyclic`, `splitIndex D hacyc hv = 0`. -/
theorem splitIndex_eq_zero_of_isDicutOf_singleton [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic)
    {v : V} (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hdic : D.IsDicutOf {v}) :
    splitIndex D hacyc hv = 0 := by
  by_contra hne
  have hpos : 0 < splitIndex D hacyc hv := Nat.pos_of_ne_zero hne
  have hk_pos : 0 < nbhdCard D v := lt_of_lt_of_le hpos (splitIndex_le D hacyc hv)
  let i0 : Fin (nbhdCard D v) := ⟨0, hk_pos⟩
  have hadj : D.Adj (nbhdOrder D hacyc hv i0).1 v := (lt_splitIndex_iff hacyc hv i0).mp hpos
  exact hdic.not_adj_of_notMem_mem (nbhdOrder D hacyc hv i0).2 (Set.mem_singleton v) hadj

/-- When `D.IsDicutOf {v}ᶜ` and `inWeightSum ≤ outWeightSum`, `inWeightSum = 0` and
`D.dicutWeight w {v}ᶜ = 0`. -/
theorem dicutWeight_compl_singleton_eq_zero [Fintype V] {D : Digraph V} {w : V × V → ℕ}
    {hacyc : D.IsAcyclic} {v : V} {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    (hsum : inWeightSum D w hacyc hv ≤ outWeightSum D w hacyc hv)
    (hdic : D.IsDicutOf {v}ᶜ) :
    D.dicutWeight w {v}ᶜ = 0 := by
  have hs_eq : splitIndex D hacyc hv = nbhdCard D v := by
    apply le_antisymm (splitIndex_le D hacyc hv)
    by_contra hlt
    have hlt' : splitIndex D hacyc hv < nbhdCard D v := Nat.lt_of_not_ge hlt
    let idx : Fin (nbhdCard D v) := ⟨splitIndex D hacyc hv, hlt'⟩
    have hadj : D.Adj v (nbhdOrder D hacyc hv idx).1 :=
      (splitIndex_le_iff hacyc hv idx).mp le_rfl
    exact hdic.not_adj_of_notMem_mem (by simp) (nbhdOrder D hacyc hv idx).2 hadj
  have hout0 : outWeightSum D w hacyc hv = 0 := by
    rw [outWeightSum_def]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := (Finset.mem_filter.mp hi).2
    have := i.2
    omega
  have hin0 : inWeightSum D w hacyc hv = 0 := by omega
  have hdw : D.dicutWeight w {v}ᶜ = inWeightSum D w hacyc hv := by
    rw [Digraph.dicutWeight_def, inWeightSum_def]
    refine (Finset.sum_bij (fun i _ ↦ ((nbhdOrder D hacyc hv i).1, v)) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_singleton_iff] at hi ⊢
      exact ⟨(lt_splitIndex_iff hacyc hv i).mp hi, (nbhdOrder D hacyc hv i).2, not_true.mp⟩
    · intro i₁ _ i₂ _ h
      exact (nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj h).1)
    · intro ⟨a, b⟩ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_not] at he
      obtain ⟨hab, hav, rfl⟩ := he
      have hnb : D.toSimpleGraphInclusive.Adj b a := by
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨Ne.symm hav, .inr hab⟩
      obtain ⟨i, hi⟩ := exists_nbhdOrder_of_adj_v hacyc hv hnb
      refine ⟨i, ?_, Prod.ext hi rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [lt_splitIndex_iff]
      rwa [hi]
    · intro i hi
      have his := (Finset.mem_filter.mp hi).2
      rw [incWeight_def]
      exact ite_eq_left_iff.mpr fun h ↦ (h his).elim
  omega

/-- Case 2 redundant-arc pruning (`main.tex` line 277): retaining only the maximum-index arc
`(v_0, v_{j*})` in `J'` preserves `IsDijoin`. -/
noncomputable def pruneCase2Dijoin [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hk0 : nbhdCard D v ≠ 0)
    (J' : Set (DeletedVertex V v × DeletedVertex V v)) :
    Set (DeletedVertex V v × DeletedVertex V v) :=
  let i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
  J' \ {e' | ∃ j1 j2 : Fin (nbhdCard D v),
    j1 < j2 ∧ e' = (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j1) ∧
    (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j2) ∈ J'}

theorem pruneCase2Dijoin_unique [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hk0 : nbhdCard D v ≠ 0)
    (J' : Set (DeletedVertex V v × DeletedVertex V v))
    {j1 j2 : Fin (nbhdCard D v)}
    (h1 : (nbhdOrder D hacyc hv ⟨0, Nat.pos_of_ne_zero hk0⟩, nbhdOrder D hacyc hv j1) ∈
      pruneCase2Dijoin hacyc hv hk0 J')
    (h2 : (nbhdOrder D hacyc hv ⟨0, Nat.pos_of_ne_zero hk0⟩, nbhdOrder D hacyc hv j2) ∈
      pruneCase2Dijoin hacyc hv hk0 J') :
    j1 = j2 := by
  rcases lt_trichotomy j1 j2 with hlt | rfl | hgt
  · exact False.elim (h1.2 ⟨j1, j2, hlt, rfl, h2.1⟩)
  · rfl
  · exact False.elim (h2.2 ⟨j2, j1, hgt, rfl, h1.1⟩)

theorem pruneCase2Dijoin_isDijoin [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hk0 : nbhdCard D v ≠ 0)
    {J' : Set (DeletedVertex V v × DeletedVertex V v)}
    (hJ' : (deleteVertex D v).IsDijoin J') :
    (deleteVertex D v).IsDijoin (pruneCase2Dijoin hacyc hv hk0 J') := by
  classical
  let i0 : Fin (nbhdCard D v) := ⟨0, Nat.pos_of_ne_zero hk0⟩
  refine ⟨Set.sdiff_subset.trans hJ'.1, fun U' hU' ↦ ?_⟩
  obtain ⟨e', he'J', he'Out⟩ := hJ'.2 hU'
  by_cases hmem : e' ∈ pruneCase2Dijoin hacyc hv hk0 J'
  · exact ⟨e', hmem, he'Out⟩
  · have hex : ∃ j1 j2 : Fin (nbhdCard D v),
        j1 < j2 ∧ e' = (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j1) ∧
        (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j2) ∈ J' := by
      by_contra hnot
      exact hmem ⟨he'J', hnot⟩
    obtain ⟨j1, j2, hlt12, rfl, hj2J'⟩ := hex
    let S_idx : Finset (Fin (nbhdCard D v)) :=
      Finset.univ.filter fun j ↦ (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv j) ∈ J'
    have hS_ne : S_idx.Nonempty := ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2J'⟩⟩
    let jmax := S_idx.max' hS_ne
    have hjmax_mem : jmax ∈ S_idx := Finset.max'_mem S_idx hS_ne
    have hjmax_J' : (nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv jmax) ∈ J' :=
      (Finset.mem_filter.mp hjmax_mem).2
    have hj2_le : j2 ≤ jmax :=
      Finset.le_max' S_idx j2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2J'⟩)
    have hj1_le : j1 ≤ jmax := le_trans (le_of_lt hlt12) hj2_le
    refine ⟨(nbhdOrder D hacyc hv i0, nbhdOrder D hacyc hv jmax), ⟨hjmax_J', ?_⟩, ?_⟩
    · rintro ⟨a1, a2, ha12, heq, ha2J'⟩
      have ha1_eq : a1 = jmax :=
        (nbhdOrder D hacyc hv).injective (Prod.mk.inj heq).2.symm
      have ha2_le : a2 ≤ jmax :=
        Finset.le_max' S_idx a2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2J'⟩)
      omega
    · obtain ⟨hadj1, hi0U', hj1_not⟩ := he'Out
      have hi0_lt_max : i0 < jmax :=
        Fin.lt_def.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hlt12) (Fin.le_def.mp hj2_le))
      refine ⟨(deleteVertex_adj D v _ _).mpr ((nbhdOrder_adj_iff hacyc hv i0 jmax).mpr hi0_lt_max),
        hi0U', ?_⟩
      rcases eq_or_lt_of_le hj1_le with rfl | hlt_max
      · exact hj1_not
      · intro hjmax_U'
        exact hU'.not_adj_of_notMem_mem hj1_not hjmax_U'
          ((deleteVertex_adj D v _ _).mpr ((nbhdOrder_adj_iff hacyc hv j1 jmax).mpr hlt_max))

/-- Invariant satisfied by candidate sets `S ⊆ D.arcSet` throughout Case 2 (`D.IsDicutOf {v}`)
of `mappingBack`. -/
def ValidCase2Set [Fintype V] (D : Digraph V) (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (S : Set (V × V)) : Prop :=
  S ⊆ D.arcSet ∧
  (∀ U' : Set (DeletedVertex V v), (deleteVertex D v).IsDicutOf U' →
    (S ∩ D.outArcSet (liftedCutSet D hacyc hv U')).Nonempty)

theorem validCase2Set_of_lift [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    {J' : Set (DeletedVertex V v × DeletedVertex V v)} (hJ' : (deleteVertex D v).IsDijoin J') :
    ValidCase2Set D hacyc hv (liftArcSet v J') := by
  classical
  refine ⟨liftArcSet_subset_arcSet hJ'.1, fun U' hU' ↦ ?_⟩
  obtain ⟨e', he'J', he'Out⟩ := hJ'.2 hU'
  have hlift := ((isDicutOf_deleteVertex_lift hacyc hv hU').2 e').mp he'Out
  dsimp only [liftedCutSet]
  split_ifs at hlift ⊢ <;> exact ⟨liftArc v e', ⟨e', he'J', rfl⟩, hlift⟩

theorem validCase2Set_reroute [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hdic : D.IsDicutOf {v})
    {i0 j : Fin (nbhdCard D v)} {S : Set (V × V)} (hS : ValidCase2Set D hacyc hv S) :
    ValidCase2Set D hacyc hv
      ((S \ {((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)}) ∪
        {(v, (nbhdOrder D hacyc hv j).1)}) := by
  classical
  have hs0 := splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  have hvj : D.Adj v (nbhdOrder D hacyc hv j).1 :=
    (splitIndex_le_iff hacyc hv j).mp (by omega)
  refine ⟨?_, fun U' hU' ↦ ?_⟩
  · rintro e (⟨heS, _⟩ | heR)
    · exact hS.1 heS
    · rw [Set.mem_singleton_iff] at heR
      exact heR ▸ hvj
  · obtain ⟨e, heS, heOut⟩ := hS.2 U' hU'
    by_cases heq : e = ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
    · subst heq
      have hex : ∃ i' : Fin (nbhdCard D v),
          splitIndex D hacyc hv ≤ i'.1 ∧ nbhdOrder D hacyc hv i' ∈ U' := by
        obtain ⟨_, hvi0U, _⟩ := heOut
        dsimp only [liftedCutSet] at hvi0U
        split_ifs at hvi0U with hex0
        · exact hex0
        · obtain ⟨z', hz'U', heqz⟩ := hvi0U
          refine ⟨i0, by omega, ?_⟩
          have : nbhdOrder D hacyc hv i0 = z' := Subtype.ext heqz.symm
          rwa [this]
      set U := liftedCutSet D hacyc hv U'
      have hvU : v ∈ U := by
        dsimp only [U, liftedCutSet]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
        exact .inl rfl
      obtain ⟨_, _, hvjU⟩ := heOut
      exact ⟨(v, (nbhdOrder D hacyc hv j).1), .inr (Set.mem_singleton _), ⟨hvj, hvU, hvjU⟩⟩
    · exact ⟨e, .inl ⟨heS, heq⟩, heOut⟩

theorem validCase2Set_insert [Fintype V] {D : Digraph V} (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v) (hdic : D.IsDicutOf {v})
    (j : Fin (nbhdCard D v)) {S : Set (V × V)} (hS : ValidCase2Set D hacyc hv S) :
    ValidCase2Set D hacyc hv (insert (v, (nbhdOrder D hacyc hv j).1) S) := by
  classical
  have hs0 := splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  have hvj : D.Adj v (nbhdOrder D hacyc hv j).1 :=
    (splitIndex_le_iff hacyc hv j).mp (by omega)
  refine ⟨Set.insert_subset hvj hS.1, fun U' hU' ↦ ?_⟩
  obtain ⟨e, heS, heOut⟩ := hS.2 U' hU'
  exact ⟨e, Set.mem_insert_of_mem _ heS, heOut⟩

/-- In Case 2 (`D.IsDicutOf {v}` and `0 < nbhdCard D v`), every set satisfying `ValidCase2Set` and
containing some `(v, v_j)` is a dijoin of `D`. -/
theorem ValidCase2Set.isDijoin [Fintype V] {D : Digraph V} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v} (hdic : D.IsDicutOf {v})
    {S : Set (V × V)} (hS : ValidCase2Set D hacyc hv S)
    {j0 : Fin (nbhdCard D v)} (hj0 : (v, (nbhdOrder D hacyc hv j0).1) ∈ S) :
    D.IsDijoin S := by
  classical
  have hs0 := splitIndex_eq_zero_of_isDicutOf_singleton hacyc hv hdic
  refine ⟨hS.1, fun U hU ↦ ?_⟩
  obtain ⟨⟨y0, hy0⟩, ⟨z0, hz0⟩, _⟩ := Digraph.isDicutOf_iff_forall_not_adj.mp hU
  by_cases hU_eq_v : U = {v}
  · subst hU_eq_v
    exact ⟨(v, (nbhdOrder D hacyc hv j0).1), hj0,
      ⟨(splitIndex_le_iff hacyc hv j0).mp (by omega), rfl, (nbhdOrder D hacyc hv j0).2⟩⟩
  · have hU_ne_compl : U ≠ {v}ᶜ := by
      intro hUc
      rw [hUc] at hU
      have hvj : D.Adj v (nbhdOrder D hacyc hv j0).1 :=
        (splitIndex_le_iff hacyc hv j0).mp (by omega)
      exact hU.not_adj_of_notMem_mem (by simp) (nbhdOrder D hacyc hv j0).2 hvj
    let U' : Set (DeletedVertex V v) := {x | x.1 ∈ U}
    have hU'_ne : U'.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hU_eq_v
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hxv ↦ ?_⟩
      · by_contra hxv
        have : (⟨x, hxv⟩ : DeletedVertex V v) ∈ U' := hx
        rw [hemp] at this
        exact this
      · have hyv : y0 = v := by
          by_contra hyv
          have : (⟨y0, hyv⟩ : DeletedVertex V v) ∈ U' := hy0
          rw [hemp] at this
          exact this
        rwa [hxv, ← hyv]
    have hU'_compl_ne : U'ᶜ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hU_ne_compl
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hx hxv ↦ ?_, fun hxv ↦ ?_⟩
      · have hyv : z0 = v := by
          by_contra hyv
          have : (⟨z0, hyv⟩ : DeletedVertex V v) ∈ U'ᶜ := hz0
          rw [hemp] at this
          exact this
        rw [hxv, ← hyv] at hx
        exact hz0 hx
      · by_contra hxU
        have : (⟨x, hxv⟩ : DeletedVertex V v) ∈ U'ᶜ := hxU
        rw [hemp] at this
        exact this
    have hU'_dicut : (deleteVertex D v).IsDicutOf U' := by
      rw [Digraph.isDicutOf_iff_forall_not_adj] at hU ⊢
      obtain ⟨_, _, hnot_adj⟩ := hU
      exact ⟨hU'_ne, hU'_compl_ne, fun a' b' ha' hb' hadj ↦
        hnot_adj ha' hb' ((deleteVertex_adj D v a' b').mp hadj)⟩
    set U_lift : Set V := liftedCutSet D hacyc hv U'
    by_cases hU_eq_lift : U_lift = U
    · obtain ⟨e, heS, heOut⟩ := hS.2 U' hU'_dicut
      exact ⟨e, heS, hU_eq_lift ▸ heOut⟩
    · have hvU : v ∈ U := by
        by_contra hv_not
        apply hU_eq_lift
        have hex_false : ¬ ∃ i : Fin (nbhdCard D v),
            splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U' := by
          rintro ⟨i, his, hiU'⟩
          exact hU.not_adj_of_notMem_mem hv_not hiU' ((splitIndex_le_iff hacyc hv i).mp his)
        dsimp only [U_lift, liftedCutSet]
        rw [ite_eq_right_iff.mpr fun h ↦ (hex_false h).elim]
        ext x
        simp only [Set.mem_image, U', Set.mem_ofPred_eq]
        refine ⟨fun ⟨z', hz', heqz⟩ ↦ heqz ▸ hz', fun hx ↦ ?_⟩
        have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hx)
        exact ⟨⟨x, hxv⟩, hx, rfl⟩
      have hall_not_U : ∀ j : Fin (nbhdCard D v), (nbhdOrder D hacyc hv j).1 ∉ U := by
        intro j hjU
        apply hU_eq_lift
        have hex : ∃ i : Fin (nbhdCard D v),
            splitIndex D hacyc hv ≤ i.1 ∧ nbhdOrder D hacyc hv i ∈ U' := ⟨j, by omega, hjU⟩
        dsimp only [U_lift, liftedCutSet]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_image, U', Set.mem_ofPred_eq]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro (rfl | ⟨z', hz', rfl⟩)
          · exact hvU
          · exact hz'
        · by_cases hxv : x = v
          · exact .inl hxv
          · exact .inr ⟨⟨x, hxv⟩, hx, rfl⟩
      exact ⟨(v, (nbhdOrder D hacyc hv j0).1), hj0,
        ⟨(splitIndex_le_iff hacyc hv j0).mp (by omega), hvU, hall_not_U j0⟩⟩

/-- Helper relating total multiplicity to disjoint-from-`incArcs v` multiplicity plus incident-arc
multiplicities when every `S ∈ 𝒥` has `S ∩ incArcs v` either empty or `{(v, v_j)}` (`j ∈ done`). -/
theorem sum_partition_incArcs [Fintype V] {D : Digraph V} {hacyc : D.IsAcyclic} {v : V}
    {hv : D.toSimpleGraphInclusive.IsSimplicial v}
    {done : Finset (Fin (nbhdCard D v))}
    {𝒥 : Finset (Set (V × V))} {lam : Set (V × V) → ℕ}
    (hpart : ∀ S ∈ 𝒥, Disjoint S (incArcs v) ∨
      ∃ j ∈ done, S ∩ incArcs v = {(v, (nbhdOrder D hacyc hv j).1)}) :
    Finset.sum (@Finset.filter _ (fun S ↦ Disjoint S (incArcs v)) (Classical.decPred _) 𝒥) lam +
      (∑ j ∈ done, arcUsage 𝒥 lam (v, (nbhdOrder D hacyc hv j).1)) =
    ∑ S ∈ 𝒥, lam S := by
  classical
  unfold arcUsage
  rw [Finset.sum_comm, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rcases hpart S hS with hdisj | ⟨j, hj_done, hcap⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hdisj).elim]
    have h0 : ∑ j ∈ done, Set.indicator S (fun _ ↦ lam S) (v, (nbhdOrder D hacyc hv j).1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hnot : (v, (nbhdOrder D hacyc hv j).1) ∉ S := fun hm ↦
          Set.disjoint_left.mp hdisj hm (.inl rfl)
        simp [hnot]
    omega
  · have hnot_disj : ¬ Disjoint S (incArcs v) := by
      intro hd
      have hmem : (v, (nbhdOrder D hacyc hv j).1) ∈ S ∩ incArcs v := by
        rw [hcap]
        exact Set.mem_singleton _
      exact Set.disjoint_left.mp hd hmem.1 hmem.2
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot_disj h).elim, zero_add,
      Finset.sum_eq_single j]
    · have hmemS : (v, (nbhdOrder D hacyc hv j).1) ∈ S := by
        have : (v, (nbhdOrder D hacyc hv j).1) ∈ S ∩ incArcs v := by
          rw [hcap]; exact Set.mem_singleton _
        exact this.1
      simp [hmemS]
    · intro j' _ hj'
      have hnotS : (v, (nbhdOrder D hacyc hv j').1) ∉ S := by
        intro hm
        have hmem : (v, (nbhdOrder D hacyc hv j').1) ∈ S ∩ incArcs v := ⟨hm, .inl rfl⟩
        rw [hcap, Set.mem_singleton_iff] at hmem
        exact hj' ((nbhdOrder D hacyc hv).injective (Subtype.ext (Prod.mk.inj hmem).2))
      simp [hnotS]
    · intro hnot
      exact (hnot hj_done).elim

/-- **Algorithm 2 (`arXiv:2501.10918`, `alg:support`)**: maps a compact dijoin packing `(𝒥', lam')`
on `(deleteVertex D v, transferWeight D w hacyc hv)` back to a compact dijoin packing `(𝒥, lam)`
on `(D, w)`. -/
noncomputable def mappingBack [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v)))
    (lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ) :
    Finset (Set (V × V)) × (Set (V × V) → ℕ) := by
  classical
  let s := splitIndex D hacyc hv
  let k := nbhdCard D v
  by_cases hdic : D.IsDicutOf {v}
  · if hk0 : k = 0 then exact (∅, fun _ ↦ 0) else
      let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
      let 𝒥'_pruned := 𝒥'.image (pruneCase2Dijoin hacyc hv hk0)
      let lam'_pruned : Set (DeletedVertex V v × DeletedVertex V v) → ℕ := fun J' ↦
        ∑ K' ∈ 𝒥' with pruneCase2Dijoin hacyc hv hk0 K' = J', lam' K'
      let jList : List (Fin k) := (Finset.univ.filter fun j : Fin k ↦ 0 < j.1).toList
      let afterLoop1 := jList.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) j ↦
        let st1 := rerouteStep ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
          {(v, (nbhdOrder D hacyc hv j).1)}
          (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j) st.1.toList
        (st1.1, st1.2.1)) (liftPacking v 𝒥'_pruned lam'_pruned)
      let afterLoop2 := jList.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) j ↦
        let e_v := (v, (nbhdOrder D hacyc hv j).1)
        let st2 := augmentStep e_v (incArcs v)
          (st.1, st.2, w e_v - arcUsage st.1 st.2 e_v) st.1.toList
        (st2.1, st2.2.1)) afterLoop1
      let e0 := (v, (nbhdOrder D hacyc hv i0).1)
      let fMap : Set (V × V) → Set (V × V) := fun S ↦
        if Disjoint S (incArcs v) then insert e0 S else S
      exact (afterLoop2.1.image fMap, fun S ↦ ∑ T ∈ afterLoop2.1 with fMap T = S, afterLoop2.2 T)
  · if hdic_c : D.IsDicutOf {v}ᶜ then exact (∅, fun _ ↦ 0) else
      let pairs : List (Fin k × Fin k) :=
        ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).toList
      exact pairs.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) p ↦
        let e_old := ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1)
        if p.1.1 < s ∧ s ≤ p.2.1 then
          let res := rerouteStep e_old
            {((nbhdOrder D hacyc hv p.1).1, v), (v, (nbhdOrder D hacyc hv p.2).1)}
            (st.1, st.2, matchingMult D w hacyc hv p.1 p.2) st.1.toList
          (res.1, res.2.1)
        else if p.1.1 = s ∧ s < p.2.1 then
          let res := rerouteStep e_old {(v, (nbhdOrder D hacyc hv p.2).1)}
            (st.1, st.2, incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2)
            st.1.toList
          (res.1, res.2.1)
        else st) (liftPacking v 𝒥' lam')

lemma mappingBack_def [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (hacyc : D.IsAcyclic) {v : V}
    (hv : D.toSimpleGraphInclusive.IsSimplicial v)
    (𝒥' : Finset (Set (DeletedVertex V v × DeletedVertex V v)))
    (lam' : Set (DeletedVertex V v × DeletedVertex V v) → ℕ) :
    mappingBack D w hacyc hv 𝒥' lam' = by
      classical
      let s := splitIndex D hacyc hv
      let k := nbhdCard D v
      by_cases _hdic : D.IsDicutOf {v}
      · if hk0 : k = 0 then exact (∅, fun _ ↦ 0) else
          let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
          let jList : List (Fin k) := (Finset.univ.filter fun j : Fin k ↦ 0 < j.1).toList
          let afterLoop1 := jList.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) j ↦
            let st1 := rerouteStep ((nbhdOrder D hacyc hv i0).1, (nbhdOrder D hacyc hv j).1)
              {(v, (nbhdOrder D hacyc hv j).1)}
              (st.1, st.2, incWeight D w hacyc hv j - transferredIncWeight D w hacyc hv j)
              st.1.toList
            (st1.1, st1.2.1))
            (liftPacking v (𝒥'.image (pruneCase2Dijoin hacyc hv hk0))
              (fun J' ↦ ∑ K' ∈ 𝒥' with pruneCase2Dijoin hacyc hv hk0 K' = J', lam' K'))
          let afterLoop2 := jList.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) j ↦
            let e_v := (v, (nbhdOrder D hacyc hv j).1)
            let st2 := augmentStep e_v (incArcs v)
              (st.1, st.2, w e_v - arcUsage st.1 st.2 e_v) st.1.toList
            (st2.1, st2.2.1)) afterLoop1
          let e0 := (v, (nbhdOrder D hacyc hv i0).1)
          let fMap : Set (V × V) → Set (V × V) := fun S ↦
            if Disjoint S (incArcs v) then insert e0 S else S
          exact (afterLoop2.1.image fMap,
            fun S ↦ ∑ T ∈ afterLoop2.1 with fMap T = S, afterLoop2.2 T)
      · if _hdic_c : D.IsDicutOf {v}ᶜ then exact (∅, fun _ ↦ 0) else
          let pairs : List (Fin k × Fin k) :=
            ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).toList
          exact pairs.foldl (fun (st : Finset (Set (V × V)) × (Set (V × V) → ℕ)) p ↦
            let e_old := ((nbhdOrder D hacyc hv p.1).1, (nbhdOrder D hacyc hv p.2).1)
            if p.1.1 < s ∧ s ≤ p.2.1 then
              let res := rerouteStep e_old
                {((nbhdOrder D hacyc hv p.1).1, v), (v, (nbhdOrder D hacyc hv p.2).1)}
                (st.1, st.2, matchingMult D w hacyc hv p.1 p.2) st.1.toList
              (res.1, res.2.1)
            else if p.1.1 = s ∧ s < p.2.1 then
              let res := rerouteStep e_old {(v, (nbhdOrder D hacyc hv p.2).1)}
                (st.1, st.2, incWeight D w hacyc hv p.2 - transferredIncWeight D w hacyc hv p.2)
                st.1.toList
              (res.1, res.2.1)
            else st) (liftPacking v 𝒥' lam') := rfl

end MappingBackHelpers

end Papers.arxiv_2501_10918
