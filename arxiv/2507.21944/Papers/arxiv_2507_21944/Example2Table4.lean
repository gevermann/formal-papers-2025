module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.CyclicCoalition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Example 2 and Table 4 Stable Allocations

Formalization of Example 2 (`\label{example2}`, Tables 3 and 4) from Section 6 of Domínguez and
Jaime-Alcántara, *Stable formulations for the Capacitated Facility Location Problem with Customer
Preferences* (`arXiv:2507.21944v1`).

## Main declarations

- `ex2Rank`, `ex2PrefMat`, `ex2Pref`, `isPrefMatrix_ex2PrefMat`: preference data for the
  `8`-customer, `3`-plant instance of Table 3.
- `ex2Cap`, `ex2Open`, `ex2Cap_ge_card`, `ex2Table4List`: uniform plant capacities (`3`), open-plant
  predicate, and the `10` cyclic-coalition stable allocations listed in Table 4.
- `ex2_isCyclicCoalitionStable_iff_mem_table4`: exact characterization showing that an allocation
  `Fin 8 → Fin 3` is cyclic-coalition stable if and only if it belongs to `ex2Table4List`.
- `ex2_permP_greedyOrderAlloc`, `ex2_permP'_greedyOrderAlloc`, `ex2_permPbar_greedyOrderAlloc`:
  explicit greedy sequential orderings (`P`, `P'`, `Pbar`) realizing the first row of Table 4.
- `ex2_plant_order_312_impossible`, `ex2_non_cyclic_counter_alloc`: infeasibility of plant order
  `P_3 = (3, 1, 2)` and a customer-stable allocation that is not cyclic-coalition stable.

## Source correspondence

Corresponds to `CFLP_with_preferences-FINAL.tex`, Section 6
(`L550–605`, Table 3 `\label{tab:toyexample2}`, Example 2 `\label{example2}`, and Table 4
`\label{tab:toyexample2solution}`).
-/

public section

namespace Papers.arxiv_2507_21944

section Example2

/-- Preference rank table (`0, 1, 2`) for Example 2 (Table 3). -/
def ex2Rank : Fin 8 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![2, 0, 1],
    ![1, 0, 2], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1]]

lemma ex2Rank_def :
    ex2Rank = ![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![2, 0, 1],
      ![1, 0, 2], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1]] := by rfl

@[simp, grind =]
lemma ex2Rank_apply (i : Fin 8) (j : Fin 3) :
    ex2Rank i j = (![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![2, 0, 1],
      ![1, 0, 2], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1]] : Fin 8 → Fin 3 → Fin 3) i j := by rfl

private lemma ex2Rank_injective (i : Fin 8) : Function.Injective (ex2Rank i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Numeric preference matrix (`1, 2, 3`) for Example 2 (Table 3). -/
def ex2PrefMat (i : Fin 8) (j : Fin 3) : ℝ := ((ex2Rank i j).1 : ℝ) + 1
lemma ex2PrefMat_def : ex2PrefMat = fun i j ↦ ((ex2Rank i j).1 : ℝ) + 1 := by rfl
@[simp, grind =]
lemma ex2PrefMat_apply (i : Fin 8) (j : Fin 3) :
    ex2PrefMat i j = ((ex2Rank i j).1 : ℝ) + 1 := by rfl

/-- Strict customer preferences for Example 2 (Table 3). -/
@[instance_reducible]
def ex2Pref (i : Fin 8) : LinearOrder (Fin 3) :=
  LinearOrder.lift' (ex2Rank i) (ex2Rank_injective i)

lemma ex2Pref_lt_iff (i : Fin 8) (j₁ j₂ : Fin 3) :
    (ex2Pref i).lt j₁ j₂ ↔ ex2Rank i j₁ < ex2Rank i j₂ := by
  change (ex2Rank i j₁ < ex2Rank i j₂) ↔ _; rfl

lemma ex2Pref_le_iff (i : Fin 8) (j₁ j₂ : Fin 3) :
    (ex2Pref i).le j₁ j₂ ↔ ex2Rank i j₁ ≤ ex2Rank i j₂ := by
  change (ex2Rank i j₁ ≤ ex2Rank i j₂) ↔ _; rfl

/-- `ex2PrefMat` faithfully represents `ex2Pref`. -/
theorem isPrefMatrix_ex2PrefMat : IsPrefMatrix ex2Pref ex2PrefMat := by
  rw [isPrefMatrix_iff]; intro i j j'
  rw [ex2Pref_lt_iff, ex2PrefMat_apply, ex2PrefMat_apply]
  norm_cast; rw [add_lt_add_iff_right, Fin.lt_def]

/-- Facility capacities in Example 2: all three plants have capacity `3`. -/
def ex2Cap : Fin 3 → ℕ := fun _ ↦ 3
lemma ex2Cap_def : ex2Cap = fun _ ↦ 3 := by rfl
@[simp, grind =] lemma ex2Cap_apply (j : Fin 3) : ex2Cap j = 3 := by rfl

/-- Open-plant predicate in Example 2: all three plants are open. -/
def ex2Open : Fin 3 → Prop := fun _ ↦ True
lemma ex2Open_def : ex2Open = fun _ ↦ True := by rfl
@[simp, grind =] lemma ex2Open_iff (j : Fin 3) : ex2Open j ↔ True := Iff.rfl

/-- The 10 cyclic-coalition stable allocations of Example 2 listed in Table 4. -/
def ex2Table4List : List (Fin 8 → Fin 3) :=
  [ ![0, 1, 2, 1, 1, 0, 0, 2], ![0, 1, 2, 1, 1, 0, 2, 0], ![0, 1, 2, 1, 2, 0, 1, 0],
    ![0, 1, 2, 2, 1, 0, 1, 0], ![0, 2, 2, 1, 1, 0, 1, 0], ![0, 1, 2, 1, 1, 2, 0, 0],
    ![1, 1, 2, 1, 2, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0], ![1, 2, 2, 1, 1, 0, 0, 0],
    ![2, 1, 2, 1, 1, 0, 0, 0] ]

lemma ex2Table4List_def :
    ex2Table4List =
      [ ![0, 1, 2, 1, 1, 0, 0, 2], ![0, 1, 2, 1, 1, 0, 2, 0], ![0, 1, 2, 1, 2, 0, 1, 0],
        ![0, 1, 2, 2, 1, 0, 1, 0], ![0, 2, 2, 1, 1, 0, 1, 0], ![0, 1, 2, 1, 1, 2, 0, 0],
        ![1, 1, 2, 1, 2, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0], ![1, 2, 2, 1, 1, 0, 0, 0],
        ![2, 1, 2, 1, 1, 0, 0, 0] ] := by rfl

/-- Total capacity of Example 2 (`3 + 3 + 3 = 9`) covers the `8` customers. -/
theorem ex2Cap_ge_card :
    Fintype.card (Fin 8) ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)), ex2Cap j := by decide

/-- Customer ordering `Fin (Fintype.card (Fin 8)) ≃ Fin 8` constructed from inverse maps. -/
def ex2Perm (f g : Fin 8 → Fin 8) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) :
    Fin (Fintype.card (Fin 8)) ≃ Fin 8 where
  toFun := fun k ↦ f (k.cast (Fintype.card_fin 8))
  invFun := fun i ↦ (g i).cast (Fintype.card_fin 8).symm
  left_inv := fun k ↦ Fin.ext (by dsimp; rw [hfg]; rfl)
  right_inv := fun i ↦ by dsimp; exact hgf i

@[simp]
lemma ex2Perm_apply (f g : Fin 8 → Fin 8) (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (k : Fin (Fintype.card (Fin 8))) :
    ex2Perm f g hfg hgf k = f (k.cast (Fintype.card_fin 8)) := by rfl

private def count8 (p : Fin 8 → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
  (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
  (if p 6 then 1 else 0) + (if p 7 then 1 else 0)

private lemma card_filter_fin8 (p : Fin 8 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = count8 (fun i ↦ decide (p i)) := by
  rw [Finset.card_filter, Fin.sum_univ_eight]; simp [count8]

private lemma ex2_greedy_eq_of_perm (f g : Fin 8 → Fin 8) (row : Fin 8 → Fin 3)
    (hfg : ∀ x, g (f x) = x := by decide) (hgf : ∀ x, f (g x) = x := by decide)
    (hfeas : ∀ j : Fin 3, count8 (fun i ↦ decide (row i = j)) ≤ 3 := by decide)
    (hgr : ∀ (k : Fin 8) (j : Fin 3),
      count8 (fun r ↦ decide (r < k ∧ row (f r) = j)) < 3 →
      ex2Rank (f k) (row (f k)) ≤ ex2Rank (f k) j := by decide) :
    greedyOrderAlloc ex2Cap ex2Pref Finset.univ (ex2Perm f g hfg hgf) ex2Cap_ge_card = row := by
  symm
  refine greedyOrderAlloc_unique_of_greedy ex2Cap ex2Pref Finset.univ
    (ex2Perm f g hfg hgf) ex2Cap_ge_card ?_ ?_
  · rw [isFeasibleAlloc_iff]
    exact ⟨fun _ ↦ Finset.mem_univ _, fun j ↦ by
      rw [card_filter_fin8, ex2Cap_apply]; exact hfeas j⟩
  · intro k j _ hload
    rw [ex2Pref_le_iff, ex2Perm_apply]
    simp only [ex2Perm_apply, ex2Cap_apply] at hload
    let k8 : Fin 8 := k.cast (Fintype.card_fin 8)
    have hload8 : (Finset.univ.filter fun r : Fin 8 ↦ r < k8 ∧ row (f r) = j).card < 3 := by
      have hcard_eq : (Finset.univ.filter fun r : Fin 8 ↦ r < k8 ∧ row (f r) = j).card =
          (Finset.univ.filter fun r : Fin (Fintype.card (Fin 8)) ↦
            r < k ∧ row (f (r.cast (Fintype.card_fin 8))) = j).card :=
        Finset.card_bij (fun r _ ↦ r.cast (Fintype.card_fin 8).symm)
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hr.1), ?_⟩
            have hrr : (r.cast (Fintype.card_fin 8).symm).cast (Fintype.card_fin 8) = r :=
              Fin.ext rfl
            rw [hrr]; exact hr.2)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact ⟨r.cast (Fintype.card_fin 8),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.lt_def.mpr (Fin.lt_def.mp hr.1), hr.2⟩,
              Fin.ext rfl⟩)
      exact hcard_eq ▸ hload
    rw [card_filter_fin8] at hload8
    exact hgr k8 j hload8

private lemma ex2_stable_of_perm (f g : Fin 8 → Fin 8) (row : Fin 8 → Fin 3)
    (hfg : ∀ x, g (f x) = x := by decide) (hgf : ∀ x, f (g x) = x := by decide)
    (hfeas : ∀ j : Fin 3, count8 (fun i ↦ decide (row i = j)) ≤ 3 := by decide)
    (hgr : ∀ (k : Fin 8) (j : Fin 3),
      count8 (fun r ↦ decide (r < k ∧ row (f r) = j)) < 3 →
      ex2Rank (f k) (row (f k)) ≤ ex2Rank (f k) j := by decide) :
    IsCyclicCoalitionStable ex2Cap ex2Pref ex2Open row := by
  have heq := ex2_greedy_eq_of_perm f g row hfg hgf hfeas hgr
  have hstab := isCyclicCoalitionStable_greedyOrderAlloc ex2Cap ex2Pref Finset.univ
    (ex2Perm f g hfg hgf) ex2Cap_ge_card
  have hopen : (fun j : Fin 3 ↦ j ∈ (Finset.univ : Finset (Fin 3))) = ex2Open := by
    funext j; simp [ex2Open]
  rwa [heq, hopen] at hstab

/-- **Example 2 characterization:** An allocation `assign : Fin 8 → Fin 3` is cyclic-coalition
stable for Example 2 if and only if it is one of the 10 rows of Table 4 (`ex2Table4List`). -/
theorem ex2_isCyclicCoalitionStable_iff_mem_table4 (assign : Fin 8 → Fin 3) :
    IsCyclicCoalitionStable ex2Cap ex2Pref ex2Open assign ↔ assign ∈ ex2Table4List := by
  constructor
  · intro hstab
    have hpw := (isCyclicCoalitionStable_iff.mp hstab).1
    have hcs := (isPairwiseStable_iff.mp hpw).1
    have hcap : ∀ j, (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card ≤ 3 :=
      (isFeasibleAlloc_iff.mp (isCustomerStable_iff.mp hcs).1).2
    have hsum : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 0).card +
        (Finset.univ.filter fun i : Fin 8 ↦ assign i = 1).card +
        (Finset.univ.filter fun i : Fin 8 ↦ assign i = 2).card = 8 := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin 8))) (f := assign) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
      simp [Fin.sum_univ_three] at hfib; exact hfib.symm
    have hnotbc : ∀ (i : Fin 8) (j : Fin 3), ex2Rank i j < ex2Rank i (assign i) →
        3 ≤ (Finset.univ.filter fun i' : Fin 8 ↦ assign i' = j).card := fun i j hlt ↦ by
      by_contra hlt3
      exact (isCustomerStable_iff.mp hcs).2 i (isBlockingCustomer_iff.mpr
        ⟨j, (ex2Pref_lt_iff i j (assign i)).mpr hlt, trivial, by rw [ex2Cap_apply]; omega⟩)
    have hc0 : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 0).card = 3 := by
      by_contra hne
      have hlt3 := lt_of_le_of_ne (hcap 0) hne
      have hsub : ({0, 5, 6, 7} : Finset (Fin 8)) ⊆ Finset.univ.filter fun i ↦ assign i = 0 :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
          by_contra hne0
          have hrk : ∀ (x : Fin 8) (j : Fin 3), x ∈ ({0, 5, 6, 7} : Finset (Fin 8)) → j ≠ 0 →
              ex2Rank x 0 < ex2Rank x j := by decide
          exact absurd (hnotbc i 0 (hrk i (assign i) hi hne0)) (by omega)⟩
      have h4 := (Finset.card_le_card hsub).trans_lt hlt3; revert h4; decide
    have hc1 : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 1).card = 3 := by
      by_contra hne
      have hlt3 := lt_of_le_of_ne (hcap 1) hne
      have hsub : ({1, 3, 4} : Finset (Fin 8)) ⊆ Finset.univ.filter fun i ↦ assign i = 1 :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
          by_contra hne1
          have hrk : ∀ (x : Fin 8) (j : Fin 3), x ∈ ({1, 3, 4} : Finset (Fin 8)) → j ≠ 1 →
              ex2Rank x 1 < ex2Rank x j := by decide
          exact absurd (hnotbc i 1 (hrk i (assign i) hi hne1)) (by omega)⟩
      have h3le := (Finset.card_le_card hsub).trans_lt hlt3; revert h3le; decide
    have hc2 : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 2).card = 2 := by omega
    have ha2 : assign 2 = 2 := by
      by_contra h
      have hrk : ∀ j : Fin 3, j ≠ 2 → ex2Rank 2 2 < ex2Rank 2 j := by decide
      exact absurd (hnotbc 2 2 (hrk (assign 2) h)) (by omega)
    have ha5 : assign 5 ≠ 1 := fun h ↦ absurd (hnotbc 5 2 (by simp [h, ex2Rank])) (by omega)
    have ha7 : assign 7 ≠ 1 := fun h ↦ absurd (hnotbc 7 2 (by simp [h, ex2Rank])) (by omega)
    have ha3 : assign 3 ≠ 0 := fun h ↦ absurd (hnotbc 3 2 (by simp [h, ex2Rank])) (by omega)
    have hnbp_01 : ¬ ((assign 0 = 1 ∨ assign 6 = 1) ∧ (assign 1 = 0 ∨ assign 4 = 0)) := by
      rintro ⟨h06, h14⟩
      have hbp : ∀ i ∈ ({0, 6} : Finset (Fin 8)), ∀ j ∈ ({1, 4} : Finset (Fin 8)),
          assign i = 1 → assign j = 0 → False := fun i hi j hj hi1 hj0 ↦ by
        refine (isPairwiseStable_iff.mp hpw).2 i j (isBlockingPair_iff.mpr ?_)
        rw [ex2Pref_lt_iff, ex2Pref_lt_iff, hi1, hj0]
        have hlt_06 : ∀ x ∈ ({0, 6} : Finset (Fin 8)), ex2Rank x 0 < ex2Rank x 1 := by decide
        have hlt_14 : ∀ y ∈ ({1, 4} : Finset (Fin 8)), ex2Rank y 1 < ex2Rank y 0 := by decide
        exact ⟨by decide, hlt_06 i hi, hlt_14 j hj⟩
      rcases h06 with h0 | h6 <;> rcases h14 with h1 | h4
      · exact hbp 0 (by decide) 1 (by decide) h0 h1
      · exact hbp 0 (by decide) 4 (by decide) h0 h4
      · exact hbp 6 (by decide) 1 (by decide) h6 h1
      · exact hbp 6 (by decide) 4 (by decide) h6 h4
    obtain ⟨k, hk2, hak⟩ : ∃ k : Fin 8, k ≠ 2 ∧ assign k = 2 := by
      by_contra h; push Not at h
      have hsub : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 2) ⊆ {2} := fun i hi ↦
        Finset.mem_singleton.mpr (by_contra fun hi2 ↦ h i hi2 (Finset.mem_filter.mp hi).2)
      have hle := Finset.card_le_card hsub; rw [hc2] at hle; revert hle; decide
    have hne2 : ∀ i : Fin 8, i ≠ 2 → i ≠ k → assign i ≠ 2 := by
      intro i hi2 hik hai
      have hsub : ({2, k, i} : Finset (Fin 8)) ⊆ Finset.univ.filter fun x ↦ assign x = 2 :=
        fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption⟩
      have hcard3 : ({2, k, i} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hik.symm]; simp [hk2.symm, hi2.symm]
      have hle := Finset.card_le_card hsub; omega
    have h14_ne0 : ∀ i₀ ∈ ({1, 4} : Finset (Fin 8)), assign i₀ ≠ 0 := by
      intro i₀ hi₀ hai₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀
      have h14 : assign 1 = 0 ∨ assign 4 = 0 :=
        hi₀.elim (fun h ↦ Or.inl (h ▸ hai₀)) (fun h ↦ Or.inr (h ▸ hai₀))
      have h0_ne1 : assign 0 ≠ 1 := fun h01 ↦ hnbp_01 ⟨Or.inl h01, h14⟩
      have h6_ne1 : assign 6 ≠ 1 := fun h61 ↦ hnbp_01 ⟨Or.inr h61, h14⟩
      have hsub : insert i₀ (({0, 5, 6, 7} : Finset (Fin 8)).erase k) ⊆
          Finset.univ.filter fun x ↦ assign x = 0 := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hai₀
        · obtain ⟨hxk, hx4⟩ := Finset.mem_erase.mp hx'
          have hx2 : x ≠ 2 := fun h ↦ by subst h; simp at hx4
          have hxn2 := hne2 x hx2 hxk
          have hxn1 : assign x ≠ 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
            rcases hx4 with rfl | rfl | rfl | rfl
            · exact h0_ne1
            · exact ha5
            · exact h6_ne1
            · exact ha7
          have h0_of : ∀ v : Fin 3, v ≠ 2 → v ≠ 1 → v = 0 := by decide
          exact h0_of (assign x) hxn2 hxn1
      have hnotmem : i₀ ∉ ({0, 5, 6, 7} : Finset (Fin 8)).erase k := fun h ↦ by
        have hm := (Finset.mem_erase.mp h).2
        rcases hi₀ with rfl | rfl <;> simp at hm
      have hcard_ge : 4 ≤ (insert i₀ (({0, 5, 6, 7} : Finset (Fin 8)).erase k)).card := by
        rw [Finset.card_insert_of_notMem hnotmem]
        have := Finset.pred_card_le_card_erase (s := ({0, 5, 6, 7} : Finset (Fin 8))) (a := k)
        have h4 : ({0, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
        omega
      have hle := Finset.card_le_card hsub
      omega
    have h134 : ∀ i ∈ ({1, 3, 4} : Finset (Fin 8)), i ≠ k → assign i = 1 := fun i hi hik ↦ by
      have hne0 : assign i ≠ 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact h14_ne0 1 (by decide)
        · exact ha3
        · exact h14_ne0 4 (by decide)
      have hne2' := hne2 i (fun h ↦ by subst h; simp at hi) hik
      have h1_of : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → v = 1 := by decide
      exact h1_of (assign i) hne0 hne2'
    have h57 : ∀ i ∈ ({5, 7} : Finset (Fin 8)), i ≠ k → assign i = 0 := fun i hi hik ↦ by
      have hne1 : assign i ≠ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ha5
        · exact ha7
      have hne2' := hne2 i (fun h ↦ by subst h; simp at hi) hik
      have h0_of : ∀ v : Fin 3, v ≠ 1 → v ≠ 2 → v = 0 := by decide
      exact h0_of (assign i) hne1 hne2'
    have h01_of_ne : ∀ i : Fin 8, i ≠ 2 → i ≠ k → assign i = 0 ∨ assign i = 1 := fun i hi2 hik ↦ by
      have h01_of : ∀ v : Fin 3, v ≠ 2 → v = 0 ∨ v = 1 := by decide
      exact h01_of (assign i) (hne2 i hi2 hik)
    have hc0_8 : count8 (fun i ↦ decide (assign i = 0)) = 3 :=
      (card_filter_fin8 (fun i ↦ assign i = 0)).symm.trans hc0
    have hmem_vals : ∀ (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3),
        assign 0 = v₀ → assign 1 = v₁ → assign 2 = v₂ → assign 3 = v₃ →
        assign 4 = v₄ → assign 5 = v₅ → assign 6 = v₆ → assign 7 = v₇ →
        (![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : Fin 8 → Fin 3) ∈ ex2Table4List →
        assign ∈ ex2Table4List := by
      intro v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ h0 h1 h2 h3 h4 h5 h6 h7 hr
      have hi_all : ∀ i : Fin 8,
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
      have heq : assign = ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] := funext fun i ↦ by
        rcases hi_all i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact heq ▸ hr
    have hcnt_bad : ∀ (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3),
        assign 0 = v₀ → assign 1 = v₁ → assign 2 = v₂ → assign 3 = v₃ →
        assign 4 = v₄ → assign 5 = v₅ → assign 6 = v₆ → assign 7 = v₇ →
        count8 (fun i ↦ decide ((![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : Fin 8 → Fin 3) i = 0)) ≠ 3 →
        assign ∈ ex2Table4List := by
      intro v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ h0 h1 h2 h3 h4 h5 h6 h7 hne
      exfalso; apply hne
      have hi_all : ∀ i : Fin 8,
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
      have heq : assign = ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] := funext fun i ↦ by
        rcases hi_all i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      exact heq ▸ hc0_8
    have hk_all : ∀ x : Fin 8,
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
    rcases hk_all k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ha1 := h134 1 (by decide) (by decide); have ha3' := h134 3 (by decide) (by decide)
      have ha4 := h134 4 (by decide) (by decide); have ha5' := h57 5 (by decide) (by decide)
      have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hmem_vals _ _ _ _ _ _ _ _ hak ha1 ha2 ha3' ha4 ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ hak ha1 ha2 ha3' ha4 ha5' h6 ha7' (by decide)
    · have ha3' := h134 3 (by decide) (by decide); have ha4 := h134 4 (by decide) (by decide)
      have ha5' := h57 5 (by decide) (by decide); have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0 <;>
        rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 hak ha2 ha3' ha4 ha5' h6 ha7' (by decide)
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 hak ha2 ha3' ha4 ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 hak ha2 ha3' ha4 ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 hak ha2 ha3' ha4 ha5' h6 ha7' (by decide)
    · exact absurd rfl hk2
    · have ha1 := h134 1 (by decide) (by decide); have ha4 := h134 4 (by decide) (by decide)
      have ha5' := h57 5 (by decide) (by decide); have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0 <;>
        rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 hak ha4 ha5' h6 ha7' (by decide)
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 hak ha4 ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 hak ha4 ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 hak ha4 ha5' h6 ha7' (by decide)
    · have ha1 := h134 1 (by decide) (by decide); have ha3' := h134 3 (by decide) (by decide)
      have ha5' := h57 5 (by decide) (by decide); have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0 <;>
        rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' hak ha5' h6 ha7' (by decide)
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' hak ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' hak ha5' h6 ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' hak ha5' h6 ha7' (by decide)
    · have ha1 := h134 1 (by decide) (by decide); have ha3' := h134 3 (by decide) (by decide)
      have ha4 := h134 4 (by decide) (by decide); have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0 <;>
        rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 hak h6 ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 hak h6 ha7' (by decide)
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 hak h6 ha7' (by decide)
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 hak h6 ha7' (by decide)
    · have ha1 := h134 1 (by decide) (by decide); have ha3' := h134 3 (by decide) (by decide)
      have ha4 := h134 4 (by decide) (by decide); have ha5' := h57 5 (by decide) (by decide)
      have ha7' := h57 7 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' hak ha7'
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' hak ha7' (by decide)
    · have ha1 := h134 1 (by decide) (by decide); have ha3' := h134 3 (by decide) (by decide)
      have ha4 := h134 4 (by decide) (by decide); have ha5' := h57 5 (by decide) (by decide)
      rcases h01_of_ne 0 (by decide) (by decide) with h0 | h0 <;>
        rcases h01_of_ne 6 (by decide) (by decide) with h6 | h6
      · exact hmem_vals _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' h6 hak
          (by simp [ex2Table4List])
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' h6 hak (by decide)
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' h6 hak (by decide)
      · exact hcnt_bad _ _ _ _ _ _ _ _ h0 ha1 ha2 ha3' ha4 ha5' h6 hak (by decide)
  · intro hmem
    simp only [ex2Table4List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ex2_stable_of_perm ![0, 5, 6, 1, 3, 4, 2, 7] ![0, 3, 6, 4, 5, 1, 2, 7] _
    · exact ex2_stable_of_perm ![0, 5, 7, 1, 3, 4, 2, 6] ![0, 3, 6, 4, 5, 1, 7, 2] _
    · exact ex2_stable_of_perm ![0, 5, 7, 1, 3, 6, 2, 4] ![0, 3, 6, 4, 7, 1, 5, 2] _
    · exact ex2_stable_of_perm ![0, 5, 7, 1, 4, 6, 2, 3] ![0, 3, 6, 7, 4, 1, 5, 2] _
    · exact ex2_stable_of_perm ![0, 5, 7, 3, 4, 6, 1, 2] ![0, 6, 7, 3, 4, 1, 5, 2] _
    · exact ex2_stable_of_perm ![0, 6, 7, 1, 3, 4, 2, 5] ![0, 3, 6, 4, 5, 7, 1, 2] _
    · exact ex2_stable_of_perm ![5, 6, 7, 0, 1, 3, 2, 4] ![3, 4, 6, 5, 7, 0, 1, 2] _
    · exact ex2_stable_of_perm ![5, 6, 7, 0, 1, 4, 2, 3] ![3, 4, 6, 7, 5, 0, 1, 2] _
    · exact ex2_stable_of_perm ![5, 6, 7, 0, 3, 4, 1, 2] ![3, 6, 7, 4, 5, 0, 1, 2] _
    · exact ex2_stable_of_perm ![5, 6, 7, 1, 3, 4, 0, 2] ![6, 3, 7, 4, 5, 0, 1, 2] _

/-- Permutation `P = (1, 2, 3, 4, 6, 7, 5, 8)` (0-indexed `[0, 1, 2, 3, 5, 6, 4, 7]`) produces the
first row of Table 4 (`ex2Table4List[0]`). -/
theorem ex2_permP_greedyOrderAlloc :
    greedyOrderAlloc ex2Cap ex2Pref Finset.univ
      (ex2Perm ![0, 1, 2, 3, 5, 6, 4, 7] ![0, 1, 2, 3, 6, 4, 5, 7] (by decide) (by decide))
      ex2Cap_ge_card = ![0, 1, 2, 1, 1, 0, 0, 2] :=
  ex2_greedy_eq_of_perm _ _ _

/-- Permutation `P' = (5, 2, 6, 7, 1, 3, 4, 8)` (0-indexed `[4, 1, 5, 6, 0, 2, 3, 7]`) also
produces `ex2Table4List[0]`. -/
theorem ex2_permP'_greedyOrderAlloc :
    greedyOrderAlloc ex2Cap ex2Pref Finset.univ
      (ex2Perm ![4, 1, 5, 6, 0, 2, 3, 7] ![4, 1, 5, 6, 0, 2, 3, 7] (by decide) (by decide))
      ex2Cap_ge_card = ![0, 1, 2, 1, 1, 0, 0, 2] :=
  ex2_greedy_eq_of_perm _ _ _

/-- Block-representative permutation `Pbar = (1, 6, 7, 2, 4, 5, 3, 8)` (0-indexed
`[0, 5, 6, 1, 3, 4, 2, 7]`) also produces `ex2Table4List[0]`. -/
theorem ex2_permPbar_greedyOrderAlloc :
    greedyOrderAlloc ex2Cap ex2Pref Finset.univ
      (ex2Perm ![0, 5, 6, 1, 3, 4, 2, 7] ![0, 3, 6, 4, 5, 1, 2, 7] (by decide) (by decide))
      ex2Cap_ge_card = ![0, 1, 2, 1, 1, 0, 0, 2] :=
  ex2_greedy_eq_of_perm _ _ _

/-- Computable `DecidablePred` instance for customers ranking plant `2` first in Example 2. -/
local instance instDecidableEx2Pref2Min :
    DecidablePred (fun i : Fin 8 ↦ ∀ j : Fin 3, (ex2Pref i).le 2 j) := fun i ↦
  decidable_of_iff (∀ j : Fin 3, ex2Rank i 2 ≤ ex2Rank i j)
    ⟨fun h j ↦ (ex2Pref_le_iff i 2 j).mpr (h j), fun h j ↦ (ex2Pref_le_iff i 2 j).mp (h j)⟩

/-- No cyclic-coalition stable allocation can fill Plant 3 (`2`) first (`P_3 = (3, 1, 2)`): fewer
than 3 customers rank Plant 3 as their favorite plant. -/
theorem ex2_plant_order_312_impossible :
    (Finset.univ.filter fun i : Fin 8 ↦ ∀ j : Fin 3, (ex2Pref i).le 2 j).card < 3 := by
  refine lt_of_le_of_lt ?_ (show ({2} : Finset (Fin 8)).card < 3 by decide)
  refine Finset.card_le_card fun i hi ↦ ?_
  have hall : ∀ j : Fin 3, ex2Rank i 2 ≤ ex2Rank i j := fun j ↦
    (ex2Pref_le_iff i 2 j).mp ((Finset.mem_filter.mp hi).2 j)
  have hmem : ∀ x : Fin 8, (∀ j : Fin 3, ex2Rank x 2 ≤ ex2Rank x j) → x = 2 := by decide
  exact Finset.mem_singleton.mpr (hmem i hall)

/-- The allocation `{0, 4, 5} ↦ 0, {1, 3, 6} ↦ 1, {2, 7} ↦ 2` (`![0, 1, 2, 1, 0, 0, 1, 2]`) is
customer stable, is not cyclic-coalition stable (admitting blocking pair `(4, 6)`), and arises
from no customer ordering `σ` via `greedyOrderAlloc`. -/
theorem ex2_non_cyclic_counter_alloc :
    let a : Fin 8 → Fin 3 := ![0, 1, 2, 1, 0, 0, 1, 2]
    IsCustomerStable ex2Cap ex2Pref ex2Open a ∧
      IsBlockingPair ex2Pref a 4 6 ∧
      ¬ IsCyclicCoalitionStable ex2Cap ex2Pref ex2Open a ∧
      ∀ (σ : Fin (Fintype.card (Fin 8)) ≃ Fin 8)
        (hcap : Fintype.card (Fin 8) ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)), ex2Cap j),
        greedyOrderAlloc ex2Cap ex2Pref Finset.univ σ hcap ≠ a := by
  intro a
  have hbp : IsBlockingPair ex2Pref a 4 6 := by
    rw [isBlockingPair_iff, ex2Pref_lt_iff, ex2Pref_lt_iff]
    exact ⟨by decide, by decide, by decide⟩
  have hnot : ¬ IsCyclicCoalitionStable ex2Cap ex2Pref ex2Open a := fun h ↦
    (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp h).1).2 4 6 hbp
  refine ⟨?_, hbp, hnot, fun σ hcap heq ↦ ?_⟩
  · rw [isCustomerStable_iff, isFeasibleAlloc_iff]
    refine ⟨⟨fun _ ↦ trivial, by decide⟩, fun i hbc ↦ ?_⟩
    rw [isBlockingCustomer_iff] at hbc
    obtain ⟨j', hj'lt, -, hj'card⟩ := hbc
    rw [ex2Pref_lt_iff] at hj'lt
    rw [card_filter_fin8] at hj'card
    have hfalse : ¬ ∃ (i : Fin 8) (j' : Fin 3), ex2Rank i j' < ex2Rank i (a i) ∧
        count8 (fun i' ↦ decide (a i' = j')) < 3 := by decide
    exact hfalse ⟨i, j', hj'lt, hj'card⟩
  · have hstab := isCyclicCoalitionStable_greedyOrderAlloc ex2Cap ex2Pref Finset.univ σ hcap
    have hopen : (fun j : Fin 3 ↦ j ∈ (Finset.univ : Finset (Fin 3))) = ex2Open := by
      funext j; simp [ex2Open]
    rw [heq, hopen] at hstab
    exact hnot hstab

end Example2

end Papers.arxiv_2507_21944

end
