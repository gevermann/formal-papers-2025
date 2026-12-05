module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.SubcubeClosure
public import Papers.arxiv_2503_00990.SpreadUpper
public import Papers.arxiv_2503_00990.SpreadLower

/-!
# Exact Percolation Time for Two Nearby Subcubes

This module formalizes Lemma `lemma:summary` from Section 3 of Fengxing Zhu, *Maximum Percolation
Time on the q-ary Hypercube* (`arXiv:2503.00990`), together with the coordinate-extension
operator `liftPow`, coordinatewise alphabet automorphisms `piAutIso`, the spread upper bound
inside `c₁ ⊔ c₂`, and the degenerate `k = 0` spread lower bounds. All proofs use standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **`liftPow` and `piAutIso`**: extending a vertex subset of `Q_{r, q}` by `p` free coordinates
   preserves `neighborBootstrapStep`, `neighborBootstrapSet`, and `neighborBootstrapTime`;
   coordinatewise alphabet permutations yield graph automorphisms of `Q_{n, q}`.
2. **Upper bound inside `c₁ ⊔ c₂` (`vertFinset_sup_subset_neighborBootstrapSet_union`)**: for any
   `c₁, c₂` with `d := c₁.subcubeDist c₂ ≤ 2`, every vertex of `c₁ ⊔ c₂` is infected by time
   `(c₁ ⊔ c₂).dim - p + d - 1`, where `p` is the number of commonly free coordinates.
3. **Degenerate `k = 0` lower bounds**: sharp time lower bounds when one subcube is a singleton
   vertex (`k = 0`) at distance `1` or `2`.
4. **Exact time (`neighborBootstrapTime_union_subcube_eq`)**: for `3 ≤ q`,
   `c₁.dim < (c₁ ⊔ c₂).dim`, `c₂.dim < (c₁ ⊔ c₂).dim`, and `c₁.subcubeDist c₂ ≤ 2`, the
   `2`-neighbor percolation time of `c₁.vertFinset ∪ c₂.vertFinset` equals `m - p + d - 1`
   (and for `d = 0`, already for `2 ≤ q`).

## Source correspondence

Corresponds to `main.tex` (Section 3, Lemma `lemma:summary`,
lines 614--634).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section LiftAndAut

/-- Extend a subset `S` of `Q_{r, q}` by `p` unconstrained trailing coordinates (`Q_{r + p, q}`).
-/
def liftPow {r p q : ℕ} (S : Finset (Fin r → Fin q)) : Finset (Fin (r + p) → Fin q) :=
  Finset.univ.filter fun y ↦ (fun i : Fin r ↦ y ⟨i.1, by omega⟩) ∈ S

/-- Definitional expansion of `liftPow`. -/
theorem liftPow_def {r p q : ℕ} (S : Finset (Fin r → Fin q)) :
    liftPow S =
      Finset.univ.filter fun (y : Fin (r + p) → Fin q) ↦
        (fun i : Fin r ↦ y ⟨i.1, by omega⟩) ∈ S := by rfl

/-- Membership characterization for `liftPow`. -/
@[simp, grind =]
theorem mem_liftPow {r p q : ℕ} {S : Finset (Fin r → Fin q)} {y : Fin (r + p) → Fin q} :
    y ∈ liftPow S ↔ (fun i : Fin r ↦ y ⟨i.1, by omega⟩) ∈ S := by
  simp [liftPow_def]

private def projPow {r p q : ℕ} (y : Fin (r + p) → Fin q) : Fin r → Fin q :=
  fun i ↦ y ⟨i.1, by omega⟩

private def extendPow {r p q : ℕ} (w : Fin r → Fin q) (y : Fin (r + p) → Fin q) :
    Fin (r + p) → Fin q :=
  fun j ↦ if h : j.1 < r then w ⟨j.1, h⟩ else y j

private lemma projPow_extendPow {r p q : ℕ} (w : Fin r → Fin q) (y : Fin (r + p) → Fin q) :
    projPow (extendPow w y) = w := by
  funext i; simp [projPow, extendPow, i.isLt]

private lemma extendPow_ge {r p q : ℕ} (w : Fin r → Fin q) (y : Fin (r + p) → Fin q)
    {j : Fin (r + p)} (hj : r ≤ j.1) : extendPow w y j = y j := by
  simp [extendPow, Nat.not_lt.mpr hj]

private lemma adj_liftPow_iff {r p q : ℕ} (y z : Fin (r + p) → Fin q)
    (hne : projPow y ≠ projPow z) :
    (uniformHammingGraph (r + p) q).Adj y z ↔
      (∀ j : Fin (r + p), r ≤ j.1 → y j = z j) ∧
        (uniformHammingGraph r q).Adj (projPow y) (projPow z) := by
  rw [uniformHammingGraph_adj, uniformHammingGraph_adj]
  constructor
  · rintro ⟨i, hxy, heq⟩
    by_cases hi : i.1 < r
    · refine ⟨fun j hj ↦ heq j (fun h ↦ by subst h; omega), ⟨i.1, hi⟩, hxy, fun k hk ↦ ?_⟩
      exact heq ⟨k.1, by omega⟩ fun h ↦ hk (Fin.ext (by simpa using congrArg Fin.val h))
    · exfalso; apply hne; funext k
      exact heq ⟨k.1, by omega⟩ fun h ↦ hi (by
        have hval := congrArg Fin.val h; dsimp at hval; omega)
  · rintro ⟨htail, i0, hxy, heq⟩
    refine ⟨⟨i0.1, by omega⟩, hxy, fun j hj ↦ ?_⟩
    by_cases hjr : j.1 < r
    · exact heq ⟨j.1, hjr⟩ fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
    · exact htail j (Nat.le_of_not_lt hjr)

/-- `liftPow` commutes with `neighborBootstrapStep 2`. -/
theorem neighborBootstrapStep_liftPow {r p q : ℕ} (S : Finset (Fin r → Fin q)) :
    (uniformHammingGraph (r + p) q).neighborBootstrapStep 2 (liftPow S) =
      liftPow ((uniformHammingGraph r q).neighborBootstrapStep 2 S) := by
  classical
  ext y
  rw [mem_neighborBootstrapStep, mem_liftPow, mem_liftPow, mem_neighborBootstrapStep]
  change projPow y ∈ S ∨ _ ↔ projPow y ∈ S ∨ _
  by_cases hy : projPow y ∈ S
  · simp [hy]
  · refine or_congr Iff.rfl ?_
    have hcard :
        #{z ∈ liftPow S | (uniformHammingGraph (r + p) q).Adj y z} =
          #{w ∈ S | (uniformHammingGraph r q).Adj (projPow y) w} := by
      refine Finset.card_bij (fun z _ ↦ projPow z) (fun z hz ↦ ?_)
        (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun w hw ↦ ?_)
      · simp only [Finset.mem_filter, mem_liftPow] at hz ⊢
        exact ⟨hz.1, ((adj_liftPow_iff y z (fun heq ↦ hy (heq ▸ hz.1))).mp hz.2).2⟩
      · simp only [Finset.mem_filter, mem_liftPow] at hz₁ hz₂
        have ht₁ := ((adj_liftPow_iff y z₁ (fun heq ↦ hy (heq ▸ hz₁.1))).mp hz₁.2).1
        have ht₂ := ((adj_liftPow_iff y z₂ (fun heq ↦ hy (heq ▸ hz₂.1))).mp hz₂.2).1
        funext j
        by_cases hjr : j.1 < r
        · exact congrFun h ⟨j.1, hjr⟩
        · have hj : r ≤ j.1 := Nat.le_of_not_lt hjr
          exact (ht₁ j hj).symm.trans (ht₂ j hj)
      · simp only [Finset.mem_filter] at hw ⊢
        refine ⟨extendPow w y, ⟨?_, ?_⟩, projPow_extendPow w y⟩
        · rw [mem_liftPow]; change projPow (extendPow w y) ∈ S
          rw [projPow_extendPow]; exact hw.1
        · have hne : projPow y ≠ w := fun heq ↦ hy (heq ▸ hw.1)
          rw [adj_liftPow_iff y (extendPow w y) (by simpa [projPow_extendPow] using hne)]
          refine ⟨fun j hj ↦ (extendPow_ge w y hj).symm, ?_⟩
          simpa [projPow_extendPow] using hw.2
    change 2 ≤ #{z ∈ liftPow S | (uniformHammingGraph (r + p) q).Adj y z} ↔
      2 ≤ #{w ∈ S | (uniformHammingGraph r q).Adj (projPow y) w}
    rw [hcard]

/-- `liftPow` commutes with `neighborBootstrapSet 2`. -/
theorem neighborBootstrapSet_liftPow {r p q : ℕ} (S : Finset (Fin r → Fin q)) (t : ℕ) :
    (uniformHammingGraph (r + p) q).neighborBootstrapSet 2 (liftPow S) t =
      liftPow ((uniformHammingGraph r q).neighborBootstrapSet 2 S t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_succ, ih, neighborBootstrapStep_liftPow]

private lemma liftPow_injective {r p q : ℕ} [NeZero q] :
    Function.Injective (liftPow (r := r) (p := p) (q := q)) := by
  intro S T h; ext x
  let x' : Fin (r + p) → Fin q := fun j ↦ if hlt : j.1 < r then x ⟨j.1, hlt⟩ else 0
  have hproj : (fun i : Fin r ↦ x' ⟨i.1, by omega⟩) = x := by
    funext i; simp [x', i.isLt]
  simpa [mem_liftPow, hproj] using congrArg (fun U ↦ x' ∈ U) h

/-- `liftPow` preserves `neighborBootstrapTime 2`. -/
theorem neighborBootstrapTime_liftPow {r p q : ℕ} [NeZero q] (S : Finset (Fin r → Fin q)) :
    (uniformHammingGraph (r + p) q).neighborBootstrapTime 2 (liftPow S) =
      (uniformHammingGraph r q).neighborBootstrapTime 2 S := by
  refine le_antisymm ?_ ?_
  · refine neighborBootstrapTime_le_of_step_eq ?_
    rw [neighborBootstrapSet_liftPow, neighborBootstrapStep_liftPow,
      neighborBootstrapStep_neighborBootstrapTime]
  · refine neighborBootstrapTime_le_of_step_eq ?_
    apply liftPow_injective (r := r) (p := p) (q := q)
    rw [← neighborBootstrapStep_liftPow, ← neighborBootstrapSet_liftPow,
      neighborBootstrapStep_neighborBootstrapTime]

/-- `liftPow` distributes over `∪`. -/
theorem liftPow_union {r p q : ℕ} (S T : Finset (Fin r → Fin q)) :
    liftPow (p := p) (S ∪ T) = liftPow S ∪ liftPow T := by ext y; simp

/-- `liftPow` sends `Finset.univ` to `Finset.univ`. -/
@[simp]
theorem liftPow_univ {r p q : ℕ} :
    liftPow (p := p) (Finset.univ : Finset (Fin r → Fin q)) = Finset.univ := by ext y; simp

/-- Coordinatewise alphabet permutation as a graph automorphism of `uniformHammingGraph n q`. -/
def piAutIso {n q : ℕ} (f : Fin n → Fin q ≃ Fin q) :
    uniformHammingGraph n q ≃g uniformHammingGraph n q where
  toEquiv := Equiv.piCongrRight f
  map_rel_iff' := by
    intro x y; rw [uniformHammingGraph_adj, uniformHammingGraph_adj]
    exact ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne (by simp [h]),
        fun j hj ↦ (f j).injective (heq j hj)⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne ((f i).injective h),
        fun j hj ↦ congrArg (f j) (heq j hj)⟩⟩

/-- Definitional expansion of `piAutIso`. -/
theorem piAutIso_def {n q : ℕ} (f : Fin n → Fin q ≃ Fin q) :
    piAutIso f =
      { toEquiv := Equiv.piCongrRight f
        map_rel_iff' := by
          intro x y; rw [uniformHammingGraph_adj, uniformHammingGraph_adj]
          exact ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne (by simp [h]),
              fun j hj ↦ (f j).injective (heq j hj)⟩,
            fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne ((f i).injective h),
              fun j hj ↦ congrArg (f j) (heq j hj)⟩⟩ } := by rfl

/-- Coordinatewise evaluation of `piAutIso`. -/
@[simp, grind =]
theorem piAutIso_apply {n q : ℕ} (f : Fin n → Fin q ≃ Fin q) (x : Fin n → Fin q) (i : Fin n) :
    piAutIso f x i = f i (x i) := by rw [piAutIso_def]; rfl

/-- Coordinatewise evaluation of `(piAutIso f).symm`. -/
@[simp, grind =]
theorem piAutIso_symm_apply {n q : ℕ} (f : Fin n → Fin q ≃ Fin q) (y : Fin n → Fin q)
    (i : Fin n) :
    (piAutIso f).symm y i = (f i).symm (y i) := by rw [piAutIso_def]; rfl

end LiftAndAut

section SubcubeReduction

private def freeA {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i = none ∧ c₂ i ≠ none

private def freeB {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i ≠ none ∧ c₂ i = none

private def confD {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i ≠ none ∧ c₂ i ≠ none ∧ c₁ i ≠ c₂ i

private def freeP {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c₁ i = none ∧ c₂ i = none

private lemma card_confD_eq_subcubeDist {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (confD c₁ c₂).card = c₁.subcubeDist c₂ := by
  rw [confD, Finset.card_filter, HammingSubcube.subcubeDist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h₁ : c₁ i with
  | none => cases c₂ i <;> simp
  | some a =>
    cases h₂ : c₂ i with
    | none => simp
    | some b => rw [HammingSubcube.coordDist_some_some]; by_cases hab : a = b <;> simp [hab]

private lemma disjoint_freeA_freeB {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂) (freeB c₁ c₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂
  simp only [freeA, freeB, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact h₂.1 h₁.1

private lemma disjoint_freeAB_confD {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂ ∪ freeB c₁ c₂) (confD c₁ c₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂
  simp only [freeA, freeB, confD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at h₁ h₂
  rcases h₁ with h | h <;> [exact h₂.1 h.1; exact h₂.2.1 h.2]

private lemma disjoint_freeABD_freeP {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Disjoint (freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂) (freeP c₁ c₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂
  simp only [freeA, freeB, confD, freeP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at h₁ h₂
  rcases h₁ with (h | h) | h <;> [exact h.2 h₂.2; exact h.1 h₂.1; exact h.1 h₂.1]

private lemma freeFinset_sup_eq_union {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (c₁ ⊔ c₂).freeFinset =
      (freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂) ∪ freeP c₁ c₂ := by
  ext i
  simp only [HammingSubcube.mem_freeFinset_iff, HammingSubcube.sup_apply, Finset.mem_union,
    freeA, freeB, confD, freeP, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with heq
  · refine ⟨fun h1 ↦ Or.inr ⟨h1, heq ▸ h1⟩, ?_⟩
    rintro ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨_, _, hne⟩)) | ⟨h1, _⟩)
    · exact False.elim (h2 (heq ▸ h1))
    · exact False.elim (h1 (heq ▸ h2))
    · exact False.elim (hne heq)
    · exact h1
  · simp only [true_iff]
    by_cases h1 : c₁ i = none
    · left; left; left; exact ⟨h1, fun h ↦ heq (h1.trans h.symm)⟩
    · by_cases h2 : c₂ i = none
      · left; left; right; exact ⟨h1, h2⟩
      · left; right; exact ⟨h1, h2, heq⟩

private lemma dim_sup_eq_cards {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (c₁ ⊔ c₂).dim =
      (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ + (freeP c₁ c₂).card := by
  rw [HammingSubcube.dim_eq_card_freeFinset, freeFinset_sup_eq_union,
    Finset.card_union_of_disjoint (disjoint_freeABD_freeP c₁ c₂),
    Finset.card_union_of_disjoint (disjoint_freeAB_confD c₁ c₂),
    Finset.card_union_of_disjoint (disjoint_freeA_freeB c₁ c₂), card_confD_eq_subcubeDist]

private lemma pos_card_freeA_add_dist_of_not_le {n q : ℕ}
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (h : ¬ c₁ ≤ c₂) :
    1 ≤ (freeA c₁ c₂).card + c₁.subcubeDist c₂ := by
  by_contra h0
  have hA : freeA c₁ c₂ = ∅ := Finset.card_eq_zero.mp (by omega)
  have hD : confD c₁ c₂ = ∅ := Finset.card_eq_zero.mp (by rw [card_confD_eq_subcubeDist]; omega)
  apply h; rw [HammingSubcube.le_iff_forall_eq_or_eq_none]; intro i
  by_cases h2 : c₂ i = none
  · exact Or.inr h2
  · left; by_cases h1 : c₁ i = none
    · have hi : i ∈ freeA c₁ c₂ := by simp [freeA, h1, h2]
      rw [hA] at hi; simp at hi
    · by_contra hne
      have hi : i ∈ confD c₁ c₂ := by simp [confD, h1, h2, hne]
      rw [hD] at hi; simp at hi

private def unionEquiv {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : Disjoint X Y) :
    ↥X ⊕ ↥Y ≃ ↥(X ∪ Y) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left Y x.2⟩)
    (fun y ↦ ⟨y.1, Finset.mem_union_right X y.2⟩)
  invFun z := if hz : z.1 ∈ X then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [hx]
    · simp [Finset.disjoint_right.mp hXY hy]
  right_inv z := by by_cases hz : z.1 ∈ X <;> simp [hz]

private noncomputable def finEquiv {α : Type*} (S : Finset α) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

private noncomputable def confDEquiv {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin (c₁.subcubeDist c₂) ≃ ↥(confD c₁ c₂) :=
  (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (confD c₁ c₂)).trans (card_confD_eq_subcubeDist c₁ c₂))).symm

private noncomputable def freeABEquiv {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card) ≃ ↥(freeA c₁ c₂ ∪ freeB c₁ c₂) :=
  finSumFinEquiv.symm.trans (((finEquiv (freeA c₁ c₂)).sumCongr (finEquiv (freeB c₁ c₂))).trans
    (unionEquiv (disjoint_freeA_freeB c₁ c₂)))

private noncomputable def freeABDEquiv {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) ≃
      ↥(freeA c₁ c₂ ∪ freeB c₁ c₂ ∪ confD c₁ c₂) :=
  finSumFinEquiv.symm.trans
    (((freeABEquiv c₁ c₂).sumCongr (confDEquiv c₁ c₂)).trans
      (unionEquiv (disjoint_freeAB_confD c₁ c₂)))

private noncomputable def freeEquiv {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ + (freeP c₁ c₂).card) ≃
      ↥((c₁ ⊔ c₂).freeFinset) :=
  finSumFinEquiv.symm.trans
    (((freeABDEquiv c₁ c₂).sumCongr (finEquiv (freeP c₁ c₂))).trans
      ((unionEquiv (disjoint_freeABD_freeP c₁ c₂)).trans
        (Equiv.subtypeEquivRight fun _ ↦ by rw [freeFinset_sup_eq_union])))

private lemma finSumFinEquiv_symm_lt {m n : ℕ} {j : Fin (m + n)} (hj : j.1 < m) :
    finSumFinEquiv.symm j = Sum.inl ⟨j.1, hj⟩ := by
  have hcast : j = Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
  conv_lhs => rw [hcast]
  rw [finSumFinEquiv_symm_apply_castAdd]

private lemma finSumFinEquiv_symm_ge {m n : ℕ} {j : Fin (m + n)} (hj : m ≤ j.1) :
    finSumFinEquiv.symm j = Sum.inr ⟨j.1 - m, by omega⟩ := by
  have hnat : j = Fin.natAdd m ⟨j.1 - m, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [hnat]
  rw [finSumFinEquiv_symm_apply_natAdd]

private lemma freeEquiv_mem_freeA_of_lt {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    (hj : j.1 < (freeA c₁ c₂).card) : (freeEquiv c₁ c₂ j).1 ∈ freeA c₁ c₂ := by
  rw [freeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by omega), Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply]
  change (freeABDEquiv c₁ c₂ ⟨j.1, by omega⟩).1 ∈ freeA c₁ c₂
  rw [freeABDEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  change (freeABEquiv c₁ c₂ ⟨j.1, by omega⟩).1 ∈ freeA c₁ c₂
  rw [freeABEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  exact (finEquiv (freeA c₁ c₂) ⟨j.1, hj⟩).2

private lemma freeEquiv_mem_freeB_of_lt {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    (hj1 : (freeA c₁ c₂).card ≤ j.1) (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card) :
    (freeEquiv c₁ c₂ j).1 ∈ freeB c₁ c₂ := by
  rw [freeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by omega), Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply]
  change (freeABDEquiv c₁ c₂ ⟨j.1, by omega⟩).1 ∈ freeB c₁ c₂
  rw [freeABDEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
  change (freeABEquiv c₁ c₂ ⟨j.1, by omega⟩).1 ∈ freeB c₁ c₂
  rw [freeABEquiv, Equiv.trans_apply, finSumFinEquiv_symm_ge (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  exact (finEquiv (freeB c₁ c₂) ⟨j.1 - (freeA c₁ c₂).card, by omega⟩).2

private lemma freeEquiv_mem_confD_of_lt {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    (hj1 : (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j.1)
    (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    (freeEquiv c₁ c₂ j).1 ∈ confD c₁ c₂ := by
  rw [freeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_lt (by omega), Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply]
  change (freeABDEquiv c₁ c₂ ⟨j.1, by omega⟩).1 ∈ confD c₁ c₂
  rw [freeABDEquiv, Equiv.trans_apply, finSumFinEquiv_symm_ge (by dsimp; omega),
    Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
  exact (confDEquiv c₁ c₂ ⟨j.1 - ((freeA c₁ c₂).card + (freeB c₁ c₂).card), by omega⟩).2

private lemma freeEquiv_mem_freeP_of_ge {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    (hj : (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ ≤ j.1) :
    (freeEquiv c₁ c₂ j).1 ∈ freeP c₁ c₂ := by
  rw [freeEquiv, Equiv.trans_apply, finSumFinEquiv_symm_ge hj, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply]
  exact (finEquiv (freeP c₁ c₂)
    ⟨j.1 - ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂), by omega⟩).2

private noncomputable def shiftPerm {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ + (freeP c₁ c₂).card) →
      Fin q ≃ Fin q :=
  fun j ↦
    let i := (freeEquiv c₁ c₂ j).1
    if c₁ i = none ∧ c₂ i ≠ none then Equiv.swap 0 ((c₂ i).getD 0)
    else if c₁ i ≠ none then Equiv.swap 0 ((c₁ i).getD 0)
    else Equiv.refl (Fin q)

private lemma shiftPerm_of_freeA {n q : ℕ} [NeZero q] {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    {b : Fin q} (h1 : c₁ (freeEquiv c₁ c₂ j).1 = none)
    (h2 : c₂ (freeEquiv c₁ c₂ j).1 = some b) : shiftPerm c₁ c₂ j = Equiv.swap 0 b := by
  dsimp [shiftPerm]; split_ifs with hcond
  · rw [h2]; rfl
  · exact False.elim (hcond ⟨h1, by simp [h2]⟩)

private lemma shiftPerm_of_c₁_some {n q : ℕ} [NeZero q] {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    {j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)}
    {a : Fin q} (h1 : c₁ (freeEquiv c₁ c₂ j).1 = some a) :
    shiftPerm c₁ c₂ j = Equiv.swap 0 a := by
  dsimp [shiftPerm]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h1 (by simp [h.1]),
    ite_eq_left_iff.mpr fun h ↦ absurd (by simp [h1]) h, h1]; rfl

private noncomputable def supReduceEmb {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    uniformHammingGraph
        ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ + (freeP c₁ c₂).card) q ↪g
      uniformHammingGraph n q :=
  ((c₁ ⊔ c₂).vertEmbedding.comp
    (hammingGraphCongr (freeEquiv c₁ c₂) (Equiv.refl (Fin q))).toRelEmbedding).comp
    (piAutIso (shiftPerm c₁ c₂)).toRelEmbedding

private lemma range_supReduceEmb {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    Set.range (supReduceEmb c₁ c₂) = (c₁ ⊔ c₂).verts := by
  dsimp [supReduceEmb]
  change Set.range ((c₁ ⊔ c₂).vertEmbedding ∘
    ⇑(hammingGraphCongr (freeEquiv c₁ c₂) (Equiv.refl (Fin q))) ∘
    ⇑(piAutIso (shiftPerm c₁ c₂))) = (c₁ ⊔ c₂).verts
  rw [Set.range_comp, Set.range_comp, EquivLike.range_eq_univ, Set.image_univ,
    EquivLike.range_eq_univ, Set.image_univ, HammingSubcube.range_vertEmbedding]

private lemma supReduceEmb_apply_free {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) → Fin q)
    (j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card)) :
    supReduceEmb c₁ c₂ v (freeEquiv c₁ c₂ j).1 = shiftPerm c₁ c₂ j (v j) := by
  dsimp [supReduceEmb]
  change (c₁ ⊔ c₂).vertEmbedding
    (hammingGraphCongr (freeEquiv c₁ c₂) (Equiv.refl (Fin q)) (piAutIso (shiftPerm c₁ c₂) v))
    (freeEquiv c₁ c₂ j).1 = _
  rw [HammingSubcube.vertEmbedding_apply_free]; simp [hammingGraphCongr_apply]

private lemma supReduceEmb_mem_verts_of_fixed {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) → Fin q)
    {i : Fin n} {a : Fin q} (ha : (c₁ ⊔ c₂) i = some a) :
    supReduceEmb c₁ c₂ v i = a :=
  HammingSubcube.mem_verts_iff.mp
    (range_supReduceEmb c₁ c₂ ▸ Set.mem_range_self v) i a ha

private lemma supReduceEmb_mem_c₁_iff {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) → Fin q) :
    supReduceEmb c₁ c₂ v ∈ c₁.verts ↔
      ∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂),
        (freeA c₁ c₂).card ≤ j.1 → v (Fin.castAdd (freeP c₁ c₂).card j) = 0 := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro hv j hj
    let j' : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
        (freeP c₁ c₂).card) := Fin.castAdd (freeP c₁ c₂).card j
    have hc1_ne : c₁ (freeEquiv c₁ c₂ j').1 ≠ none := by
      by_cases hlt : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card
      · have hB := freeEquiv_mem_freeB_of_lt c₁ c₂ (j := j') (by dsimp [j']; exact hj)
          (by dsimp [j']; exact hlt)
        simp only [freeB, Finset.mem_filter, Finset.mem_univ, true_and] at hB; exact hB.1
      · have hD := freeEquiv_mem_confD_of_lt c₁ c₂ (j := j') (by dsimp [j']; omega)
          (by dsimp [j']; exact j.isLt)
        simp only [confD, Finset.mem_filter, Finset.mem_univ, true_and] at hD; exact hD.1
    cases hc1 : c₁ (freeEquiv c₁ c₂ j').1 with
    | none => exact absurd hc1 hc1_ne
    | some a =>
      have hval := hv (freeEquiv c₁ c₂ j').1 a hc1
      rw [supReduceEmb_apply_free, shiftPerm_of_c₁_some hc1] at hval
      exact (Equiv.swap (0 : Fin q) a).injective (by simpa using hval)
  · intro hv i a hc1
    by_cases hfree : i ∈ (c₁ ⊔ c₂).freeFinset
    · let j' := (freeEquiv c₁ c₂).symm ⟨i, hfree⟩
      have hei : (freeEquiv c₁ c₂ j').1 = i :=
        congrArg Subtype.val ((freeEquiv c₁ c₂).apply_symm_apply ⟨i, hfree⟩)
      have hj_ge : (freeA c₁ c₂).card ≤ j'.1 := by
        by_contra hlt
        have hA := freeEquiv_mem_freeA_of_lt c₁ c₂ (Nat.lt_of_not_ge hlt)
        rw [hei] at hA; simp only [freeA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rw [hc1] at hA; exact absurd hA.1 (by simp)
      have hj_lt : j'.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ := by
        by_contra hge
        have hP := freeEquiv_mem_freeP_of_ge c₁ c₂ (Nat.le_of_not_lt hge)
        rw [hei] at hP; simp only [freeP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        rw [hc1] at hP; exact absurd hP.1 (by simp)
      have hv0 := hv ⟨j'.1, hj_lt⟩ hj_ge
      rw [show Fin.castAdd (freeP c₁ c₂).card ⟨j'.1, hj_lt⟩ = j' from Fin.ext rfl] at hv0
      have hc1' : c₁ (freeEquiv c₁ c₂ j').1 = some a := hei ▸ hc1
      rw [← hei, supReduceEmb_apply_free, shiftPerm_of_c₁_some hc1', hv0, Equiv.swap_apply_left]
    · have hc2 : c₂ i = some a := by
        rw [HammingSubcube.mem_freeFinset_iff, HammingSubcube.sup_apply] at hfree
        split_ifs at hfree with heq
        · rw [← heq, hc1]
        · exact absurd rfl hfree
      exact supReduceEmb_mem_verts_of_fixed c₁ c₂ v
        (by rw [HammingSubcube.sup_apply_of_eq (hc1.trans hc2.symm), hc1])

private lemma supReduceEmb_mem_c₂_iff {n q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (v : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) → Fin q) :
    supReduceEmb c₁ c₂ v ∈ c₂.verts ↔
      (∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂),
        j.1 < (freeA c₁ c₂).card → v (Fin.castAdd (freeP c₁ c₂).card j) = 0) ∧
      (∀ j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂),
        (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j.1 →
        v (Fin.castAdd (freeP c₁ c₂).card j) =
          Equiv.swap 0 ((c₁ (freeEquiv c₁ c₂ (Fin.castAdd (freeP c₁ c₂).card j)).1).getD 0)
            ((c₂ (freeEquiv c₁ c₂ (Fin.castAdd (freeP c₁ c₂).card j)).1).getD 0)) := by
  rw [HammingSubcube.mem_verts_iff]
  constructor
  · intro hv; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · let j' : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
          (freeP c₁ c₂).card) := Fin.castAdd (freeP c₁ c₂).card j
      have hA := freeEquiv_mem_freeA_of_lt c₁ c₂ (j := j') (by dsimp [j']; exact hj)
      simp only [freeA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      cases hc2 : c₂ (freeEquiv c₁ c₂ j').1 with
      | none => exact absurd hc2 hA.2
      | some b =>
        have hval := hv (freeEquiv c₁ c₂ j').1 b hc2
        rw [supReduceEmb_apply_free, shiftPerm_of_freeA hA.1 hc2] at hval
        exact (Equiv.swap (0 : Fin q) b).injective (by simpa using hval)
    · let j' : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
          (freeP c₁ c₂).card) := Fin.castAdd (freeP c₁ c₂).card j
      have hD := freeEquiv_mem_confD_of_lt c₁ c₂ (j := j') (by dsimp [j']; exact hj)
        (by dsimp [j']; exact j.isLt)
      simp only [confD, Finset.mem_filter, Finset.mem_univ, true_and] at hD
      cases hc1 : c₁ (freeEquiv c₁ c₂ j').1 with
      | none => exact absurd hc1 hD.1
      | some a =>
        cases hc2 : c₂ (freeEquiv c₁ c₂ j').1 with
        | none => exact absurd hc2 hD.2.1
        | some b =>
          have hval := hv (freeEquiv c₁ c₂ j').1 b hc2
          rw [supReduceEmb_apply_free, shiftPerm_of_c₁_some hc1] at hval
          simpa [j', hc1, hc2] using congrArg (Equiv.swap (0 : Fin q) a) hval
  · rintro ⟨hvA, hvD⟩ i b hc2
    by_cases hfree : i ∈ (c₁ ⊔ c₂).freeFinset
    · let j' := (freeEquiv c₁ c₂).symm ⟨i, hfree⟩
      have hei : (freeEquiv c₁ c₂ j').1 = i :=
        congrArg Subtype.val ((freeEquiv c₁ c₂).apply_symm_apply ⟨i, hfree⟩)
      have hj_lt : j'.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ := by
        by_contra hge
        have hP := freeEquiv_mem_freeP_of_ge c₁ c₂ (Nat.le_of_not_lt hge)
        rw [hei] at hP; simp only [freeP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        rw [hc2] at hP; exact absurd hP.2 (by simp)
      have hj'_eq : Fin.castAdd (freeP c₁ c₂).card ⟨j'.1, hj_lt⟩ = j' := Fin.ext rfl
      by_cases hjA : j'.1 < (freeA c₁ c₂).card
      · have hA := freeEquiv_mem_freeA_of_lt c₁ c₂ hjA
        simp only [freeA, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        have hv0 := hvA ⟨j'.1, hj_lt⟩ hjA; rw [hj'_eq] at hv0
        rw [← hei, supReduceEmb_apply_free, shiftPerm_of_freeA hA.1 (hei ▸ hc2), hv0,
          Equiv.swap_apply_left]
      · have hj_ge : (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j'.1 := by
          by_contra hlt
          have hB := freeEquiv_mem_freeB_of_lt c₁ c₂ (Nat.le_of_not_lt hjA) (Nat.lt_of_not_ge hlt)
          rw [hei] at hB; simp only [freeB, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          rw [hc2] at hB; exact absurd hB.2 (by simp)
        have hD := freeEquiv_mem_confD_of_lt c₁ c₂ hj_ge hj_lt
        simp only [confD, Finset.mem_filter, Finset.mem_univ, true_and] at hD
        cases hc1 : c₁ (freeEquiv c₁ c₂ j').1 with
        | none => exact absurd hc1 hD.1
        | some a =>
          have hvd := hvD ⟨j'.1, hj_lt⟩ hj_ge
          rw [hj'_eq, hei, hc2, ← hei, hc1] at hvd
          rw [← hei, supReduceEmb_apply_free, shiftPerm_of_c₁_some hc1]
          change Equiv.swap 0 a (v j') = b; simp [hvd]
    · have hc1 : c₁ i = some b := by
        rw [HammingSubcube.mem_freeFinset_iff, HammingSubcube.sup_apply] at hfree
        split_ifs at hfree with heq
        · rw [heq, hc2]
        · exact absurd rfl hfree
      exact supReduceEmb_mem_verts_of_fixed c₁ c₂ v
        (by rw [HammingSubcube.sup_apply_of_eq (hc1.trans hc2.symm), hc1])

private noncomputable def supReduceEmbOfEq {n r q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    uniformHammingGraph (r + (freeP c₁ c₂).card) q ↪g uniformHammingGraph n q :=
  (supReduceEmb c₁ c₂).comp
    (hammingGraphCongr (finCongr (by omega)) (Equiv.refl (Fin q))).toRelEmbedding

private lemma range_supReduceEmbOfEq {n r q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    Set.range (supReduceEmbOfEq c₁ c₂ hr) = (c₁ ⊔ c₂).verts := by
  dsimp [supReduceEmbOfEq]
  change Set.range ((supReduceEmb c₁ c₂) ∘
    ⇑(hammingGraphCongr (finCongr (by omega)) (Equiv.refl (Fin q)))) = (c₁ ⊔ c₂).verts
  rw [Set.range_comp, EquivLike.range_eq_univ, Set.image_univ, range_supReduceEmb]

private lemma map_univ_supReduceEmbOfEq {n r q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    Finset.univ.map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding = (c₁ ⊔ c₂).vertFinset := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    HammingSubcube.mem_vertFinset_iff]
  change x ∈ Set.range (supReduceEmbOfEq c₁ c₂ hr) ↔ x ∈ (c₁ ⊔ c₂).verts
  rw [range_supReduceEmbOfEq]

private lemma isNeighborClosed_map_univ_supReduceEmbOfEq {n r q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    (uniformHammingGraph n q).IsNeighborClosed 2
      (Finset.univ.map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding) := by
  rw [map_univ_supReduceEmbOfEq, isNeighborClosed_iff, uniformHammingGraph_eq_hammingGraph]
  exact HammingSubcube.neighborBootstrapStep_two_vertFinset (c₁ ⊔ c₂)

private lemma map_supReduceEmbOfEq_eq_of_iff {n r q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)
    (S : Finset (Fin r → Fin q)) {c : HammingSubcube (Fin n) (Fin q)} (hc : c ≤ c₁ ⊔ c₂)
    (hiff : ∀ v : Fin (r + (freeP c₁ c₂).card) → Fin q,
      v ∈ liftPow (p := (freeP c₁ c₂).card) S ↔ supReduceEmbOfEq c₁ c₂ hr v ∈ c.verts) :
    (liftPow (p := (freeP c₁ c₂).card) S).map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding =
      c.vertFinset := by
  ext x; simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
    HammingSubcube.mem_vertFinset_iff]
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ (hiff v).mp hv, fun hx ↦ ?_⟩
  have hxsup : x ∈ (c₁ ⊔ c₂).verts := HammingSubcube.verts_subset_verts_of_le hc hx
  rw [← range_supReduceEmbOfEq c₁ c₂ hr] at hxsup
  obtain ⟨v, hv⟩ := hxsup; exact ⟨v, (hiff v).mpr (hv ▸ hx), hv⟩

private lemma supReduceEmbOfEq_apply_eq {n r q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q))
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)
    (v : Fin (r + (freeP c₁ c₂).card) → Fin q) :
    supReduceEmbOfEq c₁ c₂ hr v = supReduceEmb c₁ c₂ (fun j ↦ v ⟨j.1, by omega⟩) := by
  dsimp [supReduceEmbOfEq]; exact congrArg (supReduceEmb c₁ c₂) (funext fun j ↦ rfl)

private lemma map_supReduceEmbOfEq_c₁ {n k' d' q : ℕ} [NeZero q]
    (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) (hk : k' = (freeA c₁ c₂).card)
    (hr : k' + ((freeB c₁ c₂).card + d') =
      (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    (liftPow (p := (freeP c₁ c₂).card)
        (prefixStarCube k' ((freeB c₁ c₂).card + d') q).vertFinset).map
      (supReduceEmbOfEq c₁ c₂ hr).toEmbedding = c₁.vertFinset := by
  subst hk
  refine map_supReduceEmbOfEq_eq_of_iff hr _ le_sup_left fun v ↦ ?_
  rw [supReduceEmbOfEq_apply_eq, supReduceEmb_mem_c₁_iff, mem_liftPow,
    HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube]
  exact ⟨fun hv j hj ↦ hv ⟨j.1, by omega⟩ hj, fun hv j hj ↦ hv ⟨j.1, by omega⟩ hj⟩

private lemma map_supReduceEmbOfEq_c₂_zero {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd0 : c₁.subcubeDist c₂ = 0) :
    (liftPow (p := (freeP c₁ c₂).card)
        (suffixStarCube (freeA c₁ c₂).card (freeB c₁ c₂).card q).vertFinset).map
      (supReduceEmbOfEq c₁ c₂ (by omega)).toEmbedding = c₂.vertFinset := by
  refine map_supReduceEmbOfEq_eq_of_iff (by omega) _ le_sup_right fun v ↦ ?_
  rw [supReduceEmbOfEq_apply_eq, supReduceEmb_mem_c₂_iff, mem_liftPow,
    HammingSubcube.mem_vertFinset_iff, mem_verts_suffixStarCube]
  exact ⟨fun hv ↦ ⟨fun j hj ↦ hv ⟨j.1, by omega⟩ hj, fun j _ ↦ by exfalso; have := j.isLt; omega⟩,
    fun ⟨hvA, _⟩ j hj ↦ hvA ⟨j.1, by omega⟩ hj⟩

private lemma confD_swap_ne_zero {n q : ℕ} [NeZero q] {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (j : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card))
    (hj1 : (freeA c₁ c₂).card + (freeB c₁ c₂).card ≤ j.1)
    (hj2 : j.1 < (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂) :
    Equiv.swap (0 : Fin q) ((c₁ (freeEquiv c₁ c₂ j).1).getD 0)
      ((c₂ (freeEquiv c₁ c₂ j).1).getD 0) ≠ 0 := by
  have hD := freeEquiv_mem_confD_of_lt c₁ c₂ hj1 hj2
  simp only [confD, Finset.mem_filter, Finset.mem_univ, true_and] at hD
  cases hc1 : c₁ (freeEquiv c₁ c₂ j).1 with
  | none => exact absurd hc1 hD.1
  | some a =>
    cases hc2 : c₂ (freeEquiv c₁ c₂ j).1 with
    | none => exact absurd hc2 hD.2.1
    | some b =>
      have hab : a ≠ b := fun h ↦ hD.2.2 (by rw [hc1, hc2, h])
      intro heq; dsimp at heq
      exact hab ((Equiv.swap (0 : Fin q) a).injective (by simpa using heq)).symm

private lemma map_supReduceEmbOfEq_c₂_one {n k' q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hk : k' = (freeA c₁ c₂).card)
    (hd1 : c₁.subcubeDist c₂ = 1) :
    ∃ a : Fin q, a ≠ 0 ∧
      (liftPow (p := (freeP c₁ c₂).card)
          (middleStarCubeOne k' (freeB c₁ c₂).card q a).vertFinset).map
        (supReduceEmbOfEq c₁ c₂ (by omega)).toEmbedding = c₂.vertFinset := by
  subst hk
  let j₀ : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) := ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩
  let a : Fin q :=
    Equiv.swap 0 ((c₁ (freeEquiv c₁ c₂ j₀).1).getD 0) ((c₂ (freeEquiv c₁ c₂ j₀).1).getD 0)
  refine ⟨a, confD_swap_ne_zero j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega), ?_⟩
  refine map_supReduceEmbOfEq_eq_of_iff (by omega) _ le_sup_right fun v ↦ ?_
  rw [supReduceEmbOfEq_apply_eq, supReduceEmb_mem_c₂_iff, mem_liftPow,
    HammingSubcube.mem_vertFinset_iff, mem_verts_middleStarCubeOne]
  constructor
  · rintro ⟨hA, hlast⟩
    refine ⟨fun j hj ↦ hA ⟨j.1, by omega⟩ hj, fun j hj ↦ ?_⟩
    have hjeq : Fin.castAdd (freeP c₁ c₂).card j = j₀ := by ext; dsimp [j₀]; have := j.isLt; omega
    rwa [hjeq]
  · rintro ⟨hA, hD⟩
    refine ⟨fun j hj ↦ hA ⟨j.1, by omega⟩ hj, ?_⟩
    have h := hD ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩ le_rfl
    rwa [show Fin.castAdd (freeP c₁ c₂).card
      (⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩ :
        Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)) = j₀ from rfl] at h

private lemma map_supReduceEmbOfEq_c₂_two {n k' q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hk : k' = (freeA c₁ c₂).card)
    (hd2 : c₁.subcubeDist c₂ = 2) :
    ∃ a b : Fin q, a ≠ 0 ∧ b ≠ 0 ∧
      (liftPow (p := (freeP c₁ c₂).card)
          (middleStarCubeTwo k' (freeB c₁ c₂).card q a b).vertFinset).map
        (supReduceEmbOfEq c₁ c₂ (by omega)).toEmbedding = c₂.vertFinset := by
  subst hk
  let j₀ : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) := ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩
  let j₁ : Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂ +
      (freeP c₁ c₂).card) := ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card + 1, by omega⟩
  let a : Fin q :=
    Equiv.swap 0 ((c₁ (freeEquiv c₁ c₂ j₀).1).getD 0) ((c₂ (freeEquiv c₁ c₂ j₀).1).getD 0)
  let b : Fin q :=
    Equiv.swap 0 ((c₁ (freeEquiv c₁ c₂ j₁).1).getD 0) ((c₂ (freeEquiv c₁ c₂ j₁).1).getD 0)
  refine ⟨a, b, confD_swap_ne_zero j₀ (by dsimp [j₀]; omega) (by dsimp [j₀]; omega),
    confD_swap_ne_zero j₁ (by dsimp [j₁]; omega) (by dsimp [j₁]; omega), ?_⟩
  refine map_supReduceEmbOfEq_eq_of_iff (by omega) _ le_sup_right fun v ↦ ?_
  rw [supReduceEmbOfEq_apply_eq, supReduceEmb_mem_c₂_iff, mem_liftPow,
    HammingSubcube.mem_vertFinset_iff, mem_verts_middleStarCubeTwo]
  constructor
  · rintro ⟨hA, ha', hb'⟩
    refine ⟨fun j hj ↦ hA ⟨j.1, by omega⟩ hj, fun j hj ↦ ?_⟩
    have hj_cases : j.1 = (freeA c₁ c₂).card + (freeB c₁ c₂).card ∨
        j.1 = (freeA c₁ c₂).card + (freeB c₁ c₂).card + 1 := by have := j.isLt; omega
    rcases hj_cases with hj0 | hj1
    · rwa [show Fin.castAdd (freeP c₁ c₂).card j = j₀ by ext; exact hj0]
    · rwa [show Fin.castAdd (freeP c₁ c₂).card j = j₁ by ext; exact hj1]
  · rintro ⟨hA, hD⟩
    refine ⟨fun j hj ↦ hA ⟨j.1, by omega⟩ hj, ?_, ?_⟩
    · have h := hD ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩ le_rfl
      rwa [show Fin.castAdd (freeP c₁ c₂).card
        (⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card, by omega⟩ :
          Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)) = j₀ from rfl] at h
    · have h := hD ⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card + 1, by omega⟩ (Nat.le_succ _)
      rwa [show Fin.castAdd (freeP c₁ c₂).card
        (⟨(freeA c₁ c₂).card + (freeB c₁ c₂).card + 1, by omega⟩ :
          Fin ((freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)) = j₁ from rfl] at h

private lemma vertFinset_sup_subset_of_reduction {n r q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)
    {S₀ T₀ : Finset (Fin r → Fin q)}
    (hS : (liftPow (p := (freeP c₁ c₂).card) S₀).map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding =
      c₁.vertFinset)
    (hT : (liftPow (p := (freeP c₁ c₂).card) T₀).map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding =
      c₂.vertFinset)
    {t : ℕ}
    (hsub : ∀ x : Fin r → Fin q,
      x ∈ (uniformHammingGraph r q).neighborBootstrapSet 2 (S₀ ∪ T₀) t) :
    (c₁ ⊔ c₂).vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapSet 2 (c₁.vertFinset ∪ c₂.vertFinset) t := by
  have hunion :
      (liftPow (p := (freeP c₁ c₂).card) (S₀ ∪ T₀)).map
        (supReduceEmbOfEq c₁ c₂ hr).toEmbedding = c₁.vertFinset ∪ c₂.vertFinset := by
    rw [liftPow_union, Finset.map_union, hS, hT]
  have hfull : (uniformHammingGraph r q).neighborBootstrapSet 2 (S₀ ∪ T₀) t = Finset.univ := by
    ext x; simp [hsub x]
  rw [← map_univ_supReduceEmbOfEq c₁ c₂ hr, ← liftPow_univ (r := r) (p := (freeP c₁ c₂).card),
    ← hfull, ← neighborBootstrapSet_liftPow, ← hunion]
  rw [Embedding.map_neighborBootstrapSet_of_isNeighborClosed (supReduceEmbOfEq c₁ c₂ hr)
    (isNeighborClosed_map_univ_supReduceEmbOfEq c₁ c₂ hr)]

end SubcubeReduction

section UpperBound

/-- If `c₁.subcubeDist c₂ ≤ 2`, then `(c₁ ⊔ c₂).vertFinset` is infected within
`(c₁ ⊔ c₂).dim - p + c₁.subcubeDist c₂ - 1` steps from `c₁.vertFinset ∪ c₂.vertFinset`, where
`p` is the number of commonly free coordinates. -/
theorem vertFinset_sup_subset_neighborBootstrapSet_union {n q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd : c₁.subcubeDist c₂ ≤ 2) :
    (c₁ ⊔ c₂).vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapSet 2 (c₁.vertFinset ∪ c₂.vertFinset)
        ((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1) := by
  by_cases h12 : c₁ ≤ c₂
  · rw [sup_eq_right.mpr h12]
    exact Finset.subset_union_right.trans (subset_neighborBootstrapSet 2 _ _)
  · by_cases h21 : c₂ ≤ c₁
    · rw [sup_eq_left.mpr h21]
      exact Finset.subset_union_left.trans (subset_neighborBootstrapSet 2 _ _)
    · let k' := (freeA c₁ c₂).card
      let l' := (freeB c₁ c₂).card
      let p := (freeP c₁ c₂).card
      let d := c₁.subcubeDist c₂
      have hp : p = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
      have hdim : (c₁ ⊔ c₂).dim = k' + l' + d + p := dim_sup_eq_cards c₁ c₂
      have htime_eq : (c₁ ⊔ c₂).dim - p + d - 1 = k' + l' + 2 * d - 1 := by omega
      rw [← hp, htime_eq]
      have hA_pos := pos_card_freeA_add_dist_of_not_le h12
      have hB_pos := pos_card_freeA_add_dist_of_not_le h21
      have hfreeB_eq : (freeA c₂ c₁).card = l' := by
        simp only [l', freeA, freeB]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      have hdist_comm : c₂.subcubeDist c₁ = d := HammingSubcube.subcubeDist_comm c₂ c₁
      have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hd_cases with hd0 | hd1 | hd2
      · have hk_pos : 1 ≤ k' := by omega
        have hl_pos : 1 ≤ l' := by omega
        refine vertFinset_sup_subset_of_reduction (by omega)
          (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 0) rfl (by omega))
          (map_supReduceEmbOfEq_c₂_zero hd0) fun x ↦ ?_
        apply mem_neighborBootstrapSet_prefix_suffix_of_weight_le
        have hwx := weight_le x
        omega
      · obtain ⟨a, ha, hc2_map⟩ := map_supReduceEmbOfEq_c₂_one rfl hd1
        refine vertFinset_sup_subset_of_reduction (by omega)
          (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 1) rfl (by omega)) hc2_map fun x ↦ ?_
        rw [show k' + l' + 2 * d - 1 = k' + l' + 1 by omega]
        refine mem_neighborBootstrapSet_prefix_middleOne ha (by omega) ?_
        by_cases hpre : ∀ m : Fin (k' + l' + 1), m.1 < k' + l' → x m = 0
        · exact Or.inl hpre
        · right
          push Not at hpre
          obtain ⟨m₀, hm₀_lt, hm₀_ne⟩ := hpre
          let j := x (Fin.last (k' + l'))
          have h1 : 1 ≤ weightSuffix (d := 1) (by omega) (fun _ ↦ j) x :=
            Nat.succ_le_of_lt
              (weightSuffix_pos_iff.mpr ⟨suffix_one_iff.mpr rfl, m₀, by omega, hm₀_ne⟩)
          have hle := weightSuffix_le (d := 1) (by omega) (fun _ ↦ j) x
          by_cases hj : j = 0 ∨ j = a
          · exact Or.inl ⟨j, hj, h1, by omega⟩
          · push Not at hj
            exact Or.inr ⟨j, hj.1, hj.2, h1, by omega⟩
      · obtain ⟨a, b, ha, hb, hc2_map⟩ := map_supReduceEmbOfEq_c₂_two rfl hd2
        refine vertFinset_sup_subset_of_reduction (by omega)
          (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 2) rfl (by omega)) hc2_map fun x ↦ ?_
        rw [show k' + l' + 2 * d - 1 = k' + l' + 3 by omega]
        refine mem_neighborBootstrapSet_prefix_middleTwo ha hb (by omega) ?_
        by_cases hpre : ∀ m : Fin (k' + l' + 2), m.1 < k' + l' → x m = 0
        · exact Or.inl ⟨hpre, Or.inl (by omega)⟩
        · right
          push Not at hpre
          obtain ⟨m₀, hm₀_lt, hm₀_ne⟩ := hpre
          let u := x ⟨k' + l', by omega⟩
          let v := x ⟨k' + l' + 1, by omega⟩
          have h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![u, v] x :=
            Nat.succ_le_of_lt
              (weightSuffix_pos_iff.mpr ⟨suffix_two_iff.mpr ⟨rfl, rfl⟩, m₀, by omega, hm₀_ne⟩)
          have hle := weightSuffix_le (d := 2) (by omega) ![u, v] x
          by_cases hu0 : u = 0
          · by_cases hvb : v = b
            · left; rw [hu0, hvb] at h1 hle; exact ⟨h1, by omega⟩
            · right; right; left; rw [hu0] at h1 hle; exact ⟨v, hvb, h1, by omega⟩
          · by_cases hua : u = a
            · by_cases hv0 : v = 0
              · right; left; rw [hua, hv0] at h1 hle; exact ⟨h1, by omega⟩
              · right; right; right; right; left; rw [hua] at h1 hle; exact ⟨v, hv0, h1, by omega⟩
            · by_cases hv0 : v = 0
              · right; right; right; left; rw [hv0] at h1 hle; exact ⟨u, hua, h1, by omega⟩
              · by_cases hvb : v = b
                · right; right; right; right; right; left
                  rw [hvb] at h1 hle; exact ⟨u, hu0, h1, by omega⟩
                · right; right; right; right; right; right
                  exact ⟨u, v, hu0, hua, hv0, hvb, h1, by omega⟩

end UpperBound

section DegenerateLower

private def zeroWeight {n q : ℕ} [NeZero q] (l : ℕ) (x : Fin n → Fin q) : ℕ :=
  #{p : Fin n | p.1 < l ∧ x p ≠ 0}

private lemma zeroWeight_le_update_add_one {n q : ℕ} [NeZero q] (l : ℕ)
    (x : Fin n → Fin q) (p : Fin n) (y : Fin q) :
    zeroWeight l x ≤ zeroWeight l (Function.update x p y) + 1 := by
  classical
  have hsub : (Finset.univ.filter fun r : Fin n ↦ r.1 < l ∧ x r ≠ 0) ⊆
      insert p (Finset.univ.filter fun r : Fin n ↦ r.1 < l ∧ Function.update x p y r ≠ 0) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hr ⊢
    by_cases hrp : r = p
    · exact Or.inl hrp
    · exact Or.inr ⟨hr.1, by simpa [Function.update_of_ne hrp] using hr.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma zeroWeight_update_ge {n q : ℕ} [NeZero q] {l : ℕ} {x : Fin n → Fin q}
    {p : Fin n} (hp : l ≤ p.1) (y : Fin q) :
    zeroWeight l (Function.update x p y) = zeroWeight l x := by
  rw [zeroWeight, zeroWeight]; refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hrl : r.1 < l
  · simp [hrl, Function.update_of_ne (fun h ↦ by subst h; omega : r ≠ p)]
  · simp [hrl]

private lemma update_eq_of_adj_at {ι α : Type*} [DecidableEq ι] {x w : ι → α} (p : ι)
    (heq : ∀ r, r ≠ p → x r = w r) : w = Function.update x p (w p) := by
  funext r; by_cases hr : r = p
  · subst hr; simp
  · simp [hr, (heq r hr).symm]

private lemma not_mem_step_of_adj_subset_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {x : V} (hx : x ∉ S)
    (huniq : ∃ y : V, ∀ w ∈ S, G.Adj x w → w = y) : x ∉ G.neighborBootstrapStep 2 S := by
  classical
  obtain ⟨y, hy⟩ := huniq; rw [mem_neighborBootstrapStep]; push Not; refine ⟨hx, ?_⟩
  have hle : #{w ∈ S | G.Adj x w} ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact (hy w₁ hw₁.1 hw₁.2).trans (hy w₂ hw₂.1 hw₂.2).symm
  omega

private def Q₁ {l q : ℕ} [NeZero q] (a : Fin q) (t : ℕ) (x : Fin (0 + l + 1) → Fin q) : Prop :=
  x (Fin.last (0 + l)) = a ∨ (x (Fin.last (0 + l)) = 0 ∧ zeroWeight l x ≤ t) ∨
    zeroWeight l x + 1 ≤ t

private lemma q₁_mono {l q t : ℕ} [NeZero q] {a : Fin q} {x : Fin (0 + l + 1) → Fin q}
    (h : Q₁ a t x) : Q₁ a (t + 1) x := by
  rcases h with ha | ⟨h0, hw⟩ | hw
  · exact Or.inl ha
  · exact Or.inr (Or.inl ⟨h0, by omega⟩)
  · exact Or.inr (Or.inr (by omega))

private lemma mem_neighborBootstrapSet_zero_middleOne_imp_Q₁ {l q : ℕ} [NeZero q] (a : Fin q) :
    ∀ t : ℕ, ∀ x ∈ (uniformHammingGraph (0 + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube 0 (l + 1) q).vertFinset ∪ (middleStarCubeOne 0 l q a).vertFinset) t,
      Q₁ a t x := by
  intro t; induction t with
  | zero =>
    intro x hx
    rw [neighborBootstrapSet_zero, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
      HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube, mem_verts_middleStarCubeOne]
      at hx
    rcases hx with hS | ⟨_, hlast⟩
    · refine Or.inr (Or.inl ⟨hS (Fin.last (0 + l)) (Nat.zero_le _), ?_⟩)
      have hemp : (Finset.univ.filter fun p : Fin (0 + l + 1) ↦ p.1 < l ∧ x p ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hp.2 (hS p (Nat.zero_le _))
      simp [zeroWeight, hemp]
    · exact Or.inl hlast
  | succ t ih =>
    intro x hx; rw [neighborBootstrapSet_succ, mem_neighborBootstrapStep] at hx
    rcases hx with hx | hcard
    · exact q₁_mono (ih x hx)
    · by_contra hnot
      have hx_not : x ∉ (uniformHammingGraph (0 + l + 1) q).neighborBootstrapSet 2
          ((prefixStarCube 0 (l + 1) q).vertFinset ∪ (middleStarCubeOne 0 l q a).vertFinset) t :=
        fun h ↦ hnot (q₁_mono (ih x h))
      have hne_a : x (Fin.last (0 + l)) ≠ a := fun h ↦ hnot (Or.inl h)
      have hnot_0 : x (Fin.last (0 + l)) = 0 → t + 2 ≤ zeroWeight l x := fun h0 ↦ by
        by_contra! hle; exact hnot (Or.inr (Or.inl ⟨h0, by omega⟩))
      have hnot_w : t + 1 ≤ zeroWeight l x := by
        by_contra! hle; exact hnot (Or.inr (Or.inr (by omega)))
      have hstep : x ∉ (uniformHammingGraph (0 + l + 1) q).neighborBootstrapStep 2
          ((uniformHammingGraph (0 + l + 1) q).neighborBootstrapSet 2
            ((prefixStarCube 0 (l + 1) q).vertFinset ∪
              (middleStarCubeOne 0 l q a).vertFinset) t) := by
        refine not_mem_step_of_adj_subset_singleton hx_not
          ⟨Function.update x (Fin.last (0 + l)) a, fun y hy hadj ↦ ?_⟩
        have hyQ := ih y hy
        rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
        have hyupd := update_eq_of_adj_at p heq
        by_cases hpl : p = Fin.last (0 + l)
        · subst hpl
          have hyz : zeroWeight l y = zeroWeight l x := by
            rw [hyupd]; exact zeroWeight_update_ge (by simp) _
          rcases hyQ with hya | ⟨_, hyw⟩ | hyw <;> [rwa [← hya]; omega; omega]
        · have hylast : y (Fin.last (0 + l)) = x (Fin.last (0 + l)) := (heq _ (Ne.symm hpl)).symm
          have hyz := zeroWeight_le_update_add_one l x p (y p); rw [← hyupd] at hyz
          rcases hyQ with hya | ⟨hy0, hyw⟩ | hyw
          · exact absurd (hylast.symm.trans hya) hne_a
          · have := hnot_0 (hylast.symm.trans hy0); omega
          · omega
      rw [mem_neighborBootstrapStep] at hstep; exact hstep (Or.inr hcard)

/-- Degenerate `k = 0`, `d = 1` lower bound: if `j ∉ {0, a}`, and `x` ends with `j` and
has at least `t` nonzero coordinates in `[0, l)`, then `x ∉ neighborBootstrapSet 2 (S ∪ T) t`. -/
theorem not_mem_neighborBootstrapSet_zero_middleOne
    {l q : ℕ} [NeZero q] {a j : Fin q} (hj0 : j ≠ 0) (hja : j ≠ a)
    {t : ℕ} {x : Fin (0 + l + 1) → Fin q}
    (ht : t ≤ #{p : Fin (0 + l + 1) | p.1 < l ∧ x p ≠ 0})
    (hx : x (Fin.last (0 + l)) = j) :
    x ∉ (uniformHammingGraph (0 + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube 0 (l + 1) q).vertFinset ∪ (middleStarCubeOne 0 l q a).vertFinset) t := by
  intro hmem
  rcases mem_neighborBootstrapSet_zero_middleOne_imp_Q₁ a t x hmem with h1 | ⟨h2, _⟩ | h3
  · exact hja (hx.symm.trans h1)
  · exact hj0 (hx.symm.trans h2)
  · change zeroWeight l x + 1 ≤ t at h3; change t ≤ zeroWeight l x at ht; omega

private abbrev zIdxFst (l : ℕ) : Fin (0 + l + 2) := ⟨0 + l, by omega⟩
private abbrev zIdxSnd (l : ℕ) : Fin (0 + l + 2) := ⟨0 + l + 1, by omega⟩

private def Q₂ {l q : ℕ} [NeZero q] (a b : Fin q) (t : ℕ) (x : Fin (0 + l + 2) → Fin q) :
    Prop :=
  (zeroWeight l x = 0 ∧ x (zIdxFst l) = 0 ∧ x (zIdxSnd l) = 0) ∨
  (x (zIdxFst l) = a ∧ x (zIdxSnd l) = b) ∨
  (zeroWeight l x + 1 ≤ t ∧
    ((x (zIdxFst l) = 0 ∧ x (zIdxSnd l) = b) ∨ (x (zIdxFst l) = a ∧ x (zIdxSnd l) = 0))) ∨
  (zeroWeight l x + 2 ≤ t ∧
    (x (zIdxFst l) = 0 ∨ x (zIdxFst l) = a ∨ x (zIdxSnd l) = 0 ∨ x (zIdxSnd l) = b)) ∨
  (zeroWeight l x + 3 ≤ t)

private lemma q₂_mono {l q t : ℕ} [NeZero q] {a b : Fin q} {x : Fin (0 + l + 2) → Fin q}
    (h : Q₂ a b t x) : Q₂ a b (t + 1) x := by
  rcases h with h1 | h2 | ⟨hw, h3⟩ | ⟨hw, h4⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private lemma eq_zero_of_zeroWeight_zero {l q : ℕ} [NeZero q] {w : Fin (0 + l + 2) → Fin q}
    (hz : zeroWeight l w = 0) (hw1 : w (zIdxFst l) = 0) (hw2 : w (zIdxSnd l) = 0) :
    w = fun _ ↦ 0 := by
  funext r
  by_cases hrl : r.1 < l
  · by_contra hr0
    have hmem : r ∈ Finset.univ.filter fun p : Fin (0 + l + 2) ↦ p.1 < l ∧ w p ≠ 0 := by
      simp [hrl, hr0]
    rw [zeroWeight, Finset.card_eq_zero] at hz; rw [hz] at hmem; simp at hmem
  · have := r.isLt
    by_cases hre : r.1 = l
    · exact (Fin.ext (by dsimp; omega) : r = zIdxFst l) ▸ hw1
    · exact (Fin.ext (by dsimp; omega) : r = zIdxSnd l) ▸ hw2

private lemma mem_neighborBootstrapSet_zero_middleTwo_imp_Q₂ {l q : ℕ} [NeZero q]
    {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ t : ℕ, ∀ x ∈ (uniformHammingGraph (0 + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube 0 (l + 2) q).vertFinset ∪ (middleStarCubeTwo 0 l q a b).vertFinset) t,
      Q₂ a b t x := by
  intro t; induction t with
  | zero =>
    intro x hx
    rw [neighborBootstrapSet_zero, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
      HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube, mem_verts_middleStarCubeTwo]
      at hx
    rcases hx with hS | ⟨_, h1, h2⟩
    · refine Or.inl ⟨?_, hS (zIdxFst l) (Nat.zero_le _), hS (zIdxSnd l) (Nat.zero_le _)⟩
      have hemp : (Finset.univ.filter fun p : Fin (0 + l + 2) ↦ p.1 < l ∧ x p ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hp.2 (hS p (Nat.zero_le _))
      simp [zeroWeight, hemp]
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  | succ t ih =>
    intro x hx; rw [neighborBootstrapSet_succ, mem_neighborBootstrapStep] at hx
    rcases hx with hx | hcard
    · exact q₂_mono (ih x hx)
    · by_contra hnot
      have hx_not : x ∉ (uniformHammingGraph (0 + l + 2) q).neighborBootstrapSet 2
          ((prefixStarCube 0 (l + 2) q).vertFinset ∪
            (middleStarCubeTwo 0 l q a b).vertFinset) t := fun h ↦ hnot (q₂_mono (ih x h))
      have hnot0 : ¬ (zeroWeight l x = 0 ∧ x (zIdxFst l) = 0 ∧ x (zIdxSnd l) = 0) :=
        fun h ↦ hnot (Or.inl h)
      have hnotab : ¬ (x (zIdxFst l) = a ∧ x (zIdxSnd l) = b) := fun h ↦ hnot (Or.inr (Or.inl h))
      have hnot1 : (x (zIdxFst l) = 0 ∧ x (zIdxSnd l) = b) ∨
          (x (zIdxFst l) = a ∧ x (zIdxSnd l) = 0) → t + 1 ≤ zeroWeight l x := fun h ↦ by
        by_contra! hle; exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, h⟩)))
      have hnot2 : x (zIdxFst l) = 0 ∨ x (zIdxFst l) = a ∨
          x (zIdxSnd l) = 0 ∨ x (zIdxSnd l) = b → t ≤ zeroWeight l x := fun h ↦ by
        by_contra! hle; exact hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))))
      have hnot3 : t ≤ zeroWeight l x + 1 := by
        by_contra! hle; exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      let target : Fin (0 + l + 2) → Fin q :=
        if x (zIdxFst l) = 0 ∧ x (zIdxSnd l) = b then Function.update x (zIdxFst l) a
        else if x (zIdxFst l) = a then Function.update x (zIdxSnd l) b
        else if x (zIdxSnd l) = b then Function.update x (zIdxFst l) a
        else fun _ ↦ 0
      have hstep : x ∉ (uniformHammingGraph (0 + l + 2) q).neighborBootstrapStep 2
          ((uniformHammingGraph (0 + l + 2) q).neighborBootstrapSet 2
            ((prefixStarCube 0 (l + 2) q).vertFinset ∪
              (middleStarCubeTwo 0 l q a b).vertFinset) t) := by
        refine not_mem_step_of_adj_subset_singleton hx_not ⟨target, fun y hy hadj ↦ ?_⟩
        have hyQ := ih y hy
        rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
        have hyupd := update_eq_of_adj_at p heq
        have h12 : zIdxFst l ≠ zIdxSnd l := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        by_cases hp1 : p = zIdxFst l
        · subst hp1
          have hyz : zeroWeight l y = zeroWeight l x := by
            rw [hyupd]; exact zeroWeight_update_ge (by dsimp; omega) _
          have hy2 : y (zIdxSnd l) = x (zIdxSnd l) := (heq _ h12.symm).symm
          rcases hyQ with ⟨hyw, hy10, hy20⟩ | ⟨hy1a, hy2b⟩ | ⟨hyw, hy1⟩ | ⟨hyw, _⟩ | hyw
          · have hxv : x (zIdxSnd l) = 0 := hy2.symm.trans hy20
            have hx1_0 : x (zIdxFst l) ≠ 0 := fun h ↦ hnot0 ⟨hyz.symm.trans hyw, h, hxv⟩
            have hx2_b : x (zIdxSnd l) ≠ b := by rw [hxv]; exact hb.symm
            have hx1_a : x (zIdxFst l) ≠ a := fun h ↦ by have := hnot1 (Or.inr ⟨h, hxv⟩); omega
            rw [show target = fun _ ↦ 0 by simp [target, hx1_0, hx1_a, hx2_b]]
            exact eq_zero_of_zeroWeight_zero hyw hy10 hy20
          · have hxb : x (zIdxSnd l) = b := hy2.symm.trans hy2b
            by_cases hx0 : x (zIdxFst l) = 0
            · simp only [target, hx0, hxb, and_self, ↓reduceIte]; rwa [← hy1a]
            · have hxne_a : x (zIdxFst l) ≠ a := fun h ↦ hnotab ⟨h, hxb⟩
              simp only [target, hx0, hxb, and_true, ↓reduceIte, hxne_a]; rwa [← hy1a]
          · rcases hy1 with ⟨_, hy2b⟩ | ⟨_, hy20⟩
            · have := hnot2 (Or.inr (Or.inr (Or.inr (hy2.symm.trans hy2b)))); omega
            · have := hnot2 (Or.inr (Or.inr (Or.inl (hy2.symm.trans hy20)))); omega
          · omega
          · omega
        · by_cases hp2 : p = zIdxSnd l
          · subst hp2
            have hyz : zeroWeight l y = zeroWeight l x := by
              rw [hyupd]; exact zeroWeight_update_ge (by dsimp; omega) _
            have hy1 : y (zIdxFst l) = x (zIdxFst l) := (heq _ h12).symm
            rcases hyQ with ⟨hyw, hy10, hy20⟩ | ⟨hy1a, hy2b⟩ | ⟨hyw, hy1⟩ | ⟨hyw, _⟩ | hyw
            · have hxu : x (zIdxFst l) = 0 := hy1.symm.trans hy10
              have hx1_a : x (zIdxFst l) ≠ a := by rw [hxu]; exact ha.symm
              have hx2_b : x (zIdxSnd l) ≠ b := fun h ↦ by have := hnot1 (Or.inl ⟨hxu, h⟩); omega
              rw [show target = fun _ ↦ 0 by simp [target, hx1_a, hx2_b]]
              exact eq_zero_of_zeroWeight_zero hyw hy10 hy20
            · have hxa : x (zIdxFst l) = a := hy1.symm.trans hy1a
              simp only [target, hxa, ha, false_and, ↓reduceIte]; rwa [← hy2b]
            · rcases hy1 with ⟨hy10, _⟩ | ⟨hy1a, _⟩
              · have := hnot2 (Or.inl (hy1.symm.trans hy10)); omega
              · have := hnot2 (Or.inr (Or.inl (hy1.symm.trans hy1a))); omega
            · omega
            · omega
          · have hy1 : y (zIdxFst l) = x (zIdxFst l) := (heq _ (Ne.symm hp1)).symm
            have hy2 : y (zIdxSnd l) = x (zIdxSnd l) := (heq _ (Ne.symm hp2)).symm
            have hyz := zeroWeight_le_update_add_one l x p (y p); rw [← hyupd] at hyz
            rcases hyQ with ⟨hyw, hy10, hy20⟩ | ⟨hy1a, hy2b⟩ | ⟨hyw, hy1⟩ | ⟨hyw, hy2'⟩ | hyw
            · rw [show target = fun _ ↦ 0 by
                simp [target, hy1.symm.trans hy10, hy2.symm.trans hy20, ha.symm, hb.symm]]
              exact eq_zero_of_zeroWeight_zero hyw hy10 hy20
            · exact absurd ⟨hy1.symm.trans hy1a, hy2.symm.trans hy2b⟩ hnotab
            · rcases hy1 with ⟨hy10, hy2b⟩ | ⟨hy1a, hy20⟩
              · have := hnot1 (Or.inl ⟨hy1.symm.trans hy10, hy2.symm.trans hy2b⟩); omega
              · have := hnot1 (Or.inr ⟨hy1.symm.trans hy1a, hy2.symm.trans hy20⟩); omega
            · have hdisj : x (zIdxFst l) = 0 ∨ x (zIdxFst l) = a ∨
                  x (zIdxSnd l) = 0 ∨ x (zIdxSnd l) = b := by
                rcases hy2' with h | h | h | h
                · exact Or.inl (hy1.symm.trans h)
                · exact Or.inr (Or.inl (hy1.symm.trans h))
                · exact Or.inr (Or.inr (Or.inl (hy2.symm.trans h)))
                · exact Or.inr (Or.inr (Or.inr (hy2.symm.trans h)))
              have := hnot2 hdisj; omega
            · omega
      rw [mem_neighborBootstrapStep] at hstep; exact hstep (Or.inr hcard)

/-- Degenerate `k = 0`, `d = 2` lower bound: if `a, b ≠ 0`, `c ∉ {0, a}`, `d ∉ {0, b}`, and `x`
ends with `c d` and has at least `m` nonzero coordinates in `[0, l)`, then
`x ∉ neighborBootstrapSet 2 (S ∪ T) (m + 2)`. -/
theorem not_mem_neighborBootstrapSet_zero_middleTwo
    {l q : ℕ} [NeZero q] {a b c d : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc0 : c ≠ 0) (hca : c ≠ a) (hd0 : d ≠ 0) (hdb : d ≠ b)
    {m : ℕ} {x : Fin (0 + l + 2) → Fin q}
    (hm : m ≤ #{p : Fin (0 + l + 2) | p.1 < l ∧ x p ≠ 0})
    (hc : x ⟨0 + l, by omega⟩ = c) (hd : x ⟨0 + l + 1, by omega⟩ = d) :
    x ∉ (uniformHammingGraph (0 + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube 0 (l + 2) q).vertFinset ∪ (middleStarCubeTwo 0 l q a b).vertFinset)
      (m + 2) := by
  intro hmem
  rcases mem_neighborBootstrapSet_zero_middleTwo_imp_Q₂ ha hb (m + 2) x hmem with
    ⟨_, hc', _⟩ | ⟨hc', _⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | h5
  · exact hc0 (hc.symm.trans hc')
  · exact hca (hc.symm.trans hc')
  · rcases h3 with ⟨hc', _⟩ | ⟨hc', _⟩ <;> [exact hc0 (hc.symm.trans hc');
      exact hca (hc.symm.trans hc')]
  · rcases h4 with h | h | h | h <;> [exact hc0 (hc.symm.trans h); exact hca (hc.symm.trans h);
      exact hd0 (hd.symm.trans h); exact hdb (hd.symm.trans h)]
  · change zeroWeight l x + 3 ≤ m + 2 at h5; change m ≤ zeroWeight l x at hm; omega

end DegenerateLower

section ExactTime

private lemma not_le_of_dim_lt_sup {n q : ℕ} {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (h : c₂.dim < (c₁ ⊔ c₂).dim) : ¬ c₁ ≤ c₂ := fun hle ↦ by
  rw [sup_eq_right.mpr hle] at h; exact lt_irrefl _ h

private lemma exists_ne_zero_ne {q : ℕ} [NeZero q] (hq : 3 ≤ q) (a : Fin q) :
    ∃ j : Fin q, j ≠ 0 ∧ j ≠ a := by
  have hcard : 0 < (Finset.univ \ ({0, a} : Finset (Fin q))).card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin q)) {0, a}
    have h2 : (Finset.univ ∩ ({0, a} : Finset (Fin q))).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and] at hj
  push Not at hj; exact ⟨j, hj.1, hj.2⟩

private lemma card_filter_lt_eq {n m q : ℕ} [NeZero q] (hm : m ≤ n) {x : Fin n → Fin q}
    (hx : ∀ p : Fin n, p.1 < m → x p ≠ 0) : #{p : Fin n | p.1 < m ∧ x p ≠ 0} = m := by
  refine (Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Finset.mem_filter.mp hp).2.1))
    (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ ?_).trans (Finset.card_range m)
  rw [Finset.mem_range] at hr
  exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hx ⟨r, by omega⟩ hr⟩, rfl⟩

private lemma le_neighborBootstrapTime_of_mem_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {t : ℕ} (ht : 1 ≤ t) {x : V}
    (hmem : x ∈ G.neighborBootstrapSet 2 S t)
    (hnot : x ∉ G.neighborBootstrapSet 2 S (t - 1)) : t ≤ G.neighborBootstrapTime 2 S := by
  by_contra! hlt
  have heq : G.neighborBootstrapSet 2 S (t - 1) = G.neighborBootstrapClosure 2 S := by
    rw [neighborBootstrapSet_eq_of_neighborBootstrapTime_le (by omega),
      neighborBootstrapSet_neighborBootstrapTime]
  exact hnot (heq ▸ neighborBootstrapSet_subset_neighborBootstrapClosure 2 S t hmem)

private lemma exactTime_of_reduction {n r q : ℕ} [NeZero q]
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd : c₁.subcubeDist c₂ ≤ 2)
    (hr : r = (freeA c₁ c₂).card + (freeB c₁ c₂).card + c₁.subcubeDist c₂)
    {S₀ T₀ : Finset (Fin r → Fin q)}
    (hS : (liftPow (p := (freeP c₁ c₂).card) S₀).map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding =
      c₁.vertFinset)
    (hT : (liftPow (p := (freeP c₁ c₂).card) T₀).map (supReduceEmbOfEq c₁ c₂ hr).toEmbedding =
      c₂.vertFinset)
    (ht_pos : 1 ≤ (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
      c₁.subcubeDist c₂ - 1)
    {x : Fin r → Fin q}
    (hx_not : x ∉ (uniformHammingGraph r q).neighborBootstrapSet 2 (S₀ ∪ T₀)
      (((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1) -
        1)) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have hsub := vertFinset_sup_subset_neighborBootstrapSet_union (n := n) (q := q) hd
  have hcl := neighborBootstrapClosure_union_subcube_eq_sup (n := n) (q := q) hd
  have hle : (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) ≤
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
    rw [← neighborBootstrapSet_eq_closure_iff, hcl]
    exact Finset.Subset.antisymm
      (by rw [← hcl]; exact neighborBootstrapSet_subset_neighborBootstrapClosure 2 _ _) hsub
  have hunion : (liftPow (p := (freeP c₁ c₂).card) (S₀ ∪ T₀)).map
      (supReduceEmbOfEq c₁ c₂ hr).toEmbedding = c₁.vertFinset ∪ c₂.vertFinset := by
    rw [liftPow_union, Finset.map_union, hS, hT]
  have htime : (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (uniformHammingGraph r q).neighborBootstrapTime 2 (S₀ ∪ T₀) := by
    rw [← hunion, Embedding.neighborBootstrapTime_map_of_isNeighborClosed
      (supReduceEmbOfEq c₁ c₂ hr) (isNeighborClosed_map_univ_supReduceEmbOfEq c₁ c₂ hr),
      neighborBootstrapTime_liftPow]
  let y : Fin (r + (freeP c₁ c₂).card) → Fin q := fun j ↦ if h : j.1 < r then x ⟨j.1, h⟩ else 0
  have hymem : (supReduceEmbOfEq c₁ c₂ hr) y ∈ (c₁ ⊔ c₂).vertFinset := by
    rw [← map_univ_supReduceEmbOfEq c₁ c₂ hr]
    exact Finset.mem_map.mpr ⟨y, Finset.mem_univ y, rfl⟩
  have hy_set := hsub hymem
  rw [← hunion, Embedding.map_neighborBootstrapSet_of_isNeighborClosed (supReduceEmbOfEq c₁ c₂ hr)
    (isNeighborClosed_map_univ_supReduceEmbOfEq c₁ c₂ hr), neighborBootstrapSet_liftPow] at hy_set
  obtain ⟨y', hy', hy_eq⟩ := Finset.mem_map.mp hy_set
  have hy'_eq : y' = y := (supReduceEmbOfEq c₁ c₂ hr).injective hy_eq
  subst hy'_eq
  rw [mem_liftPow, show (fun i : Fin r ↦ y ⟨i.1, by omega⟩) = x by funext i; simp [y, i.isLt]]
    at hy'
  exact le_antisymm hle (htime ▸ le_neighborBootstrapTime_of_mem_not_mem ht_pos hy' hx_not)

private lemma freeA_swap_eq_freeB {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    (freeA c₂ c₁).card = (freeB c₁ c₂).card := by
  simp only [freeA, freeB]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm

private lemma freeP_comm_card {n q : ℕ} (c₁ c₂ : HammingSubcube (Fin n) (Fin q)) :
    #{i : Fin n | c₂ i = none ∧ c₁ i = none} = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := by
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm

/-- Exact percolation time in `lemma:summary` (`main.tex:618`) when `d = 0` and `2 ≤ q`. -/
theorem neighborBootstrapTime_union_subcube_eq_of_dist_zero {n q : ℕ} (hq : 2 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁ : c₁.dim < (c₁ ⊔ c₂).dim) (hc₂ : c₂.dim < (c₁ ⊔ c₂).dim)
    (hd : c₁.subcubeDist c₂ = 0) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} - 1 := by
  have : NeZero q := ⟨by omega⟩
  have h12 : ¬ c₁ ≤ c₂ := not_le_of_dim_lt_sup hc₂
  have h21 : ¬ c₂ ≤ c₁ := not_le_of_dim_lt_sup (by rwa [sup_comm])
  let k' := (freeA c₁ c₂).card; let l' := (freeB c₁ c₂).card
  have hA_pos : 1 ≤ k' := by have := pos_card_freeA_add_dist_of_not_le h12; omega
  have hB_pos : 1 ≤ l' := by
    have := pos_card_freeA_add_dist_of_not_le h21; rw [freeA_swap_eq_freeB] at this
    have := HammingSubcube.subcubeDist_comm c₂ c₁; omega
  have hdim := dim_sup_eq_cards c₁ c₂
  have hp : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
  have htime : (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
      c₁.subcubeDist c₂ - 1 = k' + l' - 1 := by omega
  have h10 : (⟨1, by omega⟩ : Fin q) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  let x : Fin (k' + l') → Fin q := fun _ ↦ ⟨1, by omega⟩
  have hwt : weight x = k' + l' := by
    rw [weight_def, Finset.filter_true_of_mem fun _ _ ↦ h10, Finset.card_univ, Fintype.card_fin]
  have htw : weightTwoBlock k' l' x = k' + l' := by
    rw [weightTwoBlock_eq_weight ⟨⟨0, by omega⟩, by dsimp; omega, h10⟩
      ⟨⟨k', by omega⟩, le_rfl, by dsimp; omega, h10⟩, hwt]
  have hx_not := not_mem_neighborBootstrapSet_prefix_suffix_of_weightTwoBlock
    (k := k') (l := l') (q := q) (t := (k' + l' - 1) - 1) (x := x) (by omega)
  simpa [hd] using exactTime_of_reduction (n := n) (r := k' + l') (q := q) (by omega) (by omega)
    (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 0) rfl (by omega)) (map_supReduceEmbOfEq_c₂_zero hd)
    (by omega) (by rw [htime]; exact hx_not)

private lemma neighborBootstrapTime_union_subcube_eq_of_dist_one_zero {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd1 : c₁.subcubeDist c₂ = 1) (hk0 : (freeA c₁ c₂).card = 0) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have : NeZero q := ⟨by omega⟩; let l' := (freeB c₁ c₂).card
  obtain ⟨a, _, hc2_map⟩ := map_supReduceEmbOfEq_c₂_one (k' := 0) hk0.symm hd1
  obtain ⟨j, hj0, hja⟩ := exists_ne_zero_ne hq a
  have h10 : (⟨1, by omega⟩ : Fin q) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  let x : Fin (0 + l' + 1) → Fin q := fun m ↦ if m.1 < l' then ⟨1, by omega⟩ else j
  have hzw : l' ≤ #{p : Fin (0 + l' + 1) | p.1 < l' ∧ x p ≠ 0} := by
    rw [card_filter_lt_eq (by omega) fun p hp ↦ by simp [x, hp, h10]]
  have hx_not := not_mem_neighborBootstrapSet_zero_middleOne hj0 hja hzw (by simp [x])
  have hdim := dim_sup_eq_cards c₁ c₂
  have hp : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
  have htime : ((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
      c₁.subcubeDist c₂ - 1) - 1 = l' := by omega
  exact exactTime_of_reduction (by omega) (by omega)
    (map_supReduceEmbOfEq_c₁ c₁ c₂ (k' := 0) (d' := 1) hk0.symm (by omega)) hc2_map (by omega)
    (by rw [htime]; exact hx_not)

private lemma neighborBootstrapTime_union_subcube_eq_of_dist_one_aux {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd1 : c₁.subcubeDist c₂ = 1) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have : NeZero q := ⟨by omega⟩
  by_cases hk0 : (freeA c₁ c₂).card = 0
  · exact neighborBootstrapTime_union_subcube_eq_of_dist_one_zero hq hd1 hk0
  · by_cases hl0 : (freeB c₁ c₂).card = 0
    · have h := neighborBootstrapTime_union_subcube_eq_of_dist_one_zero hq
        ((HammingSubcube.subcubeDist_comm c₂ c₁).trans hd1)
        ((freeA_swap_eq_freeB c₁ c₂).trans hl0)
      rwa [Finset.union_comm c₂.vertFinset c₁.vertFinset, sup_comm c₂ c₁,
        HammingSubcube.subcubeDist_comm c₂ c₁, freeP_comm_card] at h
    · let k' := (freeA c₁ c₂).card; let l' := (freeB c₁ c₂).card
      obtain ⟨a, ha, hc2_map⟩ := map_supReduceEmbOfEq_c₂_one rfl hd1
      obtain ⟨j, hj0, hja⟩ := exists_ne_zero_ne hq a
      have h10 : (⟨1, by omega⟩ : Fin q) ≠ 0 := by intro h; simpa using congrArg Fin.val h
      let x : Fin (k' + l' + 1) → Fin q := fun m ↦ if m.1 < k' + l' then ⟨1, by omega⟩ else j
      have hpre : ∃ i : Fin (k' + l' + 1), i.1 < k' ∧ x i ≠ 0 :=
        ⟨⟨0, by omega⟩, by dsimp; omega, by simp [x, show 0 < k' + l' by omega, h10]⟩
      have hsuf : ∀ r : Fin 1, x ⟨(k' + l' + 1) - 1 + r.1, by omega⟩ = j := fun r ↦ by
        obtain rfl : r = 0 := Fin.ext (by omega); simp [x]
      have hwp : weightPrefixSuffix (d := 1) (by omega) k' (fun _ ↦ j) x = k' + l' := by
        rw [weightPrefixSuffix_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpre, hsuf⟩ h]
        rw [show (k' + l' + 1) - 1 = k' + l' by omega]
        exact card_filter_lt_eq (by omega) fun p hp ↦ by simp [x, hp, h10]
      have hx_not := not_mem_neighborBootstrapSet_prefix_middleOne_of_ne ha (t := k' + l')
        (by omega) hj0 hja (x := x) (by omega)
      have hdim := dim_sup_eq_cards c₁ c₂
      have hp : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
      have htime : ((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
          c₁.subcubeDist c₂ - 1) - 1 = k' + l' := by omega
      exact exactTime_of_reduction (by omega) (by omega)
        (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 1) rfl (by omega)) hc2_map (by omega)
        (by rw [htime]; exact hx_not)

private lemma neighborBootstrapTime_union_subcube_eq_of_dist_two_zero {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hd2 : c₁.subcubeDist c₂ = 2) (hk0 : (freeA c₁ c₂).card = 0) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have : NeZero q := ⟨by omega⟩; let l' := (freeB c₁ c₂).card
  obtain ⟨a, b, ha, hb, hc2_map⟩ := map_supReduceEmbOfEq_c₂_two (k' := 0) hk0.symm hd2
  obtain ⟨u, hu0, hua⟩ := exists_ne_zero_ne hq a
  obtain ⟨v, hv0, hvb⟩ := exists_ne_zero_ne hq b
  have h10 : (⟨1, by omega⟩ : Fin q) ≠ 0 := by intro h; simpa using congrArg Fin.val h
  let x : Fin (0 + l' + 2) → Fin q :=
    fun m ↦ if m.1 < l' then ⟨1, by omega⟩ else if m.1 = l' then u else v
  have hzw : l' ≤ #{p : Fin (0 + l' + 2) | p.1 < l' ∧ x p ≠ 0} := by
    rw [card_filter_lt_eq (by omega) fun p hp ↦ by simp [x, hp, h10]]
  have hx_not := not_mem_neighborBootstrapSet_zero_middleTwo ha hb hu0 hua hv0 hvb hzw
    (by simp [x]) (by simp [x])
  have hdim := dim_sup_eq_cards c₁ c₂
  have hp : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
  have htime : ((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
      c₁.subcubeDist c₂ - 1) - 1 = l' + 2 := by omega
  exact exactTime_of_reduction (by omega) (by omega)
    (map_supReduceEmbOfEq_c₁ c₁ c₂ (k' := 0) (d' := 2) hk0.symm (by omega)) hc2_map (by omega)
    (by rw [htime]; exact hx_not)

private lemma neighborBootstrapTime_union_subcube_eq_of_dist_two_aux {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)} (hd2 : c₁.subcubeDist c₂ = 2) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have : NeZero q := ⟨by omega⟩
  by_cases hk0 : (freeA c₁ c₂).card = 0
  · exact neighborBootstrapTime_union_subcube_eq_of_dist_two_zero hq hd2 hk0
  · by_cases hl0 : (freeB c₁ c₂).card = 0
    · have h := neighborBootstrapTime_union_subcube_eq_of_dist_two_zero hq
        ((HammingSubcube.subcubeDist_comm c₂ c₁).trans hd2)
        ((freeA_swap_eq_freeB c₁ c₂).trans hl0)
      rwa [Finset.union_comm c₂.vertFinset c₁.vertFinset, sup_comm c₂ c₁,
        HammingSubcube.subcubeDist_comm c₂ c₁, freeP_comm_card] at h
    · let k' := (freeA c₁ c₂).card; let l' := (freeB c₁ c₂).card
      obtain ⟨a, b, ha, hb, hc2_map⟩ := map_supReduceEmbOfEq_c₂_two rfl hd2
      obtain ⟨u, hu0, hua⟩ := exists_ne_zero_ne hq a
      obtain ⟨v, hv0, hvb⟩ := exists_ne_zero_ne hq b
      have h10 : (⟨1, by omega⟩ : Fin q) ≠ 0 := by intro h; simpa using congrArg Fin.val h
      let x : Fin (k' + l' + 2) → Fin q :=
        fun m ↦ if m.1 < k' + l' then ⟨1, by omega⟩ else if m.1 = k' + l' then u else v
      have hpre : ∃ i : Fin (k' + l' + 2), i.1 < k' ∧ x i ≠ 0 :=
        ⟨⟨0, by omega⟩, by dsimp; omega, by simp [x, show 0 < k' + l' by omega, h10]⟩
      have hsuf : ∀ r : Fin 2, x ⟨(k' + l' + 2) - 2 + r.1, by omega⟩ = ![u, v] r := by
        intro r; fin_cases r <;> simp [x]
      have hwp : weightPrefixSuffix (d := 2) (by omega) k' ![u, v] x = k' + l' := by
        rw [weightPrefixSuffix_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpre, hsuf⟩ h]
        rw [show (k' + l' + 2) - 2 = k' + l' by omega]
        exact card_filter_lt_eq (by omega) fun p hp ↦ by simp [x, hp, h10]
      have hx_not := (not_mem_neighborBootstrapSet_prefix_middleTwo ha hb).2.2.2.2.2.2
        (k' + l' + 2) u v x (by omega) hu0 hua hv0 hvb (by omega)
      have hdim := dim_sup_eq_cards c₁ c₂
      have hp : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
      have htime : ((c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} +
          c₁.subcubeDist c₂ - 1) - 1 = k' + l' + 2 := by omega
      exact exactTime_of_reduction (by omega) (by omega)
        (map_supReduceEmbOfEq_c₁ c₁ c₂ (d' := 2) rfl (by omega)) hc2_map (by omega)
        (by rw [htime]; exact hx_not)

/-- Lemma `lemma:summary` (`main.tex:615--634`): for `3 ≤ q`, two subcubes `c₁, c₂` with
`c₁.dim < (c₁ ⊔ c₂).dim`, `c₂.dim < (c₁ ⊔ c₂).dim`, and `c₁.subcubeDist c₂ ≤ 2` satisfy
`T_{Q_{n, q}}(Q^{c₁} ∪ Q^{c₂}) = (c₁ ⊔ c₂).dim - p + c₁.subcubeDist c₂ - 1`. -/
theorem neighborBootstrapTime_union_subcube_eq {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁ : c₁.dim < (c₁ ⊔ c₂).dim) (hc₂ : c₂.dim < (c₁ ⊔ c₂).dim)
    (hd : c₁.subcubeDist c₂ ≤ 2) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + c₁.subcubeDist c₂ - 1 := by
  have hd_cases : c₁.subcubeDist c₂ = 0 ∨ c₁.subcubeDist c₂ = 1 ∨ c₁.subcubeDist c₂ = 2 := by
    omega
  rcases hd_cases with hd0 | hd1 | hd2
  · simpa [hd0] using neighborBootstrapTime_union_subcube_eq_of_dist_zero (by omega) hc₁ hc₂ hd0
  · exact neighborBootstrapTime_union_subcube_eq_of_dist_one_aux hq hd1
  · exact neighborBootstrapTime_union_subcube_eq_of_dist_two_aux hq hd2

/-- Exact percolation time in `lemma:summary` (`main.tex:620`) when `d = 1` and `3 ≤ q`. -/
theorem neighborBootstrapTime_union_subcube_eq_of_dist_one {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁ : c₁.dim < (c₁ ⊔ c₂).dim) (hc₂ : c₂.dim < (c₁ ⊔ c₂).dim)
    (hd : c₁.subcubeDist c₂ = 1) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} := by
  have h := neighborBootstrapTime_union_subcube_eq hq hc₁ hc₂ (by omega)
  have hp_le : #{i : Fin n | c₁ i = none ∧ c₂ i = none} ≤ (c₁ ⊔ c₂).dim := by
    have := dim_sup_eq_cards c₁ c₂
    have : (freeP c₁ c₂).card = #{i : Fin n | c₁ i = none ∧ c₂ i = none} := rfl
    omega
  rw [hd] at h; omega

/-- Exact percolation time in `lemma:summary` (`main.tex:622`) when `d = 2` and `3 ≤ q`. -/
theorem neighborBootstrapTime_union_subcube_eq_of_dist_two {n q : ℕ} (hq : 3 ≤ q)
    {c₁ c₂ : HammingSubcube (Fin n) (Fin q)}
    (hc₁ : c₁.dim < (c₁ ⊔ c₂).dim) (hc₂ : c₂.dim < (c₁ ⊔ c₂).dim)
    (hd : c₁.subcubeDist c₂ = 2) :
    (uniformHammingGraph n q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
      (c₁ ⊔ c₂).dim - #{i : Fin n | c₁ i = none ∧ c₂ i = none} + 1 := by
  have h := neighborBootstrapTime_union_subcube_eq hq hc₁ hc₂ (by omega)
  rw [hd] at h; omega

end ExactTime

end

end Papers.arxiv_2503_00990
