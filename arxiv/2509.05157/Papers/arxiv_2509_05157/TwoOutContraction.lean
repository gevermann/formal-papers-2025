module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.TwoOutModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient

/-!
# Random 2-Out Contraction Component Count (`theorem:2outcontraction`, Part 2)

This module proves the high-probability `O(n / δ)` component-count bound of Ghaffari, Nowicki, and
Thorup (SODA 2020, Theorem 2.3; cited in `main.tex`,
`theorem:2outcontraction`, lines 243–246) unconditionally under standard Lean axioms, and combines
it with `twoOut_preserves_cut_prob_ge` into `theorem_2outcontraction`.

## Main results

* `twoOut_compCount_whp`: for any simple graph `G` on `Fin n` (`n ≥ 2`) with minimum degree
  `δ ≥ 1` and any exponent `c ≥ 1`, a random 2-out contraction has at most `(1024 + c) * (n / δ)`
  connected components with probability at least `1 - 1 / n ^ c`.
* `theorem_2outcontraction`: combined statement of `theorem:2outcontraction` (edge count `≤ 2n`,
  vertex count `≤ (1024 + c) * (n / δ)` w.h.p., and `≥ 1/256` survival probability for any fixed
  non-trivial minimum cut).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Finite adaptive decision trees for exact conditional expectation -/

section DecisionTrees

/-- An adaptive decision tree querying slots `s : ι` with fiber `α s` and returning a leaf value
in `β`. -/
private inductive DecisionTree {ι : Type*} (α : ι → Type*) (β : Type*) where
  | leaf (val : β)
  | branch (s : ι) (child : α s → DecisionTree α β)

namespace DecisionTree

variable {ι : Type*} {α : ι → Type*} {β γ : Type*}

private def eval : DecisionTree α β → (∀ s, α s) → β
  | .leaf v, _ => v
  | .branch s c, ω => (c (ω s)).eval ω

private def bind : DecisionTree α β → (β → DecisionTree α γ) → DecisionTree α γ
  | .leaf v, k => k v
  | .branch s c, k => .branch s fun a => (c a).bind k

private theorem eval_bind (t : DecisionTree α β) (k : β → DecisionTree α γ) (ω : ∀ s, α s) :
    (t.bind k).eval ω = (k (t.eval ω)).eval ω := by
  induction t with
  | leaf v => rfl
  | branch s c ih => exact ih (ω s)

private def NoReuse [DecidableEq ι] (used : Finset ι) : DecisionTree α β → Prop
  | .leaf _ => True
  | .branch s c => s ∉ used ∧ ∀ a, NoReuse (Insert.insert s used) (c a)

private theorem noReuse_mono [DecidableEq ι] {u₁ u₂ : Finset ι} (hsub : u₁ ⊆ u₂) :
    ∀ {t : DecisionTree α β}, t.NoReuse u₂ → t.NoReuse u₁
  | .leaf _, _ => trivial
  | .branch s _, ⟨hs, hc⟩ =>
    ⟨fun h => hs (hsub h), fun a => noReuse_mono (Finset.insert_subset_insert s hsub) (hc a)⟩

/-- Exact expectation of `f ∘ eval` under the uniform product distribution on `∀ s, α s`. -/
private noncomputable def expect [∀ s, Fintype (α s)] (f : β → ℝ) : DecisionTree α β → ℝ
  | .leaf v => f v
  | .branch s c => (∑ a : α s, expect f (c a)) / (Fintype.card (α s) : ℝ)

private theorem expect_mono [∀ s, Fintype (α s)] {f g : β → ℝ} (hfg : ∀ b, f b ≤ g b)
    (t : DecisionTree α β) : t.expect f ≤ t.expect g := by
  induction t with
  | leaf v => exact hfg v
  | branch s c ih =>
    unfold expect
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ih a) (Nat.cast_nonneg _)

private theorem expect_const [∀ s, Fintype (α s)] [∀ s, Nonempty (α s)] (r : ℝ)
    (t : DecisionTree α β) : t.expect (fun _ => r) = r := by
  induction t with
  | leaf _ => rfl
  | branch s c ih =>
    unfold expect
    have hpos : (Fintype.card (α s) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [ih]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

private theorem expect_mul_const [∀ s, Fintype (α s)] (c₀ : ℝ) (f : β → ℝ)
    (t : DecisionTree α β) : t.expect (fun b => c₀ * f b) = c₀ * t.expect f := by
  induction t with
  | leaf v => rfl
  | branch s c ih =>
    unfold expect
    simp_rw [ih, ← Finset.mul_sum, mul_div_assoc]

private theorem expect_add [∀ s, Fintype (α s)] (f g : β → ℝ) (t : DecisionTree α β) :
    t.expect (fun b => f b + g b) = t.expect f + t.expect g := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ih => unfold expect; simp_rw [ih, Finset.sum_add_distrib, add_div]

private theorem expect_sum [∀ s, Fintype (α s)] {κ : Type*} (S : Finset κ) (f : κ → β → ℝ)
    (t : DecisionTree α β) :
    t.expect (fun b => ∑ x ∈ S, f x b) = ∑ x ∈ S, t.expect (f x) := by
  induction t with
  | leaf v => rfl
  | branch s c ih =>
    unfold expect
    simp_rw [ih]
    rw [Finset.sum_comm, Finset.sum_div]

private theorem expect_bind [∀ s, Fintype (α s)] (t : DecisionTree α β)
    (k : β → DecisionTree α γ) (f : γ → ℝ) :
    (t.bind k).expect f = t.expect (fun b => (k b).expect f) := by
  induction t with
  | leaf v => rfl
  | branch s c ih =>
    unfold bind expect
    simp_rw [ih]

private theorem sum_eval_eq_prod_mul_expect [Fintype ι] [DecidableEq ι]
    [∀ s, Fintype (α s)] [∀ s, Nonempty (α s)] [∀ s, DecidableEq (α s)]
    (f : β → ℝ) (t : DecisionTree α β) :
    ∀ (used : Finset ι) (fixed : ∀ s, α s), t.NoReuse used →
      (∑ ω ∈ Finset.univ.filter (fun ω : ∀ s, α s => ∀ s ∈ used, ω s = fixed s), f (t.eval ω)) =
        (∏ s ∈ Finset.univ \ used, (Fintype.card (α s) : ℝ)) * t.expect f := by
  induction t with
  | leaf v =>
    intro used fixed _
    simp only [eval, expect, Finset.sum_const, nsmul_eq_mul]
    congr 1
    let e : {ω : ∀ s, α s // ∀ s ∈ used, ω s = fixed s} ≃
        (∀ s : {s : ι // s ∈ Finset.univ \ used}, α s.1) :=
      { toFun := fun ω s => ω.1 s.1
        invFun := fun g =>
          ⟨fun s => if h : s ∈ used then fixed s else g ⟨s, by simp [h]⟩,
           fun s hs => by simp [hs]⟩
        left_inv := fun ω => by
          apply Subtype.ext; funext s
          by_cases h : s ∈ used
          · simp [h, ω.2 s h]
          · simp [h]
        right_inv := fun g => by
          funext s
          have h : s.1 ∉ used := (Finset.mem_sdiff.mp s.2).2
          simp [h] }
    have hcard :
        (Finset.univ.filter (fun ω : ∀ s, α s => ∀ s ∈ used, ω s = fixed s)).card =
          ∏ s ∈ Finset.univ \ used, Fintype.card (α s) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
      exact Finset.prod_coe_sort (Finset.univ \ used) fun s => Fintype.card (α s)
    rw [hcard, Nat.cast_prod]
  | branch s₀ c ih =>
    intro used fixed ⟨hs₀, hchild⟩
    let F := Finset.univ.filter (fun ω : ∀ s, α s => ∀ s ∈ used, ω s = fixed s)
    let part (a : α s₀) :=
      Finset.univ.filter (fun ω : ∀ s, α s =>
        ∀ s ∈ Insert.insert s₀ used, ω s = Function.update fixed s₀ a s)
    have hpart : F = Finset.univ.biUnion part := by
      ext ω
      simp only [F, part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert]
      constructor
      · intro h
        refine ⟨ω s₀, fun s hs => ?_⟩
        rcases hs with rfl | hsu
        · simp
        · have hne : s ≠ s₀ := fun heq => hs₀ (heq ▸ hsu)
          simp [Function.update_of_ne hne, h s hsu]
      · rintro ⟨a, ha⟩ s hsu
        have hne : s ≠ s₀ := fun heq => hs₀ (heq ▸ hsu)
        have := ha s (Or.inr hsu)
        simpa [Function.update_of_ne hne] using this
    have hdisj : (↑(Finset.univ : Finset (α s₀)) : Set (α s₀)).PairwiseDisjoint part := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω ha hb
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 := ha s₀ (Finset.mem_insert_self s₀ used)
      have h2 := hb s₀ (Finset.mem_insert_self s₀ used)
      simp only [Function.update_self] at h1 h2
      exact hab (h1.symm.trans h2)
    have hsum : ∑ ω ∈ F, f ((DecisionTree.branch s₀ c).eval ω) =
        ∑ a : α s₀, ∑ ω ∈ part a, f ((c a).eval ω) := by
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ω hω => ?_
      have hωs : ω s₀ = a := by
        simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        simpa using hω s₀ (Finset.mem_insert_self s₀ used)
      simp [eval, hωs]
    rw [hsum]
    have hih : ∀ a : α s₀,
        ∑ ω ∈ part a, f ((c a).eval ω) =
          (∏ s ∈ Finset.univ \ Insert.insert s₀ used, (Fintype.card (α s) : ℝ)) *
            (c a).expect f :=
      fun a => ih a (Insert.insert s₀ used) (Function.update fixed s₀ a) (hchild a)
    simp_rw [hih, ← Finset.mul_sum]
    have hsdiff : Finset.univ \ used = Insert.insert s₀ (Finset.univ \ Insert.insert s₀ used) := by
      ext s
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      by_cases h : s = s₀
      · subst h; simp [hs₀]
      · simp [h]
    have hnotmem : s₀ ∉ Finset.univ \ Insert.insert s₀ used := by simp
    have hprod :
        (∏ s ∈ Finset.univ \ used, (Fintype.card (α s) : ℝ)) =
          (Fintype.card (α s₀) : ℝ) *
            ∏ s ∈ Finset.univ \ Insert.insert s₀ used, (Fintype.card (α s) : ℝ) := by
      rw [hsdiff, Finset.prod_insert hnotmem]
    have hpos : (Fintype.card (α s₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    conv_rhs => unfold expect
    rw [hprod]
    field_simp

private theorem avg_eval_eq_expect [Fintype ι] [DecidableEq ι]
    [∀ s, Fintype (α s)] [∀ s, Nonempty (α s)]
    (f : β → ℝ) {t : DecisionTree α β} (ht : t.NoReuse ∅) :
    (∑ ω : ∀ s, α s, f (t.eval ω)) / (Fintype.card (∀ s, α s) : ℝ) = t.expect f := by
  classical
  obtain ⟨ω₀⟩ : Nonempty (∀ s, α s) := inferInstance
  have h := sum_eval_eq_prod_mul_expect f t ∅ ω₀ ht
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
    Finset.sdiff_empty] at h
  have hcard : (∏ s : ι, (Fintype.card (α s) : ℝ)) = (Fintype.card (∀ s, α s) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [hcard] at h
  have hpos : (Fintype.card (∀ s, α s) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h, mul_div_cancel_left₀ _ hpos]

end DecisionTree

end DecisionTrees

/-! ### Component count of random 2-out contractions (`O(n / δ)` w.h.p.) -/

section ComponentCount

/-- Single exploration phase starting from an unexplored vertex `v₀ ∉ U` with threshold `L`:
reveals outgoing edges of active vertices in `A \ done` one by one until either:
* an edge lands in `U` (merge: `(U ∪ A, false, false)`),
* `A.card ≥ L` (large: `(U ∪ A, true, false)`), or
* `A = done` with `A.card < L` (small: `(U ∪ A, false, true)`). -/
private def phaseSteps {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (U : Finset (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n) →
      DecisionTree (TwoOutFiber G) (Finset (Fin n) × Bool × Bool)
  | 0, A, _ => .leaf (U ∪ A, true, false)
  | fuel + 1, A, done =>
    if L ≤ A.card then .leaf (U ∪ A, true, false)
    else if h : (A \ done).Nonempty then
      let u := (A \ done).min' h
      .branch (u, false) fun w₁ =>
        if w₁.1 ∈ U then .leaf (U ∪ A, false, false)
        else
          let A₁ := Insert.insert w₁.1 A
          if L ≤ A₁.card then .leaf (U ∪ A₁, true, false)
          else
            .branch (u, true) fun w₂ =>
              if w₂.1 ∈ U then .leaf (U ∪ A₁, false, false)
              else phaseSteps G L U fuel (Insert.insert w₂.1 A₁) (Insert.insert u done)
    else .leaf (U ∪ A, false, true)

/-- Run a single phase starting from the minimum unexplored vertex of `univ \ U`. -/
private def runPhaseTree {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (U : Finset (Fin n)) :
    DecisionTree (TwoOutFiber G) (Finset (Fin n) × Bool × Bool) :=
  if h : (Finset.univ \ U).Nonempty then
    let v₀ := (Finset.univ \ U).min' h
    phaseSteps G L U L {v₀} ∅
  else .leaf (U, false, false)

/-- Full multi-phase exploration tree running up to `steps` phases from `U`, tracking
`(U_final, largeCount, smallCount)`. -/
private def fullExploreTree {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → DecisionTree (TwoOutFiber G) (Finset (Fin n) × ℕ × ℕ)
  | 0, U, lg, sm => .leaf (U, lg, sm)
  | steps + 1, U, lg, sm =>
    if (Finset.univ \ U).Nonempty then
      (runPhaseTree G L U).bind fun r =>
        fullExploreTree G L steps r.1 (lg + if r.2.1 then 1 else 0) (sm + if r.2.2 then 1 else 0)
    else .leaf (U, lg, sm)

/-- Slots belonging to a vertex set `S`. -/
private def slotsOf {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Bool) :=
  S ×ˢ (Finset.univ : Finset Bool)

private theorem union_sdiff_left_of_disjoint {α : Type*} [DecidableEq α] {U A : Finset α}
    (hdisj : Disjoint A U) : (U ∪ A) \ U = A := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2, fun hx => ⟨Or.inr hx, Finset.disjoint_left.mp hdisj hx⟩⟩

private theorem phaseSteps_eval_props {n : ℕ} (G : SimpleGraph (Fin n)) {L : ℕ}
    (hL : 1 ≤ L) (U : Finset (Fin n)) (ω : TwoOutChoice G) :
    ∀ (fuel : ℕ) (A done : Finset (Fin n)) (v₀ : Fin n),
      done ⊆ A → Disjoint A U → v₀ ∈ A → done.card + fuel ≥ L →
      (∀ x ∈ A, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ x) →
      let r := (phaseSteps G L U fuel A done).eval ω
      U ⊆ r.1 ∧ A ⊆ r.1 ∧
      (r.2.1 = true → L ≤ (r.1 \ U).card) ∧
      (∀ x ∈ r.1 \ U, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ x) ∧
      (r.2.1 = false → r.2.2 = false →
        ∃ y ∈ U, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ y)
  | 0, A, done, v₀, hsub, hdisj, _, hfuel, hconn => by
    have hLA : L ≤ A.card := by
      have := Finset.card_le_card hsub; omega
    dsimp only [phaseSteps, DecisionTree.eval]
    refine ⟨Finset.subset_union_left, Finset.subset_union_right, fun _ => ?_, fun x hx => ?_,
      fun h => by cases h⟩
    · rw [union_sdiff_left_of_disjoint hdisj]; exact hLA
    · exact hconn x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
        (Finset.mem_sdiff.mp hx).2)
  | fuel + 1, A, done, v₀, hsub, hdisj, hv₀, hfuel, hconn => by
    have hstep_edge : ∀ (u : Fin n) (b : Bool),
        Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) u (ω (u, b)).1 := fun u b =>
      Joins.of_mem (Finset.mem_coe.mpr ((mem_twoOutEdges_iff G ω _).mpr ⟨(u, b), rfl⟩)) rfl
    unfold phaseSteps
    split_ifs with hLA hne
    · dsimp only [DecisionTree.eval]
      refine ⟨Finset.subset_union_left, Finset.subset_union_right, fun _ => ?_, fun x hx => ?_,
        fun h => by cases h⟩
      · rw [union_sdiff_left_of_disjoint hdisj]; exact hLA
      · exact hconn x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
          (Finset.mem_sdiff.mp hx).2)
    · dsimp only [DecisionTree.eval]
      let u := (A \ done).min' hne
      have hu_mem : u ∈ A \ done := Finset.min'_mem _ hne
      have huA : u ∈ A := (Finset.mem_sdiff.mp hu_mem).1
      have huD : u ∉ done := (Finset.mem_sdiff.mp hu_mem).2
      have hconn_u : Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ u := hconn u huA
      let w₁ := ω (u, false)
      by_cases hw₁U : w₁.1 ∈ U
      · simp only [u, w₁, hw₁U, ↓reduceIte, DecisionTree.eval]
        refine ⟨Finset.subset_union_left, Finset.subset_union_right, (fun h => by cases h),
          fun x hx => hconn x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
            (Finset.mem_sdiff.mp hx).2),
          fun _ _ => ⟨w₁.1, hw₁U, hconn_u.trans (hstep_edge u false)⟩⟩
      · simp only [u, w₁, hw₁U, ↓reduceIte]
        let A₁ := Insert.insert w₁.1 A
        have hdisj₁ : Disjoint A₁ U :=
          Finset.disjoint_insert_left.mpr ⟨hw₁U, hdisj⟩
        have hconn₁ : ∀ x ∈ A₁, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxA
          · exact hconn_u.trans (hstep_edge u false)
          · exact hconn x hxA
        by_cases hLA₁ : L ≤ A₁.card
        · simp only [A₁, u, w₁, hLA₁, ↓reduceIte, DecisionTree.eval]
          refine ⟨Finset.subset_union_left,
            (Finset.subset_insert w₁.1 A).trans Finset.subset_union_right, fun _ => ?_,
            fun x hx => hconn₁ x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
              (Finset.mem_sdiff.mp hx).2),
            fun h => by cases h⟩
          have hsdiff : (U ∪ A₁) \ U = A₁ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
            exact ⟨fun h => h.1.resolve_left h.2,
              fun hx => ⟨Or.inr hx, Finset.disjoint_left.mp hdisj₁ hx⟩⟩
          rw [hsdiff]; exact hLA₁
        · simp only [A₁, u, w₁, hLA₁, ↓reduceIte, DecisionTree.eval]
          let w₂ := ω (u, true)
          by_cases hw₂U : w₂.1 ∈ U
          · simp only [u, w₂, hw₂U, ↓reduceIte, DecisionTree.eval]
            refine ⟨Finset.subset_union_left,
              (Finset.subset_insert w₁.1 A).trans Finset.subset_union_right, (fun h => by cases h),
              fun x hx => hconn₁ x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
                (Finset.mem_sdiff.mp hx).2),
              fun _ _ => ⟨w₂.1, hw₂U, hconn_u.trans (hstep_edge u true)⟩⟩
          · simp only [u, w₂, hw₂U, ↓reduceIte]
            let A₂ := Insert.insert w₂.1 A₁
            have hsub₂ : Insert.insert u done ⊆ A₂ :=
              Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huA))
                (hsub.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
            have hdisj₂ : Disjoint A₂ U :=
              Finset.disjoint_insert_left.mpr ⟨hw₂U, hdisj₁⟩
            have hv₀₂ : v₀ ∈ A₂ :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv₀)
            have hfuel₂ : (Insert.insert u done).card + fuel ≥ L := by
              rw [Finset.card_insert_of_notMem huD]; omega
            have hconn₂ : ∀ x ∈ A₂, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) v₀ x := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx₁
              · exact hconn_u.trans (hstep_edge u true)
              · exact hconn₁ x hx₁
            have ih := phaseSteps_eval_props G hL U ω fuel A₂ (Insert.insert u done) v₀
              hsub₂ hdisj₂ hv₀₂ hfuel₂ hconn₂
            exact ⟨ih.1,
              ((Finset.subset_insert w₁.1 A).trans (Finset.subset_insert w₂.1 A₁)).trans ih.2.1,
              ih.2.2⟩
    · dsimp only [DecisionTree.eval]
      refine ⟨Finset.subset_union_left, Finset.subset_union_right, (fun h => by cases h),
        fun x hx => hconn x ((Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
          (Finset.mem_sdiff.mp hx).2),
        fun _ h => by cases h⟩

/-- Supermartingale potential bound for a single phase ending as a small phase of exact size `s`
(`2 ≤ s < L`): `Pr(small phase of exact size s) ≤ (1 / 4) * (4 * s / δ) ^ (s + 1)`. -/
private theorem phaseSteps_small_size_prob_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    {L : ℕ} (U : Finset (Fin n)) {s : ℕ} (hs2 : 2 ≤ s) :
    ∀ (fuel : ℕ) (A done : Finset (Fin n)),
      done ⊆ A → Disjoint A U → 1 ≤ A.card → A.card ≤ 2 * done.card + 1 →
      (phaseSteps G L U fuel A done).expect
          (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0) ≤
        (if A.card ≤ s then
          ((1 / 2 : ℝ) ^ (A.card - 1) * ((δ : ℝ) / (2 * s)) ^ (2 * done.card + 1 - A.card)) /
            (4 * ((δ : ℝ) / (4 * s)) ^ (s + 1))
        else 0) := by
  intro fuel
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let β : ℝ := (δ : ℝ) / (2 * s)
  have hβpos : 0 < β := by positivity
  let denom : ℝ := 4 * ((δ : ℝ) / (4 * s)) ^ (s + 1)
  have hdenom_pos : 0 < denom := by positivity
  let pot (a eCount : ℕ) : ℝ :=
    if a ≤ s then (1 / 2 : ℝ) ^ (a - 1) * β ^ (eCount + 1 - a) else 0
  have hpot_nonneg : ∀ a eCount, 0 ≤ pot a eCount := by
    intro a eCount; unfold pot; split_ifs <;> positivity
  have hpot_leaf : ∀ a, a = s →
      (1 : ℝ) ≤ pot a (2 * a) / denom := by
    intro a ha
    subst a
    unfold pot denom β
    simp only [le_refl, ↓reduceIte]
    have h1 : 2 * s + 1 - s = s + 1 := by omega
    rw [h1, one_le_div hdenom_pos]
    have hexp : (4 : ℝ) * ((δ : ℝ) / (4 * s)) ^ (s + 1) =
        (1 / 2 : ℝ) ^ (s - 1) * ((δ : ℝ) / (2 * s)) ^ (s + 1) := by
      have hdiv : (δ : ℝ) / (4 * s) = (1 / 2 : ℝ) * ((δ : ℝ) / (2 * s)) := by ring
      rw [hdiv, mul_pow]
      have hpow : (4 : ℝ) * (1 / 2 : ℝ) ^ (s + 1) = (1 / 2 : ℝ) ^ (s - 1) := by
        have hsp : s + 1 = (s - 1) + 2 := by omega
        rw [hsp, pow_add]; ring
      rw [← mul_assoc, hpow]
    linarith
  -- One-step supermartingale inequality for a single edge query from `u ∈ A`.
  have hone_step : ∀ (u : Fin n) (A : Finset (Fin n)) (eCount : ℕ),
      u ∈ A → 1 ≤ A.card → A.card ≤ eCount + 1 →
      (∑ w : TwoOutFiber G (u, false),
          if w.1 ∈ U then (0 : ℝ) else pot (Insert.insert w.1 A).card (eCount + 1)) /
        (Fintype.card (TwoOutFiber G (u, false)) : ℝ) ≤ pot A.card eCount := by
    intro u A eCount huA hA1 hAe
    have hcard_fib : Fintype.card (TwoOutFiber G (u, false)) = G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Fintype.card_of_subtype (G.neighborFinset u) fun w =>
        SimpleGraph.mem_neighborFinset G u w
    have hdeg_ge : (δ : ℝ) ≤ (Fintype.card (TwoOutFiber G (u, false)) : ℝ) := by
      rw [hcard_fib]; exact Nat.cast_le.mpr (hmin u)
    have hfib_pos : (0 : ℝ) < (Fintype.card (TwoOutFiber G (u, false)) : ℝ) :=
      lt_of_lt_of_le hδpos hdeg_ge
    by_cases hAs : A.card ≤ s
    · -- Split neighbors of `u` into `w ∈ A` (at most `s` neighbors) and `w ∉ A`.
      have hterm : ∀ w : TwoOutFiber G (u, false),
          (if w.1 ∈ U then (0 : ℝ) else pot (Insert.insert w.1 A).card (eCount + 1)) ≤
            if w.1 ∈ A then β * pot A.card eCount else (1 / 2 : ℝ) * pot A.card eCount := by
        intro w
        by_cases hwU : w.1 ∈ U
        · simp only [hwU, ↓reduceIte]
          split_ifs <;> positivity
        · simp only [hwU, ↓reduceIte]
          by_cases hwA : w.1 ∈ A
          · simp only [hwA, ↓reduceIte, Finset.insert_eq_of_mem hwA]
            unfold pot
            simp only [hAs, ↓reduceIte]
            have heq : eCount + 1 + 1 - A.card = (eCount + 1 - A.card) + 1 := by omega
            rw [heq, pow_succ]; ring_nf; exact le_rfl
          · simp only [hwA, ↓reduceIte, Finset.card_insert_of_notMem hwA]
            unfold pot
            simp only [hAs, ↓reduceIte]
            split_ifs with hAs1
            · have h1 : A.card + 1 - 1 = (A.card - 1) + 1 := by omega
              have h2 : eCount + 1 + 1 - (A.card + 1) = eCount + 1 - A.card := by omega
              rw [h1, h2, pow_succ]; ring_nf; exact le_rfl
            · positivity
      have hsum_le :
          (∑ w : TwoOutFiber G (u, false),
            if w.1 ∈ U then (0 : ℝ) else pot (Insert.insert w.1 A).card (eCount + 1)) ≤
          ((Finset.univ.filter fun w : TwoOutFiber G (u, false) => w.1 ∈ A).card : ℝ) *
              (β * pot A.card eCount) +
            (Fintype.card (TwoOutFiber G (u, false)) : ℝ) * ((1 / 2 : ℝ) * pot A.card eCount) := by
        calc _ ≤ ∑ w : TwoOutFiber G (u, false),
              (if w.1 ∈ A then β * pot A.card eCount else (1 / 2 : ℝ) * pot A.card eCount) :=
              Finset.sum_le_sum fun w _ => hterm w
          _ ≤ ∑ w : TwoOutFiber G (u, false),
              ((if w.1 ∈ A then β * pot A.card eCount else 0) +
                (1 / 2 : ℝ) * pot A.card eCount) := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs <;> linarith [hpot_nonneg A.card eCount]
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      have hcard_in_le :
          (Finset.univ.filter fun w : TwoOutFiber G (u, false) => w.1 ∈ A).card ≤ s := by
        have hleA : (Finset.univ.filter fun w : TwoOutFiber G (u, false) => w.1 ∈ A).card ≤
            A.card := by
          refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
          · intro w hw; exact (Finset.mem_filter.mp hw).2
          · intro w₁ _ w₂ _ heq; exact Subtype.ext heq
        omega
      have hpot0 : 0 ≤ pot A.card eCount := hpot_nonneg A.card eCount
      rw [div_le_iff₀ hfib_pos]
      have h1 :
          ((Finset.univ.filter fun w : TwoOutFiber G (u, false) => w.1 ∈ A).card : ℝ) *
            (β * pot A.card eCount) ≤
          (1 / 2 : ℝ) * (Fintype.card (TwoOutFiber G (u, false)) : ℝ) * pot A.card eCount := by
        have hcs : ((Finset.univ.filter fun w : TwoOutFiber G (u, false) => w.1 ∈ A).card : ℝ) ≤
            (s : ℝ) := Nat.cast_le.mpr hcard_in_le
        have hsb : (s : ℝ) * β = (δ : ℝ) / 2 := by dsimp only [β]; field_simp
        calc _ ≤ (s : ℝ) * (β * pot A.card eCount) :=
              mul_le_mul_of_nonneg_right hcs (mul_nonneg hβpos.le hpot0)
          _ = ((s : ℝ) * β) * pot A.card eCount := by ring
          _ = ((δ : ℝ) / 2) * pot A.card eCount := by rw [hsb]
          _ ≤ (1 / 2 : ℝ) * (Fintype.card (TwoOutFiber G (u, false)) : ℝ) * pot A.card eCount := by
              nlinarith
      linarith
    · -- When `A.card > s`, every child has `card ≥ A.card > s`, so potential is identically `0`.
      have hzero : ∀ w : TwoOutFiber G (u, false),
          (if w.1 ∈ U then (0 : ℝ) else pot (Insert.insert w.1 A).card (eCount + 1)) = 0 := by
        intro w
        split_ifs with hwU
        · rfl
        · unfold pot
          have hgt : ¬(Insert.insert w.1 A).card ≤ s := by
            have := Finset.card_le_card (Finset.subset_insert w.1 A); omega
          simp [hgt]
      simp_rw [hzero]
      simp [pot, hAs]
  -- Induction on `fuel`.
  induction fuel with
  | zero =>
    intro A done _ _ _ _
    simp only [phaseSteps, DecisionTree.expect, Bool.false_eq_true, false_and, ↓reduceIte]
    split_ifs <;> positivity
  | succ fuel ih =>
    intro A done hsub hdisj hA1 hAe
    unfold phaseSteps
    by_cases hLA : L ≤ A.card
    · simp only [hLA, ↓reduceIte, DecisionTree.expect, Bool.false_eq_true, false_and]
      split_ifs <;> positivity
    · simp only [hLA, ↓reduceIte]
      by_cases hne : (A \ done).Nonempty
      · simp only [hne, ↓reduceDIte]
        let u := (A \ done).min' hne
        have huA : u ∈ A := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).1
        have huD : u ∉ done := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
        simp only [DecisionTree.expect]
        -- Apply one-step bound for `(u, true)` inside `(u, false)`.
        have hinner : ∀ w₁ : TwoOutFiber G (u, false),
            (if w₁.1 ∈ U then (0 : ℝ)
             else if L ≤ (Insert.insert w₁.1 A).card then (0 : ℝ)
             else
               (∑ w₂ : TwoOutFiber G (u, true),
                 (if w₂.1 ∈ U then DecisionTree.leaf (U ∪ Insert.insert w₁.1 A, false, false)
                  else phaseSteps G L U fuel
                    (Insert.insert w₂.1 (Insert.insert w₁.1 A)) (Insert.insert u done)).expect
                  (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0)) /
                (Fintype.card (TwoOutFiber G (u, true)) : ℝ)) ≤
              (if w₁.1 ∈ U then (0 : ℝ)
               else pot (Insert.insert w₁.1 A).card (2 * done.card + 1)) / denom := by
          intro w₁
          by_cases hw₁U : w₁.1 ∈ U
          · simp [hw₁U]
          · simp only [hw₁U, ↓reduceIte]
            let A₁ := Insert.insert w₁.1 A
            by_cases hLA₁ : L ≤ A₁.card
            · simp only [A₁, hLA₁, ↓reduceIte]
              exact div_nonneg (hpot_nonneg _ _) hdenom_pos.le
            · simp only [A₁, hLA₁, ↓reduceIte]
              have hA₁1 : 1 ≤ A₁.card :=
                le_trans hA1 (Finset.card_le_card (Finset.subset_insert _ _))
              have hA₁e : A₁.card ≤ (2 * done.card + 1) + 1 := by
                have := Finset.card_insert_le w₁.1 A; dsimp only [A₁]; omega
              have hdisj₁ : Disjoint A₁ U := Finset.disjoint_insert_left.mpr ⟨hw₁U, hdisj⟩
              have hterm₂ : ∀ w₂ : TwoOutFiber G (u, true),
                  (if w₂.1 ∈ U then DecisionTree.leaf (U ∪ A₁, false, false)
                   else phaseSteps G L U fuel (Insert.insert w₂.1 A₁) (Insert.insert u done)).expect
                    (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0) ≤
                  (if w₂.1 ∈ U then (0 : ℝ)
                   else pot (Insert.insert w₂.1 A₁).card (2 * done.card + 2)) / denom := by
                intro w₂
                by_cases hw₂U : w₂.1 ∈ U
                · simp [hw₂U, DecisionTree.expect]
                · simp only [hw₂U, ↓reduceIte]
                  have hsub₂ : Insert.insert u done ⊆ Insert.insert w₂.1 A₁ :=
                    Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huA))
                      (hsub.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
                  have hdisj₂ : Disjoint (Insert.insert w₂.1 A₁) U :=
                    Finset.disjoint_insert_left.mpr ⟨hw₂U, hdisj₁⟩
                  have hA₂1 : 1 ≤ (Insert.insert w₂.1 A₁).card :=
                    le_trans hA₁1 (Finset.card_le_card (Finset.subset_insert _ _))
                  have hdone2 : (Insert.insert u done).card = done.card + 1 :=
                    Finset.card_insert_of_notMem huD
                  have hA₂e :
                      (Insert.insert w₂.1 A₁).card ≤ 2 * (Insert.insert u done).card + 1 := by
                    have := Finset.card_insert_le w₂.1 A₁; omega
                  have hrec := ih (Insert.insert w₂.1 A₁) (Insert.insert u done)
                    hsub₂ hdisj₂ hA₂1 hA₂e
                  have he2 : 2 * (Insert.insert u done).card = 2 * done.card + 2 := by omega
                  rw [he2] at hrec
                  dsimp only [pot, β, denom]
                  split_ifs at hrec ⊢
                  · exact hrec
                  · rw [zero_div]; exact hrec
              have hstep₂ :
                  (∑ w₂ : TwoOutFiber G (u, true),
                    if w₂.1 ∈ U then (0 : ℝ)
                    else pot (Insert.insert w₂.1 A₁).card (2 * done.card + 2)) /
                    (Fintype.card (TwoOutFiber G (u, true)) : ℝ) ≤
                  pot A₁.card (2 * done.card + 1) :=
                hone_step u A₁ (2 * done.card + 1) (Finset.mem_insert_of_mem huA) hA₁1 hA₁e
              calc _ ≤ (∑ w₂ : TwoOutFiber G (u, true),
                      (if w₂.1 ∈ U then (0 : ℝ)
                       else pot (Insert.insert w₂.1 A₁).card (2 * done.card + 2)) / denom) /
                      (Fintype.card (TwoOutFiber G (u, true)) : ℝ) :=
                    div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₂ _ => hterm₂ w₂)
                      (Nat.cast_nonneg _)
                _ = ((∑ w₂ : TwoOutFiber G (u, true),
                      if w₂.1 ∈ U then (0 : ℝ)
                      else pot (Insert.insert w₂.1 A₁).card (2 * done.card + 2)) /
                      (Fintype.card (TwoOutFiber G (u, true)) : ℝ)) / denom := by
                    rw [← Finset.sum_div, div_right_comm]
                _ ≤ pot A₁.card (2 * done.card + 1) / denom :=
                    div_le_div_of_nonneg_right hstep₂ hdenom_pos.le
        have houter :
            (∑ w₁ : TwoOutFiber G (u, false),
              (if w₁.1 ∈ U then DecisionTree.leaf (U ∪ A, false, false)
               else if L ≤ (Insert.insert w₁.1 A).card then
                 DecisionTree.leaf (U ∪ Insert.insert w₁.1 A, true, false)
               else
                 DecisionTree.branch (u, true) fun w₂ =>
                   if w₂.1 ∈ U then DecisionTree.leaf (U ∪ Insert.insert w₁.1 A, false, false)
                   else phaseSteps G L U fuel (Insert.insert w₂.1 (Insert.insert w₁.1 A))
                     (Insert.insert u done)).expect
                (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0)) /
              (Fintype.card (TwoOutFiber G (u, false)) : ℝ) ≤
            pot A.card (2 * done.card) / denom := by
          have hstep₁ := hone_step u A (2 * done.card) huA hA1 hAe
          calc _ ≤ (∑ w₁ : TwoOutFiber G (u, false),
                  (if w₁.1 ∈ U then (0 : ℝ)
                   else pot (Insert.insert w₁.1 A).card (2 * done.card + 1)) / denom) /
                  (Fintype.card (TwoOutFiber G (u, false)) : ℝ) := by
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w₁ _ => ?_)
                  (Nat.cast_nonneg _)
                have hi := hinner w₁
                by_cases hw₁U : w₁.1 ∈ U
                · simp [hw₁U, DecisionTree.expect]
                · by_cases hLA₁ : L ≤ (Insert.insert w₁.1 A).card
                  · simpa [hw₁U, hLA₁, DecisionTree.expect] using hi
                  · simpa [hw₁U, hLA₁, DecisionTree.expect] using hi
            _ = ((∑ w₁ : TwoOutFiber G (u, false),
                  if w₁.1 ∈ U then (0 : ℝ)
                  else pot (Insert.insert w₁.1 A).card (2 * done.card + 1)) /
                  (Fintype.card (TwoOutFiber G (u, false)) : ℝ)) / denom := by
                rw [← Finset.sum_div, div_right_comm]
            _ ≤ pot A.card (2 * done.card) / denom :=
                div_le_div_of_nonneg_right hstep₁ hdenom_pos.le
        dsimp only [pot, β, denom] at houter
        split_ifs at houter ⊢
        · exact houter
        · rwa [zero_div] at houter
      · simp only [hne, ↓reduceDIte, DecisionTree.expect, true_and]
        have hdone_eq : done = A :=
          Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp
            (Finset.not_nonempty_iff_eq_empty.mp hne))
        rw [union_sdiff_left_of_disjoint hdisj, hdone_eq]
        split_ifs with hAs hle
        · simpa only [pot, hAs, le_refl, ↓reduceIte] using hpot_leaf A.card hAs
        · omega
        · positivity
        · exact le_rfl

/-- Elementary geometric series bound for `s ≥ 4`:
`(m + 4) ^ 4 * (1 / 8) ^ (m + 1) ≤ 32 * (1 / 2) ^ m`. -/
private theorem pow_four_mul_inv_eight_le : ∀ m : ℕ,
    ((m + 4 : ℝ) ^ 4) * (1 / 8 : ℝ) ^ (m + 1) ≤ 32 * (1 / 2 : ℝ) ^ m
  | 0 => by norm_num
  | m + 1 => by
    have ih := pow_four_mul_inv_eight_le m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hstep : ((m + 1 + 4 : ℝ) ^ 4) ≤ 4 * ((m + 4 : ℝ) ^ 4) := by
      have h1 : (m + 5 : ℝ) * 4 ≤ 5 * (m + 4 : ℝ) := by linarith
      have h2 : ((m + 5 : ℝ) * 4) ^ 4 ≤ (5 * (m + 4 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h3 : (m + 1 + 4 : ℝ) = m + 5 := by ring
      rw [h3]
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ m + 4) 4]
    rw [Nat.cast_add, Nat.cast_one]
    calc ((m + 1 + 4 : ℝ) ^ 4) * (1 / 8 : ℝ) ^ (m + 1 + 1)
        = ((m + 1 + 4 : ℝ) ^ 4) * (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ (4 * ((m + 4 : ℝ) ^ 4)) * (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (m + 1) := by
          gcongr
      _ = (1 / 2 : ℝ) * (((m + 4 : ℝ) ^ 4) * (1 / 8 : ℝ) ^ (m + 1)) := by ring
      _ ≤ (1 / 2 : ℝ) * (32 * (1 / 2 : ℝ) ^ m) := by gcongr
      _ = 32 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- For `δ ≥ 512` and `L = δ / 32`, every single phase is a small phase with probability at most
`256 / δ ^ 3`. -/
private theorem runPhaseTree_small_prob_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 512 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) (U : Finset (Fin n)) :
    (runPhaseTree G (δ / 32) U).expect (fun r => if r.2.2 = true then (1 : ℝ) else 0) ≤
      256 / (δ : ℝ) ^ 3 := by
  have hδ1 : 1 ≤ δ := by omega
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  let L := δ / 32
  have hL16 : 16 ≤ L := by omega
  unfold runPhaseTree
  split_ifs with hne
  · let v₀ := (Finset.univ \ U).min' hne
    have hv₀U : v₀ ∉ U := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
    have hdisj : Disjoint ({v₀} : Finset (Fin n)) U := Finset.disjoint_singleton_left.mpr hv₀U
    -- A small phase cannot end at size `1` (simple graph has no self-loops!) and has size `< L`.
    have hind_le : ∀ r : Finset (Fin n) × Bool × Bool,
        (if r.2.2 = true then (1 : ℝ) else 0) ≤
          (if r.2.2 = true ∧ (r.1 \ U).card < 2 then (1 : ℝ) else 0) +
          (if r.2.2 = true ∧ L ≤ (r.1 \ U).card then (1 : ℝ) else 0) +
          ∑ s ∈ Finset.Ico 2 L, if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0 := by
      intro r
      by_cases hsm : r.2.2 = true
      · simp only [hsm, ↓reduceIte, true_and]
        by_cases hlt2 : (r.1 \ U).card < 2
        · simp only [hlt2, ↓reduceIte]
          have hnn : 0 ≤ ∑ s ∈ Finset.Ico 2 L, if (r.1 \ U).card = s then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          have hnn2 : 0 ≤ if L ≤ (r.1 \ U).card then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          linarith
        · by_cases hgeL : L ≤ (r.1 \ U).card
          · simp only [hlt2, hgeL, ↓reduceIte, zero_add]
            have hnn : 0 ≤ ∑ s ∈ Finset.Ico 2 L, if (r.1 \ U).card = s then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
          · simp only [hlt2, hgeL, ↓reduceIte, add_zero, zero_add]
            have hmem : (r.1 \ U).card ∈ Finset.Ico 2 L :=
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            rw [Finset.sum_ite_eq, ite_eq_left hmem]
      · simp [hsm]
    -- Show size `< 2` and size `≥ L` have `0` probability for a small phase.
    have hzero_lt2 :
        (phaseSteps G L U L {v₀} ∅).expect
            (fun r => if r.2.2 = true ∧ (r.1 \ U).card < 2 then (1 : ℝ) else 0) = 0 := by
      have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ1 hmin
      -- Evaluate on `L = L' + 1`: first branch queries `(v₀, false)` which yields `w₁ ≠ v₀`.
      obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [hL']
      unfold phaseSteps
      have hnotL : ¬(L' + 1 ≤ ({v₀} : Finset (Fin n)).card) := by simp; omega
      have hne0 : (({v₀} : Finset (Fin n)) \ ∅).Nonempty := by simp
      simp only [hnotL, hne0, ↓reduceIte, ↓reduceDIte, DecisionTree.expect]
      refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun w₁ _ => ?_))
      have hw₁_ne : w₁.1 ≠ v₀ := by
        have hmin_eq : (({v₀} : Finset (Fin n)) \ ∅).min' hne0 = v₀ := by simp
        have hadj : G.Adj v₀ w₁.1 := by simpa [hmin_eq] using w₁.2
        exact (G.ne_of_adj hadj).symm
      split_ifs with hw₁U hLA₁
      · simp [DecisionTree.expect]
      · simp [DecisionTree.expect]
      · simp only [DecisionTree.expect]
        refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun w₂ _ => ?_))
        split_ifs with hw₂U
        · simp [DecisionTree.expect]
        · -- Every leaf of `phaseSteps` starting from `2 ≤ A.card` has `2 ≤ (r.1 \ U).card`.
          have hge2 : ∀ (f : ℕ) (A done : Finset (Fin n)), Disjoint A U → 2 ≤ A.card →
              (phaseSteps G (L' + 1) U f A done).expect
                (fun r => if r.2.2 = true ∧ (r.1 \ U).card < 2 then (1 : ℝ) else 0) = 0 := by
            intro f
            induction f with
            | zero =>
              intro A done _ _; simp [phaseSteps, DecisionTree.expect]
            | succ f ih =>
              intro A done hdisjA hA2
              unfold phaseSteps
              split_ifs with h1 h2
              · simp [DecisionTree.expect]
              · simp only [DecisionTree.expect]
                refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x₁ _ => ?_))
                split_ifs with hx₁U hL₁
                · simp [DecisionTree.expect]
                · simp [DecisionTree.expect]
                · simp only [DecisionTree.expect]
                  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x₂ _ => ?_))
                  split_ifs with hx₂U
                  · simp [DecisionTree.expect]
                  · exact ih _ _
                      (Finset.disjoint_insert_left.mpr
                        ⟨hx₂U, Finset.disjoint_insert_left.mpr ⟨hx₁U, hdisjA⟩⟩)
                      (le_trans hA2 (Finset.card_le_card
                        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))))
              · simp only [DecisionTree.expect]
                rw [union_sdiff_left_of_disjoint hdisjA]
                have : ¬A.card < 2 := by omega
                simp [this]
          have hA2 :
              2 ≤ (Insert.insert w₂.1 (Insert.insert w₁.1 ({v₀} : Finset (Fin n)))).card := by
            have h1 : (Insert.insert w₁.1 ({v₀} : Finset (Fin n))).card = 2 := by
              rw [Finset.card_insert_of_notMem (by simp [hw₁_ne]), Finset.card_singleton]
            exact h1 ▸ Finset.card_le_card (Finset.subset_insert _ _)
          exact hge2 L' _ _
            (Finset.disjoint_insert_left.mpr
              ⟨hw₂U, Finset.disjoint_insert_left.mpr ⟨hw₁U, hdisj⟩⟩) hA2
    have hzero_geL :
        (phaseSteps G L U L {v₀} ∅).expect
            (fun r => if r.2.2 = true ∧ L ≤ (r.1 \ U).card then (1 : ℝ) else 0) = 0 := by
      have hgen : ∀ (f : ℕ) (A done : Finset (Fin n)), Disjoint A U →
          (phaseSteps G L U f A done).expect
            (fun r => if r.2.2 = true ∧ L ≤ (r.1 \ U).card then (1 : ℝ) else 0) = 0 := by
        intro f
        induction f with
        | zero => intro A done _; simp [phaseSteps, DecisionTree.expect]
        | succ f ih =>
          intro A done hdisjA
          unfold phaseSteps
          split_ifs with h1 h2
          · simp [DecisionTree.expect]
          · simp only [DecisionTree.expect]
            refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x₁ _ => ?_))
            split_ifs with hx₁U hL₁
            · simp [DecisionTree.expect]
            · simp [DecisionTree.expect]
            · simp only [DecisionTree.expect]
              refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun x₂ _ => ?_))
              split_ifs with hx₂U
              · simp [DecisionTree.expect]
              · exact ih _ _ (Finset.disjoint_insert_left.mpr
                  ⟨hx₂U, Finset.disjoint_insert_left.mpr ⟨hx₁U, hdisjA⟩⟩)
          · simp only [DecisionTree.expect]
            have hsdiff : (U ∪ A) \ U = A := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun h => h.1.resolve_left h.2,
                fun hx => ⟨Or.inr hx, Finset.disjoint_left.mp hdisjA hx⟩⟩
            rw [hsdiff]
            simp [h1]
      exact hgen L {v₀} ∅ hdisj
    -- Sum per-size bounds over `s ∈ Ico 2 L`.
    have hterm_s : ∀ s ∈ Finset.Ico 2 L,
        (phaseSteps G L U L {v₀} ∅).expect
          (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0) ≤
        (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1) := by
      intro s hs
      obtain ⟨hs2, _⟩ := Finset.mem_Ico.mp hs
      have h := phaseSteps_small_size_prob_le (L := L) hδ1 hmin U hs2 L {v₀} ∅
        (Finset.empty_subset _) hdisj (by simp) (by simp)
      have h1 : ({v₀} : Finset (Fin n)).card = 1 := Finset.card_singleton v₀
      rw [h1] at h
      have hs1 : 1 ≤ s := by omega
      simp only [hs1, ↓reduceIte, Nat.sub_self, pow_zero, Finset.card_empty, mul_zero, zero_add,
        mul_one] at h
      have heq : (1 : ℝ) / (4 * ((δ : ℝ) / (4 * (s : ℝ))) ^ (s + 1)) =
          (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1) := by
        rw [div_pow, div_pow]; field_simp
      rwa [heq] at h
    -- Bound `∑ s ∈ Ico 2 L, (1/4) * (4s/δ)^(s+1) ≤ 256 / δ^3`.
    have hsum_bound :
        ∑ s ∈ Finset.Ico 2 L, (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1) ≤
          256 / (δ : ℝ) ^ 3 := by
      have hsplit1 : Finset.Ico 2 L = Insert.insert 2 (Insert.insert 3 (Finset.Ico 4 L)) := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have ht2 : (1 / 4 : ℝ) * ((4 * (2 : ℝ)) / (δ : ℝ)) ^ (2 + 1) = 128 / (δ : ℝ) ^ 3 := by
        ring
      have ht3 : (1 / 4 : ℝ) * ((4 * (3 : ℝ)) / (δ : ℝ)) ^ (3 + 1) ≤ 11 / (δ : ℝ) ^ 3 := by
        have hδr : (512 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
        have h1 : (1 / 4 : ℝ) * ((4 * (3 : ℝ)) / (δ : ℝ)) ^ (3 + 1) = 5184 / (δ : ℝ) ^ 4 := by
          ring
        rw [h1, div_le_div_iff₀ (pow_pos hδpos 4) (pow_pos hδpos 3)]
        nlinarith [pow_pos hδpos 3]
      have htail :
          ∑ s ∈ Finset.Ico 4 L, (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1) ≤
            16 / (δ : ℝ) ^ 3 := by
        have hterm4 : ∀ s ∈ Finset.Ico 4 L,
            (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1) ≤
              (2048 / (δ : ℝ) ^ 4) * (1 / 2 : ℝ) ^ (s - 4) := by
          intro s hs
          obtain ⟨hs4, hsL⟩ := Finset.mem_Ico.mp hs
          have hfrac : (4 * (s : ℝ)) / (δ : ℝ) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ hδpos (by norm_num : (0 : ℝ) < 8)]
            have : 32 * s ≤ δ := by omega
            have : (32 * s : ℝ) ≤ (δ : ℝ) := by exact_mod_cast this
            linarith
          have hsp : s + 1 = 4 + (s - 3) := by omega
          have hsm : s - 3 = (s - 4) + 1 := by omega
          have hpow4 := pow_four_mul_inv_eight_le (s - 4)
          have hcast : ((s - 4 : ℕ) : ℝ) + 4 = (s : ℝ) := by
            have : s - 4 + 4 = s := by omega
            exact_mod_cast this
          rw [hcast] at hpow4
          calc (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1)
              = (1 / 4 : ℝ) * (((4 * (s : ℝ)) / (δ : ℝ)) ^ 4 *
                  ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s - 3)) := by rw [hsp, pow_add]
            _ ≤ (1 / 4 : ℝ) * (((4 * (s : ℝ)) / (δ : ℝ)) ^ 4 * (1 / 8 : ℝ) ^ (s - 3)) := by
                gcongr
            _ = (64 / (δ : ℝ) ^ 4) * ((s : ℝ) ^ 4 * (1 / 8 : ℝ) ^ ((s - 4) + 1)) := by
                rw [hsm]; ring
            _ ≤ (64 / (δ : ℝ) ^ 4) * (32 * (1 / 2 : ℝ) ^ (s - 4)) := by gcongr
            _ = (2048 / (δ : ℝ) ^ 4) * (1 / 2 : ℝ) ^ (s - 4) := by ring
        have hgeom : ∑ s ∈ Finset.Ico 4 L, (1 / 2 : ℝ) ^ (s - 4) ≤ 2 := by
          have hreindex :
              ∑ s ∈ Finset.Ico 4 L, (1 / 2 : ℝ) ^ (s - 4) =
                ∑ m ∈ Finset.range (L - 4), (1 / 2 : ℝ) ^ m := by
            refine Finset.sum_bij (fun s _ => s - 4) ?_ ?_ ?_ ?_
            · intro s hs; rw [Finset.mem_range]; obtain ⟨_, h⟩ := Finset.mem_Ico.mp hs; omega
            · intro s₁ hs₁ s₂ hs₂ h
              obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hs₁
              obtain ⟨h2, _⟩ := Finset.mem_Ico.mp hs₂
              omega
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨m + 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hreindex, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L - 4) := by positivity
          have hrew : ((1 / 2 : ℝ) ^ (L - 4) - 1) / (1 / 2 - 1) =
              2 * (1 - (1 / 2 : ℝ) ^ (L - 4)) := by ring
          linarith
        have hδr : (512 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
        calc ∑ s ∈ Finset.Ico 4 L, (1 / 4 : ℝ) * ((4 * (s : ℝ)) / (δ : ℝ)) ^ (s + 1)
            ≤ ∑ s ∈ Finset.Ico 4 L, (2048 / (δ : ℝ) ^ 4) * (1 / 2 : ℝ) ^ (s - 4) :=
              Finset.sum_le_sum hterm4
          _ = (2048 / (δ : ℝ) ^ 4) * ∑ s ∈ Finset.Ico 4 L, (1 / 2 : ℝ) ^ (s - 4) := by
              rw [← Finset.mul_sum]
          _ ≤ (2048 / (δ : ℝ) ^ 4) * 2 := by gcongr
          _ = 4096 / (δ : ℝ) ^ 4 := by ring
          _ ≤ 16 / (δ : ℝ) ^ 3 := by
              rw [div_le_div_iff₀ (pow_pos hδpos 4) (pow_pos hδpos 3)]
              nlinarith [pow_pos hδpos 3]
      have hpos3 : 0 < (δ : ℝ) ^ 3 := pow_pos hδpos 3
      calc _ ≤ 128 / (δ : ℝ) ^ 3 + 11 / (δ : ℝ) ^ 3 + 16 / (δ : ℝ) ^ 3 := by linarith
        _ = 155 / (δ : ℝ) ^ 3 := by ring
        _ ≤ 256 / (δ : ℝ) ^ 3 := by gcongr; norm_num
    have hexp_le := DecisionTree.expect_mono hind_le (phaseSteps G L U L {v₀} ∅)
    have hsplit_exp :
        (phaseSteps G L U L {v₀} ∅).expect (fun r =>
          (if r.2.2 = true ∧ (r.1 \ U).card < 2 then (1 : ℝ) else 0) +
          (if r.2.2 = true ∧ L ≤ (r.1 \ U).card then (1 : ℝ) else 0) +
          ∑ s ∈ Finset.Ico 2 L, if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0) =
        (phaseSteps G L U L {v₀} ∅).expect
          (fun r => if r.2.2 = true ∧ (r.1 \ U).card < 2 then (1 : ℝ) else 0) +
        (phaseSteps G L U L {v₀} ∅).expect
          (fun r => if r.2.2 = true ∧ L ≤ (r.1 \ U).card then (1 : ℝ) else 0) +
        ∑ s ∈ Finset.Ico 2 L, (phaseSteps G L U L {v₀} ∅).expect
          (fun r => if r.2.2 = true ∧ (r.1 \ U).card = s then (1 : ℝ) else 0) := by
      rw [DecisionTree.expect_add, DecisionTree.expect_add, DecisionTree.expect_sum]
    rw [hsplit_exp, hzero_lt2, hzero_geL, zero_add, zero_add] at hexp_le
    exact hexp_le.trans ((Finset.sum_le_sum hterm_s).trans hsum_bound)
  · simp only [DecisionTree.expect, Bool.false_eq_true, ↓reduceIte]
    positivity

/-- Moment generating function bound for `fullExploreTree`: with `M = δ^2` and `p = 256 / δ^3`,
`E[M ^ smallCount] ≤ (1 + 256 / δ) ^ steps * M ^ sm₀`. -/
private theorem fullExploreTree_mgf_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 512 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) :
    ∀ (steps : ℕ) (U : Finset (Fin n)) (lg sm : ℕ),
      (fullExploreTree G (δ / 32) steps U lg sm).expect
          (fun r => ((δ : ℝ) ^ 2) ^ r.2.2) ≤
        (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm := by
  intro steps
  have hδ1 : 1 ≤ δ := by omega
  have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ1 hmin
  have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : 1 ≤ (1 + 256 / (δ : ℝ)) := by
    have : (0 : ℝ) ≤ 256 / (δ : ℝ) := by positivity
    linarith
  induction steps with
  | zero =>
    intro U lg sm
    simp [fullExploreTree, DecisionTree.expect]
  | succ steps ih =>
    intro U lg sm
    unfold fullExploreTree
    split_ifs with hne
    · rw [DecisionTree.expect_bind]
      have hstep : ∀ r : Finset (Fin n) × Bool × Bool,
          (fullExploreTree G (δ / 32) steps r.1 (lg + if r.2.1 then 1 else 0)
            (sm + if r.2.2 then 1 else 0)).expect (fun x => ((δ : ℝ) ^ 2) ^ x.2.2) ≤
          (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
            (1 + ((δ : ℝ) ^ 2) * (if r.2.2 = true then (1 : ℝ) else 0)) := by
        intro r
        have hrec := ih r.1 (lg + if r.2.1 then 1 else 0) (sm + if r.2.2 then 1 else 0)
        refine hrec.trans ?_
        cases hr : r.2.2
        · simp
        · simp only [↓reduceIte, mul_one, pow_succ]
          have hnn : 0 ≤ (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm := by positivity
          calc (1 + 256 / (δ : ℝ)) ^ steps * (((δ : ℝ) ^ 2) ^ sm * (δ : ℝ) ^ 2)
              = ((1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm) * (δ : ℝ) ^ 2 := by ring
            _ ≤ ((1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm) * (1 + (δ : ℝ) ^ 2) := by
                nlinarith
      have hlin :
          (runPhaseTree G (δ / 32) U).expect
            (fun r => (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
              (1 + ((δ : ℝ) ^ 2) * (if r.2.2 = true then (1 : ℝ) else 0))) =
          (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
            (1 + ((δ : ℝ) ^ 2) *
              (runPhaseTree G (δ / 32) U).expect
                (fun r => if r.2.2 = true then (1 : ℝ) else 0)) := by
        rw [DecisionTree.expect_mul_const]
        congr 1
        rw [DecisionTree.expect_add, DecisionTree.expect_const, DecisionTree.expect_mul_const]
      have hsm_le := runPhaseTree_small_prob_le hδ hmin U
      have hmul_eq : (δ : ℝ) ^ 2 * (256 / (δ : ℝ) ^ 3) = 256 / (δ : ℝ) := by field_simp
      calc _ ≤ (runPhaseTree G (δ / 32) U).expect
              (fun r => (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
                (1 + ((δ : ℝ) ^ 2) * (if r.2.2 = true then (1 : ℝ) else 0))) :=
            DecisionTree.expect_mono hstep _
        _ = (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
              (1 + ((δ : ℝ) ^ 2) *
                (runPhaseTree G (δ / 32) U).expect
                  (fun r => if r.2.2 = true then (1 : ℝ) else 0)) :=
            hlin
        _ ≤ (1 + 256 / (δ : ℝ)) ^ steps * ((δ : ℝ) ^ 2) ^ sm *
              (1 + (δ : ℝ) ^ 2 * (256 / (δ : ℝ) ^ 3)) := by gcongr
        _ = (1 + 256 / (δ : ℝ)) ^ (steps + 1) * ((δ : ℝ) ^ 2) ^ sm := by
            rw [hmul_eq, pow_succ]; ring
    · simp only [DecisionTree.expect]
      have hpow : 1 ≤ (1 + 256 / (δ : ℝ)) ^ (steps + 1) := one_le_pow₀ hbase
      have hnn : 0 ≤ ((δ : ℝ) ^ 2) ^ sm := by positivity
      nlinarith

/-- Deterministic invariant of `fullExploreTree`: after `n` phases starting from `U = ∅`,
all vertices are covered (`r.1 = univ`), `r.2.1 * L ≤ n`, and
`twoOutCompCount G ω ≤ r.2.1 + r.2.2`. -/
private theorem fullExploreTree_eval_comp_le {n : ℕ} (G : SimpleGraph (Fin n)) {L : ℕ}
    (hL : 1 ≤ L) (ω : TwoOutChoice G) :
    let r := (fullExploreTree G L n ∅ 0 0).eval ω
    r.2.1 * L ≤ n ∧ twoOutCompCount G ω ≤ r.2.1 + r.2.2 := by
  classical
  -- Prove a generalized invariant tracking a witness set `roots : Finset (Fin n)` of cardinality
  -- `≤ lg + sm` such that every vertex in `U` is `Joins`-connected to some root in `roots`.
  have hgen : ∀ (steps : ℕ) (U roots : Finset (Fin n)) (lg sm : ℕ),
      Finset.card (Finset.univ \ U) ≤ steps →
      lg * L ≤ U.card →
      roots.card ≤ lg + sm →
      (∀ x ∈ U, ∃ y ∈ roots, Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) y x) →
      let r := (fullExploreTree G L steps U lg sm).eval ω
      r.1 = Finset.univ ∧ r.2.1 * L ≤ n ∧
      ∃ roots' : Finset (Fin n), roots'.card ≤ r.2.1 + r.2.2 ∧
        ∀ x : Fin n, ∃ y ∈ roots', Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) y x := by
    intro steps
    induction steps with
    | zero =>
      intro U roots lg sm hrem hlg hrc hcov
      have hU : U = Finset.univ := by
        have h0 : (Finset.univ \ U).card = 0 := by omega
        have he := Finset.card_eq_zero.mp h0
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx
        exact (Finset.eq_empty_iff_forall_notMem.mp he) x
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
      dsimp only [fullExploreTree, DecisionTree.eval]
      refine ⟨hU, ?_, roots, hrc, fun x => hcov x (hU ▸ Finset.mem_univ x)⟩
      have : U.card ≤ n := by simpa using Finset.card_le_univ U
      omega
    | succ steps ih =>
      intro U roots lg sm hrem hlg hrc hcov
      unfold fullExploreTree
      split_ifs with hne
      · rw [DecisionTree.eval_bind]
        let v₀ := (Finset.univ \ U).min' hne
        have hv₀U : v₀ ∉ U := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
        have hdisj : Disjoint ({v₀} : Finset (Fin n)) U := Finset.disjoint_singleton_left.mpr hv₀U
        have hphase := phaseSteps_eval_props G hL U ω L {v₀} ∅ v₀ (Finset.empty_subset _) hdisj
          (Finset.mem_singleton_self v₀) (by simp)
          (fun x hx => by rw [Finset.mem_singleton.mp hx])
        have hrun_eq : (runPhaseTree G L U).eval ω = (phaseSteps G L U L {v₀} ∅).eval ω := by
          unfold runPhaseTree; simp [hne, v₀]
        rw [hrun_eq]
        set r := (phaseSteps G L U L {v₀} ∅).eval ω
        obtain ⟨hUsub, hv₀sub, hLcard, hconnNew, hmerge⟩ := hphase
        have hv₀r : v₀ ∈ r.1 := hv₀sub (Finset.mem_singleton_self v₀)
        have hrem' : (Finset.univ \ r.1).card ≤ steps := by
          have hss : Finset.univ \ r.1 ⊂ Finset.univ \ U := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Subset.rfl hUsub, fun heq => ?_⟩
            have : v₀ ∈ Finset.univ \ r.1 := heq ▸ Finset.min'_mem _ hne
            exact (Finset.mem_sdiff.mp this).2 hv₀r
          have hlt := Finset.card_lt_card hss
          omega
        have hcard_union : r.1.card = U.card + (r.1 \ U).card := by
          have := Finset.card_sdiff_add_card_eq_card hUsub
          omega
        have hlg' : (lg + if r.2.1 then 1 else 0) * L ≤ r.1.card := by
          cases hr1 : r.2.1
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
          · simp only [↓reduceIte, add_mul, one_mul]
            have := hLcard hr1; omega
        by_cases hnew : r.2.1 = true ∨ r.2.2 = true
        · -- Large or small phase: add `v₀` to `roots`.
          have hrc' : (Insert.insert v₀ roots).card ≤
              (lg + if r.2.1 then 1 else 0) + (sm + if r.2.2 then 1 else 0) := by
            have hle := Finset.card_insert_le v₀ roots
            rcases hnew with h1 | h2
            · simp only [h1, ↓reduceIte]; omega
            · simp only [h2, ↓reduceIte]; omega
          have hcov' : ∀ x ∈ r.1, ∃ y ∈ Insert.insert v₀ roots,
              Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) y x := by
            intro x hx
            by_cases hxU : x ∈ U
            · obtain ⟨y, hy, hj⟩ := hcov x hxU
              exact ⟨y, Finset.mem_insert_of_mem hy, hj⟩
            · exact ⟨v₀, Finset.mem_insert_self v₀ roots,
                hconnNew x (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)⟩
          exact ih r.1 (Insert.insert v₀ roots) _ _ hrem' hlg' hrc' hcov'
        · -- Merge phase: `v₀` connects to some `z ∈ U`, which connects to `roots`.
          push Not at hnew
          have hr1 : r.2.1 = false := Bool.eq_false_iff.mpr hnew.1
          have hr2 : r.2.2 = false := Bool.eq_false_iff.mpr hnew.2
          obtain ⟨z, hzU, hjz⟩ := hmerge hr1 hr2
          obtain ⟨y₀, hy₀, hjy₀⟩ := hcov z hzU
          have hcov' : ∀ x ∈ r.1, ∃ y ∈ roots,
              Joins id (twoOutEdges G ω : Set (Sym2 (Fin n))) y x := by
            intro x hx
            by_cases hxU : x ∈ U
            · exact hcov x hxU
            · exact ⟨y₀, hy₀, hjy₀.trans (hjz.symm.trans
                (hconnNew x (Finset.mem_sdiff.mpr ⟨hx, hxU⟩)))⟩
          exact ih r.1 roots _ _ hrem' hlg' (by simp [hr1, hr2, hrc]) hcov'
      · have hU : U = Finset.univ := by
          have he := Finset.not_nonempty_iff_eq_empty.mp hne
          ext x; simp only [Finset.mem_univ, iff_true]
          by_contra hx
          exact (Finset.eq_empty_iff_forall_notMem.mp he) x
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
        dsimp only [DecisionTree.eval]
        refine ⟨hU, ?_, roots, hrc, fun x => hcov x (hU ▸ Finset.mem_univ x)⟩
        have : U.card ≤ n := by simpa using Finset.card_le_univ U
        omega
  obtain ⟨_, hlg, roots, hrc, hcov⟩ := hgen n ∅ ∅ 0 0 (by simp) (by simp) (by simp) (by simp)
  refine ⟨hlg, ?_⟩
  -- Every quotient component contains an image of some element of `roots`.
  have : Fintype (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n))))) :=
    Fintype.ofFinite _
  rw [twoOutCompCount_eq_card]
  have hsurj :
      Finset.univ ⊆ roots.image (contractMap id (twoOutEdges G ω : Set (Sym2 (Fin n)))) := by
    intro q _
    obtain ⟨x, rfl⟩ := contractMap_surjective id (twoOutEdges G ω : Set (Sym2 (Fin n))) q
    obtain ⟨y, hy, hj⟩ := hcov x
    exact Finset.mem_image.mpr ⟨y, hy, (contractMap_eq_iff id _).mpr hj⟩
  calc Fintype.card (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n)))))
      = (Finset.univ : Finset _).card := (Finset.card_univ).symm
    _ ≤ (roots.image (contractMap id (twoOutEdges G ω : Set (Sym2 (Fin n))))).card :=
        Finset.card_le_card hsurj
    _ ≤ roots.card := Finset.card_image_le
    _ ≤ _ := hrc

/-- Clean `NoReuse` proof for `fullExploreTree` (tracking `done ⊆ A`). -/
private theorem fullExploreTree_noReuse_empty {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) :
    (fullExploreTree G L n ∅ 0 0).NoReuse ∅ := by
  have hgen : ∀ (steps : ℕ) (U : Finset (Fin n)) (lg sm : ℕ),
      (fullExploreTree G L steps U lg sm).NoReuse (slotsOf U) := by
    intro steps
    induction steps with
    | zero => intro U lg sm; trivial
    | succ steps ih =>
      intro U lg sm
      unfold fullExploreTree
      split_ifs with hne
      · have hbind : ∀ (fuel : ℕ) (A done : Finset (Fin n)),
            done ⊆ A → Disjoint A U →
            ((phaseSteps G L U fuel A done).bind fun r =>
              fullExploreTree G L steps r.1 (lg + if r.2.1 then 1 else 0)
                (sm + if r.2.2 then 1 else 0)).NoReuse (slotsOf (U ∪ done)) := by
          intro fuel
          induction fuel with
          | zero =>
            intro A done hsub _
            simp only [phaseSteps, DecisionTree.bind]
            exact DecisionTree.noReuse_mono (by
              intro ⟨v, b⟩ h
              simp only [slotsOf, Finset.mem_product, Finset.mem_union, Finset.mem_univ,
                and_true] at h ⊢
              exact h.imp id (fun hd => hsub hd)) (ih (U ∪ A) _ _)
          | succ fuel ihf =>
            intro A done hsub hdisj
            unfold phaseSteps
            split_ifs with hL hne'
            · simp only [DecisionTree.bind]
              exact DecisionTree.noReuse_mono (by
                intro ⟨v, b⟩ h
                simp only [slotsOf, Finset.mem_product, Finset.mem_union, Finset.mem_univ,
                  and_true] at h ⊢
                exact h.imp id (fun hd => hsub hd)) (ih (U ∪ A) _ _)
            · let u := (A \ done).min' hne'
              have hu_mem : u ∈ A \ done := Finset.min'_mem _ hne'
              have huA : u ∈ A := (Finset.mem_sdiff.mp hu_mem).1
              have huD : u ∉ done := (Finset.mem_sdiff.mp hu_mem).2
              have huU : u ∉ U := Finset.disjoint_left.mp hdisj huA
              have hs1 : (u, false) ∉ slotsOf (U ∪ done) := by simp [slotsOf, huU, huD]
              simp only [DecisionTree.bind]
              refine ⟨hs1, fun w₁ => ?_⟩
              dsimp only
              split_ifs with hw₁U hL₁
              · simp only [DecisionTree.bind]
                exact DecisionTree.noReuse_mono (by
                  intro ⟨v, b⟩ h
                  simp only [slotsOf, Finset.mem_insert, Finset.mem_product, Finset.mem_union,
                    Finset.mem_univ, and_true, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, _⟩ | (hvU | hvD)
                  · exact Or.inr huA
                  · exact Or.inl hvU
                  · exact Or.inr (hsub hvD)) (ih (U ∪ A) _ _)
              · simp only [DecisionTree.bind]
                exact DecisionTree.noReuse_mono (by
                  intro ⟨v, b⟩ h
                  simp only [slotsOf, Finset.mem_insert, Finset.mem_product, Finset.mem_union,
                    Finset.mem_univ, and_true, Prod.mk.injEq] at h ⊢
                  rcases h with ⟨rfl, _⟩ | (hvU | hvD)
                  · exact Or.inr (Or.inr huA)
                  · exact Or.inl hvU
                  · exact Or.inr (Or.inr (hsub hvD)))
                  (ih (U ∪ Insert.insert w₁.1 A) _ _)
              · have hs2 : (u, true) ∉ Insert.insert (u, false) (slotsOf (U ∪ done)) := by
                  simp [slotsOf, huU, huD]
                simp only [DecisionTree.bind]
                refine ⟨hs2, fun w₂ => ?_⟩
                dsimp only
                split_ifs with hw₂U
                · simp only [DecisionTree.bind]
                  exact DecisionTree.noReuse_mono (by
                    intro ⟨v, b⟩ h
                    simp only [slotsOf, Finset.mem_insert, Finset.mem_product, Finset.mem_union,
                      Finset.mem_univ, and_true, Prod.mk.injEq] at h ⊢
                    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | (hvU | hvD)
                    · exact Or.inr (Or.inr huA)
                    · exact Or.inr (Or.inr huA)
                    · exact Or.inl hvU
                    · exact Or.inr (Or.inr (hsub hvD)))
                    (ih (U ∪ Insert.insert w₁.1 A) _ _)
                · have hsub' : Insert.insert u done ⊆
                      Insert.insert w₂.1 (Insert.insert w₁.1 A) :=
                    Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huA))
                      (hsub.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
                  have hdisj' : Disjoint (Insert.insert w₂.1 (Insert.insert w₁.1 A)) U :=
                    Finset.disjoint_insert_left.mpr
                      ⟨hw₂U, Finset.disjoint_insert_left.mpr ⟨hw₁U, hdisj⟩⟩
                  have heq :
                      Insert.insert (u, true) (Insert.insert (u, false) (slotsOf (U ∪ done))) =
                        slotsOf (U ∪ Insert.insert u done) := by
                    ext ⟨v, b⟩
                    simp only [slotsOf, Finset.mem_insert, Finset.mem_product, Finset.mem_union,
                      Finset.mem_univ, and_true, Prod.mk.injEq]
                    cases b <;> tauto
                  rw [heq]
                  exact ihf _ _ hsub' hdisj'
            · simp only [DecisionTree.bind]
              exact DecisionTree.noReuse_mono (by
                intro ⟨v, b⟩ h
                simp only [slotsOf, Finset.mem_product, Finset.mem_union, Finset.mem_univ,
                  and_true] at h ⊢
                exact h.imp id (fun hd => hsub hd)) (ih (U ∪ A) _ _)
        unfold runPhaseTree
        simp only [hne, ↓reduceDIte]
        have hdisj : Disjoint ({(Finset.univ \ U).min' hne} : Finset (Fin n)) U :=
          Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
        have h0 : slotsOf (U ∪ ∅) = slotsOf U := by simp
        simpa only [h0] using hbind L {(Finset.univ \ U).min' hne} ∅ (Finset.empty_subset _) hdisj
      · trivial
  have h0 : slotsOf (∅ : Finset (Fin n)) = ∅ := by simp [slotsOf]
  simpa only [h0] using hgen n ∅ 0 0

/-- Elementary power growth bound: for `δ ≥ 512` and `q ≥ 1`, `2 * q ≤ δ ^ (2 * q - 1)`. -/
private theorem two_mul_le_pow_two_mul_sub_one {δ : ℕ} (hδ : 512 ≤ δ) :
    ∀ q : ℕ, 1 ≤ q → 2 * q ≤ δ ^ (2 * q - 1)
  | 0, h => by omega
  | 1, _ => by simp; omega
  | q + 2, _ => by
    have ih := two_mul_le_pow_two_mul_sub_one hδ (q + 1) (by omega)
    have hexp : 2 * (q + 2) - 1 = (2 * (q + 1) - 1) + 2 := by omega
    rw [hexp, pow_add]
    have h4 : 4 ≤ δ ^ 2 := by nlinarith
    have hq2 : 2 * (q + 2) ≤ 4 * (2 * (q + 1)) := by omega
    calc 2 * (q + 2)
        ≤ (2 * (q + 1)) * 4 := by omega
      _ ≤ δ ^ (2 * (q + 1) - 1) * δ ^ 2 := Nat.mul_le_mul ih h4

/-- **Theorem `theorem:2outcontraction` (Vertex Count Bound, Ghaffari–Nowicki–Thorup SODA 2020
Thm 2.3)**: For any user-chosen exponent `c ≥ 1` and any simple graph `G` on `Fin n` (`n ≥ 2`)
with minimum degree `δ ≥ 1`, a random 2-out contraction has at most `(1024 + c) * (n / δ)`
vertices with probability at least `1 - 1 / n ^ c`. -/
theorem twoOut_compCount_whp {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) (c : ℕ) (hc : 1 ≤ c) :
    (twoOutPMF G hδ hmin).toOuterMeasure
        {ω | (1024 + c) * (n / δ) < twoOutCompCount G ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
  classical
  have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ hmin
  have hδlt : δ < n := by
    have h0 := G.degree_lt_card_verts ⟨0, by omega⟩
    rw [Fintype.card_fin] at h0
    exact lt_of_le_of_lt (hmin ⟨0, by omega⟩) h0
  let q : ℕ := n / δ
  have hq1 : 1 ≤ q := Nat.div_pos hδlt.le (by omega)
  have hn_lt_2δq : n < 2 * δ * q := by
    have hdiv := Nat.div_add_mod n δ
    have hmod := Nat.mod_lt n (by omega : 0 < δ)
    change δ * q + n % δ = n at hdiv
    nlinarith
  by_cases hsmallδ : δ < 512
  · have hdet : ∀ ω : TwoOutChoice G, twoOutCompCount G ω ≤ (1024 + c) * q := by
      intro ω
      have h1 : twoOutCompCount G ω ≤ n := twoOutCompCount_le_n G ω
      nlinarith
    have hempty : {ω : TwoOutChoice G | (1024 + c) * q < twoOutCompCount G ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hdet ω
    rw [hempty]
    simp
  · push Not at hsmallδ
    let L : ℕ := δ / 32
    have hL16 : 16 ≤ L := by omega
    have hL1 : 1 ≤ L := by omega
    have hδ_le_64L : δ ≤ 64 * L := by omega
    let bad : Finset (TwoOutChoice G) :=
      Finset.univ.filter fun ω => (1024 + c) * q < twoOutCompCount G ω
    let t := fullExploreTree G L n ∅ 0 0
    have hnoReuse : t.NoReuse ∅ := fullExploreTree_noReuse_empty G L
    -- Every `ω ∈ bad` has `smallCount ≥ (256 + c) * q`.
    have hbad_sm : ∀ ω ∈ bad, (256 + c) * q ≤ (t.eval ω).2.2 := by
      intro ω hω
      have hgt : (1024 + c) * q < twoOutCompCount G ω := (Finset.mem_filter.mp hω).2
      obtain ⟨hlg, hcomp⟩ := fullExploreTree_eval_comp_le G hL1 ω
      have hlg_bound : (t.eval ω).2.1 ≤ 128 * q := by
        have h1 : (t.eval ω).2.1 * δ ≤ 64 * n := by
          calc (t.eval ω).2.1 * δ
              ≤ (t.eval ω).2.1 * (64 * L) := Nat.mul_le_mul_left _ hδ_le_64L
            _ = 64 * ((t.eval ω).2.1 * L) := by ring
            _ ≤ 64 * n := Nat.mul_le_mul_left 64 hlg
        have h2 : 64 * n < (128 * q) * δ := by nlinarith
        have h3 : (t.eval ω).2.1 * δ < (128 * q) * δ := lt_of_le_of_lt h1 h2
        exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)
      dsimp only [t] at hlg_bound ⊢
      nlinarith
    -- Markov inequality using `DecisionTree.avg_eval_eq_expect` and `fullExploreTree_mgf_le`.
    have hδpos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1 : (1 : ℝ) ≤ (δ : ℝ) ^ 2 := by
      have : (512 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hsmallδ
      nlinarith
    have hmarkov :
        ((bad.card : ℝ) / (Fintype.card (TwoOutChoice G) : ℝ)) *
            ((δ : ℝ) ^ 2) ^ ((256 + c) * q) ≤
          (1 + 256 / (δ : ℝ)) ^ n := by
      have hsum_le :
          (bad.card : ℝ) * ((δ : ℝ) ^ 2) ^ ((256 + c) * q) ≤
            ∑ ω : TwoOutChoice G, ((δ : ℝ) ^ 2) ^ (t.eval ω).2.2 := by
        calc (bad.card : ℝ) * ((δ : ℝ) ^ 2) ^ ((256 + c) * q)
            = ∑ _ω ∈ bad, ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ω ∈ bad, ((δ : ℝ) ^ 2) ^ (t.eval ω).2.2 :=
                Finset.sum_le_sum fun ω hω =>
                  pow_le_pow_right₀ hM1 (hbad_sm ω hω)
          _ ≤ ∑ ω : TwoOutChoice G, ((δ : ℝ) ^ 2) ^ (t.eval ω).2.2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      have hcard_pos : (0 : ℝ) < (Fintype.card (TwoOutChoice G) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have havg := DecisionTree.avg_eval_eq_expect (f := fun r => ((δ : ℝ) ^ 2) ^ r.2.2) hnoReuse
      have hmgf := fullExploreTree_mgf_le hsmallδ hmin n ∅ 0 0
      simp only [pow_zero, mul_one] at hmgf
      calc ((bad.card : ℝ) / (Fintype.card (TwoOutChoice G) : ℝ)) *
              ((δ : ℝ) ^ 2) ^ ((256 + c) * q)
          = ((bad.card : ℝ) * ((δ : ℝ) ^ 2) ^ ((256 + c) * q)) /
              (Fintype.card (TwoOutChoice G) : ℝ) := by ring
        _ ≤ (∑ ω : TwoOutChoice G, ((δ : ℝ) ^ 2) ^ (t.eval ω).2.2) /
              (Fintype.card (TwoOutChoice G) : ℝ) :=
              div_le_div_of_nonneg_right hsum_le hcard_pos.le
        _ = t.expect (fun r => ((δ : ℝ) ^ 2) ^ r.2.2) := havg
        _ ≤ (1 + 256 / (δ : ℝ)) ^ n := hmgf
    -- Bound `(n : ℝ) ^ c * (1 + 256 / δ) ^ n ≤ (δ ^ 2) ^ ((256 + c) * q)`.
    have hnc_le : (n : ℝ) ^ c ≤ ((δ : ℝ) ^ 2) ^ (c * q) := by
      have hn_le_pow : n ≤ δ ^ (2 * q) := by
        have h2q := two_mul_le_pow_two_mul_sub_one hsmallδ q hq1
        have hexp : 2 * q = (2 * q - 1) + 1 := by omega
        calc n ≤ 2 * δ * q := hn_lt_2δq.le
          _ = (2 * q) * δ := by ring
          _ ≤ δ ^ (2 * q - 1) * δ := Nat.mul_le_mul_right δ h2q
          _ = δ ^ (2 * q) := by rw [← pow_succ, ← hexp]
      have hn_le_r : (n : ℝ) ≤ (δ : ℝ) ^ (2 * q) := by exact_mod_cast hn_le_pow
      calc (n : ℝ) ^ c
          ≤ ((δ : ℝ) ^ (2 * q)) ^ c := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_r c
        _ = (δ : ℝ) ^ (2 * (c * q)) := by rw [← pow_mul]; ring_nf
        _ = ((δ : ℝ) ^ 2) ^ (c * q) := by rw [pow_mul]
    have hexp_le : (1 + 256 / (δ : ℝ)) ^ n ≤ ((δ : ℝ) ^ 2) ^ (256 * q) := by
      have h1 : (1 + 256 / (δ : ℝ)) ^ n ≤ (Real.exp (256 / (δ : ℝ))) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        linarith [Real.add_one_le_exp (256 / (δ : ℝ))]
      have h2 : (Real.exp (256 / (δ : ℝ))) ^ n = Real.exp ((n : ℝ) * (256 / (δ : ℝ))) := by
        rw [← Real.exp_nat_mul]
      have h3 : (n : ℝ) * (256 / (δ : ℝ)) ≤ ((512 * q : ℕ) : ℝ) := by
        have hnr : (n : ℝ) ≤ 2 * (δ : ℝ) * (q : ℝ) := by exact_mod_cast hn_lt_2δq.le
        have hcalc : (n : ℝ) * (256 / (δ : ℝ)) ≤ (2 * (δ : ℝ) * (q : ℝ)) * (256 / (δ : ℝ)) :=
          mul_le_mul_of_nonneg_right hnr (by positivity)
        have hsimp : (2 * (δ : ℝ) * (q : ℝ)) * (256 / (δ : ℝ)) = ((512 * q : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have h4 : Real.exp ((512 * q : ℕ) : ℝ) = (Real.exp 1) ^ (512 * q) := by
        rw [← Real.exp_nat_mul, mul_one]
      have he_le_δ : Real.exp 1 ≤ (δ : ℝ) := by
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hδr : (512 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hsmallδ
        linarith
      calc (1 + 256 / (δ : ℝ)) ^ n
          ≤ Real.exp ((n : ℝ) * (256 / (δ : ℝ))) := h2 ▸ h1
        _ ≤ Real.exp ((512 * q : ℕ) : ℝ) := Real.exp_le_exp.mpr h3
        _ = (Real.exp 1) ^ (512 * q) := h4
        _ ≤ (δ : ℝ) ^ (512 * q) := pow_le_pow_left₀ (Real.exp_pos 1).le he_le_δ _
        _ = ((δ : ℝ) ^ 2) ^ (256 * q) := by
            rw [← pow_mul]; congr 1; omega
    have hprod_le :
        (n : ℝ) ^ c * (1 + 256 / (δ : ℝ)) ^ n ≤ ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := by
      calc (n : ℝ) ^ c * (1 + 256 / (δ : ℝ)) ^ n
          ≤ ((δ : ℝ) ^ 2) ^ (c * q) * ((δ : ℝ) ^ 2) ^ (256 * q) :=
            mul_le_mul hnc_le hexp_le (by positivity) (by positivity)
        _ = ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := by
            rw [← pow_add]; congr 1; ring
    have hpow_pos : (0 : ℝ) < ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := by positivity
    have hnat_bound : bad.card * n ^ c ≤ Fintype.card (TwoOutChoice G) := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (TwoOutChoice G) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have h1 :
          ((bad.card : ℝ) / (Fintype.card (TwoOutChoice G) : ℝ)) * (n : ℝ) ^ c *
              ((δ : ℝ) ^ 2) ^ ((256 + c) * q) ≤
            1 * ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := by
        calc _ = (n : ℝ) ^ c * (((bad.card : ℝ) / (Fintype.card (TwoOutChoice G) : ℝ)) *
                ((δ : ℝ) ^ 2) ^ ((256 + c) * q)) := by ring
          _ ≤ (n : ℝ) ^ c * (1 + 256 / (δ : ℝ)) ^ n :=
                mul_le_mul_of_nonneg_left hmarkov (by positivity)
          _ ≤ ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := hprod_le
          _ = 1 * ((δ : ℝ) ^ 2) ^ ((256 + c) * q) := (one_mul _).symm
      have h2 : ((bad.card : ℝ) / (Fintype.card (TwoOutChoice G) : ℝ)) * (n : ℝ) ^ c ≤ 1 :=
        le_of_mul_le_mul_right h1 hpow_pos
      have h3 : (bad.card : ℝ) * (n : ℝ) ^ c ≤ (Fintype.card (TwoOutChoice G) : ℝ) := by
        have := (div_mul_eq_mul_div (bad.card : ℝ) (Fintype.card (TwoOutChoice G) : ℝ)
          ((n : ℝ) ^ c)) ▸ h2
        exact (div_le_one hcard_pos).mp this
      have hcast : ((bad.card * n ^ c : ℕ) : ℝ) ≤ (Fintype.card (TwoOutChoice G) : ℝ) := by
        push_cast; exact h3
      exact_mod_cast hcast
    rw [twoOutPMF_toOuterMeasure]
    simp only [Set.mem_ofPred_eq]
    change ((bad.card : ℝ≥0∞) / (Fintype.card (TwoOutChoice G) : ℝ≥0∞)) ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)
    have hcard_ne0 : (Fintype.card (TwoOutChoice G) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnc_ne0 : ((n ^ c : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_pos (by omega : 0 < n) c).ne'
    rw [ENNReal.div_le_iff hcard_ne0 (ENNReal.natCast_ne_top _),
      one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hnc_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hnat_bound

/-- **Theorem `theorem:2outcontraction` (Ghaffari–Nowicki–Thorup SODA 2020 Theorem 2.3;
`main.tex`, lines 243–246)**:
Given a simple graph `G` on `Fin n` (`n ≥ 2`) with minimum degree `δ ≥ 1` and any exponent
`c ≥ 1`, a random 2-out contraction `ω ~ twoOutPMF G hδ hmin` satisfies simultaneously:
1. every sample uses at most `2 * n` edges,
2. the number of contracted vertices is at most `(1024 + c) * (n / δ)` with failure probability
   at most `1 / n ^ c`, and
3. every fixed non-trivial minimum cut `S` of `G` survives contraction with probability at least
   `1 / 256`. -/
theorem theorem_2outcontraction {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) (c : ℕ) (hc : 1 ≤ c) :
    (∀ ω : TwoOutChoice G, (twoOutEdges G ω).card ≤ 2 * n) ∧
    (twoOutPMF G hδ hmin).toOuterMeasure
        {ω | (1024 + c) * (n / δ) < twoOutCompCount G ω} ≤
      (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
    (∀ S : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) S →
      (1 : ℝ≥0∞) / 256 ≤
        (twoOutPMF G hδ hmin).toOuterMeasure {ω | TwoOutPreservesCut G S ω}) :=
  ⟨card_twoOutEdges_le G, twoOut_compCount_whp hn hδ hmin c hc,
    fun _ hS => twoOut_preserves_cut_prob_ge hδ hmin hS⟩

end ComponentCount

end Papers.arxiv_2509_05157
