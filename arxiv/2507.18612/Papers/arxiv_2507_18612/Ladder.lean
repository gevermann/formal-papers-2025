module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Shaw, Kuldeep S. Meel, "Approximate
   SMT Counting Beyond Discrete Domains", arXiv:2507.18612, https://arxiv.org/abs/2507.18612,
   DOI: https://doi.org/10.1109/DAC63849.2025.11133351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18612.Algorithm
public import Papers.arxiv_2507_18612.Defs
public import Papers.arxiv_2507_18612.HashFamilies
public import Papers.arxiv_2507_18612.Probability
import CslibFrontier.Foundations.Data.Finset.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Pairwise Independence, Ladder Decomposition, and Analytic Bounds

This module develops the probabilistic core of the single-iteration analysis for `pact`
(`arXiv:2507.18612`, Theorem 1) together with the probabilistic counterexample to the literal
pseudocode of Algorithm 2 (`main.tex:442-461`).

## Main results

* `Papers.arxiv_2507_18612.dens_levelCell_le`: exact marginal pairwise independence on the
  single-iteration seed space `IterSeed` at every ladder level `(i, j)`.
* `Papers.arxiv_2507_18612.fixLastHashLiteralShift_fails_high_prob`: probabilistic refutation
  showing literal Algorithm 2 (`main.tex:442-461`) returns `⊥` with probability `> 9 / 10` on any
  formula with `61` projected solutions at `ε = 1`.
* `Papers.arxiv_2507_18612.singleIter_fail_subset_ladder`: merged-level ladder event inclusion
  covering every single-iteration approximation failure.
* `Papers.arxiv_2507_18612.exists_target_level`: existence of the unique first ladder level
  `(bStar, jStar)` whose expected cell size falls at or below the pivot `pactPivot ε`.
* `Papers.arxiv_2507_18612.dens_small_bound_real`, `dens_not_small_bound_real`,
  `dens_small_and_badEst_bound_real`, `dens_merge_bound_real`: real-valued Cantelli and shifted
  two-sided Markov bounds for each term of the ladder union bound.
-/

public section

namespace Papers.arxiv_2507_18612

open Finset Cslib.Probability
open scoped BigOperators

/-! ### Exact Marginal Pairwise Independence on `IterSeed` -/

section MarginalHash

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem dens_filter_fst_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (P : α → Prop) [DecidablePred P] :
    dens {p : α × β | P p.1} = dens {a : α | P a} := by
  have hfilt : (univ.filter fun p : α × β => P p.1) =
      (univ.filter fun a : α => P a) ×ˢ (univ : Finset β) := by
    ext ⟨a, b⟩; simp
  have hβ : (Fintype.card β : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (univ.filter fun p : α × β => P p.1).dens = (univ.filter fun a : α => P a).dens
  rw [hfilt, dens_eq_card_div_card, card_product, card_univ, Fintype.card_prod, Nat.cast_mul,
    Nat.cast_mul, mul_div_mul_right _ _ hβ, ← dens_eq_card_div_card]

private def splitFinPrefix {α : Type*} {mMax k : ℕ} (hk : k ≤ mMax) :
    (Fin mMax → α) ≃ (Fin k → α) × (Fin (mMax - k) → α) where
  toFun f := (fun i => f ⟨i.val, by omega⟩, fun i => f ⟨k + i.val, by omega⟩)
  invFun p i := if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
  left_inv f := by
    funext i
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg f (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i; simp [i.isLt]
    · funext i
      have h : ¬ (k + i.val < k) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

private def splitPiProd {κ : Type*} {A B : κ → Type*} :
    (∀ k, A k × B k) ≃ (∀ k, A k) × (∀ k, B k) where
  toFun f := (fun k => (f k).1, fun k => (f k).2)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

private def splitDepAt {n : ℕ} {α : Fin n → Type*} (j0 : Fin n) :
    (∀ k : Fin n, α k) ≃ α j0 × (∀ k : {k : Fin n // k ≠ j0}, α k.1) where
  toFun f := (f j0, fun k => f k.1)
  invFun p k := if h : k = j0 then h ▸ p.1 else p.2 ⟨k, h⟩
  left_inv f := by
    funext k
    by_cases h : k = j0
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext ⟨k, hk⟩; simp [hk]

/-- **Exact marginal pairwise independence on `IterSeed`**: any cell-size bound valid for every
pairwise independent hash family of codomain cardinality `levelPartitions fam i j` and every
fixed target lifts directly to `IterSeed w fam mMax` at ladder level `(i, j)` (`1 ≤ i ≤ mMax`). -/
public theorem dens_levelCell_le {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax)
    (j : Fin (numSubLevels fam)) (E : ℕ → Prop) [DecidablePred E] {B : ℝ}
    (hB : ∀ {ι Y : Type} [Fintype ι] [Nonempty ι] [Fintype Y] [DecidableEq Y] [Nonempty Y]
      (h : ι → ProjAssign w → Y), IsPairwiseIndependentHash h →
      Fintype.card Y = levelPartitions fam i j →
      ∀ y : Y, (dens {s : ι | E #{σ ∈ F.projectedSol | h s σ = y}} : ℝ) ≤ B) :
    (dens {seed : IterSeed w fam mMax | E (levelCellCard F seed i j)} : ℝ) ≤ B := by
  classical
  have hshift_init : fam = .shift → 0 < pactInitEll fam := by
    intro hf; subst hf; decide
  have hshift_sub : fam = .shift → 0 < subEll fam j := by
    intro hf; subst hf; exact subEll_pos_of_shift j
  by_cases hj : j.val < numSubLevels fam - 1
  · let j0 : Fin (numSubLevels fam - 1) := ⟨j.val, hj⟩
    let k := i - 1
    have hk : k ≤ mMax := by omega
    let eOuter := splitFinPrefix (α := SingleConstraint w fam (pactInitEll fam)) hk
    let eFix := splitDepAt (α := fun r : Fin (numSubLevels fam - 1) =>
      SingleConstraint w fam (subEll fam ⟨r.val, by cases fam <;> omega⟩)) j0
    let ASeed := (Fin k → SingleSeed w fam (pactInitEll fam)) × SingleSeed w fam (subEll fam j)
    let ARange := (Fin k → SingleRange fam (pactInitEll fam)) × SingleRange fam (subEll fam j)
    let Rest := (Fin (mMax - k) → SingleConstraint w fam (pactInitEll fam)) ×
      (∀ r : {r : Fin (numSubLevels fam - 1) // r ≠ j0},
        SingleConstraint w fam (subEll fam ⟨r.1.val, by cases fam <;> omega⟩))
    have hRestNe : Nonempty Rest :=
      ⟨(fun _ => (Classical.choice inferInstance, Classical.choice inferInstance),
        fun _ => (Classical.choice inferInstance, Classical.choice inferInstance))⟩
    have hASeedNe : Nonempty ASeed :=
      ⟨(fun _ => Classical.choice inferInstance, Classical.choice inferInstance)⟩
    have hARangeNe : Nonempty ARange :=
      ⟨(fun _ => Classical.choice inferInstance, Classical.choice inferInstance)⟩
    let eFull : IterSeed w fam mMax ≃ (ASeed × ARange) × Rest :=
      (iterSeedEquiv w fam mMax).trans <|
      (eOuter.prodCongr eFix).trans <|
      { toFun := fun ⟨⟨pref, tail⟩, ⟨fj, frest⟩⟩ =>
          let pr := splitPiProd pref
          (((pr.1, fj.1), (pr.2, fj.2)), (tail, frest))
        invFun := fun ⟨⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩, ⟨tail, frest⟩⟩ =>
          ((splitPiProd.symm (s1, t1), tail), ((s2, t2), frest))
        left_inv := fun ⟨⟨pref, tail⟩, ⟨fj, frest⟩⟩ => by simp [splitPiProd]
        right_inv := fun ⟨⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩, ⟨tail, frest⟩⟩ => by simp [splitPiProd] }
    let hAct : ASeed → ProjAssign w → ARange := fun s σ =>
      (fun r => singleHashEval w fam (pactInitEll fam) (s.1 r) σ,
        singleHashEval w fam (subEll fam j) s.2 σ)
    have hhAct : IsPairwiseIndependentHash hAct :=
      isPairwiseIndependentHash_prod
        (isPairwiseIndependentHash_pi
          (fun (_ : Fin k) => singleHashEval w fam (pactInitEll fam))
          (fun _ => isPairwiseIndependentHash_singleHashEval w fam (pactInitEll fam) hshift_init))
        (isPairwiseIndependentHash_singleHashEval w fam (subEll fam j) hshift_sub)
    have hcardY : Fintype.card ARange = levelPartitions fam i j := by
      rw [levelPartitions_eq_mul, outerRangeCard_eq_hashRangeCard]
      simp only [ARange, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        card_singleRange, Finset.prod_const, Finset.card_univ, k]
    have hholds : ∀ (p : (ASeed × ARange) × Rest) (σ : ProjAssign w),
        levelHolds (eFull.symm p) i j σ ↔ hAct p.1.1 σ = p.1.2 := by
      intro ⟨⟨⟨s1, s2⟩, ⟨t1, t2⟩⟩, ⟨tail, frest⟩⟩ σ
      simp only [levelHolds_of_lt _ _ hj, outerPrefixHolds_iff, SingleConstraint.holds_iff, hAct]
      rw [Prod.ext_iff, funext_iff]
      have hfix : (eFull.symm (((s1, s2), (t1, t2)), (tail, frest))).fix ⟨j.val, hj⟩ =
          (s2, t2) := by
        change (eFix.symm ((s2, t2), frest)) j0 = (s2, t2)
        simp [eFix, splitDepAt]
      rw [hfix]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun r => ?_, h2⟩
        have hr := h1 ⟨r.val, by omega⟩ r.isLt
        simpa [eFull, iterSeedEquiv_symm_apply, eOuter, splitFinPrefix, splitPiProd, r.isLt]
          using hr
      · rintro ⟨h1, h2⟩
        refine ⟨fun r hr => ?_, h2⟩
        have hrk : r.val < k := hr
        have hr' := h1 ⟨r.val, hrk⟩
        simpa [eFull, iterSeedEquiv_symm_apply, eOuter, splitFinPrefix, splitPiProd, hrk]
          using hr'
    have hdens_eq : dens {seed : IterSeed w fam mMax | E (levelCellCard F seed i j)} =
        dens {p : ASeed × ARange | E #{σ ∈ F.projectedSol | hAct p.1 σ = p.2}} := by
      rw [← Fintype.dens_filter_comp_equiv eFull.symm]
      have hcongr : (univ.filter fun p : (ASeed × ARange) × Rest =>
            E (levelCellCard F (eFull.symm p) i j)) =
          (univ.filter fun p : (ASeed × ARange) × Rest =>
            E #{σ ∈ F.projectedSol | hAct p.1.1 σ = p.1.2}) := by
        ext p
        simp only [mem_filter, mem_univ, true_and]
        have hf : F.projectedSol.filter (levelHolds (eFull.symm p) i j) =
            F.projectedSol.filter (fun σ => hAct p.1.1 σ = p.1.2) :=
          Finset.filter_congr fun σ _ => hholds p σ
        rw [levelCellCard_eq_card_filter, hf]
      change (univ.filter fun p : (ASeed × ARange) × Rest =>
        E (levelCellCard F (eFull.symm p) i j)).dens = _
      rw [hcongr]
      exact dens_filter_fst_eq (α := ASeed × ARange) (β := Rest)
        (fun q => E #{σ ∈ F.projectedSol | hAct q.1 σ = q.2})
    rw [hdens_eq]
    refine dens_filter_prod_target_le
      (fun s y => E #{σ ∈ F.projectedSol | hAct s σ = y}) fun y => ?_
    let eSeedFin : Fin (Fintype.card ASeed) ≃ ASeed := (Fintype.equivFin ASeed).symm
    have hfin_ne : Nonempty (Fin (Fintype.card ASeed)) :=
      ⟨eSeedFin.symm (Classical.choice hASeedNe)⟩
    have hhFin := hhAct.comp_seedEquiv eSeedFin
    have hcomp : (dens {s : ASeed | E #{σ ∈ F.projectedSol | hAct s σ = y}} : ℝ) =
        (dens {s : Fin (Fintype.card ASeed) |
          E #{σ ∈ F.projectedSol | hAct (eSeedFin s) σ = y}} : ℝ) := by
      exact_mod_cast (Fintype.dens_filter_comp_equiv eSeedFin
        (fun s => E #{σ ∈ F.projectedSol | hAct s σ = y})).symm
    rw [hcomp]
    exact hB (fun s => hAct (eSeedFin s)) hhFin hcardY y
  · let eOuter := splitFinPrefix (α := SingleConstraint w fam (pactInitEll fam)) him
    let ASeed := Fin i → SingleSeed w fam (pactInitEll fam)
    let ARange := Fin i → SingleRange fam (pactInitEll fam)
    let Rest := (Fin (mMax - i) → SingleConstraint w fam (pactInitEll fam)) ×
      (∀ r : Fin (numSubLevels fam - 1),
        SingleConstraint w fam (subEll fam ⟨r.val, by cases fam <;> omega⟩))
    have hRestNe : Nonempty Rest :=
      ⟨(fun _ => (Classical.choice inferInstance, Classical.choice inferInstance),
        fun _ => (Classical.choice inferInstance, Classical.choice inferInstance))⟩
    have hASeedNe : Nonempty ASeed := ⟨fun _ => Classical.choice inferInstance⟩
    have hARangeNe : Nonempty ARange := ⟨fun _ => Classical.choice inferInstance⟩
    let eFull : IterSeed w fam mMax ≃ (ASeed × ARange) × Rest :=
      (iterSeedEquiv w fam mMax).trans <|
      (eOuter.prodCongr (Equiv.refl _)).trans <|
      { toFun := fun ⟨⟨pref, tail⟩, ffix⟩ => (splitPiProd pref, (tail, ffix))
        invFun := fun ⟨pr, ⟨tail, ffix⟩⟩ => ((splitPiProd.symm pr, tail), ffix)
        left_inv := fun ⟨⟨pref, tail⟩, ffix⟩ => by simp [splitPiProd]
        right_inv := fun ⟨pr, ⟨tail, ffix⟩⟩ => by simp [splitPiProd] }
    let hAct : ASeed → ProjAssign w → ARange := fun s σ r =>
      singleHashEval w fam (pactInitEll fam) (s r) σ
    have hhAct : IsPairwiseIndependentHash hAct :=
      isPairwiseIndependentHash_pi
        (fun (_ : Fin i) => singleHashEval w fam (pactInitEll fam))
        (fun _ => isPairwiseIndependentHash_singleHashEval w fam (pactInitEll fam) hshift_init)
    have hj_eq : j = ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ :=
      Fin.ext (by have := j.isLt; dsimp only; omega)
    have hcardY : Fintype.card ARange = levelPartitions fam i j := by
      rw [hj_eq, levelPartitions_last fam hi1]
      simp only [ARange, Fintype.card_pi, Fintype.card_fin, card_singleRange, Finset.prod_const,
        Finset.card_univ]
      rfl
    have hholds : ∀ (p : (ASeed × ARange) × Rest) (σ : ProjAssign w),
        levelHolds (eFull.symm p) i j σ ↔ hAct p.1.1 σ = p.1.2 := by
      intro ⟨⟨s1, t1⟩, ⟨tail, ffix⟩⟩ σ
      have hlast : levelHolds (eFull.symm ((s1, t1), tail, ffix)) i j σ ↔
          outerPrefixHolds (eFull.symm ((s1, t1), tail, ffix)) i σ := by
        have hlt : numSubLevels fam - 1 < numSubLevels fam := by cases fam <;> decide
        have h : ∀ j' : Fin (numSubLevels fam), j' = ⟨numSubLevels fam - 1, hlt⟩ →
            (levelHolds (eFull.symm ((s1, t1), tail, ffix)) i j' σ ↔
              outerPrefixHolds (eFull.symm ((s1, t1), tail, ffix)) i σ) := by
          rintro _ rfl
          exact levelHolds_last _ i σ
        exact h j hj_eq
      rw [hlast]
      simp only [outerPrefixHolds_iff, SingleConstraint.holds_iff, hAct]
      rw [funext_iff]
      constructor
      · intro h1 r
        have hr := h1 ⟨r.val, by omega⟩ r.isLt
        simpa [eFull, iterSeedEquiv_symm_apply, eOuter, splitFinPrefix, splitPiProd, r.isLt]
          using hr
      · intro h1 r hr
        have hr' := h1 ⟨r.val, hr⟩
        simpa [eFull, iterSeedEquiv_symm_apply, eOuter, splitFinPrefix, splitPiProd, hr] using hr'
    have hdens_eq : dens {seed : IterSeed w fam mMax | E (levelCellCard F seed i j)} =
        dens {p : ASeed × ARange | E #{σ ∈ F.projectedSol | hAct p.1 σ = p.2}} := by
      rw [← Fintype.dens_filter_comp_equiv eFull.symm]
      have hcongr : (univ.filter fun p : (ASeed × ARange) × Rest =>
            E (levelCellCard F (eFull.symm p) i j)) =
          (univ.filter fun p : (ASeed × ARange) × Rest =>
            E #{σ ∈ F.projectedSol | hAct p.1.1 σ = p.1.2}) := by
        ext p
        simp only [mem_filter, mem_univ, true_and]
        have hf : F.projectedSol.filter (levelHolds (eFull.symm p) i j) =
            F.projectedSol.filter (fun σ => hAct p.1.1 σ = p.1.2) :=
          Finset.filter_congr fun σ _ => hholds p σ
        rw [levelCellCard_eq_card_filter, hf]
      change (univ.filter fun p : (ASeed × ARange) × Rest =>
        E (levelCellCard F (eFull.symm p) i j)).dens = _
      rw [hcongr]
      exact dens_filter_fst_eq (α := ASeed × ARange) (β := Rest)
        (fun q => E #{σ ∈ F.projectedSol | hAct q.1 σ = q.2})
    rw [hdens_eq]
    refine dens_filter_prod_target_le
      (fun s y => E #{σ ∈ F.projectedSol | hAct s σ = y}) fun y => ?_
    let eSeedFin : Fin (Fintype.card ASeed) ≃ ASeed := (Fintype.equivFin ASeed).symm
    have hfin_ne : Nonempty (Fin (Fintype.card ASeed)) :=
      ⟨eSeedFin.symm (Classical.choice hASeedNe)⟩
    have hhFin := hhAct.comp_seedEquiv eSeedFin
    have hcomp : (dens {s : ASeed | E #{σ ∈ F.projectedSol | hAct s σ = y}} : ℝ) =
        (dens {s : Fin (Fintype.card ASeed) |
          E #{σ ∈ F.projectedSol | hAct (eSeedFin s) σ = y}} : ℝ) := by
      exact_mod_cast (Fintype.dens_filter_comp_equiv eSeedFin
        (fun s => E #{σ ∈ F.projectedSol | hAct s σ = y})).symm
    rw [hcomp]
    exact hB (fun s => hAct (eSeedFin s)) hhFin hcardY y

/-- Lower-tail Cantelli bound on `IterSeed` at ladder level `(i, j)`. -/
public theorem dens_levelCell_le_sub_le {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax)
    (j : Fin (numSubLevels fam)) {a : ℝ} (ha : 0 < a) :
    (dens {seed : IterSeed w fam mMax |
      (levelCellCard F seed i j : ℝ) ≤
        (F.projectedCount : ℝ) / levelPartitions fam i j - a} : ℝ) ≤
      ((F.projectedCount : ℝ) / levelPartitions fam i j) /
        ((F.projectedCount : ℝ) / levelPartitions fam i j + a ^ 2) := by
  classical
  refine dens_levelCell_le F hi1 him j
    (fun n => (n : ℝ) ≤ (F.projectedCount : ℝ) / levelPartitions fam i j - a) ?_
  intro ι Y _ _ _ _ _ h hh hcard y
  have h1 := dens_filter_le_sub_le hh F.projectedSol y ha
  simpa [F.card_projectedSol, hcard] using h1

/-- Upper-tail Cantelli bound on `IterSeed` at ladder level `(i, j)`. -/
public theorem dens_levelCell_add_le_le {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax)
    (j : Fin (numSubLevels fam)) {a : ℝ} (ha : 0 < a) :
    (dens {seed : IterSeed w fam mMax |
      (F.projectedCount : ℝ) / levelPartitions fam i j + a ≤
        (levelCellCard F seed i j : ℝ)} : ℝ) ≤
      ((F.projectedCount : ℝ) / levelPartitions fam i j) /
        ((F.projectedCount : ℝ) / levelPartitions fam i j + a ^ 2) := by
  classical
  refine dens_levelCell_le F hi1 him j
    (fun n => (F.projectedCount : ℝ) / levelPartitions fam i j + a ≤ (n : ℝ)) ?_
  intro ι Y _ _ _ _ _ h hh hcard y
  have h1 := dens_filter_add_le_le hh F.projectedSol y ha
  simpa [F.card_projectedSol, hcard] using h1

/-- Shifted two-sided Markov bound on `IterSeed` at ladder level `(i, j)`. -/
public theorem dens_levelCell_le_or_ge_le {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax)
    (j : Fin (numSubLevels fam)) {u A B R : ℝ} (hR : 0 < R) (hA : R ≤ A + u) (hB : R ≤ B - u) :
    (dens {seed : IterSeed w fam mMax |
      (levelCellCard F seed i j : ℝ) ≤
          (F.projectedCount : ℝ) / levelPartitions fam i j - A ∨
        (F.projectedCount : ℝ) / levelPartitions fam i j + B ≤
          (levelCellCard F seed i j : ℝ)} : ℝ) ≤
      ((F.projectedCount : ℝ) / levelPartitions fam i j + u ^ 2) / R ^ 2 := by
  classical
  refine dens_levelCell_le F hi1 him j
    (fun n => (n : ℝ) ≤ (F.projectedCount : ℝ) / levelPartitions fam i j - A ∨
      (F.projectedCount : ℝ) / levelPartitions fam i j + B ≤ (n : ℝ)) ?_
  intro ι Y _ _ _ _ _ h hh hcard y
  have h1 := dens_filter_le_or_ge_le hh F.projectedSol y hR hA hB
  simpa [F.card_projectedSol, hcard] using h1

end MarginalHash

/-! ### Probabilistic Counterexample to Literal Algorithm 2 (`main.tex:442-461`) -/

section LiteralFixLastHashCounterexample

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem dens_compl_le_sum3 {α : Type*} [Fintype α] [DecidableEq α]
    {E A B C : Finset α} (hsub : univ.filter (fun s => s ∉ E) ⊆ (A ∪ B) ∪ C) :
    (dens (univ.filter fun s => s ∉ E) : ℝ) ≤ (dens A : ℝ) + (dens B : ℝ) + (dens C : ℝ) := by
  have h1 : (dens (univ.filter fun s => s ∉ E) : ℝ) ≤ (dens ((A ∪ B) ∪ C) : ℝ) :=
    NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
  have h2 : (dens ((A ∪ B) ∪ C) : ℝ) ≤ (dens (A ∪ B) : ℝ) + (dens C : ℝ) := by
    have := NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le (A ∪ B) C)
    simpa [NNRat.cast_add] using this
  have h3 : (dens (A ∪ B) : ℝ) ≤ (dens A : ℝ) + (dens B : ℝ) := by
    have := NNRat.cast_le (K := ℝ).mpr (Finset.dens_union_le A B)
    simpa [NNRat.cast_add] using this
  linarith

/-- **Probabilistic refutation of literal Algorithm 2** (`main.tex:442-461`):
at `ε = 1` (`pactThresh 1 = 60.04`, `pactThreshNat 1 = 61`) and `fam = .shift`, for any hybrid
SMT formula `F` with `F.projectedCount = 61` (so `C[0] = ⊤` enters the hashing loop) and any
`mMax ≥ 1`, over uniformly random hash seeds `IterSeed w .shift mMax`, the event that
`C[1] < 61` (so `FixLastHash` is invoked at `i = 1`) **and** literal Algorithm 2
(`fixLastHashLiteralShift`) returns `⊥` (`none`) occurs with probability strictly greater than
`9 / 10`. -/
public theorem fixLastHashLiteralShift_fails_high_prob {w : S → ℕ} {Cont : Type*}
    (F : HybridFormula S w Cont) (oracle : SMTOracle F) {mMax : ℕ} (hm : 1 ≤ mMax)
    (hcnt : F.projectedCount = 61) :
    (9 / 10 : ℝ) <
      (dens {seed : IterSeed w .shift mMax |
        levelCellCard F seed 1 ⟨3, by decide⟩ < pactThreshNat 1 ∧
        fixLastHashLiteralShift oracle seed 1
          (levelCellCard F seed 1 ⟨3, by decide⟩) (pactThreshNat 1) = none} : ℝ) := by
  classical
  have hth : pactThreshNat 1 = 61 := pactThreshNat_one
  set E : Finset (IterSeed w .shift mMax) :=
    univ.filter fun seed =>
      levelCellCard F seed 1 ⟨3, by decide⟩ < 61 ∧
      fixLastHashLiteralShift oracle seed 1 (levelCellCard F seed 1 ⟨3, by decide⟩) 61 = none
  have hgoal_eq : (univ.filter fun seed : IterSeed w .shift mMax =>
      levelCellCard F seed 1 ⟨3, by decide⟩ < pactThreshNat 1 ∧
      fixLastHashLiteralShift oracle seed 1
        (levelCellCard F seed 1 ⟨3, by decide⟩) (pactThreshNat 1) = none) = E := by
    simp [hth, E]
  change (9 / 10 : ℝ) < ((univ.filter fun seed : IterSeed w .shift mMax =>
    levelCellCard F seed 1 ⟨3, by decide⟩ < pactThreshNat 1 ∧
    fixLastHashLiteralShift oracle seed 1
      (levelCellCard F seed 1 ⟨3, by decide⟩) (pactThreshNat 1) = none).dens : ℝ)
  rw [hgoal_eq]
  let B3 := univ.filter fun seed : IterSeed w .shift mMax =>
    61 ≤ levelCellCard F seed 1 ⟨3, by decide⟩
  let B1 := univ.filter fun seed : IterSeed w .shift mMax =>
    61 ≤ levelCellCard F seed 1 ⟨1, by decide⟩
  let B0 := univ.filter fun seed : IterSeed w .shift mMax =>
    61 ≤ levelCellCard F seed 1 ⟨0, by decide⟩
  have hcompl : univ.filter (fun seed : IterSeed w .shift mMax => seed ∉ E) ⊆
      (B3 ∪ B1) ∪ B0 := by
    intro seed hseed
    rw [mem_filter] at hseed
    by_contra hnot
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_le, B3, B1, B0] at hnot
    apply hseed.2
    simp only [E, mem_filter, mem_univ, true_and]
    exact ⟨hnot.1.1, fixLastHashLiteralShift_eq_none_of_small oracle seed 1 _ 61 hnot.1.2 hnot.2⟩
  have hP3 : levelPartitions .shift 1 ⟨3, by decide⟩ = 16 := by
    rw [levelPartitions_one, hashRangeCard_subEll_shift]; decide
  have hP1 : levelPartitions .shift 1 ⟨1, by decide⟩ = 4 := by
    rw [levelPartitions_one, hashRangeCard_subEll_shift]; decide
  have hP0 : levelPartitions .shift 1 ⟨0, by decide⟩ = 2 := by
    rw [levelPartitions_one, hashRangeCard_subEll_shift]; decide
  have hB3 : (dens B3 : ℝ) ≤ (61 / 16 : ℝ) / ((61 / 16 : ℝ) + (61 - 61 / 16 : ℝ) ^ 2) := by
    have hsub : B3 ⊆ univ.filter fun seed : IterSeed w .shift mMax =>
        (F.projectedCount : ℝ) / levelPartitions .shift 1 ⟨3, by decide⟩ + (61 - 61 / 16 : ℝ) ≤
          (levelCellCard F seed 1 ⟨3, by decide⟩ : ℝ) := by
      intro seed hs
      simp only [B3, mem_filter, mem_univ, true_and] at hs ⊢
      have hsR : (61 : ℝ) ≤ (levelCellCard F seed 1 ⟨3, by decide⟩ : ℝ) := by exact_mod_cast hs
      rw [hcnt, hP3]; push_cast; linarith
    have h1 : (dens B3 : ℝ) ≤ _ := NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
    have h2 := dens_levelCell_add_le_le (fam := .shift) F le_rfl hm ⟨3, by decide⟩
      (a := 61 - 61 / 16) (by norm_num)
    refine (h1.trans h2).trans_eq ?_
    rw [hcnt, hP3]; norm_num
  have hB1 : (dens B1 : ℝ) ≤ (61 / 4 : ℝ) / ((61 / 4 : ℝ) + (61 - 61 / 4 : ℝ) ^ 2) := by
    have hsub : B1 ⊆ univ.filter fun seed : IterSeed w .shift mMax =>
        (F.projectedCount : ℝ) / levelPartitions .shift 1 ⟨1, by decide⟩ + (61 - 61 / 4 : ℝ) ≤
          (levelCellCard F seed 1 ⟨1, by decide⟩ : ℝ) := by
      intro seed hs
      simp only [B1, mem_filter, mem_univ, true_and] at hs ⊢
      have hsR : (61 : ℝ) ≤ (levelCellCard F seed 1 ⟨1, by decide⟩ : ℝ) := by exact_mod_cast hs
      rw [hcnt, hP1]; push_cast; linarith
    have h1 : (dens B1 : ℝ) ≤ _ := NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
    have h2 := dens_levelCell_add_le_le (fam := .shift) F le_rfl hm ⟨1, by decide⟩
      (a := 61 - 61 / 4) (by norm_num)
    refine (h1.trans h2).trans_eq ?_
    rw [hcnt, hP1]; norm_num
  have hB0 : (dens B0 : ℝ) ≤ (61 / 2 : ℝ) / ((61 / 2 : ℝ) + (61 - 61 / 2 : ℝ) ^ 2) := by
    have hsub : B0 ⊆ univ.filter fun seed : IterSeed w .shift mMax =>
        (F.projectedCount : ℝ) / levelPartitions .shift 1 ⟨0, by decide⟩ + (61 - 61 / 2 : ℝ) ≤
          (levelCellCard F seed 1 ⟨0, by decide⟩ : ℝ) := by
      intro seed hs
      simp only [B0, mem_filter, mem_univ, true_and] at hs ⊢
      have hsR : (61 : ℝ) ≤ (levelCellCard F seed 1 ⟨0, by decide⟩ : ℝ) := by exact_mod_cast hs
      rw [hcnt, hP0]; push_cast; linarith
    have h1 : (dens B0 : ℝ) ≤ _ := NNRat.cast_le.mpr (Finset.dens_le_dens hsub)
    have h2 := dens_levelCell_add_le_le (fam := .shift) F le_rfl hm ⟨0, by decide⟩
      (a := 61 - 61 / 2) (by norm_num)
    refine (h1.trans h2).trans_eq ?_
    rw [hcnt, hP0]; norm_num
  have hsum_compl : (dens E : ℝ) + (dens (univ.filter fun s => s ∉ E) : ℝ) = 1 := by
    have hsp := Finset.dens_filter_add_dens_filter_not_eq_dens
      (s := (univ : Finset (IterSeed w .shift mMax))) (· ∈ E)
    have hE_eq : univ.filter (· ∈ E) = E := by ext s; simp
    rw [hE_eq, Finset.dens_univ] at hsp
    rw [← NNRat.cast_add, hsp, NNRat.cast_one]
  have hunion : (dens (univ.filter fun s => s ∉ E) : ℝ) ≤
      (dens B3 : ℝ) + (dens B1 : ℝ) + (dens B0 : ℝ) := dens_compl_le_sum3 hcompl
  have hnum : (61 / 16 : ℝ) / ((61 / 16 : ℝ) + (61 - 61 / 16 : ℝ) ^ 2) +
      (61 / 4 : ℝ) / ((61 / 4 : ℝ) + (61 - 61 / 4 : ℝ) ^ 2) +
      (61 / 2 : ℝ) / ((61 / 2 : ℝ) + (61 - 61 / 2 : ℝ) ^ 2) < 1 / 10 := by norm_num
  linarith

end LiteralFixLastHashCounterexample

/-! ### Real-Valued Analytic Term Bounds -/

section AnalyticBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Relating the uniform `PMF` outer measure of a predicate to `Finset.dens`. -/
public theorem uniformOfFintype_toOuterMeasure_toReal_eq_dens {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal =
      (Finset.dens {a : α | P a} : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Finset.dens_eq_card_div_card]
  push_cast
  rfl

/-- Lower-tail Cantelli bound for `Pr[X < thresh]` parameterized by normalized mean `r ≥ rLo ≥ 1`
and upper endpoint `tHi ≥ ε / (1 + ε)`. -/
public theorem dens_small_bound_real {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rLo tHi : ℝ} (htHi_pos : 0 < tHi) (ht_le : ε / (1 + ε) ≤ tHi)
    (hr_ge : rLo ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hrLo_ge1 : 1 ≤ rLo)
    (hgLo_pos : 0 < (rLo - 1) / tHi - 1 - tHi / (984 / 100)) :
    (dens {seed : IterSeed w fam mMax | levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      rLo / (rLo + (984 / 100) * ((rLo - 1) / tHi - 1 - tHi / (984 / 100)) *
        ((rLo - 1) / tHi - 1 - tHi / (984 / 100))) := by
  classical
  set t : ℝ := ε / (1 + ε)
  set f : ℝ := pactPivot ε
  set μ : ℝ := (F.projectedCount : ℝ) / levelPartitions fam i j
  set r : ℝ := μ / f
  set gLo : ℝ := (rLo - 1) / tHi - 1 - tHi / (984 / 100)
  have ht0 : 0 < t := div_pos hε (by linarith)
  have hf_eq : t ^ 2 * f = 984 / 100 := sq_ratio_mul_pactPivot hε
  have hf0 : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hμ_eq : μ = r * f := by dsimp only [r]; field_simp
  have hth_eq : pactThresh ε = 1 + (1 + t) * f := rfl
  have hr_ge1 : 1 ≤ r := hrLo_ge1.trans hr_ge
  set g : ℝ := (r - 1) / tHi - 1 - tHi / (984 / 100)
  have hg_ge : gLo ≤ g := by
    dsimp only [g, gLo]
    have : (rLo - 1) / tHi ≤ (r - 1) / tHi :=
      div_le_div_of_nonneg_right (by linarith) htHi_pos.le
    linarith
  have hg_pos : 0 < g := lt_of_lt_of_le hgLo_pos hg_ge
  have hgap_t : g ≤ (r - 1) / t - 1 - t / (984 / 100) := by
    dsimp only [g]
    have h1 : (r - 1) / tHi ≤ (r - 1) / t :=
      div_le_div_of_nonneg_left (by linarith) ht0 ht_le
    have h2 : t / (984 / 100) ≤ tHi / (984 / 100) := by linarith
    linarith
  have hdiff_eq : μ - pactThresh ε = ((r - 1) / t - 1 - t / (984 / 100)) * (t * f) := by
    rw [hμ_eq, hth_eq]
    have h1 : t / (984 / 100) * (t * f) = 1 := by
      calc t / (984 / 100) * (t * f) = (t ^ 2 * f) / (984 / 100) := by ring
        _ = 1 := by rw [hf_eq]; norm_num
    field_simp [ht0.ne'] at h1 ⊢
    nlinarith [hf_eq]
  have ha_le : g * (t * f) ≤ μ - pactThresh ε := by
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_right hgap_t (mul_pos ht0 hf0).le
  have ha_pos : 0 < g * (t * f) := mul_pos hg_pos (mul_pos ht0 hf0)
  have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
      levelCellCard F seed i j < pactThreshNat ε) ⊆
      (univ.filter fun seed : IterSeed w fam mMax =>
        (levelCellCard F seed i j : ℝ) ≤ μ - g * (t * f)) := by
    intro seed hs
    simp only [mem_filter, mem_univ, true_and, lt_pactThreshNat_iff] at hs ⊢
    linarith
  have hdens1 : (dens {seed : IterSeed w fam mMax |
      levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      (dens {seed : IterSeed w fam mMax |
        (levelCellCard F seed i j : ℝ) ≤ μ - g * (t * f)} : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  have hdens2 := dens_levelCell_le_sub_le F hi1 him j ha_pos
  have hsimp : μ / (μ + (g * (t * f)) ^ 2) = r / (r + (984 / 100) * g * g) := by
    rw [hμ_eq]
    have hsq : (g * (t * f)) ^ 2 = ((984 / 100) * g * g) * f := by
      calc (g * (t * f)) ^ 2 = g * g * (t ^ 2 * f) * f := by ring
        _ = ((984 / 100) * g * g) * f := by rw [hf_eq]; ring
    rw [hsq, ← add_mul, mul_div_mul_right _ _ hf0.ne']
  have hmono : r / (r + (984 / 100) * g * g) ≤
      rLo / (rLo + (984 / 100) * gLo * gLo) := by
    have hd1 : 0 < r + (984 / 100) * g * g := by positivity
    have hd2 : 0 < rLo + (984 / 100) * gLo * gLo := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    set a := 1 / tHi
    set b := 1 / tHi + 1 + tHi / (984 / 100)
    have hg_ab : g = a * r - b := by dsimp only [g, a, b]; ring
    have hgLo_ab : gLo = a * rLo - b := by dsimp only [gLo, a, b]; ring
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    have harLo : b < a * rLo := by linarith
    have har : b < a * r := by
      have : a * rLo ≤ a * r := mul_le_mul_of_nonneg_left hr_ge (by positivity)
      linarith
    have hquad : 0 ≤ (r - rLo) * (a * a * r * rLo - b * b) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [hg_ab, hgLo_ab]
    nlinarith
  exact hdens1.trans (hdens2.trans (hsimp.le.trans hmono))

/-- Real-valued gap monotonicity lemma for `Pr[X ≥ thresh]` on `t ∈ (tLo, tHi]`. -/
public theorem gapNotT_le_real {r rHi tLo tHi t : ℝ} (ht0 : 0 < t)
    (htLo : tLo ≤ t) (htHi : t ≤ tHi) (hr : r ≤ rHi)
    (hgap_pos : 0 < (if rHi ≤ 1 then (1 - rHi) / tHi + 1
      else if tLo ≤ 0 then -1 else 1 - (rHi - 1) / tLo)) :
    (if rHi ≤ 1 then (1 - rHi) / tHi + 1
      else if tLo ≤ 0 then -1 else 1 - (rHi - 1) / tLo) ≤ (1 - r) / t + 1 := by
  split_ifs with h1 h2
  · have h1r : 0 ≤ 1 - rHi := by linarith
    have hstep1 : (1 - rHi) / tHi ≤ (1 - rHi) / t := div_le_div_of_nonneg_left h1r ht0 htHi
    have hstep2 : (1 - rHi) / t ≤ (1 - r) / t :=
      div_le_div_of_nonneg_right (by linarith) ht0.le
    linarith
  · simp only [h1, h2, ↓reduceIte] at hgap_pos
    linarith
  · push Not at h1 h2
    by_cases hr1 : r ≤ 1
    · have h0 : 0 ≤ (1 - r) / t := div_nonneg (by linarith) ht0.le
      have h3 : 0 ≤ (rHi - 1) / tLo := div_nonneg (by linarith) h2.le
      linarith
    · push Not at hr1
      have hstep1 : (r - 1) / t ≤ (rHi - 1) / t :=
        div_le_div_of_nonneg_right (by linarith) ht0.le
      have hstep2 : (rHi - 1) / t ≤ (rHi - 1) / tLo :=
        div_le_div_of_nonneg_left (by linarith) h2 htLo
      have hneg : (1 - r) / t = -((r - 1) / t) := by ring
      linarith

/-- Upper-tail Cantelli bound for `Pr[X ≥ thresh]` given a positive gap lower bound `gHi`. -/
public theorem dens_not_small_bound_real {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rHi tLo tHi gHi : ℝ} (ht_lo : tLo ≤ ε / (1 + ε)) (ht_hi : ε / (1 + ε) ≤ tHi)
    (hr_le : ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε ≤ rHi)
    (hgHi_pos : 0 < gHi)
    (hgHi_eq : gHi = if rHi ≤ 1 then (1 - rHi) / tHi + 1
      else if tLo ≤ 0 then -1 else 1 - (rHi - 1) / tLo) :
    (dens {seed : IterSeed w fam mMax | ¬ levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      rHi / (rHi + (984 / 100) * gHi * gHi) := by
  classical
  set t : ℝ := ε / (1 + ε)
  set f : ℝ := pactPivot ε
  set μ : ℝ := (F.projectedCount : ℝ) / levelPartitions fam i j
  set r : ℝ := μ / f
  have ht0 : 0 < t := div_pos hε (by linarith)
  have hf_eq : t ^ 2 * f = 984 / 100 := sq_ratio_mul_pactPivot hε
  have hf0 : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hμ_eq : μ = r * f := by dsimp only [r]; field_simp
  have hr0 : 0 ≤ r := by dsimp only [r, μ]; positivity
  have hgap_le : gHi ≤ (1 - r) / t + 1 := by
    rw [hgHi_eq]
    exact gapNotT_le_real ht0 ht_lo ht_hi hr_le (hgHi_eq ▸ hgHi_pos)
  have ha_pos : 0 < gHi * (t * f) := mul_pos hgHi_pos (mul_pos ht0 hf0)
  have hth_ge : μ + gHi * (t * f) ≤ pactThresh ε := by
    have h1 : gHi * (t * f) ≤ ((1 - r) / t + 1) * (t * f) :=
      mul_le_mul_of_nonneg_right hgap_le (mul_pos ht0 hf0).le
    have h2 : ((1 - r) / t + 1) * (t * f) = (1 + t - r) * f := by field_simp [ht0.ne']; ring
    have h3 : pactThresh ε = 1 + (1 + t) * f := pactThresh_eq_add_mul_pactPivot ε
    rw [hμ_eq, h3]; linarith
  have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
      ¬ levelCellCard F seed i j < pactThreshNat ε) ⊆
      (univ.filter fun seed : IterSeed w fam mMax =>
        μ + gHi * (t * f) ≤ (levelCellCard F seed i j : ℝ)) := by
    intro seed hs
    simp only [mem_filter, mem_univ, true_and, lt_pactThreshNat_iff, not_lt] at hs ⊢
    linarith
  have hdens1 : (dens {seed : IterSeed w fam mMax |
      ¬ levelCellCard F seed i j < pactThreshNat ε} : ℝ) ≤
      (dens {seed : IterSeed w fam mMax |
        μ + gHi * (t * f) ≤ (levelCellCard F seed i j : ℝ)} : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  have hdens2 := dens_levelCell_add_le_le F hi1 him j ha_pos
  have hsimp : μ / (μ + (gHi * (t * f)) ^ 2) = r / (r + (984 / 100) * gHi * gHi) := by
    rw [hμ_eq]
    have hsq : (gHi * (t * f)) ^ 2 = ((984 / 100) * gHi * gHi) * f := by
      calc (gHi * (t * f)) ^ 2 = gHi * gHi * (t ^ 2 * f) * f := by ring
        _ = ((984 / 100) * gHi * gHi) * f := by rw [hf_eq]; ring
    rw [hsq, ← add_mul, mul_div_mul_right _ _ hf0.ne']
  have hmono : r / (r + (984 / 100) * gHi * gHi) ≤
      rHi / (rHi + (984 / 100) * gHi * gHi) := by
    have hd1 : 0 < r + (984 / 100) * gHi * gHi := by positivity
    have hd2 : 0 < rHi + (984 / 100) * gHi * gHi := by
      have : 0 ≤ rHi := hr0.trans hr_le
      positivity
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [sq_pos_of_pos hgHi_pos]
  exact hdens1.trans (hdens2.trans (hsimp.le.trans hmono))

/-- Lower-tail Cantelli bound for `Pr[X < thresh ∧ ¬ IsApproxCount]` whenever `r ≥ rLo ≥ 1`. -/
public theorem dens_small_and_badEst_bound_real {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rLo : ℝ}
    (hr_ge : rLo ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hrLo_ge1 : 1 ≤ rLo) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        levelCellCard F seed i j < pactThreshNat ε ∧
        ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ)}).toReal ≤
      1 / (1 + (984 / 100) * rLo) := by
  classical
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  set t : ℝ := ε / (1 + ε)
  set f : ℝ := pactPivot ε
  set D : ℝ := (levelPartitions fam i j : ℝ)
  set μ : ℝ := (F.projectedCount : ℝ) / D
  set r : ℝ := μ / f
  have hD : 0 < D := Nat.cast_pos.mpr (levelPartitions_pos fam i j)
  have ht0 : 0 < t := div_pos hε (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hf_eq : t ^ 2 * f = 984 / 100 := sq_ratio_mul_pactPivot hε
  have hf0 : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hμ_eq : μ = r * f := by dsimp only [r]; field_simp
  have hr_ge1 : 1 ≤ r := hrLo_ge1.trans hr_ge
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  have hth_le_up : pactThresh ε ≤ (1 + ε) * μ := by
    have h1mt : 1 - t = 1 / (1 + ε) := by dsimp only [t]; field_simp; ring
    have hup : (1 + ε) * μ = μ / (1 - t) := by rw [h1mt, div_div_eq_mul_div, div_one, mul_comm]
    rw [hup, le_div_iff₀ (by linarith), hμ_eq]
    have hth : pactThresh ε = 1 + (1 + t) * f := pactThresh_eq_add_mul_pactPivot ε
    rw [hth]
    have h9 : (1 + (1 + t) * f) * (1 - t) = f - (984 / 100 - (1 - t)) := by nlinarith [hf_eq]
    nlinarith
  have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
      levelCellCard F seed i j < pactThreshNat ε ∧
      ¬ IsApproxCount F.projectedCount ε
        ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ)) ⊆
      (univ.filter fun seed : IterSeed w fam mMax =>
        (levelCellCard F seed i j : ℝ) ≤ μ - t * μ) := by
    intro seed hs
    simp only [mem_filter, mem_univ, true_and, lt_pactThreshNat_iff] at hs ⊢
    obtain ⟨hsmall, hbad⟩ := hs
    have hX_le : (levelCellCard F seed i j : ℝ) ≤ (1 + ε) * μ := le_trans hsmall.le hth_le_up
    have hX_up : ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) ≤
        (1 + ε) * (F.projectedCount : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right hX_le hD.le
      have hDμ : μ * D = (F.projectedCount : ℝ) := div_mul_cancel₀ _ hD.ne'
      nlinarith
    have hX_low : ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) <
        (F.projectedCount : ℝ) / (1 + ε) := by
      by_contra hge; push Not at hge; exact hbad ((isApproxCount_iff _ _ _).mpr ⟨hge, hX_up⟩)
    have h1mt : μ - t * μ = μ / (1 + ε) := by dsimp only [t]; field_simp; ring
    rw [h1mt]
    have hDμ : (F.projectedCount : ℝ) / (1 + ε) = (μ / (1 + ε)) * D := by
      dsimp only [μ]; field_simp [hD.ne']
    rw [Nat.cast_mul, hDμ] at hX_low
    exact (lt_of_mul_lt_mul_right hX_low hD.le).le
  have hd1 := NNRat.cast_le (K := ℝ).mpr (Finset.dens_le_dens hsub)
  have hd2 := dens_levelCell_le_sub_le F hi1 him j (mul_pos ht0 hμ_pos)
  have hsimp : μ / (μ + (t * μ) ^ 2) = 1 / (1 + (984 / 100) * r) := by
    have htm : (t * μ) ^ 2 = ((984 / 100) * r) * μ := by
      calc (t * μ) ^ 2 = (t ^ 2 * (r * f)) * μ := by rw [← hμ_eq]; ring
        _ = (r * (t ^ 2 * f)) * μ := by ring
        _ = ((984 / 100) * r) * μ := by rw [hf_eq]; ring
    rw [htm]
    have hden : μ + (984 / 100) * r * μ = (1 + (984 / 100) * r) * μ := by ring
    rw [hden]
    field_simp [hμ_pos.ne']
  have hmono : 1 / (1 + (984 / 100) * r) ≤ 1 / (1 + (984 / 100) * rLo) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact hd1.trans (hd2.trans (hsimp.le.trans hmono))

/-- Shifted two-sided Markov bound for the merged pivot event `¬ IsApproxCount ∨ ¬ Small`. -/
public theorem dens_merge_bound_real {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind} {mMax : ℕ}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ mMax) (j : Fin (numSubLevels fam))
    {rl rh tLo tHi u gLo R : ℝ} (htLo_lt1 : tLo < 1)
    (ht_lo : tLo ≤ ε / (1 + ε)) (ht_hi : ε / (1 + ε) ≤ tHi)
    (hr_lo : rl ≤ ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε)
    (hr_hi : ((F.projectedCount : ℝ) / levelPartitions fam i j) / pactPivot ε ≤ rh)
    (hgLo_pos : 0 < gLo)
    (hgLo_eq : gLo = if rh ≤ 1 then (1 - rh) / tHi + 1
      else if tLo ≤ 0 then -1 else 1 - (rh - 1) / tLo)
    (hR_pos : 0 < R) (hR_le_A : R ≤ rl + u) (hR_le_U : R ≤ rl / (1 - tLo) - u)
    (hR_le_T : R ≤ gLo - u) :
    ((Cslib.Probability.PMF.uniformOfFintype (IterSeed w fam mMax)).toOuterMeasure
      {seed : IterSeed w fam mMax |
        ¬ IsApproxCount F.projectedCount ε
            ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) ∨
          ¬ levelCellCard F seed i j < pactThreshNat ε}).toReal ≤
      (rh / (984 / 100) + u * u) / (R * R) := by
  classical
  rw [uniformOfFintype_toOuterMeasure_toReal_eq_dens]
  set t : ℝ := ε / (1 + ε)
  set f : ℝ := pactPivot ε
  set D : ℝ := (levelPartitions fam i j : ℝ)
  set μ : ℝ := (F.projectedCount : ℝ) / D
  set r : ℝ := μ / f
  have hD : 0 < D := Nat.cast_pos.mpr (levelPartitions_pos fam i j)
  have ht0 : 0 < t := div_pos hε (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hf_eq : t ^ 2 * f = 984 / 100 := sq_ratio_mul_pactPivot hε
  have hf0 : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hμ_eq : μ = r * f := by dsimp only [r]; field_simp
  have hgap_le : gLo ≤ (1 - r) / t + 1 := by
    rw [hgLo_eq]
    exact gapNotT_le_real ht0 ht_lo ht_hi hr_hi (hgLo_eq ▸ hgLo_pos)
  set tf : ℝ := t * f
  have htf : 0 < tf := mul_pos ht0 hf0
  set A : ℝ := t * μ
  set B : ℝ := min (ε * μ) (gLo * tf)
  have hA_ge : rl * tf ≤ A := by
    dsimp only [A, tf]; rw [hμ_eq]
    have : rl * (t * f) = t * (rl * f) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_lo hf0.le) ht0.le
  have hU_ge : (rl / (1 - tLo)) * tf ≤ ε * μ := by
    have hεt : ε = t / (1 - t) := by dsimp only [t]; field_simp; ring
    have h1 : rl / (1 - tLo) ≤ r / (1 - t) := by
      have hr0 : 0 ≤ r := by dsimp only [r, μ]; positivity
      have hstep1 : rl / (1 - tLo) ≤ r / (1 - tLo) :=
        div_le_div_of_nonneg_right hr_lo (by linarith)
      have hstep2 : r / (1 - tLo) ≤ r / (1 - t) :=
        div_le_div_of_nonneg_left hr0 (by linarith) (by linarith)
      exact hstep1.trans hstep2
    have h2 : ε * μ = (r / (1 - t)) * tf := by rw [hεt, hμ_eq]; dsimp only [tf]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 htf.le
  have hB_ge : min ((rl / (1 - tLo)) * tf) (gLo * tf) ≤ B :=
    le_min (le_trans (min_le_left _ _) hU_ge) (min_le_right _ _)
  have hRA : R * tf ≤ A + u * tf := by nlinarith
  have hRB : R * tf ≤ B - u * tf := by
    have h1 : R * tf ≤ (rl / (1 - tLo)) * tf - u * tf := by nlinarith
    have h2 : R * tf ≤ gLo * tf - u * tf := by nlinarith
    exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))
  have hth_ge : μ + B ≤ pactThresh ε := by
    have h1 : B ≤ gLo * tf := min_le_right _ _
    have h2 : gLo * tf ≤ ((1 - r) / t + 1) * tf := mul_le_mul_of_nonneg_right hgap_le htf.le
    have h3 : ((1 - r) / t + 1) * tf = (1 + t - r) * f := by
      dsimp only [tf]; field_simp [ht0.ne']; ring
    have h4 : pactThresh ε = 1 + (1 + t) * f := pactThresh_eq_add_mul_pactPivot ε
    rw [hμ_eq, h4]; linarith
  have hsub : (univ.filter fun seed : IterSeed w fam mMax =>
      ¬ IsApproxCount F.projectedCount ε
          ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) ∨
        ¬ levelCellCard F seed i j < pactThreshNat ε) ⊆
      (univ.filter fun seed : IterSeed w fam mMax =>
        (levelCellCard F seed i j : ℝ) ≤ μ - A ∨ μ + B ≤ (levelCellCard F seed i j : ℝ)) := by
    intro seed hs
    simp only [mem_filter, mem_univ, true_and, lt_pactThreshNat_iff, not_lt] at hs ⊢
    rcases hs with hbad | hnotSmall
    · by_cases hL : (levelCellCard F seed i j : ℝ) ≤ μ - A
      · exact Or.inl hL
      · push Not at hL
        right
        have h1 : (F.projectedCount : ℝ) / (1 + ε) ≤
            ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) := by
          have h1mt : μ - A = μ / (1 + ε) := by dsimp only [A, t]; field_simp; ring
          rw [h1mt] at hL
          push_cast
          have hDμ : (F.projectedCount : ℝ) / (1 + ε) = (μ / (1 + ε)) * D := by
            dsimp only [μ]; field_simp [hD.ne']
          rw [hDμ]
          exact mul_le_mul_of_nonneg_right hL.le hD.le
        have hU : (1 + ε) * (F.projectedCount : ℝ) <
            ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) := by
          by_contra hle; push Not at hle; exact hbad ⟨h1, hle⟩
        have hX_gt : (1 + ε) * μ < (levelCellCard F seed i j : ℝ) := by
          have hDμ : (1 + ε) * (F.projectedCount : ℝ) = ((1 + ε) * μ) * D := by
            dsimp only [μ]; field_simp [hD.ne']
          rw [Nat.cast_mul, hDμ] at hU
          exact lt_of_mul_lt_mul_right hU hD.le
        have hB_le : B ≤ ε * μ := min_le_left _ _
        linarith
    · exact Or.inr (le_trans hth_ge hnotSmall)
  have hd1 := NNRat.cast_le (K := ℝ).mpr (Finset.dens_le_dens hsub)
  have hd2 := dens_levelCell_le_or_ge_le F hi1 him j (mul_pos hR_pos htf) hRA hRB
  have hsimp : (μ + (u * tf) ^ 2) / (R * tf) ^ 2 = (r / (984 / 100) + u ^ 2) / R ^ 2 := by
    have htf2 : tf ^ 2 = (984 / 100) * f := by
      calc tf ^ 2 = (t ^ 2 * f) * f := by dsimp only [tf]; ring
        _ = (984 / 100) * f := by rw [hf_eq]
    have hnum : μ + (u * tf) ^ 2 = (r / (984 / 100) + u ^ 2) * tf ^ 2 := by
      rw [hμ_eq, mul_pow, htf2]; ring
    have hden : (R * tf) ^ 2 = R ^ 2 * tf ^ 2 := by ring
    rw [hnum, hden, mul_div_mul_right _ _ (sq_pos_of_pos htf).ne']
  have hmono : (r / (984 / 100) + u ^ 2) / R ^ 2 ≤ (rh / (984 / 100) + u * u) / (R * R) := by
    rw [sq, sq]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hR_pos hR_pos).le
  exact hd1.trans (hd2.trans (hsimp.le.trans hmono))

end AnalyticBounds

/-! ### Merged Ladder Event Inclusion and Target Level Existence -/

section LadderEvents

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Merged-level ladder event inclusion**: every seed on which a single iteration of `pact`
fails to produce a `(1 + ε)`-approximation falls into one of five elementary cell-size events
anchored at any chosen merge level `(bM, jM)` and lookback window `d`. -/
public theorem singleIter_fail_subset_ladder {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    {mMax : ℕ} (F : HybridFormula S w Cont) (oracle : SMTOracle F) {ε : ℝ}
    (hlarge : pactThreshNat ε ≤ F.projectedCount)
    {bM : ℕ} (hbM1 : 1 ≤ bM) (hbMm : bM ≤ mMax) (jM : Fin (numSubLevels fam))
    (d : ℕ) (seed : IterSeed w fam mMax)
    (hfail : ¬ IsApproxCount F.projectedCount ε
      ((pactSingleIter F oracle ε fam mMax seed).1 : ℝ)) :
    (d < bM ∧ levelCellCard F seed (bM - d)
        ⟨numSubLevels fam - 1, by cases fam <;> decide⟩ < pactThreshNat ε) ∨
    (∃ b ∈ Finset.Ico (bM - d + 1) bM, ∃ j : Fin (numSubLevels fam),
      1 ≤ b ∧ levelCellCard F seed b j < pactThreshNat ε ∧
      ¬ IsApproxCount F.projectedCount ε
        ((levelCellCard F seed b j * levelPartitions fam b j : ℕ) : ℝ)) ∨
    (∃ j : Fin (numSubLevels fam), j.val < jM.val ∧
      levelCellCard F seed bM j < pactThreshNat ε ∧
      ¬ IsApproxCount F.projectedCount ε
        ((levelCellCard F seed bM j * levelPartitions fam bM j : ℕ) : ℝ)) ∨
    (¬ IsApproxCount F.projectedCount ε
        ((levelCellCard F seed bM jM * levelPartitions fam bM jM : ℕ) : ℝ) ∨
      ¬ levelCellCard F seed bM jM < pactThreshNat ε) ∨
    (∃ m : Fin (numSubLevels fam), jM.val < m.val ∧
      ¬ levelCellCard F seed bM m < pactThreshNat ε) := by
  set thresh := pactThreshNat ε
  set jLast : Fin (numSubLevels fam) := ⟨numSubLevels fam - 1, by cases fam <;> decide⟩
  rcases pactSingleIter_spec F oracle ε fam mMax seed hlarge with hnot_mMax | hstep
  · have hnot_bM : ¬ levelCellCard F seed bM jLast < thresh :=
      fun hlt => hnot_mMax (lt_of_le_of_lt (levelCellCard_last_anti F seed hbMm) hlt)
    by_cases hjeq : jM = jLast
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hjeq ▸ hnot_bM)))))
    · have hjlt : jM.val < jLast.val := by
        have hne : jM.val ≠ jLast.val := fun h => hjeq (Fin.ext h)
        have hle : jM.val ≤ jLast.val := by simp [jLast]; omega
        omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨jLast, hjlt, hnot_bM⟩)))
  · rcases hstep with ⟨i, j, hi1, him, hest, hj_small, hlt_i, hprev_outer, hprev_sub⟩
    have hj_bad : ¬ IsApproxCount F.projectedCount ε
        ((levelCellCard F seed i j * levelPartitions fam i j : ℕ) : ℝ) := by
      rwa [← hest]
    by_cases hle_lo : i ≤ bM - d
    · left
      have hdb : d < bM := by omega
      refine ⟨hdb, ?_⟩
      exact lt_of_le_of_lt (levelCellCard_last_anti F seed hle_lo) hlt_i
    · by_cases hlt_bM : i < bM
      · right; left
        exact ⟨i, Finset.mem_Ico.mpr ⟨by omega, hlt_bM⟩, j, hi1, hj_small, hj_bad⟩
      · by_cases heq_bM : i = bM
        · subst heq_bM
          by_cases h1 : j.val < jM.val
          · exact Or.inr (Or.inr (Or.inl ⟨j, h1, hj_small, hj_bad⟩))
          · by_cases h2 : j.val = jM.val
            · have hfxeq : j = jM := Fin.ext h2
              exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (hfxeq ▸ hj_bad)))))
            · have hpos : 0 < j.val := by omega
              have hfxlt := j.isLt
              have hnot_prev : ¬ levelCellCard F seed i ⟨j.val - 1, by omega⟩ < thresh :=
                hprev_sub hpos
              by_cases h3 : j.val = jM.val + 1
              · have hjeq : (⟨j.val - 1, by omega⟩ : Fin (numSubLevels fam)) = jM :=
                  Fin.ext (show j.val - 1 = jM.val by omega)
                exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hjeq ▸ hnot_prev)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨⟨j.val - 1, by omega⟩, show jM.val < j.val - 1 by omega, hnot_prev⟩)))
        · have hnot_prev : ¬ levelCellCard F seed (i - 1) jLast < thresh :=
            hprev_outer (by omega)
          have hnot_bM : ¬ levelCellCard F seed bM jLast < thresh :=
            fun hlt => hnot_prev (lt_of_le_of_lt (levelCellCard_last_anti F seed (by omega)) hlt)
          by_cases hjeq : jM = jLast
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (hjeq ▸ hnot_bM)))))
          · have hjlt : jM.val < jLast.val := by
              have hne : jM.val ≠ jLast.val := fun h => hjeq (Fin.ext h)
              have hle : jM.val ≤ jLast.val := by simp [jLast]; omega
              omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨jLast, hjlt, hnot_bM⟩)))

/-- **Existence of the unique target ladder level `(bStar, jStar)`**: whenever `F.projectedCount ≥
pactThreshNat ε`, there exists a ladder level `(bStar, jStar)` with `1 ≤ bStar ≤ pactMaxDepth w`
whose normalized mean `r* = (c / levelPartitions fam bStar jStar) / pactPivot ε` lies in
`(p_{j*-1} / p_{j*}, 1]` (with `p_{-1} = 1`). -/
public theorem exists_target_level {w : S → ℕ} {Cont : Type*} {fam : HashFamilyKind}
    (F : HybridFormula S w Cont) {ε : ℝ} (hε : 0 < ε)
    (hlarge : pactThreshNat ε ≤ F.projectedCount) :
    ∃ (bStar : ℕ) (jStar : Fin (numSubLevels fam)),
      1 ≤ bStar ∧ bStar ≤ pactMaxDepth w ∧
      ((F.projectedCount : ℝ) / levelPartitions fam bStar jStar) / pactPivot ε ≤ 1 ∧
      (if jStar.val = 0 then
          (1 : ℝ) / hashRangeCard fam (subEll fam jStar)
        else
          (hashRangeCard fam (subEll fam ⟨jStar.val - 1, by omega⟩) : ℝ) /
            hashRangeCard fam (subEll fam jStar)) <
        ((F.projectedCount : ℝ) / levelPartitions fam bStar jStar) / pactPivot ε := by
  classical
  set c : ℝ := (F.projectedCount : ℝ)
  set f : ℝ := pactPivot ε
  set mMax : ℕ := pactMaxDepth w
  set k : ℕ := numSubLevels fam
  have hf_pos : 0 < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
  have hc_gt_f : f < c := by
    have h1 : pactThresh ε ≤ c := by
      have : (pactThreshNat ε : ℝ) ≤ c := Nat.cast_le.mpr hlarge
      exact (Nat.le_ceil (pactThresh ε)).trans this
    have ht : 0 < ε / (1 + ε) := div_pos hε (by linarith)
    rw [pactThresh_eq_add_mul_pactPivot] at h1
    nlinarith
  have htop_le : c / (levelPartitions fam mMax ⟨k - 1, by cases fam <;> decide⟩ : ℝ) ≤ f := by
    have hm1 : 1 ≤ mMax := one_le_pactMaxDepth w
    rw [levelPartitions_last fam hm1]
    have hP2 : 2 ≤ outerRangeCard fam := two_le_outerRangeCard fam
    have hpow : 2 ^ totalBitWidth w ≤ outerRangeCard fam ^ mMax := by
      calc 2 ^ totalBitWidth w ≤ 2 ^ mMax :=
            Nat.pow_le_pow_right (by norm_num) (totalBitWidth_le_pactMaxDepth w)
        _ ≤ outerRangeCard fam ^ mMax := Nat.pow_le_pow_left hP2 mMax
    have hc_le : F.projectedCount ≤ outerRangeCard fam ^ mMax :=
      F.projectedCount_le_two_pow.trans hpow
    have hPpos : (0 : ℝ) < (outerRangeCard fam ^ mMax : ℕ) :=
      Nat.cast_pos.mpr (pow_pos (by omega) mMax)
    have hdiv_le1 : c / (outerRangeCard fam ^ mMax : ℕ) ≤ 1 := by
      rw [div_le_one hPpos]
      exact Nat.cast_le.mpr hc_le
    have hf1 : (1 : ℝ) < f := lt_trans (by norm_num) (pactPivot_gt_nine_point_eight_four hε)
    push_cast at hdiv_le1 ⊢
    linarith
  have hk_pos : 0 < k := by cases fam <;> decide
  let ladDiv : ℕ → ℕ := fun idx =>
    if idx = 0 then 1
    else levelPartitions fam ((idx - 1) / k + 1) ⟨(idx - 1) % k, Nat.mod_lt _ hk_pos⟩
  have htop_idx : c / (ladDiv (mMax * k) : ℝ) ≤ f := by
    have hm1 : 1 ≤ mMax := one_le_pactMaxDepth w
    have hnz : mMax * k ≠ 0 := Nat.mul_ne_zero (by omega) hk_pos.ne'
    have hmk1 : 1 ≤ mMax * k := Nat.mul_pos hm1 hk_pos
    have h1 : mMax * k - 1 = k * (mMax - 1) + (k - 1) := by zify [hmk1, hm1, hk_pos]; ring
    have hdiv_eq : (mMax * k - 1) / k + 1 = mMax := by
      rw [h1, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega)]; omega
    have hmod_eq : (mMax * k - 1) % k = k - 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simpa [ladDiv, hnz, hdiv_eq, hmod_eq] using htop_le
  have hex : ∃ idx, c / (ladDiv idx : ℝ) ≤ f := ⟨mMax * k, htop_idx⟩
  let idxStar := Nat.find hex
  have hspec : c / (ladDiv idxStar : ℝ) ≤ f := Nat.find_spec hex
  have hle_top : idxStar ≤ mMax * k := Nat.find_min' hex htop_idx
  have hidx_pos : 0 < idxStar := by
    by_contra h0
    have hz : idxStar = 0 := by omega
    rw [hz] at hspec
    simp [ladDiv] at hspec
    linarith
  have hprev_gt : f < c / (ladDiv (idxStar - 1) : ℝ) := by
    by_contra hle; push Not at hle
    exact Nat.find_min hex (by omega : idxStar - 1 < idxStar) hle
  set bStar := (idxStar - 1) / k + 1 with hbStar_def
  set jStar : Fin (numSubLevels fam) := ⟨(idxStar - 1) % k, Nat.mod_lt _ hk_pos⟩ with hjStar_def
  have hdiv_lt : (idxStar - 1) / k < mMax :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hbStar_le : bStar ≤ mMax := by omega
  have hbStar_ge1 : 1 ≤ bStar := Nat.succ_le_succ (Nat.zero_le _)
  have hlad_eq : ladDiv idxStar = levelPartitions fam bStar jStar := by
    simp [ladDiv, hidx_pos.ne', bStar, jStar]
  refine ⟨bStar, jStar, hbStar_ge1, hbStar_le, ?_, ?_⟩
  · rw [div_le_one hf_pos, ← hlad_eq]; exact hspec
  · have hdivmod : k * ((idxStar - 1) / k) + jStar.val = idxStar - 1 :=
    Nat.div_add_mod (idxStar - 1) k
    have hratio_prev : (ladDiv (idxStar - 1) : ℝ) / (levelPartitions fam bStar jStar : ℝ) =
        (if jStar.val = 0 then
            (1 : ℝ) / hashRangeCard fam (subEll fam jStar)
          else
            (hashRangeCard fam (subEll fam ⟨jStar.val - 1, by omega⟩) : ℝ) /
              hashRangeCard fam (subEll fam jStar)) := by
      by_cases hj0 : jStar.val = 0
      · simp only [hj0, ↓reduceIte]
        by_cases hb1 : bStar = 1
        · have hq0 : (idxStar - 1) / k = 0 := by omega
          have hidx1 : idxStar = 1 := by
            rw [hq0, hj0, mul_zero, add_zero] at hdivmod; omega
          simp only [hidx1, Nat.sub_self, ladDiv, ite_true, Nat.cast_one, hb1, levelPartitions_one]
        · have hq_pos : 1 ≤ (idxStar - 1) / k := by omega
          have hidx_ge2 : 2 ≤ idxStar := by
            have hk1 : k ≤ k * ((idxStar - 1) / k) := Nat.le_mul_of_pos_right k hq_pos
            omega
          have hprev_nz : idxStar - 1 ≠ 0 := by omega
          have hidx2_eq : idxStar - 2 = k * (bStar - 2) + (k - 1) := by
            have hq : (idxStar - 1) / k = bStar - 1 := by omega
            have hmul : idxStar - 1 = k * (bStar - 1) := by rw [← hdivmod, hq, hj0, add_zero]
            have hb2 : 2 ≤ bStar := by omega
            have hkb1 : 1 ≤ k * (bStar - 1) := Nat.mul_pos hk_pos (by omega)
            have hstep : idxStar - 2 = k * (bStar - 1) - 1 := by omega
            rw [hstep]
            zify [hkb1, hk_pos, hb2, hbStar_ge1]; ring
          have hdiv_m : (idxStar - 2) / k + 1 = bStar - 1 := by
            rw [hidx2_eq, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega)]; omega
          have hmod_m : (idxStar - 2) % k = k - 1 := by
            rw [hidx2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hlad_prev : ladDiv (idxStar - 1) = outerRangeCard fam ^ (bStar - 1) := by
            simp only [ladDiv, hprev_nz, ite_false,
              show idxStar - 1 - 1 = idxStar - 2 by omega, hdiv_m, hmod_m]
            exact levelPartitions_last fam (by omega)
          rw [hlad_prev, levelPartitions_eq_mul]
          simp only [Nat.cast_mul, Nat.cast_pow]
          have hPpow : ((outerRangeCard fam : ℝ) ^ (bStar - 1)) ≠ 0 :=
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := two_le_outerRangeCard fam; omega))
          field_simp [hPpow]
      · simp only [hj0, ↓reduceIte]
        have hjlt : jStar.val < k := jStar.isLt
        have hjpos : 1 ≤ jStar.val := Nat.pos_of_ne_zero hj0
        have hjm_lt : jStar.val - 1 < k := by omega
        have hprev_nz : idxStar - 1 ≠ 0 := by omega
        have hidx2_eq : idxStar - 2 = k * ((idxStar - 1) / k) + (jStar.val - 1) := by omega
        have hdiv_m : (idxStar - 2) / k + 1 = bStar := by
          rw [hidx2_eq, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hjm_lt, add_zero]
        have hmod_m : (idxStar - 2) % k = jStar.val - 1 := by
          rw [hidx2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hjm_lt]
        let jPrev : Fin (numSubLevels fam) := ⟨jStar.val - 1, by omega⟩
        have hlad_prev : ladDiv (idxStar - 1) = levelPartitions fam bStar jPrev := by
          simp only [ladDiv, hprev_nz, ite_false,
            show idxStar - 1 - 1 = idxStar - 2 by omega, hdiv_m, hmod_m]
          rfl
        rw [hlad_prev, levelPartitions_eq_mul, levelPartitions_eq_mul]
        simp only [Nat.cast_mul, Nat.cast_pow]
        have hPpow : ((outerRangeCard fam : ℝ) ^ (bStar - 1)) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := two_le_outerRangeCard fam; omega))
        field_simp [hPpow]
        rfl
    have hD_pos : (0 : ℝ) < levelPartitions fam bStar jStar :=
      Nat.cast_pos.mpr (levelPartitions_pos fam bStar jStar)
    have hDprev_pos : (0 : ℝ) < ladDiv (idxStar - 1) := by
      unfold ladDiv
      split_ifs
      · norm_num
      · exact Nat.cast_pos.mpr (levelPartitions_pos fam _ _)
    rw [← hratio_prev, div_lt_div_iff₀ hD_pos hf_pos]
    have h1 := (lt_div_iff₀ hDprev_pos).mp hprev_gt
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD_pos]
    nlinarith

end LadderEvents

end Papers.arxiv_2507_18612
