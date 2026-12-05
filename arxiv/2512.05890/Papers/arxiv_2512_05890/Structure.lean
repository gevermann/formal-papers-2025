module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.GeneratingFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structure of Seaweed Meanders

This module formalizes Section 2 of Kassie Archer, Aaron Geary, and Robert P. Laudone,
*Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.indecomposableMeanders_equiv`,
  `Papers.arxiv_2512_05890.card_indecomposableMeanders`: Proposition 2.1, enumerating
  indecomposable meanders `|\mathcal{I}_n| = 3^{n - 1}`.
- `Papers.arxiv_2512_05890.Meander.meanderIndex_directSum`,
  `Papers.arxiv_2512_05890.Meander.exists_unique_indecomp_directSumList`,
  `Papers.arxiv_2512_05890.meanderCount_succ_eq_sum`,
  `Papers.arxiv_2512_05890.meanderGF_eq_inv_one_sub_indecompMeanderGF`,
  `meanderLengthGF_eq_inv_one_sub_indecompLengthGF`: Proposition 2.2, direct-sum index
  additivity, unique indecomposable factorization, and
  `A_J = (1 - I_J)⁻¹`.
- `Papers.arxiv_2512_05890.Meander.cycleCount_inflate`,
  `Papers.arxiv_2512_05890.Meander.pathCount_inflate`,
  `Papers.arxiv_2512_05890.Meander.meanderIndex_inflate`,
  `Papers.arxiv_2512_05890.figInflationMeander`,
  `Papers.arxiv_2512_05890.fig_inflation_verification`,
  `Papers.arxiv_2512_05890.meanderGF_scalePartSet`,
  `Papers.arxiv_2512_05890.indecompMeanderGF_scalePartSet`,
  `Papers.arxiv_2512_05890.meanderLengthGF_scalePartSet`,
  `indecompLengthGF_scalePartSet`: Proposition 2.3, Figure 2, and generating-function
  `c`-inflation scaling identities.

## Source correspondence

- Section 2 (`lines 231–237`): Proposition 2.1 (`indecomposableMeanders_equiv`,
  `card_indecomposableMeanders`).
- Section 2 (`lines 241–251`): Proposition 2.2
  (`Meander.meanderIndex_directSum`, `Meander.exists_unique_indecomp_directSumList`,
  `meanderGF_eq_inv_one_sub_indecompMeanderGF`).
- Section 2 (`lines 253–260`): Proposition 2.3
  (`Meander.meanderIndex_inflate`, `meanderGF_scalePartSet`).
- Section 2 (`lines 264–345`): Figure 2 (`figInflationMeander`,
  `fig_inflation_verification`).
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Proposition 2.1: Enumeration of indecomposable meanders -/

private def compFinsetEquiv (n : ℕ) : Composition n ≃ Finset (Fin (n - 1)) :=
  (compositionEquiv n).trans (compositionAsSetEquiv n)

private lemma mem_compFinsetEquiv_iff {n : ℕ} (hn : 1 ≤ n) (c : Composition n)
    (i : Fin (n - 1)) :
    i ∈ compFinsetEquiv n c ↔ 1 + i.val ∈ partialSums c := by
  rw [mem_partialSums_iff_mem_boundaries (by omega) (by omega)]
  simp only [compFinsetEquiv, Equiv.trans_apply, compositionAsSetEquiv, Equiv.coe_fn_mk,
    Set.mem_toFinset, Set.mem_ofPred_eq]
  simp [compositionEquiv, Composition.toCompositionAsSet_boundaries]

private lemma isIndecomposable_iff_disjoint_compFinset {n : ℕ} (hn : 1 ≤ n) (M : Meander n) :
    M.IsIndecomposable ↔
      Disjoint (compFinsetEquiv n M.upper) (compFinsetEquiv n M.lower) := by
  rw [Meander.isIndecomposable_iff_inter_partialSums hn, Finset.disjoint_left]
  simp_rw [mem_compFinsetEquiv_iff hn]
  refine ⟨fun h i hiU hiL ↦ ?_, fun hdisj ↦ ?_⟩
  · have hmem := Finset.mem_inter.mpr ⟨hiU, hiL⟩
    rw [h, Finset.mem_singleton] at hmem; omega
  · ext m
    simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨hmU, hmL⟩ ↦ ?_, by
      rintro rfl; exact ⟨self_mem_partialSums M.upper hn, self_mem_partialSums M.lower hn⟩⟩
    have := bounds_of_mem_partialSums hmU
    by_contra hne
    have hlt : m - 1 < n - 1 := by omega
    have heq : 1 + (⟨m - 1, hlt⟩ : Fin (n - 1)).val = m := by dsimp; omega
    exact hdisj (a := ⟨m - 1, hlt⟩) (by rw [heq]; exact hmU) (by rw [heq]; exact hmL)

/-- Bijection between indecomposable meanders of length `n ≥ 1` and functions
`Fin (n - 1) → Fin 3`, encoding whether each interior cut `1 ≤ m < n` belongs to `PS(λ)`,
`PS(μ)`, or neither (Proposition 2.1). -/
noncomputable def indecomposableMeanders_equiv (n : ℕ) (hn : 1 ≤ n) :
    {M : Meander n // M.IsIndecomposable} ≃ (Fin (n - 1) → Fin 3) where
  toFun M i :=
    if i ∈ compFinsetEquiv n M.1.upper then 0
    else if i ∈ compFinsetEquiv n M.1.lower then 1
    else 2
  invFun f :=
    ⟨⟨(compFinsetEquiv n).symm (Finset.univ.filter fun i ↦ f i = 0),
        (compFinsetEquiv n).symm (Finset.univ.filter fun i ↦ f i = 1)⟩,
      (isIndecomposable_iff_disjoint_compFinset hn _).mpr (by
        rw [Finset.disjoint_left]; intro i hi₁ hi₂
        simp only [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi₁ hi₂
        omega)⟩
  left_inv M := by
    have hdisj :=
      Finset.disjoint_left.mp ((isIndecomposable_iff_disjoint_compFinset hn M.1).mp M.2)
    ext1; apply Meander.ext <;> apply (compFinsetEquiv n).injective <;> ext i <;>
      simp only [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    · by_cases hU : i ∈ compFinsetEquiv n M.1.upper <;>
        by_cases hL : i ∈ compFinsetEquiv n M.1.lower <;> simp [hU, hL]
    · by_cases hU : i ∈ compFinsetEquiv n M.1.upper
      · have hL := hdisj hU; simp [hU, hL]
      · by_cases hL : i ∈ compFinsetEquiv n M.1.lower <;> simp [hU, hL]
  right_inv f := by
    ext i
    simp only [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hfi : f i with ⟨_ | _ | _ | v, hv⟩ <;> simp
    omega

/-- Proposition 2.1 (`1 ≤ n` form): `|\mathcal{I}_n| = 3^{n - 1}`. -/
theorem card_indecomposableMeanders_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (indecomposableMeanders n).card = 3 ^ (n - 1) := by
  classical
  rw [show indecomposableMeanders n = Finset.univ.filter Meander.IsIndecomposable from
      by ext M; simp,
    ← Fintype.card_subtype, Fintype.card_congr (indecomposableMeanders_equiv n hn)]
  simp

/-- Proposition 2.1 (`lines 230–236`): for `n ≥ 2`, `|\mathcal{I}_n| = 3^{n - 1}`. -/
theorem card_indecomposableMeanders {n : ℕ} (hn : 2 ≤ n) :
    (indecomposableMeanders n).card = 3 ^ (n - 1) :=
  card_indecomposableMeanders_of_one_le (by omega)

/-! ### Proposition 2.2: Direct-sum index additivity and unique decomposition -/

/-- Upper-arc action of a direct sum `M₁ ⊕ M₂` on `Fin (n + m)`. -/
theorem Meander.directSum_upperArc {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (v : Fin (n + m)) :
    ((M₁.directSum M₂).upperArc v : ℕ) =
      if hv : (v : ℕ) < n then (M₁.upperArc ⟨v, hv⟩ : ℕ)
      else n + (M₂.upperArc ⟨v - n, by omega⟩ : ℕ) := by
  rw [Meander.upperArc_def, coe_compArcPerm_apply, Meander.directSum_upper,
    Composition.append_blocks, listArcVal_append, M₁.upper.blocks_sum]
  split_ifs with hv <;> rfl

/-- Lower-arc action of a direct sum `M₁ ⊕ M₂` on `Fin (n + m)`. -/
theorem Meander.directSum_lowerArc {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (v : Fin (n + m)) :
    ((M₁.directSum M₂).lowerArc v : ℕ) =
      if hv : (v : ℕ) < n then (M₁.lowerArc ⟨v, hv⟩ : ℕ)
      else n + (M₂.lowerArc ⟨v - n, by omega⟩ : ℕ) := by
  rw [Meander.lowerArc_def, coe_compArcPerm_apply, Meander.directSum_lower,
    Composition.append_blocks, listArcVal_append, M₁.lower.blocks_sum]
  split_ifs with hv <;> rfl

@[simp]
theorem Meander.directSum_upperArc_castAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin n) :
    (M₁.directSum M₂).upperArc (Fin.castAdd m i) = Fin.castAdd m (M₁.upperArc i) := by
  apply Fin.ext; rw [Meander.directSum_upperArc]; simp [i.isLt]

@[simp]
theorem Meander.directSum_upperArc_natAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (j : Fin m) :
    (M₁.directSum M₂).upperArc (Fin.natAdd n j) = Fin.natAdd n (M₂.upperArc j) := by
  apply Fin.ext; rw [Meander.directSum_upperArc]; simp

@[simp]
theorem Meander.directSum_lowerArc_castAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin n) :
    (M₁.directSum M₂).lowerArc (Fin.castAdd m i) = Fin.castAdd m (M₁.lowerArc i) := by
  apply Fin.ext; rw [Meander.directSum_lowerArc]; simp [i.isLt]

@[simp]
theorem Meander.directSum_lowerArc_natAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (j : Fin m) :
    (M₁.directSum M₂).lowerArc (Fin.natAdd n j) = Fin.natAdd n (M₂.lowerArc j) := by
  apply Fin.ext; rw [Meander.directSum_lowerArc]; simp

private lemma countP_finRange_eq_card {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun u : Fin n ↦ p u = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext u; simp

private lemma countP_finRange_add {n m : ℕ} (p : Fin (n + m) → Bool) :
    (List.finRange (n + m)).countP p =
      (List.finRange n).countP (fun i ↦ p (Fin.castAdd m i)) +
        (List.finRange m).countP (fun j ↦ p (Fin.natAdd n j)) := by
  have h : List.finRange (n + m) =
      (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, List.getElem_map]
      split_ifs with hlt <;> apply Fin.ext <;> simp
      omega
  rw [h, List.countP_append, List.countP_map, List.countP_map]; rfl

private def stepArc {n : ℕ} (M : Meander n) (b : Bool) : Fin n → Fin n :=
  if b then M.upperArc else M.lowerArc

private lemma stepArc_involutive {n : ℕ} (M : Meander n) (b : Bool) (x : Fin n) :
    stepArc M b (stepArc M b x) = x := by cases b <;> simp [stepArc]

private lemma stepArc_reachable {n : ℕ} (M : Meander n) (b : Bool) (x : Fin n) :
    M.meanderGraph.Reachable x (stepArc M b x) := by
  cases b <;> [exact M.reachable_lowerArc x; exact M.reachable_upperArc x]

private def evalWord {n : ℕ} (M : Meander n) : List Bool → Fin n → Fin n
  | [], x => x
  | b :: bs, x => evalWord M bs (stepArc M b x)

private lemma evalWord_append {n : ℕ} (M : Meander n) (xs ys : List Bool) (x : Fin n) :
    evalWord M (xs ++ ys) x = evalWord M ys (evalWord M xs x) := by
  induction xs generalizing x with | nil => rfl | cons b _ ih => exact ih (stepArc M b x)

private lemma evalWord_reverse {n : ℕ} (M : Meander n) :
    ∀ (ws : List Bool) (x : Fin n), evalWord M ws.reverse (evalWord M ws x) = x
  | [], _ => rfl
  | b :: bs, x => by
    rw [evalWord, List.reverse_cons, evalWord_append, evalWord_reverse M bs, evalWord,
      stepArc_involutive]; rfl

private lemma reachable_iff_exists_evalWord {n : ℕ} (M : Meander n) (q₁ q₂ : Fin n) :
    M.meanderGraph.Reachable q₁ q₂ ↔ ∃ ws : List Bool, evalWord M ws q₁ = q₂ := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨[], rfl⟩
    | @cons a b _ hab _ ih =>
      rw [Meander.meanderGraph_adj] at hab
      rcases ih with ⟨ws, hws⟩
      rcases hab.2 with h | h
      · exact ⟨true :: ws, by simpa [evalWord, stepArc, h] using hws⟩
      · exact ⟨false :: ws, by simpa [evalWord, stepArc, h] using hws⟩
  · rintro ⟨ws, rfl⟩
    induction ws generalizing q₁ with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons b bs ih => exact (stepArc_reachable M b q₁).trans (ih _)

private lemma evalWord_directSum_castAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    ∀ (ws : List Bool) (i : Fin n),
      evalWord (M₁.directSum M₂) ws (Fin.castAdd m i) = Fin.castAdd m (evalWord M₁ ws i)
  | [], _ => rfl
  | b :: bs, i => by
    have hstep : stepArc (M₁.directSum M₂) b (Fin.castAdd m i) =
        Fin.castAdd m (stepArc M₁ b i) := by cases b <;> simp [stepArc]
    rw [evalWord, hstep, evalWord_directSum_castAdd M₁ M₂ bs, evalWord]

private lemma evalWord_directSum_natAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    ∀ (ws : List Bool) (j : Fin m),
      evalWord (M₁.directSum M₂) ws (Fin.natAdd n j) = Fin.natAdd n (evalWord M₂ ws j)
  | [], _ => rfl
  | b :: bs, j => by
    have hstep : stepArc (M₁.directSum M₂) b (Fin.natAdd n j) =
        Fin.natAdd n (stepArc M₂ b j) := by cases b <;> simp [stepArc]
    rw [evalWord, hstep, evalWord_directSum_natAdd M₁ M₂ bs, evalWord]

private lemma directSum_reachable_castAdd_iff {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin n) (v : Fin (n + m)) :
    (M₁.directSum M₂).meanderGraph.Reachable (Fin.castAdd m i) v ↔
      ∃ j : Fin n, v = Fin.castAdd m j ∧ M₁.meanderGraph.Reachable i j := by
  simp_rw [reachable_iff_exists_evalWord, evalWord_directSum_castAdd]
  exact ⟨fun ⟨ws, h⟩ ↦ ⟨_, h.symm, ws, rfl⟩, fun ⟨j, hj, ws, h⟩ ↦ ⟨ws, by rw [hj, h]⟩⟩

private lemma directSum_reachable_natAdd_iff {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin m) (v : Fin (n + m)) :
    (M₁.directSum M₂).meanderGraph.Reachable (Fin.natAdd n i) v ↔
      ∃ j : Fin m, v = Fin.natAdd n j ∧ M₂.meanderGraph.Reachable i j := by
  simp_rw [reachable_iff_exists_evalWord, evalWord_directSum_natAdd]
  exact ⟨fun ⟨ws, h⟩ ↦ ⟨_, h.symm, ws, rfl⟩, fun ⟨j, hj, ws, h⟩ ↦ ⟨ws, by rw [hj, h]⟩⟩

private lemma isMinInCompBool_eq_true_iff {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isMinInCompBool u = true ↔ ∀ w : Fin n, M.meanderGraph.Reachable u w → u ≤ w := by
  simp only [Meander.isMinInCompBool_def, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨fun h w hr ↦ (h w).resolve_left (by simp [hr]), fun h w ↦ ?_⟩
  by_cases hr : M.reachBool u w = true
  · exact Or.inr (h w ((M.reachBool_eq_true_iff u w).mp hr))
  · simp [hr]

private lemma isCycleAtBool_eq_true_iff {n : ℕ} (M : Meander n) (u : Fin n) :
    M.isCycleAtBool u = true ↔
      ∀ w : Fin n, M.meanderGraph.Reachable u w → M.upperArc w ≠ w ∧ M.lowerArc w ≠ w := by
  simp only [Meander.isCycleAtBool_def, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h w hr ↦ (h w).resolve_left (by simp [hr]), fun h w ↦ ?_⟩
  by_cases hr : M.reachBool u w = true
  · exact Or.inr (h w ((M.reachBool_eq_true_iff u w).mp hr))
  · simp [hr]

private lemma isMinInCompBool_directSum_castAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin n) :
    (M₁.directSum M₂).isMinInCompBool (Fin.castAdd m i) = M₁.isMinInCompBool i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isMinInCompBool_eq_true_iff, directSum_reachable_castAdd_iff]
  refine ⟨fun h j hj ↦ ?_, fun h _ ⟨j, hj, hr⟩ ↦ ?_⟩
  · exact Fin.le_def.mpr (by simpa using Fin.le_def.mp (h (Fin.castAdd m j) ⟨j, rfl, hj⟩))
  · exact hj ▸ Fin.le_def.mpr (by simpa using Fin.le_def.mp (h j hr))

private lemma isMinInCompBool_directSum_natAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin m) :
    (M₁.directSum M₂).isMinInCompBool (Fin.natAdd n i) = M₂.isMinInCompBool i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isMinInCompBool_eq_true_iff, directSum_reachable_natAdd_iff]
  refine ⟨fun h j hj ↦ ?_, fun h _ ⟨j, hj, hr⟩ ↦ ?_⟩
  · exact Fin.le_def.mpr (by simpa using Fin.le_def.mp (h (Fin.natAdd n j) ⟨j, rfl, hj⟩))
  · exact hj ▸ Fin.le_def.mpr (by simpa using Fin.le_def.mp (h j hr))

private lemma isCycleAtBool_directSum_castAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin n) :
    (M₁.directSum M₂).isCycleAtBool (Fin.castAdd m i) = M₁.isCycleAtBool i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isCycleAtBool_eq_true_iff, directSum_reachable_castAdd_iff]
  exact ⟨fun h j hj ↦ by simpa [Fin.castAdd_inj] using h (Fin.castAdd m j) ⟨j, rfl, hj⟩,
    fun h _ ⟨j, hj, hr⟩ ↦ by subst hj; simpa [Fin.castAdd_inj] using h j hr⟩

private lemma isCycleAtBool_directSum_natAdd {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m)
    (i : Fin m) :
    (M₁.directSum M₂).isCycleAtBool (Fin.natAdd n i) = M₂.isCycleAtBool i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isCycleAtBool_eq_true_iff, directSum_reachable_natAdd_iff]
  exact ⟨fun h j hj ↦ by simpa [Fin.natAdd_inj] using h (Fin.natAdd n j) ⟨j, rfl, hj⟩,
    fun h _ ⟨j, hj, hr⟩ ↦ by subst hj; simpa [Fin.natAdd_inj] using h j hr⟩

/-- Number of cycles of a direct sum `M₁ ⊕ M₂` equals `M₁.cycleCount + M₂.cycleCount`. -/
@[simp]
theorem Meander.cycleCount_directSum {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).cycleCount = M₁.cycleCount + M₂.cycleCount := by
  rw [Meander.cycleCount_eq_compCycleCount, Meander.cycleCount_eq_compCycleCount,
    Meander.cycleCount_eq_compCycleCount, Meander.compCycleCount_def, Meander.compCycleCount_def,
    Meander.compCycleCount_def, countP_finRange_add]
  simp [isMinInCompBool_directSum_castAdd, isCycleAtBool_directSum_castAdd,
    isMinInCompBool_directSum_natAdd, isCycleAtBool_directSum_natAdd]

/-- Number of paths of a direct sum `M₁ ⊕ M₂` equals `M₁.pathCount + M₂.pathCount`. -/
@[simp]
theorem Meander.pathCount_directSum {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).pathCount = M₁.pathCount + M₂.pathCount := by
  rw [Meander.pathCount_eq_compPathCount, Meander.pathCount_eq_compPathCount,
    Meander.pathCount_eq_compPathCount, Meander.compPathCount_def, Meander.compPathCount_def,
    Meander.compPathCount_def, countP_finRange_add]
  simp [isMinInCompBool_directSum_castAdd, isCycleAtBool_directSum_castAdd,
    isMinInCompBool_directSum_natAdd, isCycleAtBool_directSum_natAdd]

/-- Index additivity under direct sum (`lines 221, 245`):
`\mathrm{ind}(M_1 \oplus M_2) = \mathrm{ind}(M_1) + \mathrm{ind}(M_2)`. -/
@[simp]
theorem Meander.meanderIndex_directSum {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).meanderIndex = M₁.meanderIndex + M₂.meanderIndex := by
  simp only [Meander.meanderIndex_def, Meander.cycleCount_directSum, Meander.pathCount_directSum]
  ring

@[simp]
theorem Meander.isAcyclic_directSum_iff {n m : ℕ} (M₁ : Meander n) (M₂ : Meander m) :
    (M₁.directSum M₂).IsAcyclic ↔ M₁.IsAcyclic ∧ M₂.IsAcyclic := by
  simp [Meander.isAcyclic_iff]

/-- Two sigma-packed meanders coincide iff their upper and lower block lists coincide. -/
theorem Meander.sigma_eq_iff {p q : Σ n, Meander n} :
    p = q ↔ p.2.upper.blocks = q.2.upper.blocks ∧ p.2.lower.blocks = q.2.lower.blocks := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rcases p with ⟨n, M₁⟩; rcases q with ⟨m, M₂⟩; rintro ⟨hu, hl⟩
    have hnm : n = m := by rw [← M₁.upper.blocks_sum, ← M₂.upper.blocks_sum, hu]
    subst hnm; congr 1; exact Meander.ext (Composition.ext hu) (Composition.ext hl)

/-- Iterated direct sum `\bigoplus_{i=1}^\ell M_i` of a list of meanders. -/
@[expose] def Meander.directSumList : List (Σ m, Meander m) → Σ n, Meander n
  | [] => ⟨0, ⟨Composition.ones 0, Composition.ones 0⟩⟩
  | p :: rest =>
    let q := Meander.directSumList rest
    ⟨p.1 + q.1, p.2.directSum q.2⟩

/-- Predicate that every factor in `L` is indecomposable. -/
def Meander.IsIndecompList (L : List (Σ m, Meander m)) : Prop :=
  ∀ p ∈ L, p.2.IsIndecomposable

theorem Meander.isIndecompList_def (L : List (Σ m, Meander m)) :
    Meander.IsIndecompList L ↔ ∀ p ∈ L, p.2.IsIndecomposable :=
  Iff.rfl

@[simp]
theorem Meander.directSumList_nil :
    Meander.directSumList [] = ⟨0, ⟨Composition.ones 0, Composition.ones 0⟩⟩ :=
  rfl

theorem Meander.directSumList_cons (p : Σ m, Meander m) (L : List (Σ m, Meander m)) :
    Meander.directSumList (p :: L) =
      ⟨p.1 + (Meander.directSumList L).1, p.2.directSum (Meander.directSumList L).2⟩ :=
  rfl

@[simp]
theorem Meander.directSumList_singleton (p : Σ m, Meander m) :
    Meander.directSumList [p] = p := by
  rw [Meander.sigma_eq_iff]; simp [Meander.directSumList]

theorem Meander.directSumList_fst :
    ∀ L : List (Σ m, Meander m), (Meander.directSumList L).1 = (L.map Sigma.fst).sum
  | [] => rfl
  | p :: rest => by simp [Meander.directSumList, Meander.directSumList_fst rest]

@[simp]
theorem Meander.hasPartsIn_directSumList_iff (J : Set ℕ) :
    ∀ L : List (Σ m, Meander m),
      (Meander.directSumList L).2.HasPartsIn J ↔ ∀ p ∈ L, p.2.HasPartsIn J
  | [] => by simp [Meander.hasPartsIn_iff]
  | p :: rest => by
    simp only [Meander.directSumList_cons, Meander.hasPartsIn_directSum_iff, List.mem_cons,
      forall_eq_or_imp, Meander.hasPartsIn_directSumList_iff J rest]

/-- Proposition 2.2 part 1 (`\label{prop: ItoA}`, line 245): the index of a direct sum
`\bigoplus_{i=1}^\ell M_i` is the sum of the indices of its factors. -/
theorem Meander.meanderIndex_directSumList :
    ∀ L : List (Σ m, Meander m),
      (Meander.directSumList L).2.meanderIndex = (L.map fun p ↦ p.2.meanderIndex).sum
  | [] => by simp
  | p :: rest => by
    rw [Meander.directSumList_cons, Meander.meanderIndex_directSum, List.map_cons, List.sum_cons,
      ← Meander.meanderIndex_directSumList rest]

private lemma list_append_inj_of_pos :
    ∀ {L₁ L₂ M₁ M₂ : List ℕ},
      (∀ x ∈ L₁, 0 < x) → (∀ x ∈ M₁, 0 < x) →
      L₁.sum = M₁.sum → L₁ ++ L₂ = M₁ ++ M₂ → L₁ = M₁ ∧ L₂ = M₂
  | [], L₂, [], M₂, _, _, _, h => ⟨rfl, h⟩
  | [], _, y :: _, _, _, hM, hsum, _ => by have := hM y (by simp); simp at hsum; omega
  | x :: _, _, [], _, hL, _, hsum, _ => by have := hL x (by simp); simp at hsum; omega
  | x :: xs, L₂, y :: ys, M₂, hL, hM, hsum, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    simp only [List.sum_cons] at hsum
    have ih := list_append_inj_of_pos (fun z hz ↦ hL z (by simp [hz]))
      (fun z hz ↦ hM z (by simp [hz])) (by omega) htail
    exact ⟨congr_arg (x :: ·) ih.1, ih.2⟩

private lemma split_composition_of_mem_partialSums_le {n a : ℕ} (c : Composition n)
    (ha : a ∈ partialSums c) :
    ∃ (c₁ : Composition a) (c₂ : Composition (n - a)),
      (c₁.append c₂).cast (Nat.add_sub_of_le (bounds_of_mem_partialSums ha).2) = c := by
  rcases mem_partialSums_iff.mp ha with ⟨i, hi⟩
  have htake : (c.blocks.take (i.val + 1)).sum = a := by simpa [Composition.sizeUpTo] using hi
  have hdrop : (c.blocks.drop (i.val + 1)).sum = n - a := by
    have htot := congr_arg List.sum (List.take_append_drop (i.val + 1) c.blocks)
    rw [List.sum_append, c.blocks_sum] at htot; omega
  refine ⟨⟨c.blocks.take (i.val + 1), fun hx ↦ c.blocks_pos (List.mem_of_mem_take hx), htake⟩,
    ⟨c.blocks.drop (i.val + 1), fun hx ↦ c.blocks_pos (List.mem_of_mem_drop hx), hdrop⟩, ?_⟩
  ext1; simp [Composition.append]

private lemma mem_partialSums_append_iff_of_le {a b x : ℕ} (c₁ : Composition a)
    (c₂ : Composition b) (hx : x ≤ a) :
    x ∈ partialSums (c₁.append c₂) ↔ x ∈ partialSums c₁ := by
  simp only [mem_partialSums_iff, Composition.length]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by simp [Composition.append]; omega⟩,
    by simpa [Composition.sizeUpTo, Composition.append,
      List.take_append_of_le_length (Nat.succ_le_of_lt i.isLt)] using hi⟩⟩
  rintro ⟨i, hi⟩
  by_cases hi1 : i.val < c₁.blocks.length
  · exact ⟨⟨i.val, hi1⟩, by
      simpa [Composition.sizeUpTo, List.take_append_of_le_length
        (Nat.succ_le_of_lt hi1)] using hi⟩
  · exfalso
    have hlen : (c₁.append c₂).blocks.length = c₁.blocks.length + c₂.blocks.length := by
      simp [Composition.append]
    have hle1 : c₁.blocks.length ≤ i.val + 1 := by omega
    have hc2 : 0 < c₂.blocks.length := by have := i.isLt; omega
    have htake : ((c₁.append c₂).blocks.take (i.val + 1)).sum =
        c₁.blocks.sum + (c₂.blocks.take (i.val + 1 - c₁.blocks.length)).sum := by
      simp [Composition.append_blocks, List.take_append, List.take_of_length_le hle1]
    rcases hcons : c₂.blocks with _ | ⟨hd, tl⟩
    · simp [hcons] at hc2
    · have hd_pos : 0 < hd := c₂.blocks_pos (by rw [hcons]; simp)
      have htake_c : c₂.blocks.take (i.val + 1 - c₁.blocks.length) =
          hd :: tl.take (i.val - c₁.blocks.length) := by
        rw [hcons, show i.val + 1 - c₁.blocks.length = (i.val - c₁.blocks.length) + 1 by omega]
        rfl
      change ((c₁.append c₂).blocks.take (i.val + 1)).sum = x at hi
      rw [htake, htake_c, List.sum_cons, c₁.blocks_sum] at hi; omega

private noncomputable def firstCut {n : ℕ} (hn : 1 ≤ n) (M : Meander n) : ℕ :=
  (partialSums M.upper ∩ partialSums M.lower).min' ⟨n, Finset.mem_inter.mpr
    ⟨self_mem_partialSums M.upper hn, self_mem_partialSums M.lower hn⟩⟩

private lemma firstCut_bounds {n : ℕ} (hn : 1 ≤ n) (M : Meander n) :
    1 ≤ firstCut hn M ∧ firstCut hn M ≤ n :=
  bounds_of_mem_partialSums (Finset.mem_inter.mp (Finset.min'_mem _ _)).1

private lemma firstCut_directSum {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n)
    {M₁ : Meander a} {M₂ : Meander (n - a)} (hM₁ : M₁.IsIndecomposable) :
    firstCut hn ((M₁.directSum M₂).cast (Nat.add_sub_of_le ha)) = a := by
  have ha1 : 1 ≤ a := (Meander.isIndecomposable_def M₁).mp hM₁ |>.1
  let M := (M₁.directSum M₂).cast (Nat.add_sub_of_le ha)
  have ha_mem : a ∈ partialSums M.upper ∩ partialSums M.lower := by
    simp only [M, Meander.cast_upper, Meander.cast_lower, partialSums_cast,
      Meander.directSum_upper, Meander.directSum_lower, Finset.mem_inter,
      mem_partialSums_append_iff_of_le _ _ le_rfl]
    exact ⟨self_mem_partialSums M₁.upper ha1, self_mem_partialSums M₁.lower ha1⟩
  apply le_antisymm (Finset.min'_le _ a ha_mem)
  change a ≤ firstCut hn M; by_contra hlt; push Not at hlt
  rcases Finset.mem_inter.mp (Finset.min'_mem (partialSums M.upper ∩ partialSums M.lower) _) with
    ⟨hfU, hfL⟩
  change firstCut hn M ∈ partialSums M.upper at hfU
  change firstCut hn M ∈ partialSums M.lower at hfL
  simp only [M, Meander.cast_upper, Meander.cast_lower, partialSums_cast,
    Meander.directSum_upper, Meander.directSum_lower,
    mem_partialSums_append_iff_of_le _ _ hlt.le] at hfU hfL
  have hmem := Finset.mem_inter.mpr ⟨hfU, hfL⟩
  rw [(Meander.isIndecomposable_iff_inter_partialSums ha1).mp hM₁, Finset.mem_singleton] at hmem
  dsimp only [M] at hlt
  omega

private lemma split_at_firstCut {n : ℕ} (hn : 1 ≤ n) (M : Meander n) :
    ∃ (M₁ : Meander (firstCut hn M)) (M₂ : Meander (n - firstCut hn M)),
      M₁.IsIndecomposable ∧
        (M₁.directSum M₂).cast (Nat.add_sub_of_le (firstCut_bounds hn M).2) = M := by
  rcases Finset.mem_inter.mp (Finset.min'_mem (partialSums M.upper ∩ partialSums M.lower)
    ⟨n, Finset.mem_inter.mpr ⟨self_mem_partialSums M.upper hn, self_mem_partialSums M.lower hn⟩⟩)
    with ⟨haU, haL⟩
  have hb := firstCut_bounds hn M
  rcases split_composition_of_mem_partialSums_le M.upper haU with ⟨u₁, u₂, hu⟩
  rcases split_composition_of_mem_partialSums_le M.lower haL with ⟨l₁, l₂, hl⟩
  refine ⟨⟨u₁, l₁⟩, ⟨u₂, l₂⟩, ?_, by ext1 <;> simpa using ‹_›⟩
  rw [Meander.isIndecomposable_iff_inter_partialSums hb.1]
  ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hxU, hxL⟩ ↦ ?_,
    by rintro rfl; exact ⟨self_mem_partialSums u₁ hb.1, self_mem_partialSums l₁ hb.1⟩⟩
  have hx_le : x ≤ firstCut hn M := (bounds_of_mem_partialSums hxU).2
  have hmin := Finset.min'_le (partialSums M.upper ∩ partialSums M.lower) x (Finset.mem_inter.mpr
    ⟨by rw [← hu, partialSums_cast]; exact (mem_partialSums_append_iff_of_le u₁ u₂ hx_le).mpr hxU,
     by
       rw [← hl, partialSums_cast]
       exact (mem_partialSums_append_iff_of_le l₁ l₂ hx_le).mpr hxL⟩)
  change firstCut hn M ≤ x at hmin; omega

private lemma split_first_indecomposable_unique {n a₁ a₂ : ℕ} (ha₁ : a₁ ≤ n) (ha₂ : a₂ ≤ n)
    {M₁ : Meander a₁} {M₂ : Meander (n - a₁)} {N₁ : Meander a₂} {N₂ : Meander (n - a₂)}
    (hM₁ : M₁.IsIndecomposable) (hN₁ : N₁.IsIndecomposable)
    (heq : (M₁.directSum M₂).cast (Nat.add_sub_of_le ha₁) =
      (N₁.directSum N₂).cast (Nat.add_sub_of_le ha₂)) :
    a₁ = a₂ ∧ ⟨a₁, M₁⟩ = (⟨a₂, N₁⟩ : Σ m, Meander m) ∧
      ⟨n - a₁, M₂⟩ = (⟨n - a₂, N₂⟩ : Σ m, Meander m) := by
  have ha1_pos : 1 ≤ a₁ := (Meander.isIndecomposable_def M₁).mp hM₁ |>.1
  have ha2_pos : 1 ≤ a₂ := (Meander.isIndecomposable_def N₁).mp hN₁ |>.1
  have hblocksU : M₁.upper.blocks ++ M₂.upper.blocks = N₁.upper.blocks ++ N₂.upper.blocks := by
    simpa [Meander.directSum_upper] using congr_arg (fun X ↦ X.upper.blocks) heq
  have hblocksL : M₁.lower.blocks ++ M₂.lower.blocks = N₁.lower.blocks ++ N₂.lower.blocks := by
    simpa [Meander.directSum_lower] using congr_arg (fun X ↦ X.lower.blocks) heq
  have hcast_eq : ∀ {x₁ x₂ y₁ y₂} (c₁ : Composition x₁) (c₂ : Composition x₂)
      (d₁ : Composition y₁) (d₂ : Composition y₂),
      c₁.blocks ++ c₂.blocks = d₁.blocks ++ d₂.blocks → x₁ ≤ y₁ → 1 ≤ x₁ → 1 ≤ y₁ →
      x₁ ∈ partialSums d₁ := fun {x₁ x₂ y₁ y₂} c₁ c₂ d₁ d₂ hbl hxy hx1 _ ↦ by
    rw [← mem_partialSums_append_iff_of_le d₁ d₂ hxy]
    have hlen : y₁ + y₂ = x₁ + x₂ := by
      rw [← d₁.blocks_sum, ← d₂.blocks_sum, ← c₁.blocks_sum, ← c₂.blocks_sum,
        ← List.sum_append, ← List.sum_append, hbl]
    have heqC : (d₁.append d₂).cast hlen = c₁.append c₂ := Composition.ext hbl.symm
    have hmem : x₁ ∈ partialSums ((d₁.append d₂).cast hlen) := by
      rw [heqC]; exact (mem_partialSums_append_iff_of_le c₁ c₂ le_rfl).mpr
        (self_mem_partialSums c₁ hx1)
    simpa using hmem
  have ha12 : a₁ = a₂ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : a₁ ∈ partialSums N₁.upper ∩ partialSums N₁.lower := Finset.mem_inter.mpr
        ⟨hcast_eq _ _ _ _ hblocksU hlt.le ha1_pos ha2_pos,
         hcast_eq _ _ _ _ hblocksL hlt.le ha1_pos ha2_pos⟩
      rw [(Meander.isIndecomposable_iff_inter_partialSums ha2_pos).mp hN₁,
        Finset.mem_singleton] at hmem; omega
    · have hmem : a₂ ∈ partialSums M₁.upper ∩ partialSums M₁.lower := Finset.mem_inter.mpr
        ⟨hcast_eq _ _ _ _ hblocksU.symm hgt.le ha2_pos ha1_pos,
         hcast_eq _ _ _ _ hblocksL.symm hgt.le ha2_pos ha1_pos⟩
      rw [(Meander.isIndecomposable_iff_inter_partialSums ha1_pos).mp hM₁,
        Finset.mem_singleton] at hmem; omega
  have hU := list_append_inj_of_pos (fun _ hx ↦ M₁.upper.blocks_pos hx)
    (fun _ hx ↦ N₁.upper.blocks_pos hx) (by simp [ha12]) hblocksU
  have hL := list_append_inj_of_pos (fun _ hx ↦ M₁.lower.blocks_pos hx)
    (fun _ hx ↦ N₁.lower.blocks_pos hx) (by simp [ha12]) hblocksL
  exact ⟨ha12, Meander.sigma_eq_iff.mpr ⟨hU.1, hL.1⟩, Meander.sigma_eq_iff.mpr ⟨hU.2, hL.2⟩⟩

/-- Every meander decomposes uniquely as a direct sum of indecomposable meanders (`line 241`). -/
theorem Meander.exists_unique_indecomp_directSumList {n : ℕ} (M : Meander n) :
    ∃! L : List (Σ m, Meander m),
      Meander.IsIndecompList L ∧ Meander.directSumList L = ⟨n, M⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨[], ⟨fun _ h ↦ by simp at h, Meander.sigma_eq_iff.mpr (by
        simp [Composition.blocks_eq_nil])⟩, ?_⟩
      rintro (_ | ⟨p, rest⟩) ⟨hInd, hEq⟩
      · rfl
      · have hp1 := (Meander.isIndecomposable_def p.2).mp (hInd p (by simp)) |>.1
        have hlen := congr_arg Sigma.fst hEq; simp only [Meander.directSumList] at hlen; omega
    · rcases split_at_firstCut hn M with ⟨M₁, M₂, hM₁, hcast⟩
      have hb := firstCut_bounds hn M
      rcases ih (n - firstCut hn M) (by omega) M₂ with ⟨L₂, ⟨hL₂_ind, hL₂_eq⟩, hL₂_uniq⟩
      refine ⟨⟨firstCut hn M, M₁⟩ :: L₂, ⟨fun p hp ↦ ?_, ?_⟩, ?_⟩
      · simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hM₁
        · exact hL₂_ind p hp
      · rw [Meander.directSumList_cons, hL₂_eq, Meander.sigma_eq_iff]
        simpa [Meander.directSum_upper, Meander.directSum_lower] using
          congr_arg (fun X ↦ (X.upper.blocks, X.lower.blocks)) hcast
      · rintro (_ | ⟨p, rest⟩) ⟨hInd, hEq⟩
        · have hlen := congr_arg Sigma.fst hEq; simp at hlen; omega
        · have hp := hInd p (by simp)
          have hrest : Meander.IsIndecompList rest := fun q hq ↦ hInd q (by simp [hq])
          have hlen := congr_arg Sigma.fst hEq; simp only [Meander.directSumList] at hlen
          let M₂' : Meander (n - p.1) := (Meander.directSumList rest).2.cast (by omega)
          have heq_cast : (p.2.directSum M₂').cast (Nat.add_sub_of_le (by omega)) = M := by
            have hb' := Meander.sigma_eq_iff.mp hEq
            apply Meander.ext <;> apply Composition.ext
            · simpa [M₂', Meander.directSumList] using hb'.1
            · simpa [M₂', Meander.directSumList] using hb'.2
          rcases split_first_indecomposable_unique (by omega) hb.2 hp hM₁
              (heq_cast.trans hcast.symm) with ⟨_, hp_eq, hM₂_eq⟩
          have hrest_eq : Meander.directSumList rest = ⟨n - firstCut hn M, M₂⟩ :=
            (Meander.sigma_eq_iff.mpr (by simp [M₂'])).trans hM₂_eq
          have hp_eta : p = ⟨firstCut hn M, M₁⟩ := by rcases p with ⟨p1, p2⟩; exact hp_eq
          rw [hp_eta, hL₂_uniq rest ⟨hrest, hrest_eq⟩]

private lemma split_at_eq_of_firstCut {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) {M : Meander n}
    (hfa : firstCut hn M = a) :
    ∃ (M₁ : Meander a) (M₂ : Meander (n - a)),
      M₁.IsIndecomposable ∧ (M₁.directSum M₂).cast (Nat.add_sub_of_le ha) = M := by
  subst hfa; exact split_at_firstCut hn M

private lemma card_filter_firstCut {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n)
    (P : Meander n → Prop) (P₁ : Meander a → Prop) (P₂ : Meander (n - a) → Prop)
    (hP : ∀ {M₁ : Meander a} {M₂ : Meander (n - a)}, M₁.IsIndecomposable →
      (P ((M₁.directSum M₂).cast (Nat.add_sub_of_le ha)) ↔ P₁ M₁ ∧ P₂ M₂)) :
    Nat.card {M : Meander n // P M ∧ firstCut hn M = a} =
      Nat.card {M₁ : Meander a // M₁.IsIndecomposable ∧ P₁ M₁} *
        Nat.card {M₂ : Meander (n - a) // P₂ M₂} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun M := let h := split_at_eq_of_firstCut hn ha M.2.2
        let hp := (hP h.choose_spec.choose_spec.1).mp
          (by rw [h.choose_spec.choose_spec.2]; exact M.2.1)
        (⟨h.choose, h.choose_spec.choose_spec.1, hp.1⟩, ⟨h.choose_spec.choose, hp.2⟩)
      invFun q := ⟨(q.1.1.directSum q.2.1).cast (Nat.add_sub_of_le ha),
        (hP q.1.2.1).mpr ⟨q.1.2.2, q.2.2⟩, firstCut_directSum hn ha q.1.2.1⟩
      left_inv M := Subtype.ext (split_at_eq_of_firstCut hn ha M.2.2).choose_spec.choose_spec.2
      right_inv := fun ⟨⟨M₁, hM₁, hP₁⟩, ⟨M₂, hP₂⟩⟩ ↦ by
        have h := split_at_eq_of_firstCut hn ha (firstCut_directSum hn ha (M₂ := M₂) hM₁)
        have hu := split_first_indecomposable_unique ha ha h.choose_spec.choose_spec.1 hM₁
          h.choose_spec.choose_spec.2
        exact Prod.ext (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hu.2.1).2))
          (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hu.2.2).2)) }

/-- Convolution recurrence for `a_{n,k}^J` (`1 ≤ n`): splitting off the unique first
indecomposable factor of length `a ∈ [1, n]` and index `k₁ ≤ k`. -/
theorem meanderCount_succ_eq_sum (J : Set ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    meanderCount J n k =
      ∑ a ∈ Finset.Icc 1 n, ∑ k₁ ∈ Finset.range (k + 1),
        indecompCount J a k₁ * meanderCount J (n - a) (k - k₁) := by
  classical
  rw [meanderCount_def]
  let f : Meander n → ℕ × ℕ := fun M ↦
    (firstCut hn M, (split_at_firstCut hn M).choose.meanderIndex)
  have hmaps : Set.MapsTo f ↑((restrictedMeanders J n).filter fun M ↦ M.meanderIndex = k)
      ↑(Finset.Icc 1 n ×ˢ Finset.range (k + 1)) := fun M hM ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hM ⊢
    refine ⟨firstCut_bounds hn M, ?_⟩
    have hidx : M.meanderIndex = (split_at_firstCut hn M).choose.meanderIndex +
        (split_at_firstCut hn M).choose_spec.choose.meanderIndex := by
      conv_lhs => rw [← (split_at_firstCut hn M).choose_spec.choose_spec.2]
      rw [Meander.meanderIndex_cast, Meander.meanderIndex_directSum]
    dsimp only [f]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have ha_mem := Finset.mem_Icc.mp ha
  have hk_le : k₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
  have hlhs : (((restrictedMeanders J n).filter fun M ↦ M.meanderIndex = k).filter
      fun M ↦ f M = (a, k₁)).card =
      Nat.card {M : Meander n // (M.HasPartsIn J ∧ M.meanderIndex = k ∧
        (split_at_firstCut hn M).choose.meanderIndex = k₁) ∧ firstCut hn M = a} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext M
    simp only [Finset.mem_filter, mem_restrictedMeanders_iff, Prod.ext_iff, Finset.mem_univ,
      true_and, f]; tauto
  have hP : ∀ {M₁ : Meander a} {M₂ : Meander (n - a)}, M₁.IsIndecomposable →
      ((let M := (M₁.directSum M₂).cast (Nat.add_sub_of_le ha_mem.2)
        M.HasPartsIn J ∧ M.meanderIndex = k ∧ (split_at_firstCut hn M).choose.meanderIndex = k₁) ↔
        (M₁.HasPartsIn J ∧ M₁.meanderIndex = k₁) ∧
          (M₂.HasPartsIn J ∧ M₂.meanderIndex = k - k₁)) := by
    intro M₁ M₂ hM₁; let M := (M₁.directSum M₂).cast (Nat.add_sub_of_le ha_mem.2)
    have hu := split_first_indecomposable_unique ha_mem.2 (firstCut_bounds hn M).2 hM₁
      (split_at_firstCut hn M).choose_spec.choose_spec.1
      (split_at_firstCut hn M).choose_spec.choose_spec.2.symm
    have hidx : (split_at_firstCut hn M).choose.meanderIndex = M₁.meanderIndex :=
      congr_arg (fun p : Σ m, Meander m ↦ p.2.meanderIndex) hu.2.1.symm
    simp only [M, Meander.hasPartsIn_cast_iff, Meander.hasPartsIn_directSum_iff,
      Meander.meanderIndex_cast, Meander.meanderIndex_directSum, hidx]
    exact ⟨fun ⟨⟨h1, h2⟩, hk, hk1⟩ ↦ ⟨⟨h1, hk1⟩, ⟨h2, by omega⟩⟩,
      fun ⟨⟨h1, hk1⟩, ⟨h2, hk2⟩⟩ ↦ ⟨⟨h1, h2⟩, by omega, hk1⟩⟩
  rw [hlhs, card_filter_firstCut hn ha_mem.2 _ _ _ hP, indecompCount_def, meanderCount_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  congr 1 <;> congr 1 <;> ext M <;> simp [and_assoc]

/-- Convolution recurrence for `|\mathcal{M}_n^J|` (`1 ≤ n`). -/
theorem card_restrictedMeanders_eq_sum (J : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (restrictedMeanders J n).card =
      ∑ a ∈ Finset.Icc 1 n, indecompTotalCount J a * (restrictedMeanders J (n - a)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := firstCut hn) (s := restrictedMeanders J n)
    (t := Finset.Icc 1 n) fun M _ ↦ Finset.mem_Icc.mpr (firstCut_bounds hn M)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hlhs : ((restrictedMeanders J n).filter fun M ↦ firstCut hn M = a).card =
      Nat.card {M : Meander n // M.HasPartsIn J ∧ firstCut hn M = a} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext M; simp
  rw [hlhs, card_filter_firstCut hn (Finset.mem_Icc.mp ha).2 (Meander.HasPartsIn J)
      (Meander.HasPartsIn J) (Meander.HasPartsIn J) (fun _ ↦ by simp),
    indecompTotalCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  congr 1 <;> congr 1 <;> ext M <;> simp [and_comm]

private lemma coeff_bivDeg_mul {R : Type*} [CommSemiring R] (F G : MvPowerSeries (Fin 2) R)
    (n k : ℕ) :
    MvPowerSeries.coeff (bivDeg n k) (F * G) =
      ∑ a ∈ Finset.range (n + 1), ∑ k₁ ∈ Finset.range (k + 1),
        MvPowerSeries.coeff (bivDeg a k₁) F *
          MvPowerSeries.coeff (bivDeg (n - a) (k - k₁)) G := by
  classical
  symm; rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ (bivDeg p.1 p.2, bivDeg (n - p.1) (k - p.2)))
    (fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2; rw [Finset.mem_antidiagonal, ← bivDeg_add]
      congr 1 <;> omega)
    (fun p₁ _ p₂ _ h ↦ by
      have h1 := congr_arg Prod.fst h; simp only [bivDeg_inj] at h1
      exact Prod.ext h1.1 h1.2)
    (fun ⟨d₁, d₂⟩ hd ↦ by
      rw [Finset.mem_antidiagonal] at hd
      have h0 : d₁ 0 + d₂ 0 = n := by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) hd
      have h1 : d₁ 1 + d₂ 1 = k := by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) hd
      refine ⟨(d₁ 0, d₁ 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, Prod.ext (bivDeg_surjective d₁).symm ?_⟩
      rw [show n - d₁ 0 = d₂ 0 by omega, show k - d₁ 1 = d₂ 1 by omega]
      exact (bivDeg_surjective d₂).symm)
    (fun _ _ ↦ rfl)

/-- Generating-function equation `A_J(x, y) (1 - I_J(x, y)) = 1`. -/
theorem meanderGF_mul_one_sub_indecompMeanderGF (J : Set ℕ) :
    meanderGF J * (1 - indecompMeanderGF J) = 1 := by
  have h : meanderGF J = 1 + indecompMeanderGF J * meanderGF J := by
    apply ext_bivDeg; intro n k
    rw [map_add, coeff_meanderGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [meanderCount_zero, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply]
      rw [Finset.range_one, Finset.sum_singleton,
        Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · have hne : bivDeg 0 k ≠ 0 := fun h0 ↦ by
          have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h0; simp [hk] at this
        simp [hk, MvPowerSeries.coeff_one, hne]
    · have hne : bivDeg n k ≠ 0 := fun h0 ↦ by
        have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
        simp only [bivDeg_zero_apply, Finsupp.coe_zero, Pi.zero_apply] at this; omega
      rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), zero_add,
        Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 0 < n + 1),
        Finset.sum_insert (by simp), Finset.sum_eq_zero (fun k₁ _ ↦ by simp), zero_add,
        meanderCount_succ_eq_sum J hn k]
      push_cast; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by simp
  rw [mul_sub, mul_one, mul_comm (meanderGF J), sub_eq_iff_eq_add]; exact h

/-- Commuted form `(1 - I_J(x, y)) A_J(x, y) = 1`. -/
theorem one_sub_indecompMeanderGF_mul_meanderGF (J : Set ℕ) :
    (1 - indecompMeanderGF J) * meanderGF J = 1 := by
  rw [mul_comm]; exact meanderGF_mul_one_sub_indecompMeanderGF J

/-- Proposition 2.2 (`\label{prop: ItoA}`, line 247): `A_J(x, y) = \frac{1}{1 - I_J(x, y)}`. -/
theorem meanderGF_eq_inv_one_sub_indecompMeanderGF (J : Set ℕ) :
    meanderGF J = (1 - indecompMeanderGF J)⁻¹ :=
  (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (meanderGF_mul_one_sub_indecompMeanderGF J)

/-- Univariate length generating-function equation `A_J(x) (1 - I_J(x)) = 1`. -/
theorem meanderLengthGF_mul_one_sub_indecompLengthGF (J : Set ℕ) :
    meanderLengthGF J * (1 - indecompLengthGF J) = 1 := by
  have h : meanderLengthGF J = 1 + indecompLengthGF J * meanderLengthGF J := by
    ext n
    rw [map_add, coeff_meanderLengthGF, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        PowerSeries.coeff i (indecompLengthGF J) * PowerSeries.coeff j (meanderLengthGF J))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have huniv : restrictedMeanders J 0 = Finset.univ := by ext M; simp [Meander.hasPartsIn_iff]
      simp [huniv]
    · rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add, Finset.range_eq_Ico,
        ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 0 < n + 1),
        Finset.sum_insert (by simp), coeff_indecompLengthGF, indecompTotalCount_zero,
        Nat.cast_zero, zero_mul, zero_add, card_restrictedMeanders_eq_sum J hn]
      push_cast; exact Finset.sum_congr rfl fun a _ ↦ by simp
  rw [mul_sub, mul_one, mul_comm (meanderLengthGF J), sub_eq_iff_eq_add]; exact h

/-- Commuted univariate length generating-function equation `(1 - I_J(x)) A_J(x) = 1`. -/
theorem one_sub_indecompLengthGF_mul_meanderLengthGF (J : Set ℕ) :
    (1 - indecompLengthGF J) * meanderLengthGF J = 1 := by
  rw [mul_comm]; exact meanderLengthGF_mul_one_sub_indecompLengthGF J

/-- Univariate length generating-function inverse `A_J(x) = (1 - I_J(x))⁻¹`. -/
theorem meanderLengthGF_eq_inv_one_sub_indecompLengthGF (J : Set ℕ) :
    meanderLengthGF J = (1 - indecompLengthGF J)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    (meanderLengthGF_mul_one_sub_indecompLengthGF J)

/-- Rational-denominator helper: if `I_J * Q = P`, then `A_J * (Q - P) = Q`. -/
theorem meanderGF_mul_eq_of_indecomp {J : Set ℕ} {P Q : MvPowerSeries (Fin 2) ℚ}
    (h : indecompMeanderGF J * Q = P) : meanderGF J * (Q - P) = Q := by
  calc meanderGF J * (Q - P)
      = meanderGF J * (Q - indecompMeanderGF J * Q) := by rw [h]
    _ = (meanderGF J * (1 - indecompMeanderGF J)) * Q := by ring
    _ = Q := by rw [meanderGF_mul_one_sub_indecompMeanderGF J, one_mul]

/-- Rational-expression helper: if `I_J * Q = P` with `Q.constantCoeff ≠ 0`, then
`A_J = Q * (Q - P)⁻¹`. -/
theorem meanderGF_eq_mul_inv_of_indecomp {J : Set ℕ} {P Q : MvPowerSeries (Fin 2) ℚ}
    (h : indecompMeanderGF J * Q = P) (hQ : MvPowerSeries.constantCoeff Q ≠ 0) :
    meanderGF J = Q * (Q - P)⁻¹ := by
  have hQP : MvPowerSeries.constantCoeff (Q - P) ≠ 0 := by
    rw [map_sub, ← h, map_mul, constantCoeff_indecompMeanderGF, zero_mul, sub_zero]; exact hQ
  exact (MvPowerSeries.eq_mul_inv_iff_mul_eq hQP).mpr (meanderGF_mul_eq_of_indecomp h)

/-! ### Proposition 2.3: Inflation and generating-function scaling -/

@[simp]
theorem partialSums_scaleComposition (c : ℕ) (hc : 0 < c) {n : ℕ} (lam : Composition n) :
    partialSums (scaleComposition c hc lam) = (partialSums lam).image (c * ·) := by
  ext m
  simp only [mem_partialSums_iff, Finset.mem_image]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, ⟨i, hik⟩, hkm⟩ ↦ ⟨⟨i.val,
      by rw [length_scaleComposition]; exact i.isLt⟩,
    by rw [sizeUpTo_scaleComposition, hik, hkm]⟩⟩
  rw [sizeUpTo_scaleComposition] at hi
  exact ⟨lam.sizeUpTo (i.val + 1),
    ⟨⟨i.val, by rw [← length_scaleComposition c hc lam]; exact i.isLt⟩, rfl⟩, hi⟩

/-- Inflating a meander by `c > 0` preserves indecomposability. -/
@[simp]
theorem Meander.isIndecomposable_inflate_iff {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).IsIndecomposable ↔ M.IsIndecomposable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Meander.not_isIndecomposable_zero]
  · rw [Meander.isIndecomposable_iff_inter_partialSums (Nat.mul_pos hc hn),
      Meander.isIndecomposable_iff_inter_partialSums hn, Meander.inflate_upper,
      Meander.inflate_lower, partialSums_scaleComposition c hc, partialSums_scaleComposition c hc]
    have hinj : Function.Injective (c * ·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h
    rw [← Finset.image_inter (partialSums M.upper) (partialSums M.lower) hinj,
      show ({c * n} : Finset ℕ) = ({n} : Finset ℕ).image (c * ·) by simp]
    exact (Finset.image_injective hinj).eq_iff

private def inflateCoord (c n : ℕ) : Fin n × Fin c ≃ Fin (c * n) :=
  finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm n c)).toEquiv

private lemma inflateCoord_val {c n : ℕ} (q : Fin n) (r : Fin c) :
    (inflateCoord c n (q, r) : ℕ) = c * q.val + r.val := by
  simp [inflateCoord, finProdFinEquiv]; ring

private lemma inflateCoord_le_of_lt {c n : ℕ} {q₁ q₂ : Fin n} (hq : q₁ < q₂)
    (r₁ r₂ : Fin c) : inflateCoord c n (q₁, r₁) ≤ inflateCoord c n (q₂, r₂) := by
  rw [Fin.le_def, inflateCoord_val, inflateCoord_val]
  have h1 : q₁.val + 1 ≤ q₂.val := hq
  nlinarith [r₁.isLt, r₂.isLt]

private lemma inflateCoord_le_of_eq {c n : ℕ} (q : Fin n) {r₁ r₂ : Fin c} :
    inflateCoord c n (q, r₁) ≤ inflateCoord c n (q, r₂) ↔ r₁ ≤ r₂ := by
  simp only [Fin.le_def, inflateCoord_val, Nat.add_le_add_iff_left]

private lemma fst_le_of_inflateCoord_le {c n : ℕ} {q₁ q₂ : Fin n} {r₁ r₂ : Fin c}
    (h : inflateCoord c n (q₁, r₁) ≤ inflateCoord c n (q₂, r₂)) : q₁ ≤ q₂ := by
  rw [Fin.le_def, inflateCoord_val, inflateCoord_val] at h
  rw [Fin.le_def]; by_contra hlt; push Not at hlt
  have h1 : q₂.val + 1 ≤ q₁.val := hlt
  nlinarith [r₁.isLt, r₂.isLt]

private lemma inflate_arc_coord {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q : Fin n) (r : Fin c) :
    (M.inflate c hc).upperArc (inflateCoord c n (q, r)) =
      inflateCoord c n (M.upperArc q, r.rev) ∧
    (M.inflate c hc).lowerArc (inflateCoord c n (q, r)) =
      inflateCoord c n (M.lowerArc q, r.rev) := by
  constructor <;> apply Fin.ext
  · rw [Meander.upperArc_def, coe_compArcPerm_apply, Meander.inflate_upper,
      blocks_scaleComposition, inflateCoord_val,
      listArcVal_map_mul hc M.upper.blocks (by simp [q.isLt]) r.isLt, inflateCoord_val]
    have := r.isLt; simp [Fin.val_rev, Meander.upperArc_def]; omega
  · rw [Meander.lowerArc_def, coe_compArcPerm_apply, Meander.inflate_lower,
      blocks_scaleComposition, inflateCoord_val,
      listArcVal_map_mul hc M.lower.blocks (by simp [q.isLt]) r.isLt, inflateCoord_val]
    have := r.isLt; simp [Fin.val_rev, Meander.lowerArc_def]; omega

private lemma bool_list_odd_reduce :
    ∀ (m : ℕ) (ws : List Bool), ws.length = 2 * m + 3 →
      (∃ l₁ b l₂, ws = l₁ ++ b :: b :: l₂) ∨
        ∃ b mid, mid.length = 2 * m + 1 ∧ ws = b :: mid ++ [b]
  | 0, ws, hw => by
    rcases ws with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hw
    by_cases hab : a = b
    · subst hab; exact Or.inl ⟨[], a, [c], rfl⟩
    · by_cases hbc : b = c
      · subst hbc; exact Or.inl ⟨[a], b, [], rfl⟩
      · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
        subst hac; exact Or.inr ⟨a, [b], rfl, rfl⟩
  | m + 1, ws, hw => by
    rcases ws with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hw
    · simp at hw
    · by_cases hab : a = b
      · subst hab; exact Or.inl ⟨[], a, rest, rfl⟩
      · have hrest : rest.length = 2 * m + 3 := by simp at hw; omega
        rcases bool_list_odd_reduce m rest hrest with ⟨l₁, d, l₂, rfl⟩ | ⟨c, mid, hmid, rfl⟩
        · exact Or.inl ⟨a :: b :: l₁, d, l₂, rfl⟩
        · by_cases hbc : b = c
          · subst hbc; exact Or.inl ⟨[a], b, mid ++ [b], rfl⟩
          · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
            subst hac; exact Or.inr ⟨a, b :: a :: mid, by simp [hmid]; omega, rfl⟩

private lemma no_odd_cycle_of_involutions {n : ℕ} (M : Meander n) :
    ∀ (k : ℕ) (ws : List Bool) (x : Fin n), ws.length = 2 * k + 1 →
      (∀ y, M.meanderGraph.Reachable x y → M.upperArc y ≠ y ∧ M.lowerArc y ≠ y) →
      evalWord M ws x = x → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ws x hlen hcyc heval
    cases k with
    | zero =>
      rcases ws with _ | ⟨b, _ | _⟩ <;> simp at hlen
      have hxy := hcyc x (SimpleGraph.Reachable.refl x)
      cases b <;> [exact hxy.2 heval; exact hxy.1 heval]
    | succ k =>
      rcases bool_list_odd_reduce k ws (by omega) with ⟨l₁, b, l₂, rfl⟩ | ⟨b, mid, hmid, rfl⟩
      · have heval' : evalWord M (l₁ ++ l₂) x = x := by
          simpa [evalWord_append, evalWord, stepArc_involutive] using heval
        simp only [List.length_append, List.length_cons] at hlen
        exact ih k (Nat.lt_succ_self k) (l₁ ++ l₂) x (by simp; omega) hcyc heval'
      · have heval' : evalWord M mid (stepArc M b x) = stepArc M b x := by
          change evalWord M (mid ++ [b]) (stepArc M b x) = x at heval
          rw [evalWord_append, evalWord, evalWord] at heval
          simpa [stepArc_involutive] using congr_arg (stepArc M b) heval
        exact ih k (Nat.lt_succ_self k) mid (stepArc M b x) hmid
          (fun y hy ↦ hcyc y ((stepArc_reachable M b x).trans hy)) heval'

private lemma inflate_reachable_iff {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q₁ q₂ : Fin n) (r₁ r₂ : Fin c) :
    (M.inflate c hc).meanderGraph.Reachable
        (inflateCoord c n (q₁, r₁)) (inflateCoord c n (q₂, r₂)) ↔
      ∃ ws : List Bool, evalWord M ws q₁ = q₂ ∧
        r₂ = if ws.length % 2 = 0 then r₁ else r₁.rev := by
  constructor
  · rintro ⟨w⟩
    have hwalk : ∀ {u v : Fin (c * n)}, (M.inflate c hc).meanderGraph.Walk u v →
        let p₁ := (inflateCoord c n).symm u; let p₂ := (inflateCoord c n).symm v
        ∃ ws : List Bool, evalWord M ws p₁.1 = p₂.1 ∧
          p₂.2 = if ws.length % 2 = 0 then p₁.2 else p₁.2.rev := by
      intro u v w; induction w with
      | nil => exact ⟨[], rfl, rfl⟩
      | @cons a b _ hab _ ih =>
        obtain ⟨⟨qa, ra⟩, ha⟩ := (inflateCoord c n).surjective a
        obtain ⟨⟨qb, rb⟩, hb⟩ := (inflateCoord c n).surjective b
        rw [Meander.meanderGraph_adj, ← ha, (inflate_arc_coord hc M qa ra).1,
          (inflate_arc_coord hc M qa ra).2, ← hb,
          (inflateCoord c n).apply_eq_iff_eq, (inflateCoord c n).apply_eq_iff_eq] at hab
        rcases ih with ⟨ws, hq, hr⟩
        have ha' : (inflateCoord c n).symm a = (qa, ra) := by simp [← ha]
        have hb' : (inflateCoord c n).symm b = (qb, rb) := by simp [← hb]
        rw [hb'] at hq hr; rw [ha']
        have hstep : ∃ b0 : Bool, stepArc M b0 qa = qb ∧ ra.rev = rb := by
          rcases hab.2 with h | h
          · rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨true, h1, h2⟩
          · rcases Prod.mk.inj h with ⟨h1, h2⟩; exact ⟨false, h1, h2⟩
        rcases hstep with ⟨b0, rfl, rfl⟩
        refine ⟨b0 :: ws, by simpa [evalWord] using hq, ?_⟩
        rw [hr]; rcases Nat.mod_two_eq_zero_or_one ws.length with hpar | hpar <;>
          simp [hpar, Nat.add_mod]
    simpa using hwalk w
  · rintro ⟨ws, hq, hr⟩; induction ws generalizing q₁ r₁ with
    | nil =>
      dsimp [evalWord] at hq; subst hq
      simp only [List.length_nil, Nat.zero_mod, ↓reduceIte] at hr; rw [hr]
    | cons b bs ih =>
      have hstep : (M.inflate c hc).meanderGraph.Reachable
          (inflateCoord c n (q₁, r₁)) (inflateCoord c n (stepArc M b q₁, r₁.rev)) := by
        cases b <;> [simpa [stepArc, (inflate_arc_coord hc M q₁ r₁).2] using
            (M.inflate c hc).reachable_lowerArc (inflateCoord c n (q₁, r₁));
          simpa [stepArc, (inflate_arc_coord hc M q₁ r₁).1] using
            (M.inflate c hc).reachable_upperArc (inflateCoord c n (q₁, r₁))]
      refine hstep.trans (ih (stepArc M b q₁) r₁.rev hq ?_)
      rw [hr]; rcases Nat.mod_two_eq_zero_or_one bs.length with hpar | hpar <;>
        simp [hpar, Nat.add_mod]

private lemma isCycleAtBool_inflate_coord_of_rev_ne {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q : Fin n) {r : Fin c} (hrev : r.rev ≠ r) :
    (M.inflate c hc).isCycleAtBool (inflateCoord c n (q, r)) = true := by
  rw [isCycleAtBool_eq_true_iff]; intro w hw
  obtain ⟨⟨qw, rw_⟩, rfl⟩ := (inflateCoord c n).surjective w
  obtain ⟨_, _, hr⟩ := (inflate_reachable_iff hc M q qw r rw_).mp hw
  have hrev_w : rw_.rev ≠ rw_ := by rw [hr]; split_ifs <;> [exact hrev; simpa using hrev.symm]
  rw [(inflate_arc_coord hc M qw rw_).1, (inflate_arc_coord hc M qw rw_).2]
  simp only [ne_eq, (inflateCoord c n).apply_eq_iff_eq, Prod.mk.injEq]
  exact ⟨fun h ↦ hrev_w h.2, fun h ↦ hrev_w h.2⟩

private lemma isCycleAtBool_inflate_coord_of_rev_eq {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q : Fin n) {r : Fin c} (hrev : r.rev = r) :
    (M.inflate c hc).isCycleAtBool (inflateCoord c n (q, r)) = M.isCycleAtBool q := by
  rw [Bool.eq_iff_iff, isCycleAtBool_eq_true_iff, isCycleAtBool_eq_true_iff]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨ws, hws⟩ := (reachable_iff_exists_evalWord M q y).mp hy
    have hw' := (inflate_reachable_iff hc M q y r r).mpr
      ⟨ws, hws, by split_ifs <;> [rfl; exact hrev.symm]⟩
    have ha := h _ hw'
    rw [(inflate_arc_coord hc M y r).1, (inflate_arc_coord hc M y r).2] at ha
    simpa [(inflateCoord c n).apply_eq_iff_eq, hrev] using ha
  · obtain ⟨⟨qw, rw_⟩, rfl⟩ := (inflateCoord c n).surjective w
    obtain ⟨ws, hq, hr⟩ := (inflate_reachable_iff hc M q qw r rw_).mp hw
    have ha := h qw ((reachable_iff_exists_evalWord M q qw).mpr ⟨ws, hq⟩)
    rw [(inflate_arc_coord hc M qw rw_).1, (inflate_arc_coord hc M qw rw_).2]
    simpa [(inflateCoord c n).apply_eq_iff_eq, hr, hrev] using ha

private lemma isMinInCompBool_inflate_coord_of_le_rev {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q : Fin n) {r : Fin c} (hle : r ≤ r.rev) :
    (M.inflate c hc).isMinInCompBool (inflateCoord c n (q, r)) = M.isMinInCompBool q := by
  rw [Bool.eq_iff_iff, isMinInCompBool_eq_true_iff, isMinInCompBool_eq_true_iff]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨ws, hws⟩ := (reachable_iff_exists_evalWord M q y).mp hy
    exact fst_le_of_inflateCoord_le
      (h _ ((inflate_reachable_iff hc M q y r _).mpr ⟨ws, hws, rfl⟩))
  · obtain ⟨⟨qw, rw_⟩, rfl⟩ := (inflateCoord c n).surjective w
    obtain ⟨ws, hq, hr⟩ := (inflate_reachable_iff hc M q qw r rw_).mp hw
    rcases lt_or_eq_of_le (h qw ((reachable_iff_exists_evalWord M q qw).mpr ⟨ws, hq⟩)) with
      hlt | rfl
    · exact inflateCoord_le_of_lt hlt r rw_
    · rw [inflateCoord_le_of_eq, hr]; split_ifs <;> [exact le_rfl; exact hle]

private lemma isMinInCompBool_inflate_coord_of_rev_lt {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n)
    (q : Fin n) {r : Fin c} (hlt : r.rev < r) :
    (M.inflate c hc).isMinInCompBool (inflateCoord c n (q, r)) =
      (M.isMinInCompBool q && M.isCycleAtBool q) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, isMinInCompBool_eq_true_iff, isMinInCompBool_eq_true_iff,
    isCycleAtBool_eq_true_iff]
  refine ⟨fun h ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hmin, hcyc⟩ w hw ↦ ?_⟩
  · obtain ⟨ws, hws⟩ := (reachable_iff_exists_evalWord M q y).mp hy
    exact fst_le_of_inflateCoord_le
      (h _ ((inflate_reachable_iff hc M q y r _).mpr ⟨ws, hws, rfl⟩))
  · by_contra hnot; rw [not_and_or, not_ne_iff, not_ne_iff] at hnot
    obtain ⟨ws₁, hws₁⟩ := (reachable_iff_exists_evalWord M q y).mp hy
    let b0 : Bool := if M.upperArc y = y then true else false
    have hfix : stepArc M b0 y = y := by
      by_cases hu : M.upperArc y = y <;> rcases hnot with h1 | h2 <;> simp [b0, stepArc, *]
    have heval : evalWord M (ws₁ ++ [b0] ++ ws₁.reverse) q = q := by
      rw [evalWord_append, evalWord_append, hws₁, evalWord, hfix, evalWord, ← hws₁,
        evalWord_reverse]
    have hreach := (inflate_reachable_iff hc M q q r r.rev).mpr
      ⟨ws₁ ++ [b0] ++ ws₁.reverse, heval, (ite_eq_right_iff.mpr fun hev ↦ by
        simp only [List.length_append, List.length_cons, List.length_nil,
          List.length_reverse] at hev; omega).symm⟩
    have hle := Fin.le_def.mp ((inflateCoord_le_of_eq q).mp (h _ hreach))
    have hlt' := Fin.lt_def.mp hlt; omega
  · obtain ⟨⟨qw, rw_⟩, rfl⟩ := (inflateCoord c n).surjective w
    obtain ⟨ws, hq, hr⟩ := (inflate_reachable_iff hc M q qw r rw_).mp hw
    rcases lt_or_eq_of_le (hmin qw ((reachable_iff_exists_evalWord M q qw).mpr ⟨ws, hq⟩)) with
      hqlt | rfl
    · exact inflateCoord_le_of_lt hqlt r rw_
    · have heven : ws.length % 2 = 0 := by
        by_contra hodd
        exact no_odd_cycle_of_involutions M (ws.length / 2) ws q (by omega) hcyc hq
      rw [inflateCoord_le_of_eq, hr, ite_eq_left_iff.mpr fun h ↦ absurd heven h]

private lemma countP_inflateCoord_eq_sum {c n : ℕ} (p : Fin (c * n) → Bool) :
    (List.finRange (c * n)).countP p =
      ∑ r : Fin c,
        (Finset.univ.filter fun q : Fin n ↦ p (inflateCoord c n (q, r)) = true).card := by
  classical
  simp only [countP_finRange_eq_card, Finset.card_filter]
  rw [← (inflateCoord c n).sum_comp fun u ↦ if p u = true then 1 else 0,
    Fintype.sum_prod_type, Finset.sum_comm]

private lemma card_fin_lt_half (c : ℕ) :
    (Finset.univ.filter fun r : Fin c ↦ r.val < c / 2).card = c / 2 := by
  conv_rhs => rw [← Finset.card_range (c / 2)]
  refine Finset.card_bij (fun (r : Fin c) _ ↦ r.val)
    (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk; exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩

private lemma card_fin_rev_eq (c : ℕ) :
    (Finset.univ.filter fun r : Fin c ↦ r.rev = r).card = c % 2 := by
  have hiff : ∀ r : Fin c, r.rev = r ↔ 2 * r.val + 1 = c := fun r ↦ by
    have := r.isLt; rw [Fin.ext_iff, Fin.val_rev]; omega
  rcases Nat.mod_two_eq_zero_or_one c with hc0 | hc1
  · rw [hc0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr; rw [hiff] at hr; omega
  · rw [hc1, Finset.card_eq_one]; refine ⟨⟨c / 2, by omega⟩, ?_⟩
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
    exact ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by subst h; dsimp; omega⟩

/-- Cycle count under `c`-inflation (`lines 258–260`):
`c(M^{(c)}) = c \cdot c(M) + \lfloor c / 2 \rfloor \cdot p(M)`. -/
theorem Meander.cycleCount_inflate {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).cycleCount = c * M.cycleCount + (c / 2) * M.pathCount := by
  classical
  have hmin_tot : (Finset.univ.filter fun q : Fin n ↦ M.isMinInCompBool q = true).card =
      M.compCycleCount + M.compPathCount := by
    let S := Finset.univ.filter fun q : Fin n ↦ M.isMinInCompBool q = true
    have hp := Finset.card_filter_add_card_filter_not (s := S) (fun q ↦ M.isCycleAtBool q = true)
    have h1 : S.filter (fun q ↦ M.isCycleAtBool q = true) = Finset.univ.filter
        (fun q : Fin n ↦ (M.isMinInCompBool q && M.isCycleAtBool q) = true) := by
      ext q; simp [S]
    have h2 : S.filter (fun q ↦ ¬ M.isCycleAtBool q = true) = Finset.univ.filter
        (fun q : Fin n ↦ (M.isMinInCompBool q && !(M.isCycleAtBool q)) = true) := by
      ext q; simp [S]
    rw [h1, h2] at hp
    rw [Meander.compCycleCount_def, Meander.compPathCount_def, countP_finRange_eq_card,
      countP_finRange_eq_card, ← hp]
  have hsum_q : ∀ r : Fin c,
      (Finset.univ.filter fun q : Fin n ↦
        ((M.inflate c hc).isMinInCompBool (inflateCoord c n (q, r)) &&
          (M.inflate c hc).isCycleAtBool (inflateCoord c n (q, r))) = true).card =
        if r.val < c / 2 then M.compCycleCount + M.compPathCount else M.compCycleCount := by
    intro r; split_ifs with hr
    · have hle : r ≤ r.rev := by
        rw [Fin.le_def, Fin.val_rev]; have := r.isLt; omega
      have hne : r.rev ≠ r := by
        intro h; have := congr_arg Fin.val h; rw [Fin.val_rev] at this; have := r.isLt; omega
      simp_rw [isMinInCompBool_inflate_coord_of_le_rev hc M _ hle,
        isCycleAtBool_inflate_coord_of_rev_ne hc M _ hne, Bool.and_true]
      exact hmin_tot
    · by_cases hrev : r.rev = r
      · have hle : r ≤ r.rev := by rw [hrev]
        simp_rw [isMinInCompBool_inflate_coord_of_le_rev hc M _ hle,
          isCycleAtBool_inflate_coord_of_rev_eq hc M _ hrev]
        rw [Meander.compCycleCount_def, countP_finRange_eq_card]
      · have hlt : r.rev < r := by
          have := r.isLt
          have hne : r.rev.val ≠ r.val := fun h ↦ hrev (Fin.ext h)
          rw [Fin.lt_def, Fin.val_rev]; rw [Fin.val_rev] at hne; omega
        simp_rw [isMinInCompBool_inflate_coord_of_rev_lt hc M _ hlt,
          isCycleAtBool_inflate_coord_of_rev_ne hc M _ hrev, Bool.and_true]
        rw [Meander.compCycleCount_def, countP_finRange_eq_card]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin c)))
    (fun r : Fin c ↦ r.val < c / 2)
  rw [Finset.card_univ, Fintype.card_fin, card_fin_lt_half] at hpart
  have hge : (Finset.univ.filter fun r : Fin c ↦ ¬ r.val < c / 2).card = c - c / 2 := by omega
  have hcc : c / 2 + (c - c / 2) = c := Nat.add_sub_of_le (Nat.div_le_self c 2)
  rw [Meander.cycleCount_eq_compCycleCount, Meander.compCycleCount_def, countP_inflateCoord_eq_sum]
  simp_rw [hsum_q, Finset.sum_ite, Finset.sum_const, smul_eq_mul, card_fin_lt_half, hge]
  calc (c / 2) * (M.compCycleCount + M.compPathCount) + (c - c / 2) * M.compCycleCount
      = (c / 2 + (c - c / 2)) * M.compCycleCount + (c / 2) * M.compPathCount := by ring
    _ = c * M.cycleCount + (c / 2) * M.pathCount := by
        rw [hcc, ← M.cycleCount_eq_compCycleCount, ← M.pathCount_eq_compPathCount]

/-- Path count under `c`-inflation (`lines 258–260`):
`p(M^{(c)}) = (c \bmod 2) \cdot p(M)`. -/
theorem Meander.pathCount_inflate {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).pathCount = (c % 2) * M.pathCount := by
  classical
  have hsum_q : ∀ r : Fin c,
      (Finset.univ.filter fun q : Fin n ↦
        ((M.inflate c hc).isMinInCompBool (inflateCoord c n (q, r)) &&
          !((M.inflate c hc).isCycleAtBool (inflateCoord c n (q, r)))) = true).card =
        if r.rev = r then M.pathCount else 0 := by
    intro r; split_ifs with hrev
    · have hle : r ≤ r.rev := by rw [hrev]
      simp_rw [isMinInCompBool_inflate_coord_of_le_rev hc M _ hle,
        isCycleAtBool_inflate_coord_of_rev_eq hc M _ hrev]
      rw [M.pathCount_eq_compPathCount, Meander.compPathCount_def, countP_finRange_eq_card]
    · simp_rw [isCycleAtBool_inflate_coord_of_rev_ne hc M _ hrev, Bool.not_true, Bool.and_false]
      simp
  rw [Meander.pathCount_eq_compPathCount, Meander.compPathCount_def, countP_inflateCoord_eq_sum]
  simp_rw [hsum_q, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    card_fin_rev_eq]

/-- Proposition 2.3 (`\label{prop: scaleIndex}`, line 255):
`\mathrm{ind}(\frac{c\lambda}{c\mu}) = c \cdot \mathrm{ind}(\frac{\lambda}{\mu})`. -/
@[simp]
theorem Meander.meanderIndex_inflate {c : ℕ} (hc : 0 < c) {n : ℕ} (M : Meander n) :
    (M.inflate c hc).meanderIndex = c * M.meanderIndex := by
  rw [Meander.meanderIndex_def, Meander.meanderIndex_def,
    Meander.cycleCount_inflate hc M, Meander.pathCount_inflate hc M]
  have hdiv : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
  calc 2 * (c * M.cycleCount + (c / 2) * M.pathCount) + (c % 2) * M.pathCount
      = c * (2 * M.cycleCount) + (2 * (c / 2) + c % 2) * M.pathCount := by ring
    _ = c * (2 * M.cycleCount + M.pathCount) := by rw [hdiv]; ring

/-! ### Figure 2 verification (`\label{fig:inflation}`, line 343) -/

/-- Upper composition `5 | 2 | 1` of `8` in Figure 2. -/
@[expose] def figInflationUpper : Composition 8 := compOfList [5, 2, 1] (by decide)

/-- Lower composition `2 | 4 | 1 | 1` of `8` in Figure 2. -/
@[expose] def figInflationLower : Composition 8 := compOfList [2, 4, 1, 1] (by decide)

/-- The meander `\frac{5|2|1}{2|4|1|1}` of length `8` in Figure 2. -/
@[expose] def figInflationMeander : Meander 8 := ⟨figInflationUpper, figInflationLower⟩

/-- Concrete verification of Figure 2 (`line 343`): `\frac{5|2|1}{2|4|1|1}` and its
`2`- and `3`-inflations have indices `4`, `8`, and `12`. -/
theorem fig_inflation_verification :
    figInflationMeander.meanderIndex = 4 ∧
      (figInflationMeander.inflate 2 (by decide)).meanderIndex = 8 ∧
      (figInflationMeander.inflate 3 (by decide)).meanderIndex = 12 := by
  have hbase : figInflationMeander.meanderIndex = 4 := by
    rw [figInflationMeander.meanderIndex_eq_compIndex]; decide
  exact ⟨hbase, by rw [Meander.meanderIndex_inflate, hbase],
    by rw [Meander.meanderIndex_inflate, hbase]⟩

/-! ### Generating-function scaling under part-set scaling `cJ` -/

private lemma scaleComposition_inj {c : ℕ} (hc : 0 < c) {n : ℕ} :
    Function.Injective (scaleComposition c hc (n := n)) := by
  intro lam₁ lam₂ h; ext1
  have hb := congr_arg Composition.blocks h
  rw [blocks_scaleComposition, blocks_scaleComposition] at hb
  exact List.map_injective_iff.mpr (fun _ _ hxy ↦ Nat.eq_of_mul_eq_mul_left hc hxy) hb

private lemma scaleComposition_surj_of_hasPartsIn {c : ℕ} (hc : 0 < c) {J : Set ℕ} {m : ℕ}
    {lam : Composition m} (hlam : HasPartsIn (scalePartSet c J) lam) :
    ∃ (n : ℕ) (hcn : c * n = m) (lam₀ : Composition n),
      HasPartsIn J lam₀ ∧ (scaleComposition c hc lam₀).cast hcn = lam := by
  let L₀ : List ℕ := lam.blocks.map (· / c)
  have hdvd : ∀ b ∈ lam.blocks, ∃ j ∈ J, c * j = b :=
    fun b hb ↦ mem_scalePartSet_iff.mp (hasPartsIn_iff.mp hlam b hb)
  have hL₀ : ∀ j ∈ L₀, j ∈ J ∧ 0 < j := fun j hj ↦ by
    rcases List.mem_map.mp hj with ⟨b, hb, rfl⟩
    rcases hdvd b hb with ⟨j₀, hj₀, rfl⟩
    have hb_pos := lam.blocks_pos hb
    rw [Nat.mul_div_cancel_left _ hc]; exact ⟨hj₀, by nlinarith⟩
  have hmap : L₀.map (c * ·) = lam.blocks := by
    rw [List.map_map]
    refine (List.map_congr_left fun b hb ↦ ?_).trans (List.map_id _)
    rcases hdvd b hb with ⟨j₀, _, rfl⟩; simp [Nat.mul_div_cancel_left _ hc]
  have hsum : c * L₀.sum = m := by
    have hmul : ∀ L : List ℕ, (L.map (c * ·)).sum = c * L.sum :=
      fun L ↦ by induction L with | nil => simp | cons x xs ih => simp [ih, Nat.mul_add]
    rw [← hmul L₀, hmap, lam.blocks_sum]
  exact ⟨L₀.sum, hsum, ⟨L₀, fun hx ↦ (hL₀ _ hx).2, rfl⟩,
    hasPartsIn_iff.mpr fun x hx ↦ (hL₀ x hx).1, Composition.ext (by simp [hmap])⟩

private lemma meander_inflate_surj_of_hasPartsIn {c : ℕ} (hc : 0 < c) {J : Set ℕ} {m : ℕ}
    {M : Meander m} (hM : M.HasPartsIn (scalePartSet c J)) :
    ∃ (n : ℕ) (hcn : c * n = m) (M₀ : Meander n),
      M₀.HasPartsIn J ∧ (M₀.inflate c hc).cast hcn = M := by
  rw [Meander.hasPartsIn_iff] at hM
  rcases scaleComposition_surj_of_hasPartsIn hc hM.1 with ⟨n₁, h1, u₀, hu₀, hu_eq⟩
  rcases scaleComposition_surj_of_hasPartsIn hc hM.2 with ⟨n₂, h2, l₀, hl₀, hl_eq⟩
  obtain rfl : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hc (h1.trans h2.symm)
  exact ⟨n₁, h1, ⟨u₀, l₀⟩, Meander.hasPartsIn_iff.mpr ⟨hu₀, hl₀⟩,
    Meander.ext (by simpa using hu_eq) (by simpa using hl_eq)⟩

private lemma meander_inflate_surj_mul {c : ℕ} (hc : 0 < c) {J : Set ℕ} {n : ℕ}
    {M : Meander (c * n)} (hM : M.HasPartsIn (scalePartSet c J)) :
    ∃ M₀ : Meander n, M₀.HasPartsIn J ∧ M₀.inflate c hc = M := by
  rcases meander_inflate_surj_of_hasPartsIn hc hM with ⟨n₀, hn₀, M₀, hM₀, hM₀_eq⟩
  obtain rfl : n₀ = n := Nat.eq_of_mul_eq_mul_left hc hn₀
  exact ⟨M₀, hM₀, by simpa using hM₀_eq⟩

private lemma meander_inflate_inj {c : ℕ} (hc : 0 < c) {n : ℕ} :
    Function.Injective (Meander.inflate c hc (n := n)) := fun M₁ M₂ h ↦
  Meander.ext (scaleComposition_inj hc (by simpa using congr_arg Meander.upper h))
    (scaleComposition_inj hc (by simpa using congr_arg Meander.lower h))

private lemma card_restricted_filter_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ) {n : ℕ}
    (P : Meander (c * n) → Prop) (Q : Meander n → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ M : Meander n, M.HasPartsIn J → (P (M.inflate c hc) ↔ Q M)) :
    ((restrictedMeanders (scalePartSet c J) (c * n)).filter P).card =
      ((restrictedMeanders J n).filter Q).card := by
  classical
  rw [show (restrictedMeanders (scalePartSet c J) (c * n)).filter P =
      Finset.univ.filter fun M ↦ M.HasPartsIn (scalePartSet c J) ∧ P M from by ext; simp,
    show (restrictedMeanders J n).filter Q =
      Finset.univ.filter fun M ↦ M.HasPartsIn J ∧ Q M from by ext; simp,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun M := let h := meander_inflate_surj_mul hc M.2.1; ⟨h.choose, h.choose_spec.1,
        (hPQ h.choose h.choose_spec.1).mp (by rw [h.choose_spec.2]; exact M.2.2)⟩
      invFun M := ⟨M.1.inflate c hc,
        (Meander.hasPartsIn_inflate_iff hc).mpr M.2.1, (hPQ M.1 M.2.1).mpr M.2.2⟩
      left_inv M := Subtype.ext (meander_inflate_surj_mul hc M.2.1).choose_spec.2
      right_inv M := Subtype.ext (meander_inflate_inj hc (meander_inflate_surj_mul hc
        ((Meander.hasPartsIn_inflate_iff hc).mpr M.2.1)).choose_spec.2) }

private lemma card_filter_dvd_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ)
    (P : ∀ {m}, Meander m → Prop) [∀ m, DecidablePred (@P m)]
    (hinf : ∀ {n} (M : Meander n), M.HasPartsIn J → (P (M.inflate c hc) ↔ P M)) (m : ℕ) :
    ((restrictedMeanders (scalePartSet c J) m).filter P).card =
      if c ∣ m then ((restrictedMeanders J (m / c)).filter P).card else 0 := by
  classical
  split_ifs with hdvd
  · rcases hdvd with ⟨n, rfl⟩
    rw [Nat.mul_div_cancel_left n hc]
    exact card_restricted_filter_scalePartSet hc J _ _ fun M hM ↦ hinf M hM
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M hM _
    rcases meander_inflate_surj_of_hasPartsIn hc (mem_restrictedMeanders_iff.mp hM) with
      ⟨n, hn, _⟩
    exact hdvd ⟨n, hn.symm⟩

private lemma card_filter_index_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ)
    (P : ∀ {m}, Meander m → Prop) [∀ m, DecidablePred (@P m)]
    (hinf : ∀ {n} (M : Meander n), M.HasPartsIn J → (P (M.inflate c hc) ↔ P M)) (m k : ℕ) :
    ((restrictedMeanders (scalePartSet c J) m).filter fun M ↦ P M ∧ M.meanderIndex = k).card =
      if c ∣ m ∧ c ∣ k then
        ((restrictedMeanders J (m / c)).filter fun M ↦ P M ∧ M.meanderIndex = k / c).card
      else 0 := by
  classical
  split_ifs with hdvd
  · rcases hdvd with ⟨⟨n, rfl⟩, ⟨k₀, rfl⟩⟩
    rw [Nat.mul_div_cancel_left n hc, Nat.mul_div_cancel_left k₀ hc]
    exact card_restricted_filter_scalePartSet hc J _ _ fun M hM ↦ by
      rw [hinf M hM, Meander.meanderIndex_inflate]
      exact ⟨fun ⟨hp, hk⟩ ↦ ⟨hp, Nat.eq_of_mul_eq_mul_left hc hk⟩,
        fun ⟨hp, hk⟩ ↦ ⟨hp, congr_arg (c * ·) hk⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M hM ⟨_, hidx⟩
    rcases meander_inflate_surj_of_hasPartsIn hc (mem_restrictedMeanders_iff.mp hM) with
      ⟨n, hn, M₀, _, rfl⟩
    simp only [Meander.meanderIndex_cast, Meander.meanderIndex_inflate] at hidx
    exact hdvd ⟨⟨n, hn.symm⟩, ⟨M₀.meanderIndex, hidx.symm⟩⟩

private lemma coeff_bivDeg_subst_X_pow {c : ℕ} (hc : 0 < c) (F : MvPowerSeries (Fin 2) ℚ)
    (m k : ℕ) :
    MvPowerSeries.coeff (bivDeg m k)
        (MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
          F) =
      if c ∣ m ∧ c ∣ k then MvPowerSeries.coeff (bivDeg (m / c) (k / c)) F else 0 := by
  have ha : MvPowerSeries.HasSubst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) :=
    MvPowerSeries.HasSubst.X_pow hc.ne'
  rw [MvPowerSeries.coeff_subst ha F (bivDeg m k)]
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      d.prod (fun s n ↦ ((MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) ^ n) =
        MvPowerSeries.monomial (bivDeg (c * d 0) (c * d 1)) (1 : ℚ) := fun d ↦ by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two, ← pow_mul, ← pow_mul, ← gfX_pow_mul_gfY_pow_eq_monomial]
  split_ifs with hdvd
  · rcases hdvd with ⟨⟨n, rfl⟩, ⟨k₀, rfl⟩⟩
    rw [Nat.mul_div_cancel_left n hc, Nat.mul_div_cancel_left k₀ hc,
      finsum_eq_single _ (bivDeg n k₀)]
    · rw [hprod, bivDeg_zero_apply, bivDeg_one_apply, MvPowerSeries.coeff_monomial_same,
        smul_eq_mul, mul_one]
    · intro d hd; rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr]
      · simp
      · intro h; exfalso; apply hd
        rw [bivDeg_inj] at h; rw [bivDeg_surjective d, bivDeg_inj]
        exact ⟨Nat.eq_of_mul_eq_mul_left hc h.1.symm, Nat.eq_of_mul_eq_mul_left hc h.2.symm⟩
  · rw [finsum_eq_zero_of_forall_eq_zero]; intro d
    rw [hprod, MvPowerSeries.coeff_monomial, ite_eq_right_iff.mpr]
    · simp
    · intro h; exfalso; rw [bivDeg_inj] at h; exact hdvd ⟨⟨d 0, h.1⟩, ⟨d 1, h.2⟩⟩

/-- Scaling formula for bivariate meander generating functions (`lines 253–260`):
`A_{cJ}(x, y) = A_J(x^c, y^c)`. -/
theorem meanderGF_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ) :
    meanderGF (scalePartSet c J) =
      MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
        (meanderGF J) := by
  classical
  apply ext_bivDeg; intro m k
  rw [coeff_meanderGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_subst_X_pow hc,
    meanderCount_def]
  have h1 := card_filter_index_scalePartSet hc J (fun _ ↦ True) (fun _ _ ↦ Iff.rfl) m k
  simp only [true_and] at h1
  rw [h1]; split_ifs <;> simp [meanderCount_def]

/-- Scaling formula for bivariate indecomposable meander generating functions:
`I_{cJ}(x, y) = I_J(x^c, y^c)`. -/
theorem indecompMeanderGF_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ) :
    indecompMeanderGF (scalePartSet c J) =
      MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
        (indecompMeanderGF J) := by
  classical
  apply ext_bivDeg; intro m k
  rw [coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_subst_X_pow hc,
    indecompCount_def,
    show (restrictedIndecompMeanders (scalePartSet c J) m).filter (fun M ↦ M.meanderIndex = k) =
      (restrictedMeanders (scalePartSet c J) m).filter
        (fun M ↦ M.IsIndecomposable ∧ M.meanderIndex = k) from by ext M; simp; tauto,
    card_filter_index_scalePartSet hc J Meander.IsIndecomposable
      (fun M _ ↦ Meander.isIndecomposable_inflate_iff hc M) m k]
  split_ifs
  · rw [coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply, indecompCount_def]
    congr 2; ext M; simp; tauto
  · simp

/-- Scaling formula for univariate indecomposable length generating functions:
`I_{cJ}(x) = I_J(x^c)`. -/
theorem indecompLengthGF_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ) :
    indecompLengthGF (scalePartSet c J) =
      PowerSeries.subst (PowerSeries.X ^ c) (indecompLengthGF J) := by
  classical
  ext m
  rw [coeff_indecompLengthGF, PowerSeries.coeff_subst_X_pow hc.ne', indecompTotalCount_def,
    show restrictedIndecompMeanders (scalePartSet c J) m =
      (restrictedMeanders (scalePartSet c J) m).filter Meander.IsIndecomposable from
      by ext M; simp; tauto,
    card_filter_dvd_scalePartSet hc J Meander.IsIndecomposable
      (fun M _ ↦ Meander.isIndecomposable_inflate_iff hc M) m]
  split_ifs
  · rw [coeff_indecompLengthGF, indecompTotalCount_def]
    congr 2; ext M; simp; tauto
  · simp

/-- Scaling formula for univariate meander length generating functions:
`A_{cJ}(x) = A_J(x^c)`. -/
theorem meanderLengthGF_scalePartSet {c : ℕ} (hc : 0 < c) (J : Set ℕ) :
    meanderLengthGF (scalePartSet c J) =
      PowerSeries.subst (PowerSeries.X ^ c) (meanderLengthGF J) := by
  classical
  ext m
  rw [coeff_meanderLengthGF, PowerSeries.coeff_subst_X_pow hc.ne']
  have h1 := card_filter_dvd_scalePartSet hc J (fun _ ↦ True) (fun _ _ ↦ Iff.rfl) m
  simp only [Finset.filter_true] at h1
  rw [h1]; split_ifs <;> simp

/-- Helper for scaling bivariate rational generating functions: if `F * Q = P` with
`Q.constantCoeff ≠ 0`, then `F(x^c, y^c) = P(x^c, y^c) * Q(x^c, y^c)⁻¹`. -/
theorem substPow_inv_eq {c : ℕ} (hc : 0 < c) {F P Q : MvPowerSeries (Fin 2) ℚ}
    (h : F * Q = P) (hQ : MvPowerSeries.constantCoeff Q ≠ 0) :
    MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) F =
      MvPowerSeries.subst (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) P *
        (MvPowerSeries.subst
          (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) Q)⁻¹ := by
  let a : Fin 2 → MvPowerSeries (Fin 2) ℚ := fun s ↦ (MvPowerSeries.X s) ^ c
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.HasSubst.X_pow hc.ne'
  have hQ' : MvPowerSeries.constantCoeff (MvPowerSeries.subst a Q) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← bivDeg_zero_zero,
      coeff_bivDeg_subst_X_pow hc,
      ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨dvd_zero c, dvd_zero c⟩ hn),
      Nat.zero_div, bivDeg_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hQ
  exact (MvPowerSeries.eq_mul_inv_iff_mul_eq hQ').mpr (by rw [← MvPowerSeries.subst_mul ha, h])

/-- Helper for scaling univariate rational generating functions: if `F * Q = P` with
`Q.constantCoeff ≠ 0`, then `F(x^c) = P(x^c) * Q(x^c)⁻¹`. -/
theorem substPow₁_inv_eq {c : ℕ} (hc : 0 < c) {F P Q : PowerSeries ℚ}
    (h : F * Q = P) (hQ : PowerSeries.constantCoeff Q ≠ 0) :
    PowerSeries.subst (PowerSeries.X ^ c : PowerSeries ℚ) F =
      PowerSeries.subst (PowerSeries.X ^ c : PowerSeries ℚ) P *
        (PowerSeries.subst (PowerSeries.X ^ c : PowerSeries ℚ) Q)⁻¹ := by
  have ha : PowerSeries.HasSubst (PowerSeries.X ^ c : PowerSeries ℚ) :=
    PowerSeries.HasSubst.X_pow hc.ne'
  have hQ' : PowerSeries.constantCoeff
      (PowerSeries.subst (PowerSeries.X ^ c : PowerSeries ℚ) Q) ≠ 0 := by
    simpa [PowerSeries.constantCoeff_subst_X_pow hc.ne'] using hQ
  exact (PowerSeries.eq_mul_inv_iff_mul_eq hQ').mpr (by rw [← PowerSeries.subst_mul ha, h])

end Papers.arxiv_2512_05890
end
