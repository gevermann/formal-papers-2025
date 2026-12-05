module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.FastModelCounting
public import Papers.arxiv_2502_00434.SubsetTransforms

/-!
# Fast Model Counting for Clauses and Modulo Constraints

Formalization of the DFT + fast subset union-product join-node acceleration for mixed clause and
modulo constraint systems from Section 5.2 of Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 1295–1350):

1. **Clauses and modulo constraints via DFT + fast union product (`theorem:modulo`, Equation
   `join_node`, and XOR corollary)**: mixed clause/modulo STS family `clauseModSTS`, Equation
   `join_node` (`dpCount_join_eq_invDftMulti_unionProduct`), accelerated join evaluator
   `moduloJoinEval` using `fftMulti`, `fastUnionProduct`, and `invFftMulti`, DP algorithm
   `moduloDPTable`, elementary operation counters `moduloNodeOps` and `moduloTotalOps`,
   `modulo_model_counting` (`O(w^{k+1} (k+1) log w · |J|)`), and the clauses-plus-XOR specialization
   `clause_xor_model_counting` (`O(2^{k+1} (k+1) · |J|)`).
2. **Concrete nontrivial witnesses**: end-to-end DP model counting on `xorOrMixedSystem`
   (`(x₀ ⊕ x₁ = 1) ∧ (x₁ ∨ x₂)`) verifying `computeDPTable`, `oneSidedDPTable`, and
   `moduloDPTable` against `xorOrMixedSystem.modelCount = 3`.

## Source correspondence

- `\label{join_node}` and `\label{theorem:modulo}`: `dpCount_join_eq_invDftMulti_unionProduct`,
  `moduloJoinEval`, `moduloDPTable`, `moduloNodeOps`, `moduloTotalOps`, `modulo_model_counting`.
- Section 5.2 Corollary (clauses and XOR constraints, line 1346): `clause_xor_model_counting`.

## Formalization notes

- Throughout Section 5 (`arXiv:2502.00434`, lines 1113–1349), treewidth `k` allows bag size
  `|b(t)| ≤ k + 1` in the standard convention (`SimpleGraph.IsTreeDecompositionOfWidthLe`);
  explicit complexity bounds are stated in terms of `k + 1` (matching `O(w^k k log w)` and
  `O(2^k k)` for fixed `w ≥ 2`).
- In `\label{join_node}` (`arXiv:2502.00434`, lines 1331–1340), the finite-subset union product
  uses the corrected Möbius transform from `SubsetTransforms.lean` (`(-1)^|X \ Y|`).
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Clauses and Modulo Constraints (`theorem:modulo`, Equation `join_node`, XOR Corollary) -/

section ClauseModuloModelCounting

section ClauseModSTS

/-- State carrier of a mixed clause-or-modulo constraint system over `C ⊕ M`:
`Fin 2` for clause constraints `.inl i` and `ZMod (moduli j)` for modulo constraints `.inr j`. -/
@[expose] def ClauseModState {C M : Type*} (moduli : M → ℕ) : C ⊕ M → Type
  | .inl _ => Fin 2
  | .inr j => ZMod (moduli j)

instance instFintypeClauseModState {C M : Type*} {moduli : M → ℕ} [∀ j, NeZero (moduli j)]
    (c : C ⊕ M) : Fintype (ClauseModState moduli c) := by
  cases c with
  | inl _ => exact inferInstanceAs (Fintype (Fin 2))
  | inr j => exact inferInstanceAs (Fintype (ZMod (moduli j)))

/-- Mixed CSTS family assigning `orCSTS` to each clause `.inl i` and `modCSTS (moduli j) (T j)`
to each modulo constraint `.inr j`. -/
@[expose] def clauseModSTS {C M : Type*} (moduli : M → ℕ)
    (T : ∀ j : M, Set (ZMod (moduli j))) : ∀ c : C ⊕ M, STS (ClauseModState moduli c)
  | .inl _ => orCSTS
  | .inr j => modCSTS (moduli j) (T j)

lemma clauseModSTS_isCommutative {C M : Type*} (moduli : M → ℕ)
    (T : ∀ j : M, Set (ZMod (moduli j))) (c : C ⊕ M) :
    (clauseModSTS moduli T c).IsCommutative := by
  cases c with
  | inl _ => exact orCSTS_isCommutative
  | inr j => exact modCSTS_isCommutative (moduli j) (T j)

lemma orCSTS_mem_reachable (s : Fin 2) : s ∈ orCSTS.Reachable := by
  fin_cases s
  · exact ⟨[], by rw [orCSTS_delta]; rfl⟩
  · exact ⟨[true], by rw [orCSTS_delta]; rfl⟩

lemma orCSTS_addState_val (x y : {s : Fin 2 // s ∈ orCSTS.Reachable}) :
    (orCSTS.addState orCSTS_isCommutative x y).1 = if x.1 = 1 ∨ y.1 = 1 then 1 else 0 := by
  obtain ⟨l₁, hl₁⟩ := x.2
  obtain ⟨l₂, hl₂⟩ := y.2
  have hx : x = ⟨orCSTS.delta l₁, orCSTS.delta_mem_reachable l₁⟩ := Subtype.ext hl₁.symm
  have hy : y = ⟨orCSTS.delta l₂, orCSTS.delta_mem_reachable l₂⟩ := Subtype.ext hl₂.symm
  have hadd : (orCSTS.addState orCSTS_isCommutative x y).1 = orCSTS.delta (l₁ ++ l₂) := by
    rw [hx, hy, STS.addState_delta]
  simp only [hadd, ← hl₁, ← hl₂, orCSTS_delta, List.count_append]
  by_cases h1 : l₁.count true = 0 <;> by_cases h2 : l₂.count true = 0 <;> simp [h1, h2]

/-- Extract the clause subset `bagClauses X t ⊆ C` from `bagCons X t`. -/
noncomputable def bagClauses {V C M J : Type*} [Fintype C] [Fintype M]
    (X : J → Set (V ⊕ (C ⊕ M))) (t : J) : Finset C := by
  classical exact Finset.univ.filter fun i ↦ Sum.inl i ∈ bagCons X t

/-- Extract the modulo-constraint subset `bagMods X t ⊆ M` from `bagCons X t`. -/
noncomputable def bagMods {V C M J : Type*} [Fintype C] [Fintype M]
    (X : J → Set (V ⊕ (C ⊕ M))) (t : J) : Finset M := by
  classical exact Finset.univ.filter fun j ↦ Sum.inr j ∈ bagCons X t

@[simp]
lemma mem_bagClauses_iff {V C M J : Type*} [Fintype C] [Fintype M]
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J} {i : C} :
    i ∈ bagClauses X t ↔ Sum.inl i ∈ bagCons X t := by
  classical simp [bagClauses]

@[simp]
lemma mem_bagMods_iff {V C M J : Type*} [Fintype C] [Fintype M]
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J} {j : M} :
    j ∈ bagMods X t ↔ Sum.inr j ∈ bagCons X t := by
  classical simp [bagMods]

lemma card_bagClauses_add_bagMods {V C M J : Type*} [Fintype C] [Fintype M]
    (X : J → Set (V ⊕ (C ⊕ M))) (t : J) :
    (bagClauses X t).card + (bagMods X t).card = (bagCons X t).card := by
  classical
  let sC : Finset (C ⊕ M) := (bagClauses X t).image (Sum.inl : C → C ⊕ M)
  let sM : Finset (C ⊕ M) := (bagMods X t).image (Sum.inr : M → C ⊕ M)
  have hdisj : Disjoint sC sM := Finset.disjoint_left.mpr fun _ hx hy ↦ by
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨_, _, heq⟩; cases heq
  have hunion : sC ∪ sM = bagCons X t := by
    ext x; cases x with
    | inl i => simp [sC, sM]
    | inr j => simp [sC, sM]
  have hcC : sC.card = (bagClauses X t).card := Finset.card_image_of_injective _ Sum.inl_injective
  have hcM : sM.card = (bagMods X t).card := Finset.card_image_of_injective _ Sum.inr_injective
  rw [← hcC, ← hcM, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Equivalence between `StateTuple (clauseModSTS moduli T) (bagCons X t)` and pairs `(S_cl, z)`
consisting of a satisfied-clause subset `S_cl ⊆ Fin |b_C(t)|` and a modulo-residue tuple
`z : ∀ k : Fin |b_D(t)|, ZMod (moduli (eM k))`. -/
noncomputable def clauseModTupleEquiv {V C M J : Type*} [Fintype C] [Fintype M]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J}
    (eC : Fin (bagClauses X t).card ≃ bagClauses X t)
    (eM : Fin (bagMods X t).card ≃ bagMods X t) :
    StateTuple (clauseModSTS moduli T) (bagCons X t) ≃
      (Finset (Fin (bagClauses X t).card) ×
        (∀ k : Fin (bagMods X t).card, ZMod (moduli (eM k).1))) where
  toFun s := by
    classical
    exact (Finset.univ.filter fun i ↦
        (s ⟨.inl (eC i).1, mem_bagClauses_iff.mp (eC i).2⟩).1 = (1 : Fin 2),
      fun k ↦ (s ⟨.inr (eM k).1, mem_bagMods_iff.mp (eM k).2⟩).1)
  invFun p c := by
    classical
    rcases c with ⟨i | j, h⟩
    · let idx := eC.symm ⟨i, mem_bagClauses_iff.mpr h⟩
      exact (⟨if idx ∈ p.1 then (1 : Fin 2) else (0 : Fin 2), orCSTS_mem_reachable _⟩ :
        {s : Fin 2 // s ∈ orCSTS.Reachable})
    · let idx := eM.symm ⟨j, mem_bagMods_iff.mpr h⟩
      have heq : (eM idx).1 = j := congrArg Subtype.val (eM.apply_symm_apply _)
      exact ⟨cast (congrArg ZMod (congrArg moduli heq)) (p.2 idx),
        modCSTS_mem_reachable (moduli j) (T j) _⟩
  left_inv s := by
    classical
    funext c; rcases c with ⟨i | j, h⟩
    · apply Subtype.ext; dsimp only
      let ic : bagClauses X t := ⟨i, mem_bagClauses_iff.mpr h⟩
      have hv : ((s ⟨.inl (eC (eC.symm ic)).1,
          mem_bagClauses_iff.mp (eC (eC.symm ic)).2⟩).1 : Fin 2) = (s ⟨.inl i, h⟩).1 :=
        congrArg (fun x : bagClauses X t ↦
          ((s ⟨.inl x.1, mem_bagClauses_iff.mp x.2⟩).1 : Fin 2)) (eC.apply_symm_apply ic)
      change (if eC.symm ic ∈ Finset.univ.filter (fun k ↦
          ((s ⟨.inl (eC k).1, mem_bagClauses_iff.mp (eC k).2⟩).1 : Fin 2) = (1 : Fin 2))
        then (1 : Fin 2) else (0 : Fin 2)) = ((s ⟨.inl i, h⟩).1 : Fin 2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv]
      let v : Fin 2 := (s ⟨.inl i, h⟩).1
      split_ifs with hv
      · exact (hv : v = (1 : Fin 2)).symm
      · have hne : v ≠ (1 : Fin 2) := hv
        exact (Fin.ext (by
          have := v.isLt; have : v.val ≠ 1 := fun h1 ↦ hne (Fin.ext h1); omega) : v = 0).symm
    · apply Subtype.ext; dsimp only
      let jm : bagMods X t := ⟨j, mem_bagMods_iff.mpr h⟩
      have hem : eM (eM.symm jm) = jm := eM.apply_symm_apply jm
      exact eq_of_heq ((cast_heq _ _).trans (by rw [hem]; rfl))
  right_inv := fun ⟨S_cl, z⟩ ↦ by
    classical
    refine Prod.ext ?_ ?_
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsym : eC.symm ⟨(eC i).1, mem_bagClauses_iff.mpr (mem_bagClauses_iff.mp (eC i).2)⟩ = i :=
        eC.symm_apply_apply i
      change (if eC.symm ⟨(eC i).1, mem_bagClauses_iff.mpr (mem_bagClauses_iff.mp (eC i).2)⟩ ∈ S_cl
        then (1 : Fin 2) else (0 : Fin 2)) = (1 : Fin 2) ↔ i ∈ S_cl
      rw [hsym]; split_ifs with h <;> simp [h]
    · funext k; dsimp only
      have hsym : eM.symm ⟨(eM k).1, mem_bagMods_iff.mpr (mem_bagMods_iff.mp (eM k).2)⟩ = k :=
        eM.symm_apply_apply k
      exact eq_of_heq ((cast_heq _ _).trans (by rw [hsym]))

@[simp]
lemma mem_clauseModTupleEquiv_fst {V C M J : Type*} [Fintype C] [Fintype M]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J}
    (eC : Fin (bagClauses X t).card ≃ bagClauses X t)
    (eM : Fin (bagMods X t).card ≃ bagMods X t)
    (s : StateTuple (clauseModSTS moduli T) (bagCons X t)) (i : Fin (bagClauses X t).card) :
    i ∈ (clauseModTupleEquiv T eC eM s).1 ↔
      (s ⟨.inl (eC i).1, mem_bagClauses_iff.mp (eC i).2⟩).1 = (1 : Fin 2) := by
  classical
  simp [clauseModTupleEquiv]

@[simp]
lemma clauseModTupleEquiv_snd {V C M J : Type*} [Fintype C] [Fintype M]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J}
    (eC : Fin (bagClauses X t).card ≃ bagClauses X t)
    (eM : Fin (bagMods X t).card ≃ bagMods X t)
    (s : StateTuple (clauseModSTS moduli T) (bagCons X t)) (k : Fin (bagMods X t).card) :
    (clauseModTupleEquiv T eC eM s).2 k =
      (s ⟨.inr (eM k).1, mem_bagMods_iff.mp (eM k).2⟩).1 := by rfl

lemma clauseModTupleEquiv_add {V C M J : Type*} [Fintype C] [Fintype M]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {X : J → Set (V ⊕ (C ⊕ M))} {t : J}
    (eC : Fin (bagClauses X t).card ≃ bagClauses X t)
    (eM : Fin (bagMods X t).card ≃ bagMods X t)
    (s₁ s₂ : StateTuple (clauseModSTS moduli T) (bagCons X t)) :
    clauseModTupleEquiv T eC eM (addTuple (clauseModSTS_isCommutative moduli T) s₁ s₂) =
      ((clauseModTupleEquiv T eC eM s₁).1 ∪ (clauseModTupleEquiv T eC eM s₂).1,
        (clauseModTupleEquiv T eC eM s₁).2 + (clauseModTupleEquiv T eC eM s₂).2) := by
  classical
  refine Prod.ext ?_ ?_
  · ext i
    simp only [Finset.mem_union, mem_clauseModTupleEquiv_fst, addTuple_apply]
    let x₁ : {s : Fin 2 // s ∈ orCSTS.Reachable} :=
      s₁ ⟨.inl (eC i).1, mem_bagClauses_iff.mp (eC i).2⟩
    let x₂ : {s : Fin 2 // s ∈ orCSTS.Reachable} :=
      s₂ ⟨.inl (eC i).1, mem_bagClauses_iff.mp (eC i).2⟩
    change (orCSTS.addState orCSTS_isCommutative x₁ x₂).1 = (1 : Fin 2) ↔
      x₁.1 = (1 : Fin 2) ∨ x₂.1 = (1 : Fin 2)
    rw [orCSTS_addState_val]
    split_ifs with h <;> simp [h]
  · funext k
    simp only [Pi.add_apply, clauseModTupleEquiv_snd, addTuple_apply]
    exact modCSTS_addState_val (moduli (eM k).1) (T (eM k).1) _ _ _

/-- Algebraic identity behind Equation `join_node`: in `(Finset (Fin c)) × G` with
`G = ∀ k : Fin d, ZMod (N k)`, the `(∪, +)`-convolution equals `invDftMulti` applied to the
frequency-wise `unionProduct` of `dftMulti`s. -/
theorem union_groupConv_eq_invDftMulti_unionProduct {c d : ℕ} {N : Fin d → ℕ} [∀ k, NeZero (N k)]
    (f g : Finset (Fin c) → (∀ k, ZMod (N k)) → ℂ)
    (S : Finset (Fin c)) (z : ∀ k, ZMod (N k)) :
    (∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      if A ∪ B = S then
        ∑ u : (∀ k, ZMod (N k)), ∑ v : (∀ k, ZMod (N k)),
          if u + v = z then f A u * g B v else 0
      else 0) =
    invDftMulti (fun freq ↦
      unionProduct (fun A ↦ dftMulti (f A) freq) (fun B ↦ dftMulti (g B) freq) S) z := by
  classical
  have hgc : ∀ A B : Finset (Fin c),
      (∑ u : (∀ k, ZMod (N k)), ∑ v : (∀ k, ZMod (N k)),
        if u + v = z then f A u * g B v else 0) = groupConv (f A) (g B) z := fun A B ↦ by
    rw [groupConv_eq_sum_add_eq, ← Fintype.sum_prod_type']
  simp_rw [hgc, groupConv_eq_invDftMulti_mul, invDftMulti_apply, unionProduct_apply]
  have hdist : ∀ A ∈ S.powerset,
      (∑ B ∈ S.powerset,
        if A ∪ B = S then
          (∏ i : Fin d, (N i : ℂ))⁻¹ *
            ∑ n : (∀ i, ZMod (N i)), (∏ i : Fin d, ZMod.stdAddChar (n i * z i)) *
              (dftMulti (f A) n * dftMulti (g B) n)
        else 0) =
      (∏ i : Fin d, (N i : ℂ))⁻¹ *
        ∑ B ∈ S.powerset, ∑ n : (∀ i, ZMod (N i)),
          (∏ i : Fin d, ZMod.stdAddChar (n i * z i)) *
            (if A ∪ B = S then dftMulti (f A) n * dftMulti (g B) n else 0) := by
    intro A _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hAB : A ∪ B = S
    · simp_rw [ite_eq_left hAB]
    · simp_rw [ite_eq_right hAB, mul_zero, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl hdist, ← Finset.mul_sum]
  congr 1
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  exact (Finset.mul_sum _ _ _).symm

/-- **Equation `join_node`**: at a join node `t` of a mixed clause-and-modulo constraint system,
the complexified DP count `(dpCount t α sbar : ℂ)` equals `invDftMulti` of the subset
`unionProduct` of the child `dftMulti` tables. -/
theorem dpCount_join_eq_invDftMulti_unionProduct {V C M J : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype M] {moduli : M → ℕ} [∀ j, NeZero (moduli j)]
    (T : ∀ j : M, Set (ZMod (moduli j))) (F : ConstraintSystem V (C ⊕ M)) (φ : (C ⊕ M) → V → Bool)
    {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))}
    (hTD : F.incidenceGraph.IsTreeDecomposition TG X)
    {r t t₁ t₂ : J} (hne : t₁ ≠ t₂) (hc : ∀ c, hTD.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂)
    (eC : Fin (bagClauses X t).card ≃ bagClauses X t)
    (eM : Fin (bagMods X t).card ≃ bagMods X t)
    (α : bagVars X t → Bool)
    (sbar : StateTuple (clauseModSTS moduli T) (bagCons X t)) :
    let hC₁' : bagCons X t₁ ⊆ bagCons X t := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₁.symm ▸ mem_bagCons_iff.mp hm)
    let hC₂' : bagCons X t₂ ⊆ bagCons X t := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₂.symm ▸ mem_bagCons_iff.mp hm)
    let α₁ : bagVars X t₁ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
    let α₂ : bagVars X t₂ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
    let e := clauseModTupleEquiv T eC eM
    let f₁ : Finset (Fin (bagClauses X t).card) →
        (∀ k : Fin (bagMods X t).card, ZMod (moduli (eM k).1)) → ℂ :=
      fun S z ↦ (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁
        (recastTuple hC₁' (e.symm (S, z))) : ℂ)
    let f₂ : Finset (Fin (bagClauses X t).card) →
        (∀ k : Fin (bagMods X t).card, ZMod (moduli (eM k).1)) → ℂ :=
      fun S z ↦ (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂
        (recastTuple hC₂' (e.symm (S, z))) : ℂ)
    (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t α sbar : ℂ) =
      invDftMulti (fun freq ↦
        unionProduct (fun A ↦ dftMulti (f₁ A) freq) (fun B ↦ dftMulti (f₂ B) freq)
          (e sbar).1) (e sbar).2 := by
  classical
  dsimp only
  let hC₁' : bagCons X t₁ ⊆ bagCons X t := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₁.symm ▸ mem_bagCons_iff.mp hm)
  let hC₂' : bagCons X t₂ ⊆ bagCons X t := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₂.symm ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let e := clauseModTupleEquiv T eC eM
  let f₁ : Finset (Fin (bagClauses X t).card) →
      (∀ k : Fin (bagMods X t).card, ZMod (moduli (eM k).1)) → ℂ :=
    fun S z ↦ (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁
      (recastTuple hC₁' (e.symm (S, z))) : ℂ)
  let f₂ : Finset (Fin (bagClauses X t).card) →
      (∀ k : Fin (bagMods X t).card, ZMod (moduli (eM k).1)) → ℂ :=
    fun S z ↦ (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂
      (recastTuple hC₂' (e.symm (S, z))) : ℂ)
  let hcomm : ∀ c : C ⊕ M, (clauseModSTS moduli T c).IsCommutative :=
    clauseModSTS_isCommutative moduli T
  let hC₁ : bagCons X t ⊆ bagCons X t₁ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
  let hC₂ : bagCons X t ⊆ bagCons X t₂ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
  rw [dpCount_join F (clauseModSTS moduli T) φ hcomm hTD hne hc hX₁ hX₂ α sbar]
  push_cast
  rw [← union_groupConv_eq_invDftMulti_unionProduct f₁ f₂]
  have hpow : ∀ A B : Finset (Fin (bagClauses X t).card),
      A ∪ B = (e sbar).1 → A ∈ (e sbar).1.powerset ∧ B ∈ (e sbar).1.powerset := fun A B hAB ↦
    ⟨Finset.mem_powerset.mpr (hAB ▸ Finset.subset_union_left),
      Finset.mem_powerset.mpr (hAB ▸ Finset.subset_union_right)⟩
  have hextend_pow :
      (∑ A ∈ (e sbar).1.powerset, ∑ B ∈ (e sbar).1.powerset,
        if A ∪ B = (e sbar).1 then
          ∑ u : (∀ k, ZMod (moduli (eM k).1)), ∑ v : (∀ k, ZMod (moduli (eM k).1)),
            if u + v = (e sbar).2 then f₁ A u * f₂ B v else 0
        else 0) =
      ∑ A : Finset (Fin (bagClauses X t).card), ∑ B : Finset (Fin (bagClauses X t).card),
        ∑ u : (∀ k, ZMod (moduli (eM k).1)), ∑ v : (∀ k, ZMod (moduli (eM k).1)),
          if A ∪ B = (e sbar).1 ∧ u + v = (e sbar).2 then f₁ A u * f₂ B v else 0 := by
    rw [Finset.sum_subset (Finset.subset_univ ((e sbar).1.powerset)) (fun A _ hA ↦
      Finset.sum_eq_zero fun B _ ↦ ite_eq_right fun hAB ↦ hA (hpow A B hAB).1)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_subset (Finset.subset_univ ((e sbar).1.powerset)) (fun B _ hB ↦
      ite_eq_right fun hAB ↦ hB (hpow A B hAB).2)]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hAB : A ∪ B = (e sbar).1
    · simp only [hAB, ↓reduceIte, true_and]
    · simp only [hAB, ↓reduceIte, false_and, Finset.sum_const_zero]
  rw [hextend_pow]
  have hbij1 :
      (∑ p ∈ joinPairs hcomm hC₁ hC₂ sbar,
        (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁ p.1 : ℂ) *
          (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂ p.2 : ℂ)) =
      ∑ s₁ : StateTuple (clauseModSTS moduli T) (bagCons X t),
        ∑ s₂ : StateTuple (clauseModSTS moduli T) (bagCons X t),
          if addTuple hcomm s₁ s₂ = sbar then
            (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁ (recastTuple hC₁' s₁) : ℂ) *
              (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂ (recastTuple hC₂' s₂) : ℂ)
          else 0 := by
    have hjp : (∑ p ∈ joinPairs hcomm hC₁ hC₂ sbar,
          (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁ p.1 : ℂ) *
            (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂ p.2 : ℂ)) =
        ∑ p ∈ joinPairs hcomm Finset.Subset.rfl Finset.Subset.rfl sbar,
          (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁ (recastTuple hC₁' p.1) : ℂ) *
            (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂
              (recastTuple hC₂' p.2) : ℂ) := by
      refine Finset.sum_bij (fun q _ ↦ (recastTuple hC₁ q.1, recastTuple hC₂ q.2))
        ?_ ?_ ?_ ?_
      · intro q hq; rw [mem_joinPairs_iff] at hq ⊢; rw [← hq]
        congr 1 <;> funext c <;> simp [recastTuple_apply]
      · intro q₁ _ q₂ _ heq
        refine Prod.ext (funext fun c ↦ ?_) (funext fun c ↦ ?_)
        · have := congr_fun (congrArg Prod.fst heq) ⟨c.1, hC₁' c.2⟩
          simpa [recastTuple_apply] using this
        · have := congr_fun (congrArg Prod.snd heq) ⟨c.1, hC₂' c.2⟩
          simpa [recastTuple_apply] using this
      · intro p hp; rw [mem_joinPairs_iff] at hp
        refine ⟨(recastTuple hC₁' p.1, recastTuple hC₂' p.2),
          (mem_joinPairs_iff ..).mpr (by
            rw [← hp]; congr 1 <;> funext c <;> simp [recastTuple_apply]),
          Prod.ext (funext fun _ ↦ by simp [recastTuple_apply])
            (funext fun _ ↦ by simp [recastTuple_apply])⟩
      · intro q _; congr 2
        · congr 1; funext c; simp [recastTuple_apply]
        · congr 1; funext c; simp [recastTuple_apply]
    rw [hjp]
    have hfilt : joinPairs hcomm Finset.Subset.rfl Finset.Subset.rfl sbar =
        (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ addTuple hcomm p.1 p.2 = sbar) := by
      ext p; rw [mem_joinPairs_iff, Finset.mem_filter]
      have hr1 : recastTuple Finset.Subset.rfl p.1 = p.1 := funext fun _ ↦ recastTuple_apply ..
      have hr2 : recastTuple Finset.Subset.rfl p.2 = p.2 := funext fun _ ↦ recastTuple_apply ..
      rw [hr1, hr2]; simp
    rw [hfilt, Finset.sum_filter, ← Finset.sum_product']
  rw [hbij1]
  calc
    (∑ s₁ : StateTuple (clauseModSTS moduli T) (bagCons X t),
      ∑ s₂ : StateTuple (clauseModSTS moduli T) (bagCons X t),
        if addTuple hcomm s₁ s₂ = sbar then
          (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₁ α₁ (recastTuple hC₁' s₁) : ℂ) *
            (dpCount F (clauseModSTS moduli T) φ hTD.isTree r X t₂ α₂ (recastTuple hC₂' s₂) : ℂ)
        else 0)
      = ∑ p₁ : Finset (Fin (bagClauses X t).card) × (∀ k, ZMod (moduli (eM k).1)),
          ∑ p₂ : Finset (Fin (bagClauses X t).card) × (∀ k, ZMod (moduli (eM k).1)),
            if p₁.1 ∪ p₂.1 = (e sbar).1 ∧ p₁.2 + p₂.2 = (e sbar).2 then
              f₁ p₁.1 p₁.2 * f₂ p₂.1 p₂.2
            else 0 := by
        refine Fintype.sum_equiv e _ _ fun s₁ ↦ Fintype.sum_equiv e _ _ fun s₂ ↦ ?_
        have hiff : addTuple hcomm s₁ s₂ = sbar ↔
            (e s₁).1 ∪ (e s₂).1 = (e sbar).1 ∧ (e s₁).2 + (e s₂).2 = (e sbar).2 := by
          rw [← e.injective.eq_iff, clauseModTupleEquiv_add, Prod.ext_iff]
        simp only [hiff, f₁, f₂, e.symm_apply_apply]
    _ = ∑ A : Finset (Fin (bagClauses X t).card),
          ∑ u : (∀ k, ZMod (moduli (eM k).1)),
            ∑ B : Finset (Fin (bagClauses X t).card),
              ∑ v : (∀ k, ZMod (moduli (eM k).1)),
                if A ∪ B = (e sbar).1 ∧ u + v = (e sbar).2 then f₁ A u * f₂ B v else 0 := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ A : Finset (Fin (bagClauses X t).card),
          ∑ B : Finset (Fin (bagClauses X t).card),
            ∑ u : (∀ k, ZMod (moduli (eM k).1)),
              ∑ v : (∀ k, ZMod (moduli (eM k).1)),
                if A ∪ B = (e sbar).1 ∧ u + v = (e sbar).2 then f₁ A u * f₂ B v else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Accelerated join evaluator for clauses and modulo constraints (`theorem:modulo`), combining
`fftMulti`, `fastUnionProduct`, and `invFftMulti`. -/
noncomputable def moduloJoinEval {V C M J : Type*} [Fintype V] [Fintype C] [Fintype M]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))} {r : J} {hT : TG.IsTree}
    (t t₁ t₂ : J) (_ : t₁ ≠ t₂) (_ : ∀ c, hT.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂)
    (tab₁ : (bagVars X t₁ → Bool) → StateTuple (clauseModSTS moduli T) (bagCons X t₁) → ℕ)
    (tab₂ : (bagVars X t₂ → Bool) → StateTuple (clauseModSTS moduli T) (bagCons X t₂) → ℕ)
    (α : bagVars X t → Bool) (sbar : StateTuple (clauseModSTS moduli T) (bagCons X t)) : ℕ := by
  classical
  let eC := finsetFinEquiv (bagClauses X t)
  let eM := finsetFinEquiv (bagMods X t)
  let e := clauseModTupleEquiv T eC eM
  let N : Fin (bagMods X t).card → ℕ := fun k ↦ moduli (eM k).1
  let hC₁' : bagCons X t₁ ⊆ bagCons X t := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₁.symm ▸ mem_bagCons_iff.mp hm)
  let hC₂' : bagCons X t₂ ⊆ bagCons X t := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₂.symm ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦
    α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
  let f₁ : Finset (Fin (bagClauses X t).card) → (∀ k, ZMod (N k)) → ℂ :=
    fun S z ↦ (tab₁ α₁ (recastTuple hC₁' (e.symm (S, z))) : ℂ)
  let f₂ : Finset (Fin (bagClauses X t).card) → (∀ k, ZMod (N k)) → ℂ :=
    fun S z ↦ (tab₂ α₂ (recastTuple hC₂' (e.symm (S, z))) : ℂ)
  let valC : ℂ := invFftMulti (N := N)
    (fun freq ↦ fastUnionProduct (bagClauses X t).card
      (fun A ↦ fftMulti (N := N) (f₁ A) freq)
      (fun B ↦ fftMulti (N := N) (f₂ B) freq) (e sbar).1) (e sbar).2
  exact ⌊valC.re⌋₊

/-- Accelerated DP algorithm for clauses and modulo constraints (`theorem:modulo`). -/
noncomputable def moduloDPTable {V C M J : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype M] {moduli : M → ℕ} [∀ j, NeZero (moduli j)]
    (T : ∀ j : M, Set (ZMod (moduli j))) (F : ConstraintSystem V (C ⊕ M)) (φ : (C ⊕ M) → V → Bool)
    [Finite J] {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph TG X r)
    (t : J) (α : bagVars X t → Bool)
    (sbar : StateTuple (clauseModSTS moduli T) (bagCons X t)) : ℕ :=
  computeDPTableWithJoin F (clauseModSTS moduli T) φ (clauseModSTS_isCommutative moduli T) hNice
    (moduloJoinEval T (hT := hNice.isTree)) t α sbar

/-- Exactness of `moduloDPTable`: it computes `dpCount` at every node `t`. -/
theorem moduloDPTable_eq_dpCount {V C M J : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype M] {moduli : M → ℕ} [∀ j, NeZero (moduli j)]
    (T : ∀ j : M, Set (ZMod (moduli j))) (F : ConstraintSystem V (C ⊕ M)) (φ : (C ⊕ M) → V → Bool)
    [Finite J] {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph TG X r)
    (t : J) (α : bagVars X t → Bool)
    (sbar : StateTuple (clauseModSTS moduli T) (bagCons X t)) :
    moduloDPTable T F φ hNice t α sbar =
      dpCount F (clauseModSTS moduli T) φ hNice.isTree r X t α sbar := by
  refine computeDPTableWithJoin_eq_dpCount F (clauseModSTS moduli T) φ
    (clauseModSTS_isCommutative moduli T) hNice (moduloJoinEval T (hT := hNice.isTree))
    (fun t₀ t₁ t₂ hne hc hX₁ hX₂ α₀ sbar₀ ↦ ?_) t α sbar
  dsimp only [moduloJoinEval]
  simp_rw [fftMulti_eq_dftMulti, fastUnionProduct_eq_unionProduct, invFftMulti_eq_invDftMulti]
  have heq := (dpCount_join_eq_invDftMulti_unionProduct T F φ hNice.isTreeDecomposition
    hne hc hX₁ hX₂ (finsetFinEquiv (bagClauses X t₀)) (finsetFinEquiv (bagMods X t₀))
    α₀ sbar₀).symm
  rw [heq, Complex.natCast_re, Nat.floor_natCast]

section ModuloOps

variable {V C M J : Type*} [Fintype V] [Fintype C] [Fintype M]

/-- Elementary operation count at node `t` in `moduloDPTable`: `nonJoinNodeOps` on non-join nodes,
and at join nodes `2^|b_V(t)|` evaluations of `2 * 2^|b_C(t)|` forward `fftMulti`s,
`∏ moduli` calls to `fastUnionProductOps |b_C(t)|`, and `2^|b_C(t)|` inverse `invFftMulti`s
(including `|G|` normalization scalings). -/
noncomputable def moduloNodeOps {TG : SimpleGraph J} (hT : TG.IsTree) (r : J)
    (moduli : M → ℕ) (T : ∀ j : M, Set (ZMod (moduli j)))
    (X : J → Set (V ⊕ (C ⊕ M))) (t : J) : ℕ := by
  classical
  exact if IsJoinNode hT r X t then
    let cCard := (bagClauses X t).card
    let eM := finsetFinEquiv (bagMods X t)
    let N : Fin (bagMods X t).card → ℕ := fun k ↦ moduli (eM k).1
    2 ^ (bagVars X t).card *
      (3 * 2 ^ cCard * fftMultiOps N + 2 ^ cCard * (∏ k, N k) +
        (∏ k, N k) * fastUnionProductOps cCard)
  else nonJoinNodeOps hT r (clauseModSTS moduli T) X t

/-- Total elementary operations across all nodes `t : J` in `moduloDPTable`. -/
noncomputable def moduloTotalOps [Fintype J] {TG : SimpleGraph J} (hT : TG.IsTree) (r : J)
    (moduli : M → ℕ) (T : ∀ j : M, Set (ZMod (moduli j)))
    (X : J → Set (V ⊕ (C ⊕ M))) : ℕ :=
  ∑ t : J, moduloNodeOps hT r moduli T X t

lemma moduloNodeOps_le {TG : SimpleGraph J} (hT : TG.IsTree) (r : J)
    (moduli : M → ℕ) [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    {w B : ℕ} (hw : ∀ j : M, moduli j ≤ w) (hw2 : 2 ≤ w)
    (X : J → Set (V ⊕ (C ⊕ M))) (hB : ∀ s : J, (X s).Finite ∧ (X s).ncard ≤ B) (t : J) :
    moduloNodeOps hT r moduli T X t ≤
      59 * w ^ B * (B + 1) * (Nat.clog 2 (2 * w) + 1) := by
  classical
  have hw1 : 1 ≤ w := le_trans (by decide) hw2
  have hlog1 : 1 ≤ Nat.clog 2 (2 * w) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  dsimp only [moduloNodeOps]
  split_ifs
  · set cCard := (bagClauses X t).card
    set dCard := (bagMods X t).card
    set eM := finsetFinEquiv (bagMods X t)
    let N : Fin dCard → ℕ := fun k ↦ moduli (eM k).1
    have hN_le : ∀ k, N k ≤ w := fun k ↦ hw (eM k).1
    have hprod_le : (∏ k : Fin dCard, N k) ≤ w ^ dCard := by
      calc
        (∏ k : Fin dCard, N k) ≤ ∏ _k : Fin dCard, w := Finset.prod_le_prod fun k _ ↦ hN_le k
        _ = w ^ dCard := by simp
    have hsum_bag : (bagVars X t).card + (cCard + dCard) ≤ B := by
      rw [card_bagClauses_add_bagMods]
      exact (card_bagVars_add_bagCons_le X t (hB t).1).trans (hB t).2
    have hd_le : dCard ≤ B := by omega
    have hc_le : cCard ≤ B := by omega
    have hclog : (∑ k : Fin dCard, (Nat.clog 2 (2 * N k) + 1)) ≤
        B * (Nat.clog 2 (2 * w) + 1) := by
      calc
        (∑ k : Fin dCard, (Nat.clog 2 (2 * N k) + 1))
          ≤ ∑ _k : Fin dCard, (Nat.clog 2 (2 * w) + 1) :=
            Finset.sum_le_sum fun k _ ↦
              Nat.add_le_add_right (Nat.clog_mono_right 2 (by have := hN_le k; omega)) 1
        _ = dCard * (Nat.clog 2 (2 * w) + 1) := by simp
        _ ≤ B * (Nat.clog 2 (2 * w) + 1) := Nat.mul_le_mul_right _ hd_le
    have hfft_le : fftMultiOps N ≤ 18 * w ^ dCard * (B * (Nat.clog 2 (2 * w) + 1)) := by
      calc
        fftMultiOps N ≤ 18 * (∏ k, N k) * ∑ k, (Nat.clog 2 (2 * N k) + 1) := fftMultiOps_le
        _ ≤ 18 * w ^ dCard * (B * (Nat.clog 2 (2 * w) + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 18 hprod_le) hclog
    have hfup_le : fastUnionProductOps cCard ≤ (3 * B + 1) * 2 ^ cCard :=
      (fastUnionProductOps_le cCard).trans
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hc_le) 1))
    have hpow_cd : 2 ^ (bagVars X t).card * (2 ^ cCard * w ^ dCard) ≤ w ^ B := by
      calc
        2 ^ (bagVars X t).card * (2 ^ cCard * w ^ dCard)
          ≤ w ^ (bagVars X t).card * (w ^ cCard * w ^ dCard) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hw2 _)
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw2 _))
        _ = w ^ ((bagVars X t).card + (cCard + dCard)) := by rw [← pow_add, ← pow_add]
        _ ≤ w ^ B := Nat.pow_le_pow_right hw1 hsum_bag
    set L := Nat.clog 2 (2 * w) + 1
    have hinner : 3 * 2 ^ cCard * fftMultiOps N + 2 ^ cCard * (∏ k, N k) +
        (∏ k, N k) * fastUnionProductOps cCard ≤
        (2 ^ cCard * w ^ dCard) * (59 * (B + 1) * L) := by
      have ht1 : 3 * 2 ^ cCard * fftMultiOps N ≤ (2 ^ cCard * w ^ dCard) * (54 * B * L) := by
        calc
          3 * 2 ^ cCard * fftMultiOps N
            ≤ 3 * 2 ^ cCard * (18 * w ^ dCard * (B * L)) := Nat.mul_le_mul_left _ hfft_le
          _ = (2 ^ cCard * w ^ dCard) * (54 * B * L) := by ring
      have ht2 : 2 ^ cCard * (∏ k, N k) ≤ (2 ^ cCard * w ^ dCard) * L := by
        calc
          2 ^ cCard * (∏ k, N k) ≤ (2 ^ cCard * w ^ dCard) * 1 := by
            rw [mul_one]; exact Nat.mul_le_mul_left _ hprod_le
          _ ≤ (2 ^ cCard * w ^ dCard) * L := Nat.mul_le_mul_left _ hlog1
      have ht3 : (∏ k, N k) * fastUnionProductOps cCard ≤
          (2 ^ cCard * w ^ dCard) * ((3 * B + 1) * L) := by
        calc
          (∏ k, N k) * fastUnionProductOps cCard
            ≤ w ^ dCard * ((3 * B + 1) * 2 ^ cCard) := Nat.mul_le_mul hprod_le hfup_le
          _ = (2 ^ cCard * w ^ dCard) * (3 * B + 1) * 1 := by ring
          _ ≤ (2 ^ cCard * w ^ dCard) * (3 * B + 1) * L := Nat.mul_le_mul_left _ hlog1
          _ = (2 ^ cCard * w ^ dCard) * ((3 * B + 1) * L) := by ring
      calc
        3 * 2 ^ cCard * fftMultiOps N + 2 ^ cCard * (∏ k, N k) +
            (∏ k, N k) * fastUnionProductOps cCard
          ≤ (2 ^ cCard * w ^ dCard) * (54 * B * L) + (2 ^ cCard * w ^ dCard) * L +
              (2 ^ cCard * w ^ dCard) * ((3 * B + 1) * L) :=
            Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
        _ = (2 ^ cCard * w ^ dCard) * ((57 * B + 2) * L) := by ring
        _ ≤ (2 ^ cCard * w ^ dCard) * ((59 * B + 59) * L) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_); omega
        _ = (2 ^ cCard * w ^ dCard) * (59 * (B + 1) * L) := by ring
    calc
      2 ^ (bagVars X t).card * (3 * 2 ^ cCard * fftMultiOps N + 2 ^ cCard * (∏ k, N k) +
          (∏ k, N k) * fastUnionProductOps cCard)
        ≤ 2 ^ (bagVars X t).card * ((2 ^ cCard * w ^ dCard) * (59 * (B + 1) * L)) :=
          Nat.mul_le_mul_left _ hinner
      _ = 59 * (2 ^ (bagVars X t).card * (2 ^ cCard * w ^ dCard)) * (B + 1) * L := by ring
      _ ≤ 59 * w ^ B * (B + 1) * L := by gcongr
  · have hw_card : ∀ c : C ⊕ M, Nat.card (ClauseModState moduli c) ≤ w := fun c ↦ by
      cases c with
      | inl _ => simpa [ClauseModState] using hw2
      | inr j => simpa [ClauseModState, Nat.card_zmod] using hw j
    have hnj := nonJoinNodeOps_le hT r (clauseModSTS moduli T) hw_card hw2 X hB t
    calc
      nonJoinNodeOps hT r (clauseModSTS moduli T) X t ≤ 3 * w ^ B := hnj
      _ ≤ 59 * w ^ B * 1 * 1 := by rw [mul_one, mul_one]; gcongr; decide
      _ ≤ 59 * w ^ B * (B + 1) * (Nat.clog 2 (2 * w) + 1) := by
          gcongr; exact Nat.succ_pos B

end ModuloOps

/-- **Theorem `theorem:modulo`**: given a system `F` of clauses (`C`) and modulo constraints (`M`)
whose moduli are bounded by `w ≥ 2`, and a nice width-`≤ k` tree decomposition `(TG, X, r)` of
`F.incidenceGraph` on `J`, `moduloDPTable` computes `F.modelCount` in at most
`59 * w ^ (k + 1) * (k + 2) * (Nat.clog 2 (2 * w) + 1) * Fintype.card J` elementary operations
(`O(w^k * k * log w * |J|)` for fixed `w ≥ 2`). -/
theorem modulo_model_counting {V C M J : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype M] [Fintype J]
    {moduli : M → ℕ} [∀ j, NeZero (moduli j)] (T : ∀ j : M, Set (ZMod (moduli j)))
    (F : ConstraintSystem V (C ⊕ M)) (φ : (C ⊕ M) → V → Bool)
    (hdesc : ∀ c : C ⊕ M, ∀ α : V → Bool,
      F.eval c α = true ↔
        (clauseModSTS moduli T c).deltaPartial (F.scope c) (φ c) α (F.scope c) ∈
          (clauseModSTS moduli T c).accepting)
    {w k : ℕ} (hw : ∀ j : M, moduli j ≤ w) (hw2 : 2 ≤ w)
    {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph TG X r)
    (hWidth : F.incidenceGraph.IsTreeDecompositionOfWidthLe TG X k)
    (α₀ : bagVars X r → Bool)
    (sbar₀ : StateTuple (clauseModSTS moduli T) (bagCons X r)) :
    moduloDPTable T F φ hNice r α₀ sbar₀ = F.modelCount ∧
      moduloTotalOps hNice.isTree r moduli T X ≤
        59 * w ^ (k + 1) * (k + 2) * (Nat.clog 2 (2 * w) + 1) * Fintype.card J := by
  refine ⟨?_, ?_⟩
  · rw [moduloDPTable_eq_dpCount]
    exact dpCount_root_eq_modelCount F (clauseModSTS moduli T) φ hdesc
      hNice.isTreeDecomposition hNice.bag_root_eq_empty α₀ sbar₀
  · calc
      moduloTotalOps hNice.isTree r moduli T X
        = ∑ t : J, moduloNodeOps hNice.isTree r moduli T X t := by rfl
      _ ≤ ∑ _t : J, (59 * w ^ (k + 1) * (k + 2) * (Nat.clog 2 (2 * w) + 1)) :=
          Finset.sum_le_sum fun t _ ↦
            moduloNodeOps_le hNice.isTree r moduli T hw hw2 X hWidth.2 t
      _ = 59 * w ^ (k + 1) * (k + 2) * (Nat.clog 2 (2 * w) + 1) * Fintype.card J := by
          simp [mul_comm]

/-- **Section 5.2 Corollary (clauses and XOR constraints)**: for a constraint system `F` consisting
of clauses (`C`) and parity/XOR constraints (`M`, modeled as `2`-modulo constraints over `ZMod 2`),
`moduloDPTable` computes `F.modelCount` in at most `177 * 2 ^ (k + 1) * (k + 2) * Fintype.card J`
(`O(2^k * k * |J|)`) elementary operations. -/
theorem clause_xor_model_counting {V C M J : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [Fintype M] [Fintype J]
    (parity : M → Bool) (F : ConstraintSystem V (C ⊕ M)) (φ : (C ⊕ M) → V → Bool)
    (hdesc : ∀ c : C ⊕ M, ∀ α : V → Bool,
      F.eval c α = true ↔
        (clauseModSTS (fun _ : M ↦ 2)
          (fun j ↦ {if parity j then (1 : ZMod 2) else 0}) c).deltaPartial
          (F.scope c) (φ c) α (F.scope c) ∈
        (clauseModSTS (fun _ : M ↦ 2)
          (fun j ↦ {if parity j then (1 : ZMod 2) else 0}) c).accepting)
    {k : ℕ} {TG : SimpleGraph J} {X : J → Set (V ⊕ (C ⊕ M))} {r : J}
    (hNice : IsNiceTreeDecomposition F.incidenceGraph TG X r)
    (hWidth : F.incidenceGraph.IsTreeDecompositionOfWidthLe TG X k)
    (α₀ : bagVars X r → Bool)
    (sbar₀ : StateTuple
      (clauseModSTS (fun _ : M ↦ 2) (fun j ↦ {if parity j then (1 : ZMod 2) else 0}))
      (bagCons X r)) :
    let T_xor : ∀ _ : M, Set (ZMod 2) := fun j ↦ {if parity j then 1 else 0}
    moduloDPTable T_xor F φ hNice r α₀ sbar₀ = F.modelCount ∧
      moduloTotalOps hNice.isTree r (fun _ : M ↦ 2) T_xor X ≤
        177 * 2 ^ (k + 1) * (k + 2) * Fintype.card J := by
  intro T_xor
  obtain ⟨heq, hle⟩ := modulo_model_counting (moduli := fun _ : M ↦ 2) T_xor F φ hdesc
    (w := 2) (fun _ ↦ le_rfl) le_rfl hNice hWidth α₀ sbar₀
  have hclog : Nat.clog 2 (2 * 2) + 1 = 3 := by decide
  rw [hclog] at hle
  refine ⟨heq, hle.trans ?_⟩
  exact le_of_eq (by ring)

end ClauseModSTS

end ClauseModuloModelCounting

/-! ### 2. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Mixed clause-and-XOR version of `xorOrSystem` (`(x₀ ⊕ x₁ = 1) ∧ (x₁ ∨ x₂)`) over `Fin 3` with
constraint index `Unit ⊕ Unit` (`.inl ()` for `x₁ ∨ x₂`, `.inr ()` for `x₀ ⊕ x₁ = 1`). -/
@[expose] def xorOrMixedSystem : ConstraintSystem (Fin 3) (Unit ⊕ Unit) where
  scope
    | .inl () => {1, 2}
    | .inr () => {0, 1}
  eval
    | .inl (), α => α 1 || α 2
    | .inr (), α => xor (α 0) (α 1)
  depends_on_scope := by
    intro c α β h
    rcases c with ⟨⟩ | ⟨⟩
    · simp [h 1 (by simp), h 2 (by simp)]
    · simp [h 0 (by simp), h 1 (by simp)]

lemma xorOrMixedSystem_modelCount : xorOrMixedSystem.modelCount = 3 := by
  rw [ConstraintSystem.modelCount_eq_card_filter]
  decide

private lemma sts_f1_start {S : Type*} (A : STS S) : A.f1 A.start = A.delta [true] := by
  simpa using (A.delta_append_singleton_true []).symm

private lemma sts_f0_start {S : Type*} (A : STS S) : A.f0 A.start = A.delta [false] := by
  simpa using (A.delta_append_singleton_false []).symm

lemma clauseModSTS_describes_xorOrMixed (c : Unit ⊕ Unit) (α : Fin 3 → Bool) :
    xorOrMixedSystem.eval c α = true ↔
      (clauseModSTS (fun _ : Unit ↦ 2) (fun _ ↦ {(1 : ZMod 2)}) c).deltaPartial
        (xorOrMixedSystem.scope c) (fun _ ↦ false) α (xorOrMixedSystem.scope c) ∈
      (clauseModSTS (fun _ : Unit ↦ 2) (fun _ ↦ {(1 : ZMod 2)}) c).accepting := by
  rcases c with ⟨⟩ | ⟨⟩
  · change (α 1 || α 2) = true ↔
      orCSTS.deltaPartial {1, 2} (fun _ ↦ false) α {1, 2} ∈ orCSTS.accepting
    have hunion : ({1, 2} : Finset (Fin 3)) = {1} ∪ {2} := by rfl
    have hdisj : Disjoint ({1} : Finset (Fin 3)) {2} := by decide
    have hadd := orCSTS.deltaPartial_union_disjoint orCSTS_isCommutative {1, 2}
      (fun _ ↦ false) α hdisj
    rw [← hunion] at hadd
    have hval := congrArg Subtype.val hadd; dsimp only at hval
    have hmem_or : ∀ s : Fin 2, s ∈ orCSTS.accepting ↔ s = 1 := by
      intro s
      have h0 : (0 : Fin 2) ∉ orCSTS.accepting := by
        simpa [orCSTS_delta] using (orCSTS_describes 1 (fun _ ↦ false)).mp
      have h1 : (1 : Fin 2) ∈ orCSTS.accepting := by
        simpa [orCSTS_delta] using (orCSTS_describes 1 (fun _ ↦ true)).mpr
      fin_cases s
      · exact ⟨fun h ↦ (h0 h).elim, fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ h1⟩
    rw [hval, orCSTS_addState_val, hmem_or]
    have hs1 : orCSTS.deltaPartial {1, 2} (fun _ ↦ false) α {1} = if α 1 then 1 else 0 := by
      rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
      cases α 1 <;> simp [orCSTS_delta]
    have hs2 : orCSTS.deltaPartial {1, 2} (fun _ ↦ false) α {2} = if α 2 then 1 else 0 := by
      rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
      cases α 2 <;> simp [orCSTS_delta]
    simp only [hs1, hs2]
    cases α 1 <;> cases α 2 <;> decide
  · change xor (α 0) (α 1) = true ↔
      (modCSTS 2 {(1 : ZMod 2)}).deltaPartial {0, 1} (fun _ ↦ false) α {0, 1} ∈
        (modCSTS 2 {(1 : ZMod 2)}).accepting
    have hunion : ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} := by rfl
    have hdisj : Disjoint ({0} : Finset (Fin 3)) {1} := by decide
    have hadd := (modCSTS 2 {(1 : ZMod 2)}).deltaPartial_union_disjoint
      (modCSTS_isCommutative 2 {(1 : ZMod 2)}) {0, 1} (fun _ ↦ false) α hdisj
    rw [← hunion] at hadd
    have hval := congrArg Subtype.val hadd; dsimp only at hval
    have hmem_mod : ∀ z : ZMod 2, z ∈ (modCSTS 2 {(1 : ZMod 2)}).accepting ↔ z = 1 := by
      intro z
      have h0 : (0 : ZMod 2) ∉ (modCSTS 2 {(1 : ZMod 2)}).accepting := by
        simpa [modCSTS_delta] using (modCSTS_describes 2 {(1 : ZMod 2)} 1 (fun _ ↦ false)).mp
      have h1 : (1 : ZMod 2) ∈ (modCSTS 2 {(1 : ZMod 2)}).accepting := by
        simpa [modCSTS_delta] using (modCSTS_describes 2 {(1 : ZMod 2)} 1 (fun _ ↦ true)).mpr
      fin_cases z
      · exact ⟨fun h ↦ (h0 h).elim, fun h ↦ absurd h zero_ne_one⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ h1⟩
    rw [hval, modCSTS_addState_val, hmem_mod]
    have hs0 : (modCSTS 2 {(1 : ZMod 2)}).deltaPartial {0, 1} (fun _ ↦ false) α {0} =
        if α 0 then 1 else 0 := by
      rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
      cases α 0 <;> simp [modCSTS_delta]
    have hs1 : (modCSTS 2 {(1 : ZMod 2)}).deltaPartial {0, 1} (fun _ ↦ false) α {1} =
        if α 1 then 1 else 0 := by
      rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
      cases α 1 <;> simp [modCSTS_delta]
    simp only [hs0, hs1]
    cases α 0 <;> cases α 1 <;> decide

/-- Mixed one-sided CSTS family (`orCSTS` and `xorCSTS true`) for `xorOrMixedSystem`. -/
@[expose] def xorOrOneSidedSTS : (Unit ⊕ Unit) → STS (Fin 2)
  | .inl () => orCSTS
  | .inr () => xorCSTS true

lemma xorOrOneSidedSTS_isOneSided (c : Unit ⊕ Unit) : (xorOrOneSidedSTS c).IsOneSided := by
  rcases c with ⟨⟩ | ⟨⟩
  · exact orCSTS_isOneSided
  · exact xorCSTS_isOneSided true

lemma xorOrOneSidedSTS_isCommutative (c : Unit ⊕ Unit) : (xorOrOneSidedSTS c).IsCommutative :=
  (xorOrOneSidedSTS_isOneSided c).isCommutative

/-- End-to-end concrete witness for Section 5: on `xorOrMixedSystem` (`3` variables, `1` clause,
`1` XOR constraint, `3` satisfying assignments), Kloks's theorem produces a nice incidence tree
decomposition on which `computeDPTable`, `oneSidedDPTable`, and `moduloDPTable` all evaluate to the
exact model count `3` within their proved polynomial-in-`|J|`, FPT-in-treewidth operation bounds. -/
theorem fast_model_counting_xorOrMixed_witness :
    ∃ (n : ℕ) (TG : SimpleGraph (Fin n)) (X : Fin n → Set (Fin 3 ⊕ (Unit ⊕ Unit))) (r : Fin n)
      (hNice : IsNiceTreeDecomposition xorOrMixedSystem.incidenceGraph TG X r),
      xorOrMixedSystem.incidenceGraph.IsTreeDecompositionOfWidthLe TG X 2 ∧
      (∀ (α₀ : bagVars X r → Bool)
          (sbar₀ : StateTuple
            (clauseModSTS (fun _ : Unit ↦ 2) (fun _ ↦ {(1 : ZMod 2)})) (bagCons X r)),
        moduloDPTable (fun _ : Unit ↦ {(1 : ZMod 2)}) xorOrMixedSystem (fun _ _ ↦ false)
          hNice r α₀ sbar₀ = 3) ∧
      (∀ (α₀ : bagVars X r → Bool) (sbar₀ : StateTuple xorOrOneSidedSTS (bagCons X r)),
        computeDPTable xorOrMixedSystem xorOrOneSidedSTS (fun _ _ ↦ false)
          xorOrOneSidedSTS_isCommutative hNice r α₀ sbar₀ = 3 ∧
        oneSidedDPTable xorOrMixedSystem xorOrOneSidedSTS_isOneSided
          (fun _ _ ↦ false) hNice r α₀ sbar₀ = 3) := by
  have htw : xorOrMixedSystem.incidenceGraph.HasTreewidthLe 2 := by
    have hdual_tw : xorOrMixedSystem.dualGraph.treewidth ≤ 1 := by
      have hcard : Nat.card (Unit ⊕ Unit) = 2 := by simp
      have hle := xorOrMixedSystem.dualGraph.treewidth_le_natCard_sub_one
      rw [hcard] at hle; exact hle
    have hinc : xorOrMixedSystem.incidenceGraph.treewidth ≤ 2 :=
      xorOrMixedSystem.incidenceTreewidth_le_dualTreewidth_add_one.trans (by omega)
    exact SimpleGraph.treewidth_le_iff.mp hinc
  obtain ⟨n, TG, X, r, hNice, hWidth⟩ := exists_isNice_of_hasTreewidthLe htw
  refine ⟨n, TG, X, r, hNice, hWidth, ?_, ?_⟩
  · intro α₀ sbar₀
    have h1 := (clause_xor_model_counting (fun _ : Unit ↦ true) xorOrMixedSystem
      (fun _ _ ↦ false) clauseModSTS_describes_xorOrMixed hNice hWidth α₀ sbar₀).1
    exact h1.trans xorOrMixedSystem_modelCount
  · intro α₀ sbar₀
    have hdesc_1s : ∀ c : Unit ⊕ Unit, ∀ α : Fin 3 → Bool,
        xorOrMixedSystem.eval c α = true ↔
          (xorOrOneSidedSTS c).deltaPartial (xorOrMixedSystem.scope c) (fun _ ↦ false) α
            (xorOrMixedSystem.scope c) ∈ (xorOrOneSidedSTS c).accepting := by
      intro c α; rcases c with ⟨⟩ | ⟨⟩
      · exact clauseModSTS_describes_xorOrMixed (.inl ()) α
      · change xor (α 0) (α 1) = true ↔
          (xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {0, 1} ∈ (xorCSTS true).accepting
        have hunion : ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} := by rfl
        have hdisj : Disjoint ({0} : Finset (Fin 3)) {1} := by decide
        have hadd := (xorCSTS true).deltaPartial_union_disjoint (xorCSTS_isCommutative true)
          {0, 1} (fun _ ↦ false) α hdisj
        rw [← hunion] at hadd
        have hs0 : (xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {0} =
            if α 0 then 1 else 0 := by
          rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
          cases α 0 <;> simp [xorCSTS_delta]
        have hs1 : (xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {1} =
            if α 1 then 1 else 0 := by
          rw [STS.deltaPartial_singleton, ite_eq_left (by simp), sts_f1_start, sts_f0_start]
          cases α 1 <;> simp [xorCSTS_delta]
        have hsub0 : (⟨(xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {0},
            (xorCSTS true).deltaPartial_mem_reachable _ _ _ _⟩ :
            {s // s ∈ (xorCSTS true).Reachable}) =
            ⟨(xorCSTS true).delta (if α 0 then [true] else []),
              (xorCSTS true).delta_mem_reachable _⟩ := by
          apply Subtype.ext; dsimp only; rw [hs0]
          cases α 0 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [xorCSTS_delta]; rfl)
        have hsub1 : (⟨(xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {1},
            (xorCSTS true).deltaPartial_mem_reachable _ _ _ _⟩ :
            {s // s ∈ (xorCSTS true).Reachable}) =
            ⟨(xorCSTS true).delta (if α 1 then [true] else []),
              (xorCSTS true).delta_mem_reachable _⟩ := by
          apply Subtype.ext; dsimp only; rw [hs1]
          cases α 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [xorCSTS_delta]; rfl)
        have hval : (xorCSTS true).deltaPartial {0, 1} (fun _ ↦ false) α {0, 1} =
            (xorCSTS true).delta
              ((if α 0 then [true] else []) ++ (if α 1 then [true] else [])) := by
          have := congrArg Subtype.val hadd
          dsimp only at this
          rw [this, hsub0, hsub1, STS.addState_delta]
        rw [hval, xorCSTS_mem_accepting_iff, xorCSTS_delta]
        cases α 0 <;> cases α 1 <;> decide
    have hbf := (dynamic_brute_force_model_counting xorOrMixedSystem (fun _ ↦ 2) xorOrOneSidedSTS
      xorOrOneSidedSTS_isCommutative (fun _ _ ↦ false) hdesc_1s (w := 2)
      (fun _ ↦ le_rfl) le_rfl hNice hWidth α₀ sbar₀).1
    have h1s := (one_sided_model_counting xorOrMixedSystem (fun _ ↦ 2) xorOrOneSidedSTS
      xorOrOneSidedSTS_isOneSided (fun _ _ ↦ false) hdesc_1s (w := 2)
      (fun _ ↦ le_rfl) le_rfl hNice hWidth α₀ sbar₀).1
    exact ⟨hbf.trans xorOrMixedSystem_modelCount, h1s.trans xorOrMixedSystem_modelCount⟩

end Witnesses

end Papers.arxiv_2502_00434
