module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Papers.arxiv_2507_18434.EulerianPolynomials

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import TauCeti.RingTheory.Derivation.Basic

/-!
# Exact Descent-Top Finsets and Combinatorial Eulerian Expansion

Formalization of exact descent-top finsets, value-insertion permutation bijections, and the
combinatorial expansion of the multivariate homogeneous and dehomogenized Eulerian polynomials
over symmetric groups from Section 1 and Section 6 of Alejandro González Nevado, *Guessing
sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly convex
sets* (`arXiv:2507.18434v1`), under standard Lean axioms.

## Main declarations

* **Exact descent-top finset**: `exactDescentTopSet`, `mem_exactDescentTopSet_iff`,
  `mem_descentTopSet_succ_iff`, `zero_not_mem_descentTopSet`, `zero_not_mem_ascentTopSet`,
  `exactDescentTopSet_eq_empty_of_zero_mem`.
* **Value-insertion bijections**: `insertValPerm`, `insertValPermEquiv`,
  `insertValPermEquiv_apply`.
* **Combinatorial Eulerian expansion**: `eulerianMultivariateHom_eq_sum_perm`,
  `eulerianMultivariate_eq_sum_perm`, `coeff_eulerianMultivariate_indicator`.

## Source correspondence

* `main.tex:247–250` & `main.tex:373–376` (Construction 1.5 & Definition 6.1):
  `exactDescentTopSet`, `eulerianMultivariateHom_eq_sum_perm`, `eulerianMultivariate_eq_sum_perm`,
  `coeff_eulerianMultivariate_indicator`.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### Exact Descent-Top Finsets and Adjacent-Pair Characterizations -/

section ExactDescentTop

/-- The finset $R(n, S) = \{\sigma \in \mathfrak{S}_{n+1} \mid \mathcal{DT}(\sigma) = S\}$ of
permutations of `Fin (n + 1)` whose descent-top finset is exactly $S$. -/
def exactDescentTopSet (n : ℕ) (S : Finset (Fin (n + 1))) :
    Finset (Equiv.Perm (Fin (n + 1))) :=
  Finset.univ.filter fun σ ↦ σ.descentTopSet = S

theorem exactDescentTopSet_def (n : ℕ) (S : Finset (Fin (n + 1))) :
    exactDescentTopSet n S = Finset.univ.filter fun σ ↦ σ.descentTopSet = S := by rfl

@[simp, grind =]
theorem mem_exactDescentTopSet_iff {n : ℕ} {S : Finset (Fin (n + 1))}
    {σ : Equiv.Perm (Fin (n + 1))} :
    σ ∈ exactDescentTopSet n S ↔ σ.descentTopSet = S := by
  simp [exactDescentTopSet_def]

/-- Adjacent-index characterization of membership in the descent-top finset of a permutation of
`Fin (n + 1)`. -/
theorem mem_descentTopSet_succ_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1)) :
    v ∈ σ.descentTopSet ↔ ∃ j : Fin n, σ j.castSucc = v ∧ σ j.succ < σ j.castSucc := by
  rw [Equiv.Perm.mem_descentTopSet_iff]
  refine ⟨fun ⟨i, h, hv, hlt⟩ ↦ ?_, fun ⟨j, hv, hlt⟩ ↦ ?_⟩
  · refine ⟨⟨i.val, Nat.lt_of_succ_lt_succ h⟩, ?_, ?_⟩
    · simpa [Fin.castSucc_mk] using hv
    · simpa [Fin.succ_mk, Fin.castSucc_mk] using hlt
  · exact ⟨j.castSucc, Nat.succ_lt_succ j.isLt, hv, hlt⟩

private lemma mem_ascentTopSet_succ_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1)) :
    v ∈ σ.ascentTopSet ↔ ∃ j : Fin n, σ j.succ = v ∧ σ j.castSucc < σ j.succ := by
  rw [Equiv.Perm.mem_ascentTopSet_iff]
  refine ⟨fun ⟨i, h, hv, hlt⟩ ↦ ?_, fun ⟨j, hv, hlt⟩ ↦ ?_⟩
  · refine ⟨⟨i.val, Nat.lt_of_succ_lt_succ h⟩, ?_, ?_⟩
    · simpa [Fin.succ_mk] using hv
    · simpa [Fin.succ_mk, Fin.castSucc_mk] using hlt
  · exact ⟨j.castSucc, Nat.succ_lt_succ j.isLt, hv, hlt⟩

/-- The minimum value `0 : Fin (n + 1)` is never a descent top of any permutation. -/
theorem zero_not_mem_descentTopSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ σ.descentTopSet := by
  rw [mem_descentTopSet_succ_iff]
  rintro ⟨j, h0, hlt⟩
  rw [h0] at hlt
  exact Fin.not_lt_zero _ hlt

/-- The minimum value `0 : Fin (n + 1)` is never an ascent top of any permutation. -/
theorem zero_not_mem_ascentTopSet {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (0 : Fin (n + 1)) ∉ σ.ascentTopSet := by
  rw [mem_ascentTopSet_succ_iff]
  rintro ⟨j, h0, hlt⟩
  rw [h0] at hlt
  exact Fin.not_lt_zero _ hlt

/-- Whenever `0 ∈ S`, no permutation of `Fin (n + 1)` has descent-top set equal to `S`. -/
theorem exactDescentTopSet_eq_empty_of_zero_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) : exactDescentTopSet n S = ∅ := by
  rw [exactDescentTopSet_def, Finset.filter_eq_empty_iff]
  intro σ _ heq
  exact zero_not_mem_descentTopSet σ (heq ▸ h0)

end ExactDescentTop

/-! ### Value-Insertion Permutations on `Fin (m + 2)` -/

section InsertionBijection

/-- Inserts a fresh value `v : Fin (m + 2)` at position `p : Fin (m + 2)` into a permutation `e` of
`Fin (m + 1)` embedded via an injection `f` avoiding `v`. -/
noncomputable def insertValPerm {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) (p : Fin (m + 2))
    (e : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (p.insertNth (α := fun _ ↦ Fin (m + 2)) v (f ∘ e)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, rfl⟩
    induction i using Fin.succAboveCases p with
    | x =>
      induction j using Fin.succAboveCases p with
      | x => rfl
      | p j =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h.symm (hf (e j))
    | p i =>
      induction j using Fin.succAboveCases p with
      | x =>
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h (hf (e i))
      | p j =>
        simp only [Fin.insertNth_apply_succAbove, Function.comp_apply,
          EmbeddingLike.apply_eq_iff_eq] at h
        rw [h]

@[simp]
theorem insertValPerm_apply_same {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) (p : Fin (m + 2))
    (e : Equiv.Perm (Fin (m + 1))) :
    insertValPerm v f hf p e p = v := by
  rw [insertValPerm, Equiv.coe_ofBijective]
  exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) p v (f ∘ e)

@[simp]
theorem insertValPerm_apply_succAbove {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) (p : Fin (m + 2))
    (e : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    insertValPerm v f hf p e (p.succAbove j) = f (e j) := by
  rw [insertValPerm, Equiv.coe_ofBijective]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 2)) p v (f ∘ e) j

/-- Evaluates `insertValPerm` strictly to the left of the insertion position `p`. -/
theorem insertValPerm_apply_castSucc_of_lt {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) {p : Fin (m + 2)}
    (e : Equiv.Perm (Fin (m + 1))) {r : Fin (m + 1)} (hr : r.castSucc < p) :
    insertValPerm v f hf p e r.castSucc = f (e r) := by
  rw [← Fin.succAbove_of_castSucc_lt p r hr, insertValPerm_apply_succAbove]

/-- Evaluates `insertValPerm` strictly to the right of the insertion position `p`. -/
theorem insertValPerm_apply_succ_of_le {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) {p : Fin (m + 2)}
    (e : Equiv.Perm (Fin (m + 1))) {r : Fin (m + 1)} (hr : p ≤ r.castSucc) :
    insertValPerm v f hf p e r.succ = f (e r) := by
  rw [← Fin.succAbove_of_le_castSucc p r hr, insertValPerm_apply_succAbove]

/-- Bijection `Fin (m + 2) × Perm (Fin (m + 1)) ≃ Perm (Fin (m + 2))` given by inserting `v` at
each position `p : Fin (m + 2)`. -/
noncomputable def insertValPermEquiv {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v) :
    Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Function.uncurry (insertValPerm v f hf)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p, e⟩ ⟨p', e'⟩ h ↦ ?_, ?_⟩
    · have hp : p = p' := by
        have h1 := congr($h p)
        simp only [Function.uncurry_apply_pair, insertValPerm_apply_same] at h1
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        rw [← hj, insertValPerm_apply_succAbove] at h1
        exact hf (e' j) h1.symm
      subst hp
      refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
      have hj := congr($h (p.succAbove j))
      simpa only [Function.uncurry_apply_pair, insertValPerm_apply_succAbove,
        EmbeddingLike.apply_eq_iff_eq] using hj
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
        Nat.factorial_succ (m + 1)]

@[simp]
theorem insertValPermEquiv_apply {m : ℕ} (v : Fin (m + 2))
    (f : Fin (m + 1) ↪ Fin (m + 2)) (hf : ∀ x, f x ≠ v)
    (pe : Fin (m + 2) × Equiv.Perm (Fin (m + 1))) :
    insertValPermEquiv v f hf pe = insertValPerm v f hf pe.1 pe.2 := by
  rw [insertValPermEquiv, Equiv.coe_ofBijective]
  rfl

end InsertionBijection

/-! ### Combinatorial Expansion of Multivariate Eulerian Polynomials -/

section CombinatorialEulerian

private def stepTopVar {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) : Fin n ⊕ Fin n :=
  if h : σ j.succ < σ j.castSucc then
    Sum.inl ((σ j.castSucc).pred (by intro h0; rw [h0] at h; exact Fin.not_lt_zero _ h))
  else
    Sum.inr ((σ j.succ).pred (by
      intro h0
      have hlt : σ j.castSucc < σ j.succ :=
        lt_of_le_of_ne (le_of_not_gt h) (σ.injective.ne Fin.castSucc_lt_succ.ne)
      rw [h0] at hlt; exact Fin.not_lt_zero _ hlt))

private lemma stepTopVar_injective {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (stepTopVar σ) := by
  intro j₁ j₂ heq
  dsimp only [stepTopVar] at heq
  by_cases h1 : σ j₁.succ < σ j₁.castSucc <;> by_cases h2 : σ j₂.succ < σ j₂.castSucc
  · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
    injection heq with hinj
    have hsucc := congrArg Fin.succ hinj
    rw [Fin.succ_pred, Fin.succ_pred] at hsucc
    exact Fin.castSucc_injective n (σ.injective hsucc)
  · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at heq
    nomatch heq
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
    nomatch heq
  · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] at heq
    injection heq with hinj
    have hsucc := congrArg Fin.succ hinj
    rw [Fin.succ_pred, Fin.succ_pred] at hsucc
    exact Fin.succ_injective n (σ.injective hsucc)

private lemma image_stepTopVar_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Finset.univ.image (stepTopVar σ) =
      (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ σ.descentTopSet).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun i : Fin n ↦ i.succ ∈ σ.ascentTopSet).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
    Finset.mem_filter, Function.Embedding.coeFn_mk]
  rcases v with i | i
  · simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right,
      mem_descentTopSet_succ_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hv, hlt⟩ ↦ ⟨j, ?_⟩⟩
    · dsimp only [stepTopVar] at hj
      by_cases hlt : σ j.succ < σ j.castSucc
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hj
        injection hj with hi
        refine ⟨j, ?_, hlt⟩
        rw [← hi, Fin.succ_pred]
      · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hj
        nomatch hj
    · dsimp only [stepTopVar]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      congr 1
      exact Fin.succ_injective n (by rw [Fin.succ_pred, hv])
  · simp only [reduceCtorEq, and_false, exists_false, Sum.inr.injEq, false_or, exists_eq_right,
      mem_ascentTopSet_succ_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hv, hlt⟩ ↦ ⟨j, ?_⟩⟩
    · dsimp only [stepTopVar] at hj
      by_cases hlt : σ j.succ < σ j.castSucc
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hj
        nomatch hj
      · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hj
        injection hj with hi
        have hlt' : σ j.castSucc < σ j.succ :=
          lt_of_le_of_ne (le_of_not_gt hlt) (σ.injective.ne Fin.castSucc_lt_succ.ne)
        refine ⟨j, ?_, hlt'⟩
        rw [← hi, Fin.succ_pred]
    · dsimp only [stepTopVar]
      rw [dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hlt))]
      congr 1
      exact Fin.succ_injective n (by rw [Fin.succ_pred, hv])

private lemma prod_stepTopVar_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (∏ j : Fin n, MvPolynomial.X (R := ℝ) (stepTopVar σ j)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.descentTopSet),
          MvPolynomial.X (Sum.inl i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.ascentTopSet),
          MvPolynomial.X (Sum.inr i)) := by
  have himg := image_stepTopVar_eq σ
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n ↦ i.succ ∈ σ.descentTopSet).map
        ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ.filter fun i : Fin n ↦ i.succ ∈ σ.ascentTopSet).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨i1, _, rfl⟩
    rcases Finset.mem_map.mp hv2 with ⟨i2, _, h⟩
    nomatch h
  rw [← Finset.prod_image (f := fun v ↦ MvPolynomial.X (R := ℝ) v)
      (fun j1 _ j2 _ h ↦ stepTopVar_injective σ h),
    himg, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

private noncomputable def insertMaxPerm {m : ℕ} (p : Fin (m + 2))
    (e : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
  insertValPerm (Fin.last (m + 1)) Fin.castSuccEmb (fun x ↦ (Fin.castSucc_lt_last x).ne) p e

private lemma stepTopVar_of_castSucc_pair {m : ℕ} {τ : Equiv.Perm (Fin (m + 2))}
    {σ : Equiv.Perm (Fin (m + 1))} {j : Fin (m + 1)} {i : Fin m}
    (h1 : τ j.castSucc = (σ i.castSucc).castSucc) (h2 : τ j.succ = (σ i.succ).castSucc) :
    stepTopVar τ j = Sum.map Fin.castSucc Fin.castSucc (stepTopVar σ i) := by
  have pred_castSucc : ∀ {u : Fin (m + 1)} (hu : u ≠ 0) (hu' : u.castSucc ≠ 0),
      u.castSucc.pred hu' = (u.pred hu).castSucc := fun {u} hu hu' ↦
    Fin.succ_injective (m + 1) (by rw [Fin.succ_pred, Fin.succ_castSucc, Fin.succ_pred])
  dsimp only [stepTopVar]
  by_cases hlt : σ i.succ < σ i.castSucc
  · have hlt' : τ j.succ < τ j.castSucc := by
      rw [h1, h2]; exact Fin.castSucc_lt_castSucc_iff.mpr hlt
    rw [dite_eq_left_of_eq_true (eq_true hlt'), dite_eq_left_of_eq_true (eq_true hlt)]
    simp only [Sum.map_inl, Sum.inl.injEq]
    have hne : σ i.castSucc ≠ 0 := by intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
    have hpred : (τ j.castSucc).pred (by intro h0; rw [h0] at hlt'; exact Fin.not_lt_zero _ hlt') =
        (σ i.castSucc).castSucc.pred (by simpa using hne) := by congr 1
    exact hpred.trans (pred_castSucc hne _)
  · have hlt' : ¬ τ j.succ < τ j.castSucc := by
      rw [h1, h2]; exact fun h ↦ hlt (Fin.castSucc_lt_castSucc_iff.mp h)
    rw [dite_eq_right_of_eq_false (eq_false hlt'), dite_eq_right_of_eq_false (eq_false hlt)]
    simp only [Sum.map_inr, Sum.inr.injEq]
    have hne : σ i.succ ≠ 0 := by
      intro h0
      have hgt : σ i.castSucc < σ i.succ :=
        lt_of_le_of_ne (le_of_not_gt hlt) (σ.injective.ne Fin.castSucc_lt_succ.ne)
      rw [h0] at hgt; exact Fin.not_lt_zero _ hgt
    have hpred : (τ j.succ).pred (by
          intro h0
          have hgt : τ j.castSucc < τ j.succ :=
            lt_of_le_of_ne (le_of_not_gt hlt') (τ.injective.ne Fin.castSucc_lt_succ.ne)
          rw [h0] at hgt; exact Fin.not_lt_zero _ hgt) =
        (σ i.succ).castSucc.pred (by simpa using hne) := by congr 1
    exact hpred.trans (pred_castSucc hne _)

private lemma prod_insertMaxPerm_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (∏ j : Fin (m + 1),
        MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm (Fin.last (m + 1)) σ) j)) =
      MvPolynomial.X (Sum.inr (Fin.last m)) *
        MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i)) := by
  rw [Fin.prod_univ_castSucc, mul_comm, map_prod]
  congr 1
  · have h1 : insertMaxPerm (Fin.last (m + 1)) σ (Fin.last m).castSucc =
        (σ (Fin.last m)).castSucc :=
      insertValPerm_apply_castSucc_of_lt _ _ _ _ (Fin.castSucc_lt_last _)
    have h2 : insertMaxPerm (Fin.last (m + 1)) σ (Fin.last m).succ = Fin.last (m + 1) := by
      rw [Fin.succ_last]; exact insertValPerm_apply_same _ _ _ _ _
    have hnotlt : ¬ insertMaxPerm (Fin.last (m + 1)) σ (Fin.last m).succ <
        insertMaxPerm (Fin.last (m + 1)) σ (Fin.last m).castSucc := by
      rw [h1, h2]; exact not_lt_of_ge (Fin.le_last _)
    dsimp only [stepTopVar]
    rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
    congr 2
    exact Fin.succ_injective (m + 1) (by rw [Fin.succ_pred, h2, Fin.succ_last])
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.rename_X]
    congr 1
    refine stepTopVar_of_castSucc_pair ?_ ?_
    · exact insertValPerm_apply_castSucc_of_lt _ _ _ _ (Fin.castSucc_lt_last _)
    · rw [← Fin.castSucc_succ]
      exact insertValPerm_apply_castSucc_of_lt _ _ _ _ (Fin.castSucc_lt_last _)

private lemma prod_insertMaxPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (∏ j : Fin (m + 1), MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm 0 σ) j)) =
      MvPolynomial.X (Sum.inl (Fin.last m)) *
        MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i)) := by
  rw [Fin.prod_univ_succ, map_prod]
  congr 1
  · have h1 : insertMaxPerm 0 σ (0 : Fin (m + 1)).castSucc = Fin.last (m + 1) :=
      insertValPerm_apply_same _ _ _ _ _
    have h2 : insertMaxPerm 0 σ (0 : Fin (m + 1)).succ = (σ 0).castSucc :=
      insertValPerm_apply_succ_of_le _ _ _ _ (Fin.zero_le _)
    have hlt : insertMaxPerm 0 σ (0 : Fin (m + 1)).succ <
        insertMaxPerm 0 σ (0 : Fin (m + 1)).castSucc := by
      rw [h1, h2]; exact Fin.castSucc_lt_last _
    dsimp only [stepTopVar]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.rename_X]
    congr 1
    refine stepTopVar_of_castSucc_pair ?_ ?_
    · rw [Fin.castSucc_succ]
      exact insertValPerm_apply_succ_of_le _ _ _ _ (Fin.zero_le _)
    · exact insertValPerm_apply_succ_of_le _ _ _ _ (Fin.zero_le _)

private lemma prod_insertMaxPerm_mid {m : ℕ} (k : Fin m) (σ : Equiv.Perm (Fin (m + 1))) :
    (∏ j : Fin (m + 1), MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm k.succ.castSucc σ) j)) =
      MvPolynomial.X (Sum.inl (Fin.last m)) * MvPolynomial.X (Sum.inr (Fin.last m)) *
        MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (∏ i ∈ Finset.univ.erase k, MvPolynomial.X (R := ℝ) (stepTopVar σ i)) := by
  classical
  let emb : Fin m → Fin (m + 1) := fun i ↦ if i < k then i.castSucc else i.succ
  have hemb_inj : Set.InjOn emb (Finset.univ.erase k) := by
    intro i1 hi1 i2 hi2 heq
    have hne1 : i1 ≠ k := (Finset.mem_erase.mp hi1).1
    have hne2 : i2 ≠ k := (Finset.mem_erase.mp hi2).1
    dsimp only [emb] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.castSucc_injective m heq
    · exfalso; have := congrArg Fin.val heq; simp at this; omega
    · exfalso; have := congrArg Fin.val heq; simp at this; omega
    · exact Fin.succ_injective m heq
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert k.succ (insert k.castSucc ((Finset.univ.erase k).image emb)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, true_iff,
      and_true]
    rcases lt_trichotomy j.val k.val with hlt | heq | hgt
    · right; right
      refine ⟨⟨j.val, lt_trans hlt k.isLt⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · dsimp only [emb]
        rw [ite_eq_left (Fin.mk_lt_of_lt_val hlt)]
        ext; rfl
    · right; left; ext; exact heq
    · by_cases heq1 : j.val = k.val + 1
      · left; ext; exact heq1
      · right; right
        refine ⟨⟨j.val - 1, by omega⟩, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · dsimp only [emb]
          have hnotlt : ¬ (⟨j.val - 1, by omega⟩ : Fin m) < k := by
            rw [Fin.lt_def]; dsimp; omega
          rw [ite_eq_right hnotlt]
          ext; simp; omega
  have hk_not_in1 : k.succ ∉ insert k.castSucc ((Finset.univ.erase k).image emb) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, not_or, not_exists, not_and]
    refine ⟨Fin.castSucc_lt_succ.ne.symm, fun i hik h ↦ ?_⟩
    dsimp only [emb] at h
    split_ifs at h with hlt
    · have := congrArg Fin.val h; simp at this; omega
    · exact hik (Fin.succ_injective m h)
  have hk_not_in2 : k.castSucc ∉ (Finset.univ.erase k).image emb := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro i hik h
    dsimp only [emb] at h
    split_ifs at h with hlt
    · exact hlt.ne (Fin.castSucc_injective m h)
    · have := congrArg Fin.val h; simp at this; omega
  rw [show (∏ j : Fin (m + 1),
      MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm k.succ.castSucc σ) j)) =
      ∏ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm k.succ.castSucc σ) j) by rfl,
    huniv, Finset.prod_insert hk_not_in1, Finset.prod_insert hk_not_in2,
    Finset.prod_image hemb_inj, ← mul_assoc, map_prod]
  congr 1
  · congr 1
    · have h1 : insertMaxPerm k.succ.castSucc σ k.succ.castSucc = Fin.last (m + 1) :=
        insertValPerm_apply_same _ _ _ _ _
      have h2 : insertMaxPerm k.succ.castSucc σ k.succ.succ = (σ k.succ).castSucc :=
        insertValPerm_apply_succ_of_le _ _ _ _ le_rfl
      have hlt : insertMaxPerm k.succ.castSucc σ k.succ.succ <
          insertMaxPerm k.succ.castSucc σ k.succ.castSucc := by
        rw [h1, h2]; exact Fin.castSucc_lt_last _
      dsimp only [stepTopVar]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      congr 2
      exact Fin.succ_injective (m + 1) (by rw [Fin.succ_pred, h1, Fin.succ_last])
    · have h1 : insertMaxPerm k.succ.castSucc σ k.castSucc.castSucc = (σ k.castSucc).castSucc :=
        insertValPerm_apply_castSucc_of_lt _ _ _ _
          (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
      have h2 : insertMaxPerm k.succ.castSucc σ k.castSucc.succ = Fin.last (m + 1) := by
        rw [Fin.succ_castSucc]; exact insertValPerm_apply_same _ _ _ _ _
      have hnotlt : ¬ insertMaxPerm k.succ.castSucc σ k.castSucc.succ <
          insertMaxPerm k.succ.castSucc σ k.castSucc.castSucc := by
        rw [h1, h2]; exact not_lt_of_ge (Fin.le_last _)
      dsimp only [stepTopVar]
      rw [dite_eq_right_of_eq_false (eq_false hnotlt)]
      congr 2
      exact Fin.succ_injective (m + 1) (by rw [Fin.succ_pred, h2, Fin.succ_last])
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [MvPolynomial.rename_X]
    congr 1
    dsimp only [emb]
    split_ifs with hlt
    · refine stepTopVar_of_castSucc_pair ?_ ?_
      · exact insertValPerm_apply_castSucc_of_lt _ _ _ _
          (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ_iff.mpr hlt.le))
      · rw [← Fin.castSucc_succ]
        exact insertValPerm_apply_castSucc_of_lt _ _ _ _
          (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hlt))
    · have hgt : k < i := lt_of_le_of_ne (le_of_not_gt hlt) hik.symm
      refine stepTopVar_of_castSucc_pair ?_ ?_
      · rw [Fin.castSucc_succ]
        exact insertValPerm_apply_succ_of_le _ _ _ _
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hgt))
      · exact insertValPerm_apply_succ_of_le _ _ _ _
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hgt.le))

private lemma sum_pderiv_prod_stepTopVar {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (∑ v : Fin m ⊕ Fin m,
        MvPolynomial.pderiv v (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i))) =
      ∑ k : Fin m, ∏ i ∈ Finset.univ.erase k, MvPolynomial.X (R := ℝ) (stepTopVar σ i) := by
  classical
  have hleib : ∀ v : Fin m ⊕ Fin m,
      MvPolynomial.pderiv v (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i)) =
        ∑ k : Fin m,
          (∏ i ∈ Finset.univ.erase k, MvPolynomial.X (R := ℝ) (stepTopVar σ i)) *
            MvPolynomial.pderiv v (MvPolynomial.X (R := ℝ) (stepTopVar σ k)) := fun v ↦ by
    simpa [smul_eq_mul] using
      (MvPolynomial.pderiv v).leibniz_prod Finset.univ
        (fun i : Fin m ↦ MvPolynomial.X (R := ℝ) (stepTopVar σ i))
  simp_rw [hleib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsum1 : (∑ v : Fin m ⊕ Fin m,
      MvPolynomial.pderiv v (MvPolynomial.X (R := ℝ) (stepTopVar σ k))) = 1 := by
    rw [Finset.sum_eq_single (stepTopVar σ k)]
    · simp
    · intro v _ hv; simp [MvPolynomial.pderiv_X, hv.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum1, mul_one]

/-- **Combinatorial expansion of `eulerianMultivariateHom`**: the $n$-th multivariate homogeneous
Eulerian polynomial equals the generating sum over `Perm (Fin (n + 1))` tagging descent tops with
$x$-variables and ascent tops with $y$-variables. -/
theorem eulerianMultivariateHom_eq_sum_perm (n : ℕ) :
    eulerianMultivariateHom n =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.descentTopSet),
            MvPolynomial.X (Sum.inl i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.ascentTopSet),
            MvPolynomial.X (Sum.inr i)) := by
  simp_rw [← prod_stepTopVar_eq]
  induction n with
  | zero => simp [Finset.univ_unique]
  | succ m ih =>
    rw [eulerianMultivariateHom_succ]; dsimp only
    have hsum_pd :
        (∑ i : Fin m,
          (MvPolynomial.pderiv (Sum.inl i.castSucc)
              (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                (eulerianMultivariateHom m)) +
            MvPolynomial.pderiv (Sum.inr i.castSucc)
              (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                (eulerianMultivariateHom m)))) =
          MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
            (∑ v : Fin m ⊕ Fin m, MvPolynomial.pderiv v (eulerianMultivariateHom m)) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinj : Function.Injective
          (Sum.map (Fin.castSucc (n := m)) (Fin.castSucc (n := m))) :=
        (Fin.castSucc_injective m).sumMap (Fin.castSucc_injective m)
      have hp1 : ∀ w : Fin m ⊕ Fin m,
          MvPolynomial.pderiv (Sum.map Fin.castSucc Fin.castSucc w)
              (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
                (eulerianMultivariateHom m)) =
            MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
              (MvPolynomial.pderiv w (eulerianMultivariateHom m)) := fun w ↦ by
        rw [← MvPolynomial.multiPDeriv_single_one, ← MvPolynomial.multiPDeriv_single_one,
          ← Finsupp.mapDomain_single, MvPolynomial.multiPDeriv_rename hinj]
      rw [map_add]
      exact congrArg₂ (· + ·) (hp1 (Sum.inl i)) (hp1 (Sum.inr i))
    rw [hsum_pd, ih]
    simp_rw [map_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    let eqv := insertValPermEquiv (Fin.last (m + 1)) Fin.castSuccEmb
      (fun x ↦ (Fin.castSucc_lt_last x).ne)
    rw [← eqv.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [eqv]
    change _ = ∑ p : Fin (m + 2),
      ∏ j : Fin (m + 1), MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm p σ) j)
    have hrw_sum :
        (∑ v : Fin m ⊕ Fin m,
          MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
            (MvPolynomial.pderiv v (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i)))) =
          MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
            (∑ v : Fin m ⊕ Fin m,
              MvPolynomial.pderiv v (∏ i : Fin m, MvPolynomial.X (R := ℝ) (stepTopVar σ i))) :=
      (map_sum _ _ _).symm
    rw [hrw_sum, Fin.sum_univ_castSucc, prod_insertMaxPerm_last, Fin.sum_univ_succ,
      Fin.castSucc_zero, prod_insertMaxPerm_zero, sum_pderiv_prod_stepTopVar, map_sum,
      Finset.mul_sum]
    have hmid : (∑ k : Fin m,
        MvPolynomial.X (Sum.inl (Fin.last m)) * MvPolynomial.X (Sum.inr (Fin.last m)) *
          MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
            (∏ i ∈ Finset.univ.erase k, MvPolynomial.X (R := ℝ) (stepTopVar σ i))) =
        ∑ k : Fin m,
          ∏ j : Fin (m + 1),
            MvPolynomial.X (R := ℝ) (stepTopVar (insertMaxPerm k.succ.castSucc σ) j) :=
      Finset.sum_congr rfl fun k _ ↦ (prod_insertMaxPerm_mid k σ).symm
    rw [hmid]
    ring

/-- **Combinatorial expansion of `eulerianMultivariate`**: the $n$-th dehomogenized multivariate
Eulerian polynomial equals the descent-top generating polynomial over `Perm (Fin (n + 1))`. -/
theorem eulerianMultivariate_eq_sum_perm (n : ℕ) :
    eulerianMultivariate n =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.descentTopSet),
          MvPolynomial.X i := by
  rw [eulerianMultivariate_def, eulerianMultivariateHom_eq_sum_perm, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_prod, map_prod]
  simp

/-- The squarefree coefficient of $\prod_{i \in S} X_i$ in `eulerianMultivariate n` equals the
cardinality of `exactDescentTopSet n (S.map (Fin.succEmb n))`. -/
theorem coeff_eulerianMultivariate_indicator (n : ℕ) (S : Finset (Fin n)) :
    (eulerianMultivariate n).coeff (∑ i ∈ S, Finsupp.single i 1) =
      ((exactDescentTopSet n (S.map (Fin.succEmb n))).card : ℝ) := by
  classical
  have hmon : ∀ T : Finset (Fin n),
      (∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)) =
        MvPolynomial.monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  have heval : ∀ (T : Finset (Fin n)) (j : Fin n),
      (∑ i ∈ T, Finsupp.single i (1 : ℕ)) j = if j ∈ T then 1 else 0 := by
    intro T j
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja, Ne.symm hja]
  have hinj : ∀ T₁ T₂ : Finset (Fin n),
      (∑ i ∈ T₁, Finsupp.single i (1 : ℕ)) = ∑ i ∈ T₂, Finsupp.single i (1 : ℕ) → T₁ = T₂ := by
    intro T₁ T₂ h
    ext j
    have hj := DFunLike.congr_fun h j
    rw [heval, heval] at hj
    by_cases h1 : j ∈ T₁ <;> by_cases h2 : j ∈ T₂ <;> simp [h1, h2] at hj ⊢
  rw [eulerianMultivariate_eq_sum_perm, MvPolynomial.coeff_sum]
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  have hset_eq : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.succ ∈ σ.descentTopSet),
          Finsupp.single i (1 : ℕ)) = ∑ i ∈ S, Finsupp.single i 1 ↔
        σ.descentTopSet = S.map (Fin.succEmb n) := by
    intro σ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hT := hinj _ _ h
      ext v
      refine Fin.cases ?_ (fun i ↦ ?_) v
      · simp [zero_not_mem_descentTopSet σ]
      · have hi := congrArg (i ∈ ·) hT
        simpa using hi
    · congr 1
      ext i
      simp [h]
  simp_rw [hset_eq]
  rw [exactDescentTopSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : σ.descentTopSet = S.map (Fin.succEmb n) <;> simp [h]

end CombinatorialEulerian

end Papers.arxiv_2507_18434
