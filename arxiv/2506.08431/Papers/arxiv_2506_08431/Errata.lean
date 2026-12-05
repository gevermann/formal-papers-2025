module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08431.FiniteTopologies

import Papers.arxiv_2506_08431.SoftlyNormal

/-!
# Counterexamples for Source Discrepancies (`arXiv:2506.08431v1`)

Machine-checked counterexamples on genuine `TopologicalSpace` instances refuting the
discrepancies documented in `Papers/arxiv-2506.08431/README.md` (`## Formalization Notes`) for
`arXiv:2506.08431v1`:

1. **Example 2.8 (line 144)**: on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`, `{0, 1}` is
   not $\pi g\widehat{D}$-closed.
2. **Example 2.15(2) (line 177)**: on the same `Fin 3` space, `{0}` is not $g$-closed, whereas
   `{1, 2}` is $g$-closed.
3. **Proposition 2.12 proof step (line 164)**: on indiscrete `Fin 2`, `{0}` is $w$-closed with
   `preClosure {0} = {0}` strictly smaller than `closure {0} = univ` (and on `Fin 4` with opens
   `{∅, {2}, {0, 2}, {0, 1, 2}, {2, 3}, {0, 2, 3}, univ}`, `closure {0} = {0, 1}` is not
   contained in `preClosure {0} = {0}`).
4. **Remark 3.6, Example 3.9, and Example 3.11 (lines 204–229)**:
   - Weak $\pi g\widehat{D}$-normality implications are reversible on every topological space.
   - In Example 3.9 (`Fin 3`, opens `{∅, {0}, {0, 1}, {0, 2}, univ}`), the space is
     `IsPiGDHatNormal`, and both `{1}` and `{2}` are $\pi g\widehat{D}$-open.
   - The printed family in Example 3.11 omits `{0} ∪ {3} = {0, 3}`, so it is not closed under
     binary unions.
5. **Theorem 3.14 necessity direction (line 273)**: connected `Fin 5` space that is
   `IsSoftlyPiGDHatNormal` and admits disjoint closed $\pi$-closed `{0, 1}` and regular closed
   `{2, 3}`, yet every continuous function `f : Fin 5 → Set.Icc (0 : ℝ) 1` is constant.
6. **Lemma 3.17 (line 285)**: on `Fin 4` with opens `{∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3},
   {1, 2, 3}, univ}`, `M = {0, 1, 2}` is regular closed and `A = {0, 3}` is
   $\pi g\widehat{D}$-open, yet `Subtype.val ⁻¹' A` is not $\pi g\widehat{D}$-open in `M`.
7. **Example 4.3 (line 349)**: on `(Fin 4, τ)` and `(Fin 4, σ)` of Example 4.3, `{0}` is
   $\pi g\widehat{D}$-closed in `σ` and `id` is $\pi g\widehat{D}$-closed.
8. **Theorem 4.4 (line 353)**: on `Fin 4`, `id` is almost $\pi$-continuous and
   $\pi g\widehat{D}$-closed, and `{0, 3}` is $\pi g\widehat{D}$-closed in domain but not
   codomain (repaired sharp positive theorems in `Maps.lean`:
   `isPiGDHatClosed_image_of_isAlmostPiContinuous_of_isPiGClosed` and
   `isPiGDHatClosed_image_of_dHatClosure`).
9. **Lemma 5.2 backward direction (line 377)**: on `Fin 4` with opens
   `{∅, {1}, {3}, {1, 3}, {1, 2, 3}, univ}`, `A = {0, 2}` satisfies `piGDHatInterior A = A`
   (so every closed subset `F ⊆ A` satisfies `F ⊆ piGDHatInterior A`), yet `¬ IsPiGDHatOpen A`.

## Source correspondence

Corresponds item-by-item to `Papers/arxiv-2506.08431/README.md` (`## Formalization Notes`) and
`main.tex` (`arXiv:2506.08431v1`).
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Finite preorder relations for errata witnesses -/

section Relations

/-- Preorder on `Fin 3` with opens `{∅, {0}, {1}, {0, 1}, univ}`. -/
@[expose] def relErr28 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 2 ∧ (y = 0 ∨ y = 1)))

/-- Indiscrete preorder on `Fin 2`. -/
@[expose] def relErr212Indisc : Fin 2 → Fin 2 → Bool := fun _ _ ↦ true

/-- `Fin 4` preorder with opens `{∅, {2}, {0, 2}, {0, 1, 2}, {2, 3}, {0, 2, 3}, univ}`. -/
@[expose] def relErr212Fin4 : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ (y = 0 ∨ y = 2)) ∨ (x = 3 ∧ y = 2))

/-- Preorder on `Fin 3` with opens `{∅, {0}, {0, 1}, {0, 2}, univ}`. -/
@[expose] def relErr39 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (y = 0 ∧ (x = 1 ∨ x = 2)))

/-- `Fin 5` preorder with edges `1 → 0, 4` and `3 → 2, 4`. -/
@[expose] def relErr314 : Fin 5 → Fin 5 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 4)) ∨ (x = 3 ∧ (y = 2 ∨ y = 4)))

/-- `Fin 4` preorder with edges `0 → 1, 2, 3`. -/
@[expose] def relErr317 : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)))

/-- `Fin 3` subspace preorder with edges `0 → 1, 2`. -/
@[expose] def relErr317M : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2)))

/-- Preorder `τ` on `Fin 4` with edges `0 → 1, 3` and `1 ↔ 3`. -/
@[expose] def relErr43Tau : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1))

/-- Preorder `σ` on `Fin 4` with edges `1 → 0, 2, 3` and `2 → 3`. -/
@[expose] def relErr43Sigma : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) ∨ (x = 2 ∧ y = 3))

/-- `Fin 4` preorder with edges `1 → 2, 3`. -/
@[expose] def relErr44Tau : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ (y = 2 ∨ y = 3)))

/-- `Fin 4` preorder with edges `0 → 1, 2, 3` and `2 → 1, 3`. -/
@[expose] def relErr52 : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 2 ∧ (y = 1 ∨ y = 3)))

private lemma relErr28_refl : ∀ x : Fin 3, relErr28 x x = true := by decide
private lemma relErr28_trans :
    ∀ x y z : Fin 3, relErr28 x y = true → relErr28 y z = true →
      relErr28 x z = true := by decide
private lemma relErr212Indisc_refl : ∀ x : Fin 2, relErr212Indisc x x = true := by decide
private lemma relErr212Indisc_trans :
    ∀ x y z : Fin 2, relErr212Indisc x y = true → relErr212Indisc y z = true →
      relErr212Indisc x z = true := by decide
private lemma relErr212Fin4_refl : ∀ x : Fin 4, relErr212Fin4 x x = true := by decide
private lemma relErr212Fin4_trans :
    ∀ x y z : Fin 4, relErr212Fin4 x y = true → relErr212Fin4 y z = true →
      relErr212Fin4 x z = true := by decide
private lemma relErr39_refl : ∀ x : Fin 3, relErr39 x x = true := by decide
private lemma relErr39_trans :
    ∀ x y z : Fin 3, relErr39 x y = true → relErr39 y z = true →
      relErr39 x z = true := by decide
private lemma relErr314_refl : ∀ x : Fin 5, relErr314 x x = true := by decide
private lemma relErr314_trans :
    ∀ x y z : Fin 5, relErr314 x y = true → relErr314 y z = true →
      relErr314 x z = true := by decide
private lemma relErr317_refl : ∀ x : Fin 4, relErr317 x x = true := by decide
private lemma relErr317_trans :
    ∀ x y z : Fin 4, relErr317 x y = true → relErr317 y z = true →
      relErr317 x z = true := by decide
private lemma relErr317M_refl : ∀ x : Fin 3, relErr317M x x = true := by decide
private lemma relErr317M_trans :
    ∀ x y z : Fin 3, relErr317M x y = true → relErr317M y z = true →
      relErr317M x z = true := by decide
private lemma relErr43Sigma_refl : ∀ x : Fin 4, relErr43Sigma x x = true := by decide
private lemma relErr43Sigma_trans :
    ∀ x y z : Fin 4, relErr43Sigma x y = true → relErr43Sigma y z = true →
      relErr43Sigma x z = true := by decide
private lemma relErr44Tau_refl : ∀ x : Fin 4, relErr44Tau x x = true := by decide
private lemma relErr44Tau_trans :
    ∀ x y z : Fin 4, relErr44Tau x y = true → relErr44Tau y z = true →
      relErr44Tau x z = true := by decide
private lemma relErr52_refl : ∀ x : Fin 4, relErr52 x x = true := by decide
private lemma relErr52_trans :
    ∀ x y z : Fin 4, relErr52 x y = true → relErr52 y z = true →
      relErr52 x z = true := by decide

end Relations

/-! ### Compiled-source discrepancy counterexamples -/

section Counterexamples

/-- On the `Fin 3` topology `{∅, {0}, {1}, {0, 1}, univ}`, the set `{0, 1}` is not
$\pi g\widehat{D}$-closed. -/
theorem erratum_ex2_8_not_isPiGDHatClosed :
    let _ := topologyOfPreorder (fun x y ↦ relErr28 x y = true)
    ¬ IsPiGDHatClosed ({0, 1} : Set (Fin 3)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr28 x y = true)
  let A : Finset (Fin 3) := {0, 1}
  have hcoe : (A : Set (Fin 3)) = {0, 1} := by simp [A]
  rw [← hcoe, ← isPiGDHatClosedB_eq_true_iff relErr28_refl relErr28_trans]
  decide

/-- On the `Fin 3` topology `{∅, {0}, {1}, {0, 1}, univ}`, `{0}` is not $g$-closed while `{1, 2}`
is $g$-closed. -/
theorem erratum_ex2_15_gClosed_discrepancy :
    let _ := topologyOfPreorder (fun x y ↦ relErr28 x y = true)
    ¬ IsGClosed ({0} : Set (Fin 3)) ∧ IsGClosed ({1, 2} : Set (Fin 3)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr28 x y = true)
  let A0 : Finset (Fin 3) := {0}
  let A12 : Finset (Fin 3) := {1, 2}
  have h0 : (A0 : Set (Fin 3)) = {0} := by simp [A0]
  have h12 : (A12 : Set (Fin 3)) = {1, 2} := by simp [A12]
  rw [← h0, ← h12, ← isGClosedB_eq_true_iff relErr28_refl relErr28_trans,
    ← isGClosedB_eq_true_iff relErr28_refl relErr28_trans]
  decide

/-- On indiscrete `Fin 2`, `{0}` is $w$-closed, yet `closure {0} = univ` is not contained in
`preClosure {0} = {0}`. -/
theorem erratum_prop2_12_wClosed_closure_not_subset_preClosure :
    let _ := topologyOfPreorder (fun x y ↦ relErr212Indisc x y = true)
    IsWClosed ({0} : Set (Fin 2)) ∧
      ¬ closure ({0} : Set (Fin 2)) ⊆ preClosure ({0} : Set (Fin 2)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr212Indisc x y = true)
  let A : Finset (Fin 2) := {0}
  have hcoe : (A : Set (Fin 2)) = {0} := by simp [A]
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rw [← hcoe, ← isWClosedB_eq_true_iff relErr212Indisc_refl relErr212Indisc_trans]
    decide
  · rw [← hcoe, ← coe_preClB relErr212Indisc_refl relErr212Indisc_trans,
      ← coe_pclB relErr212Indisc_refl relErr212Indisc_trans] at hsub
    have hfin : (decide (preClB relErr212Indisc A ⊆ pclB relErr212Indisc A) = true) :=
      decide_eq_true (Finset.coe_subset.mp hsub)
    revert hfin; decide

/-- On `Fin 4` with opens `{∅, {2}, {0, 2}, {0, 1, 2}, {2, 3}, {0, 2, 3}, univ}`, `closure {0}`
is not contained in `preClosure {0}`. -/
theorem erratum_prop2_12_fin4_closure_not_subset_preClosure :
    let _ := topologyOfPreorder (fun x y ↦ relErr212Fin4 x y = true)
    ¬ closure ({0} : Set (Fin 4)) ⊆ preClosure ({0} : Set (Fin 4)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr212Fin4 x y = true)
  let A : Finset (Fin 4) := {0}
  have hcoe : (A : Set (Fin 4)) = {0} := by simp [A]
  intro hsub
  rw [← hcoe, ← coe_preClB relErr212Fin4_refl relErr212Fin4_trans,
    ← coe_pclB relErr212Fin4_refl relErr212Fin4_trans] at hsub
  have hfin : decide (preClB relErr212Fin4 A ⊆ pclB relErr212Fin4 A) = true :=
    decide_eq_true (Finset.coe_subset.mp hsub)
  revert hfin; decide

/-- Refutation of `Remark 3.6` (`main.tex:204-211`, `arXiv:2506.08431v1`): no topological
space witnesses non-reversibility of `IsAlmostPiGDHatNormal → IsSoftlyPiGDHatNormal` or
`IsSoftlyPiGDHatNormal → IsMildlyPiGDHatNormal` (in fact, all three hold on every space). -/
theorem erratum_remark3_6_weak_implications_reversible :
    ¬ ∃ (X : Type) (_ : TopologicalSpace X),
      (IsSoftlyPiGDHatNormal X ∧ ¬ IsAlmostPiGDHatNormal X) ∨
      (IsMildlyPiGDHatNormal X ∧ ¬ IsSoftlyPiGDHatNormal X) := by
  rintro ⟨X, _, ⟨_, hna⟩ | ⟨_, hns⟩⟩
  · exact hna isAlmostPiGDHatNormal_of_topologicalSpace
  · exact hns isSoftlyPiGDHatNormal_of_topologicalSpace

/-- On `Fin 3` with opens `{∅, {0}, {0, 1}, {0, 2}, univ}`, the space IS `IsPiGDHatNormal`, and
the singletons `{1}` and `{2}` are both $\pi g\widehat{D}$-open. -/
theorem erratum_ex3_9_isPiGDHatNormal :
    let _ := topologyOfPreorder (fun x y ↦ relErr39 x y = true)
    IsPiGDHatNormal (Fin 3) ∧ IsPiGDHatOpen ({1} : Set (Fin 3)) ∧
      IsPiGDHatOpen ({2} : Set (Fin 3)) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr39 x y = true)
  have h1 : IsPiGDHatOpen ({1} : Set (Fin 3)) := by
    let A : Finset (Fin 3) := {1}
    have hcoe : (A : Set (Fin 3)) = {1} := by simp [A]
    rw [← hcoe, ← isPiGDHatOpenB_eq_true_iff relErr39_refl relErr39_trans]
    decide
  have h2 : IsPiGDHatOpen ({2} : Set (Fin 3)) := by
    let A : Finset (Fin 3) := {2}
    have hcoe : (A : Set (Fin 3)) = {2} := by simp [A]
    rw [← hcoe, ← isPiGDHatOpenB_eq_true_iff relErr39_refl relErr39_trans]
    decide
  have hn : IsPiNormal (Fin 3) := ⟨fun A B _ hB hAB ↦ by
    have hB_cases : B = ∅ ∨ B = Set.univ := by
      classical
      let Bf : Finset (Fin 3) := B.toFinset
      have hBf : (Bf : Set (Fin 3)) = B := by simp [Bf]
      have hpiB : IsPiClosed (Bf : Set (Fin 3)) := hBf.symm ▸ hB
      rw [← isPiClosedB_eq_true_iff relErr39_refl relErr39_trans] at hpiB
      have hdec : decide (∀ F : Finset (Fin 3),
          isPiClosedB relErr39 F = true → F = ∅ ∨ F = Finset.univ) = true := by decide
      rcases of_decide_eq_true hdec Bf hpiB with h0 | h0
      · left; simpa [Bf, h0] using hBf.symm
      · right; simpa [Bf, h0] using hBf.symm
    rcases hB_cases with rfl | rfl
    · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
    · have hA0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.disjoint_left.mp hAB hx trivial
      subst hA0
      exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩⟩
  exact ⟨hn.isPiGDHatNormal, h1, h2⟩

/-- The collection `{∅, {0}, {1}, {3}, {0,1}, {1,3}, {0,1,2}, {0,1,3}, univ}` is not closed under
binary union (`{0} ∪ {3} = {0, 3}` is missing). -/
theorem erratum_ex3_11_not_union_closed :
    let F : Set (Set (Fin 4)) :=
      {∅, {0}, {1}, {3}, {0, 1}, {1, 3}, {0, 1, 2}, {0, 1, 3}, Set.univ}
    ({0} : Set (Fin 4)) ∈ F ∧ ({3} : Set (Fin 4)) ∈ F ∧
      (({0} : Set (Fin 4)) ∪ {3}) ∉ F := by
  intro F
  refine ⟨by simp [F], by simp [F], fun hmem ↦ ?_⟩
  rcases hmem with h | h | h | h | h | h | h | h | h <;>
    have h0 : (0 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {3} := Or.inl rfl <;>
    have h3 : (3 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {3} := Or.inr rfl
  · rw [h] at h0; exact h0
  · rw [h] at h3; simp at h3
  · rw [h] at h0; simp at h0
  · rw [h] at h0; simp at h0
  · rw [h] at h3; simp at h3
  · rw [h] at h0; simp at h0
  · rw [h] at h3; simp at h3
  · have h1 : (1 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := by simp
    rw [← h] at h1; simp at h1
  · have h1 : (1 : Fin 4) ∈ (Set.univ : Set (Fin 4)) := trivial
    rw [← h] at h1; simp at h1

/-- There exists a connected softly $\pi g\widehat{D}$-normal space (`Fin 5`) with disjoint
closed $\pi$-closed `A = {0, 1}` and regular closed `B = {2, 3}`, yet every continuous
`f : X → Set.Icc (0 : ℝ) 1` is constant (hence no continuous Urysohn function separates `A` and
`B`). -/
theorem erratum_thm3_14_no_urysohn_function :
    ∃ (X : Type) (_ : TopologicalSpace X) (A B : Set X),
      ConnectedSpace X ∧ IsSoftlyPiGDHatNormal X ∧ IsClosed A ∧ IsPiClosed A ∧
        IsRegularClosed B ∧ Disjoint A B ∧
        ¬ ContinuousUrysohnPiRegular X ∧
        (¬ ∃ f : C(X, Set.Icc (0 : ℝ) 1),
          (∀ x ∈ A, (f x : ℝ) = 0) ∧ (∀ x ∈ B, (f x : ℝ) = 1)) ∧
        (∀ f : C(X, Set.Icc (0 : ℝ) 1), ∀ x y : X, f x = f y) := by
  let τ : TopologicalSpace (Fin 5) := topologyOfPreorder (fun x y ↦ relErr314 x y = true)
  let _ := τ
  let A : Set (Fin 5) := {0, 1}
  let B : Set (Fin 5) := {2, 3}
  have h1c : ∀ f : C(Fin 5, Set.Icc (0 : ℝ) 1), f 1 = f 0 ∧ f 1 = f 4 := by
    intro f
    have ht10 : ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → f 1 ∈ U → f 0 ∈ U := by
      intro U hU hf1
      have hop := hU.preimage f.continuous
      exact hop 1 0 hf1 (by decide)
    have ht14 : ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → f 1 ∈ U → f 4 ∈ U := by
      intro U hU hf1
      have hop := hU.preimage f.continuous
      exact hop 1 4 hf1 (by decide)
    have h0 : f 0 = f 1 := by
      by_contra hne
      obtain ⟨U, hUo, hf1U, hf0U⟩ :=
        t1Space_iff_exists_open.mp inferInstance (fun h ↦ hne h.symm)
      exact hf0U (ht10 U hUo hf1U)
    have h4 : f 4 = f 1 := by
      by_contra hne
      obtain ⟨U, hUo, hf1U, hf4U⟩ :=
        t1Space_iff_exists_open.mp inferInstance (fun h ↦ hne h.symm)
      exact hf4U (ht14 U hUo hf1U)
    exact ⟨h0.symm, h4.symm⟩
  have h3c : ∀ f : C(Fin 5, Set.Icc (0 : ℝ) 1), f 3 = f 2 ∧ f 3 = f 4 := by
    intro f
    have ht32 : ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → f 3 ∈ U → f 2 ∈ U := by
      intro U hU hf3
      have hop := hU.preimage f.continuous
      exact hop 3 2 hf3 (by decide)
    have ht34 : ∀ U : Set (Set.Icc (0 : ℝ) 1), IsOpen U → f 3 ∈ U → f 4 ∈ U := by
      intro U hU hf3
      have hop := hU.preimage f.continuous
      exact hop 3 4 hf3 (by decide)
    have h2 : f 2 = f 3 := by
      by_contra hne
      obtain ⟨U, hUo, hf3U, hf2U⟩ :=
        t1Space_iff_exists_open.mp inferInstance (fun h ↦ hne h.symm)
      exact hf2U (ht32 U hUo hf3U)
    have h4 : f 4 = f 3 := by
      by_contra hne
      obtain ⟨U, hUo, hf3U, hf4U⟩ :=
        t1Space_iff_exists_open.mp inferInstance (fun h ↦ hne h.symm)
      exact hf4U (ht34 U hUo hf3U)
    exact ⟨h2.symm, h4.symm⟩
  have hconst : ∀ f : C(Fin 5, Set.Icc (0 : ℝ) 1), ∀ x y : Fin 5, f x = f y := by
    intro f x y
    have hf := h1c f
    have hg := h3c f
    have hall : ∀ z : Fin 5, f z = f 4 := fun z ↦ by
      fin_cases z
      · exact hf.1.symm.trans hf.2
      · exact hf.2
      · exact hg.1.symm.trans hg.2
      · exact hg.2
      · rfl
    exact (hall x).trans (hall y).symm
  have hconn : ConnectedSpace (Fin 5) :=
    connectedSpace_iff_clopen.mpr ⟨⟨(0 : Fin 5)⟩, fun U ⟨hUc, hUo⟩ ↦ by
      rw [isClosed_topologyOfPreorder_iff] at hUc
      rw [isOpen_topologyOfPreorder_iff] at hUo
      by_cases h4 : (4 : Fin 5) ∈ U
      · right
        refine eq_univ_of_forall fun z ↦ ?_
        have h1 : (1 : Fin 5) ∈ U := hUc 1 4 h4 (by decide)
        have h3 : (3 : Fin 5) ∈ U := hUc 3 4 h4 (by decide)
        fin_cases z
        · exact hUo 1 0 h1 (by decide)
        · exact h1
        · exact hUo 3 2 h3 (by decide)
        · exact h3
        · exact h4
      · left
        refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ h4 ?_
        fin_cases z
        · exact hUo 1 4 (hUc 1 0 hz (by decide)) (by decide)
        · exact hUo 1 4 hz (by decide)
        · exact hUo 3 4 (hUc 3 2 hz (by decide)) (by decide)
        · exact hUo 3 4 hz (by decide)
        · exact hz⟩
  have hAc : IsClosed A := by
    rw [isClosed_topologyOfPreorder_iff]
    intro x y hy hR
    rcases hy with rfl | rfl <;> fin_cases x <;> simp_all [relErr314, A]
  have hBc : IsClosed B := by
    rw [isClosed_topologyOfPreorder_iff]
    intro x y hy hR
    rcases hy with rfl | rfl <;> fin_cases x <;> simp_all [relErr314, B]
  have hAreg : IsRegularClosed A := by
    rw [isRegularClosed_iff_subset_closure_interior hAc]
    have h0int : (0 : Fin 5) ∈ interior A := by
      rw [mem_interior_topologyOfPreorder_iff (fun x ↦ relErr314_refl x)
        (fun x y z h1 h2 ↦ relErr314_trans x y z h1 h2)]
      intro y hy
      fin_cases y <;> simp_all [relErr314, A]
    have h1cl : (1 : Fin 5) ∈ closure (interior A) := by
      rw [mem_closure_topologyOfPreorder_iff (fun x ↦ relErr314_refl x)
        (fun x y z h1 h2 ↦ relErr314_trans x y z h1 h2)]
      exact ⟨0, h0int, by decide⟩
    rintro x (rfl | rfl)
    · exact subset_closure h0int
    · exact h1cl
  have hBreg : IsRegularClosed B := by
    rw [isRegularClosed_iff_subset_closure_interior hBc]
    have h2int : (2 : Fin 5) ∈ interior B := by
      rw [mem_interior_topologyOfPreorder_iff (fun x ↦ relErr314_refl x)
        (fun x y z h1 h2 ↦ relErr314_trans x y z h1 h2)]
      intro y hy
      fin_cases y <;> simp_all [relErr314, B]
    have h3cl : (3 : Fin 5) ∈ closure (interior B) := by
      rw [mem_closure_topologyOfPreorder_iff (fun x ↦ relErr314_refl x)
        (fun x y z h1 h2 ↦ relErr314_trans x y z h1 h2)]
      exact ⟨2, h2int, by decide⟩
    rintro x (rfl | rfl)
    · exact subset_closure h2int
    · exact h3cl
  have hApi : IsPiClosed A := isPiClosed_of_isRegularClosed hAreg
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) (h | h) <;> simp at h
  have hnot_sep : ¬ ∃ f : C(Fin 5, Set.Icc (0 : ℝ) 1),
      (∀ x ∈ A, (f x : ℝ) = 0) ∧ (∀ x ∈ B, (f x : ℝ) = 1) := by
    rintro ⟨f, hfA, hfB⟩
    have h0 : (f 0 : ℝ) = 0 := hfA 0 (by simp [A])
    have h2 : (f 2 : ℝ) = 1 := hfB 2 (by simp [B])
    have h02 : (f 0 : ℝ) = (f 2 : ℝ) := congrArg Subtype.val (hconst f 0 2)
    exact zero_ne_one (h0.symm.trans (h02.trans h2))
  have hnot_urysohn : ¬ ContinuousUrysohnPiRegular (Fin 5) := fun hU ↦
    hnot_sep (((continuousUrysohnPiRegular_iff (Fin 5)).mp hU) hApi hBreg hdisj)
  exact ⟨Fin 5, τ, A, B, hconn, inferInstance, hAc, hApi, hBreg, hdisj,
    hnot_urysohn, hnot_sep, hconst⟩

/-- On `Fin 4` with `0 → {1, 2, 3}`, `M = {0, 1, 2}` is regular closed and `A = {0, 3}` is
$\pi g\widehat{D}$-open, yet `Subtype.val ⁻¹' A` is not $\pi g\widehat{D}$-open in the subspace
`M`. -/
theorem erratum_lem3_17_not_hereditary :
    let _ := topologyOfPreorder (fun x y ↦ relErr317 x y = true)
    let M : Set (Fin 4) := {0, 1, 2}
    let A : Set (Fin 4) := {0, 3}
    IsRegularClosed M ∧ IsPiGDHatOpen A ∧ ¬ IsPiGDHatOpen ((Subtype.val : M → Fin 4) ⁻¹' A) := by
  dsimp only
  let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr317 x y = true)
  let _ := τ
  let M : Set (Fin 4) := {0, 1, 2}
  let A : Set (Fin 4) := {0, 3}
  have hMreg : IsRegularClosed M := by
    let Mf : Finset (Fin 4) := {0, 1, 2}
    have hm : (Mf : Set (Fin 4)) = M := by simp [Mf, M]
    rw [← hm, ← isRegClosedB_eq_true_iff relErr317_refl relErr317_trans]
    decide
  have hAo : IsPiGDHatOpen A := by
    let Af : Finset (Fin 4) := {0, 3}
    have ha : (Af : Set (Fin 4)) = A := by simp [Af, A]
    rw [← ha, ← isPiGDHatOpenB_eq_true_iff relErr317_refl relErr317_trans]
    decide
  refine ⟨hMreg, hAo, fun hsub ↦ ?_⟩
  let τM : TopologicalSpace (Fin 3) := topologyOfPreorder (fun x y ↦ relErr317M x y = true)
  have hm3 : ∀ x : M, x.1.1 < 3 := fun ⟨x, hx⟩ ↦
    lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2) fun h ↦ by
      have hx3 : x = 3 := Fin.ext h
      subst hx3
      simp [M] at hx
  let e : @Homeomorph M (Fin 3) inferInstance τM :=
    @Homeomorph.mk M (Fin 3) inferInstance τM
      { toFun := fun x ↦ ⟨x.1.1, hm3 x⟩
        invFun := fun y ↦ ⟨⟨y.1, by omega⟩, by
          fin_cases y <;> simp [M]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
      ((@continuous_def M (Fin 3) inferInstance τM).mpr fun U hUo ↦ by
        rw [isOpen_induced_iff]
        refine ⟨insert (3 : Fin 4) ((Fin.castLE (by omega) : Fin 3 → Fin 4) '' U), ?_, ?_⟩
        · rw [isOpen_topologyOfPreorder_iff]
          rintro x y (rfl | ⟨a, haU, rfl⟩) hR
          · have hy3 : y = 3 := by fin_cases y <;> simp_all [relErr317]
            exact Or.inl hy3
          · by_cases hy3 : y = 3
            · exact Or.inl hy3
            · have hy_lt : y.1 < 3 :=
                lt_of_le_of_ne (Nat.lt_succ_iff.mp y.2) (fun h ↦ hy3 (Fin.ext h))
              have hUo' : ∀ u v : Fin 3, u ∈ U → relErr317M u v = true → v ∈ U := hUo
              refine Or.inr ⟨⟨y.1, hy_lt⟩, hUo' a ⟨y.1, hy_lt⟩ haU ?_, rfl⟩
              fin_cases a <;> fin_cases y <;> simp_all [relErr317, relErr317M]
        · ext x
          rw [mem_preimage, mem_preimage, mem_insert_iff, mem_image]
          constructor
          · rintro (hx3 | ⟨a, haU, hax⟩)
            · exact absurd (hx3 ▸ x.2 : (3 : Fin 4) ∈ M) (by simp [M])
            · have ha' : a = ⟨x.1.1, hm3 x⟩ := Fin.ext (by
                change a.1 = x.1.1
                exact congrArg Fin.val hax)
              exact show (⟨x.1.1, hm3 x⟩ : Fin 3) ∈ U from ha' ▸ haU
          · intro hx
            exact Or.inr ⟨⟨x.1.1, hm3 x⟩, hx, rfl⟩)
      ((@continuous_def (Fin 3) M τM inferInstance).mpr fun U hU ↦ by
        rw [isOpen_induced_iff] at hU
        rcases hU with ⟨V, hVo, rfl⟩
        have hVo' : ∀ u v : Fin 4, u ∈ V → relErr317 u v = true → v ∈ V := hVo
        change @IsOpen (Fin 3) τM ((fun y : Fin 3 ↦ (⟨⟨y.1, by omega⟩, _⟩ : M)) ⁻¹'
          ((Subtype.val : M → Fin 4) ⁻¹' V))
        rw [isOpen_topologyOfPreorder_iff]
        intro x y hx hR
        exact hVo' ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ hx (by
          fin_cases x <;> fin_cases y <;> simp_all [relErr317, relErr317M]))
  have heimg : @IsPiGDHatOpen (Fin 3) τM (e '' ((Subtype.val : M → Fin 4) ⁻¹' A)) :=
    (@isPiGDHatOpen_image_iff M (Fin 3) inferInstance τM e ((Subtype.val : M → Fin 4) ⁻¹' A)).mpr
      hsub
  have heq : e '' ((Subtype.val : M → Fin 4) ⁻¹' A) = ({0} : Set (Fin 3)) := by
    ext z
    simp only [mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, hxM⟩, hxA, rfl⟩
      rcases hxA with hx0 | hx3
      · exact Fin.ext (by change x.1 = 0; exact congrArg Fin.val hx0)
      · exact absurd (hx3 ▸ hxM : (3 : Fin 4) ∈ M) (by simp [M])
    · rintro rfl
      exact ⟨⟨0, by simp [M]⟩, by simp [A], rfl⟩
  rw [heq] at heimg
  let _ := τM
  let Z : Finset (Fin 3) := {0}
  have hz : (Z : Set (Fin 3)) = {0} := by simp [Z]
  rw [← hz, ← isPiGDHatOpenB_eq_true_iff relErr317M_refl relErr317M_trans] at heimg
  revert heimg; decide

/-- On `(Fin 4, relErr43Tau)` and `(Fin 4, relErr43Sigma)`, the identity map IS almost
$\pi g\alpha$-closed and almost $\pi g\widehat{D}$-closed, AND the singleton `{0}` is
$\pi g\widehat{D}$-closed in `σ` and `id` is $\pi g\widehat{D}$-closed. -/
theorem erratum_ex4_3_piGDHatClosed :
    let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Tau x y = true)
    let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Sigma x y = true)
    @IsAlmostPiGAlphaClosedMap (Fin 4) (Fin 4) τ σ id ∧
      @IsAlmostPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id ∧
      @IsPiGDHatClosed (Fin 4) σ ({0} : Set (Fin 4)) ∧
      @IsPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id := by
  let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Tau x y = true)
  let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Sigma x y = true)
  have h0 : @IsPiGDHatClosed (Fin 4) σ ({0} : Set (Fin 4)) := by
    let _ := σ
    let A : Finset (Fin 4) := {0}
    have hcoe : (A : Set (Fin 4)) = {0} := by simp [A]
    rw [← hcoe, ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
    decide
  have hclosed : @IsPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id :=
    (@isPiGDHatClosedMap_iff (Fin 4) (Fin 4) τ σ id).mpr fun F hF ↦ by
      have hF_cases :
          F = ∅ ∨ F = {0} ∨ F = {2} ∨ F = {0, 2} ∨ F = {0, 1, 3} ∨ F = Set.univ := by
        let _ := τ
        rw [isClosed_topologyOfPreorder_iff] at hF
        by_cases h1 : (1 : Fin 4) ∈ F
        · have h0' : (0 : Fin 4) ∈ F := hF 0 1 h1 (by decide)
          have h3' : (3 : Fin 4) ∈ F := hF 3 1 h1 (by decide)
          by_cases h2 : (2 : Fin 4) ∈ F
          · right; right; right; right; right
            refine eq_univ_of_forall fun x ↦ ?_
            fin_cases x <;> assumption
          · right; right; right; right; left
            ext x; fin_cases x <;> simp_all
        · have h3' : (3 : Fin 4) ∉ F := fun h3' ↦ h1 (hF 1 3 h3' (by decide))
          by_cases h0' : (0 : Fin 4) ∈ F <;> by_cases h2 : (2 : Fin 4) ∈ F
          · right; right; right; left; ext x; fin_cases x <;> simp_all
          · right; left; ext x; fin_cases x <;> simp_all
          · right; right; left; ext x; fin_cases x <;> simp_all
          · left; ext x; fin_cases x <;> simp_all
      let _ := σ
      rcases hF_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [image_id]; exact isPiGDHatClosed_of_isClosed isClosed_empty
      · simp only [image_id]; exact h0
      · let A : Finset (Fin 4) := {2}
        have hcoe : (A : Set (Fin 4)) = {2} := by simp [A]
        rw [image_id, ← hcoe,
          ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
        decide
      · let A : Finset (Fin 4) := {0, 2}
        have hcoe : (A : Set (Fin 4)) = {0, 2} := by simp [A]
        rw [image_id, ← hcoe,
          ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
        decide
      · let A : Finset (Fin 4) := {0, 1, 3}
        have hcoe : (A : Set (Fin 4)) = {0, 1, 3} := by simp [A]
        rw [image_id, ← hcoe,
          ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
        decide
      · simp only [image_id]; exact isPiGDHatClosed_of_isClosed isClosed_univ
  have h1 : ∀ x : Fin 4, relErr43Tau x x = true := by decide
  have h2 : ∀ x y z : Fin 4, relErr43Tau x y = true → relErr43Tau y z = true →
      relErr43Tau x z = true := by decide
  have halm_pga : @IsAlmostPiGAlphaClosedMap (Fin 4) (Fin 4) τ σ id :=
    (@isAlmostPiGAlphaClosedMap_iff (Fin 4) (Fin 4) τ σ id).mpr fun F hF ↦ by
      classical
      let Ff : Finset (Fin 4) := F.toFinset
      have hcoe : (Ff : Set (Fin 4)) = F := by simp [Ff]
      have hrc : @isRegClosedB (Fin 4) _ _ relErr43Tau Ff = true :=
        (@isRegClosedB_eq_true_iff (Fin 4) _ _ relErr43Tau h1 h2 Ff).mpr (hcoe ▸ hF)
      rw [image_id, ← hcoe,
        ← isPiGAlphaClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
      exact of_decide_eq_true (by decide :
        decide (∀ G : Finset (Fin 4), isRegClosedB relErr43Tau G = true →
          isPiGAlphaClosedB relErr43Sigma G = true) = true) Ff hrc
  have halm_pgd : @IsAlmostPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id :=
    (@isAlmostPiGDHatClosedMap_iff_forall (Fin 4) (Fin 4) τ σ id).mpr fun F hF ↦
      ((@isAlmostPiGAlphaClosedMap_iff (Fin 4) (Fin 4) τ σ id).mp halm_pga F hF).isPiGDHatClosed
  exact ⟨halm_pga, halm_pgd, h0, hclosed⟩

/-- On `Fin 4` with `relErr44Tau` and `relErr43Sigma`, `id` is both almost $\pi$-continuous and
$\pi g\widehat{D}$-closed, `{0, 3}` is $\pi g\widehat{D}$-closed in the domain, yet `id '' {0, 3}`
is not $\pi g\widehat{D}$-closed in the codomain. -/
theorem erratum_thm4_4_counterexample :
    let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr44Tau x y = true)
    let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Sigma x y = true)
    @IsAlmostPiContinuous (Fin 4) (Fin 4) τ σ id ∧
      @IsPiGDHatClosedMap (Fin 4) (Fin 4) τ σ id ∧
      @IsPiGDHatClosed (Fin 4) τ ({0, 3} : Set (Fin 4)) ∧
      ¬ @IsPiGDHatClosed (Fin 4) σ (id '' ({0, 3} : Set (Fin 4))) := by
  let τ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr44Tau x y = true)
  let σ : TopologicalSpace (Fin 4) := topologyOfPreorder (fun x y ↦ relErr43Sigma x y = true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [@isAlmostPiContinuous_iff (Fin 4) (Fin 4) τ σ id]
    intro F hF
    classical
    let Ff : Finset (Fin 4) := F.toFinset
    have hcoe : (Ff : Set (Fin 4)) = F := by simp [Ff]
    have hreg : isRegClosedB relErr43Sigma Ff = true :=
      (isRegClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans Ff).mpr (hcoe ▸ hF)
    rw [preimage_id, ← hcoe, ← isPiClosedB_eq_true_iff relErr44Tau_refl relErr44Tau_trans]
    exact of_decide_eq_true (by decide :
      decide (∀ G : Finset (Fin 4), isRegClosedB relErr43Sigma G = true →
        isPiClosedB relErr44Tau G = true) = true) Ff hreg
  · rw [@isPiGDHatClosedMap_iff (Fin 4) (Fin 4) τ σ id]
    intro F hF
    classical
    let Ff : Finset (Fin 4) := F.toFinset
    have hcoe : (Ff : Set (Fin 4)) = F := by simp [Ff]
    have hcl : isClosedB relErr44Tau Ff = true :=
      (isClosedB_eq_true_iff (R := relErr44Tau) Ff).mpr (hcoe ▸ hF)
    rw [image_id, ← hcoe, ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
    exact of_decide_eq_true (by decide :
      decide (∀ G : Finset (Fin 4), isClosedB relErr44Tau G = true →
        isPiGDHatClosedB relErr43Sigma G = true) = true) Ff hcl
  · let _ := τ
    let A : Finset (Fin 4) := {0, 3}
    have hcoe : (A : Set (Fin 4)) = {0, 3} := by simp [A]
    rw [← hcoe, ← isPiGDHatClosedB_eq_true_iff relErr44Tau_refl relErr44Tau_trans]
    decide
  · let _ := σ
    let A : Finset (Fin 4) := {0, 3}
    have hcoe : (A : Set (Fin 4)) = {0, 3} := by simp [A]
    rw [image_id, ← hcoe, ← isPiGDHatClosedB_eq_true_iff relErr43Sigma_refl relErr43Sigma_trans]
    decide

/-- On `Fin 4` with `relErr52`, `A = {0, 2}` satisfies `piGDHatInterior A = A` (hence every closed
subset `F ⊆ A` satisfies `F ⊆ piGDHatInterior A`), yet `¬ IsPiGDHatOpen A`. -/
theorem erratum_lem5_2_backward_counterexample :
    let _ := topologyOfPreorder (fun x y ↦ relErr52 x y = true)
    let A : Set (Fin 4) := {0, 2}
    (∀ F : Set (Fin 4), IsClosed F → F ⊆ A → F ⊆ piGDHatInterior A) ∧
      ¬ IsPiGDHatOpen A := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relErr52 x y = true)
  let A : Finset (Fin 4) := {0, 2}
  have hcoe : (A : Set (Fin 4)) = {0, 2} := by simp [A]
  have hint_eq : piGDHatIntB relErr52 A = A := by decide
  have hint : piGDHatInterior (A : Set (Fin 4)) = A := by
    rw [← coe_piGDHatIntB relErr52_refl relErr52_trans, hint_eq]
  refine ⟨fun F _ hFA ↦ hcoe ▸ (hint.symm ▸ (hcoe.symm ▸ hFA)), ?_⟩
  rw [← hcoe, ← isPiGDHatOpenB_eq_true_iff relErr52_refl relErr52_trans]
  decide

end Counterexamples

end Papers.arxiv_2506_08431
