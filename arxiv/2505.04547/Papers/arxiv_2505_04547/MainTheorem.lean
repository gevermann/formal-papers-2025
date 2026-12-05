module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.TreeBijection

/-!
# Main Decorated-Tree Birkhoff Normal Form Theorem

Formalizes Theorem 1 (`\label{main_theorem}`, `Birkhoff_paper.tex:1819-1981`) of Jacob
Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via decorated trees*
(`arXiv:2505.04547v1`), under standard Lean axioms.

## Main declarations

* `main_theorem_inductive`, `main_theorem_hamiltonian`, `main_theorem_hamiltonian_at_succ`,
  `main_theorem_generator`, `main_theorem_homological`, `main_theorem`: inductive proof
  identifying `\mathscr{H}_m^\ell`, `\mathscr{H}_m^{m+1}`, `F_i`, and `{H_0, F_i}` with weighted
  sums over admissible decorated trees.

## Source correspondence

* Section 4, Theorem (`\label{main_theorem}`, `Birkhoff_paper.tex:1819-1981`) —
  `main_theorem_hamiltonian`, `main_theorem_generator`, `main_theorem_homological`, `main_theorem`.

## Formalization Notes

* At `ℓ = m + 1` (permitted by `m < ℓ`, e.g. `m = 1, ℓ = 2`), `\mathscr{H}_m^{m+1}` is truncated
  at degree `2m + 2`, whereas `\mathcal{T}_\circ^{m+2}` has degree `2m + 4`; see
  `main_theorem_hamiltonian_at_succ` here, `main_theorem_boundary_succ_counterexample` in
  `ErrataWitnesses.lean`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

private lemma iteratedBracket_add_left_of_mom {d : ℕ} (G₁ G₂ : FourierSeries d)
    {F : FourierSeries d} (hF : IsMomentumConserving F) (k : ℕ) :
    iteratedBracket fourierPoissonBracket (G₁ + G₂) F k =
      iteratedBracket fourierPoissonBracket G₁ F k +
        iteratedBracket fourierPoissonBracket G₂ F k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedBracket_succ, ih, fourierPoissonBracket_add_left_of_right _ _ hF,
      iteratedBracket_succ, iteratedBracket_succ]

private lemma four_le_valid_ne {T : DecoratedTree} (hv : IsSubtreeValid T) (hne : T ≠ .leaf .k) :
    4 ≤ treeDeg T := by
  induction T with
  | leaf d => cases d <;> simp_all
  | branch d L R _ ihR =>
    have hvb := (isSubtreeValid_branch d L R).mp hv
    have := ihR hvb.2.2.2.2.2.2.2 (fun h ↦ by rw [h, rootDec_leaf] at hvb; cases hvb.2.1)
    have := two_le_treeDeg L
    rw [treeDeg_branch]; omega

private lemma noLargeNBranch_of_adm_circ_le {m : ℕ} {T : DecoratedTree} (hT : IsAdmissibleTree T)
    (hc : rootDec T = .circ) (hdeg : treeDeg T ≤ 2 * m) : NoLargeNBranch m T := by
  cases T with
  | leaf d => exact noLargeNBranch_leaf m d
  | branch d L R =>
    have hT' := (isAdmissibleTree_iff _).mp hT
    have hv := (isSubtreeValid_branch d L R).mp hT'.2.2
    have hL : 4 ≤ treeDeg L :=
      four_le_valid_ne hv.2.2.2.2.2.2.1 (fun h ↦ hT'.2.1 d R (h ▸ rfl))
    have hR : 4 ≤ treeDeg R :=
      four_le_valid_ne hv.2.2.2.2.2.2.2 (fun h ↦ by rw [h, rootDec_leaf] at hv; cases hv.2.1)
    rw [treeDeg_branch] at hdeg
    exact (noLargeNBranch_branch m d L R).mpr
      ⟨fun hd ↦ absurd (hc ▸ rootDec_branch d L R ▸ hd) (by decide),
        noLargeNBranch_of_treeDeg_lt (by omega), noLargeNBranch_of_treeDeg_lt (by omega)⟩

private lemma targetTrees_eq_union {q ℓ : ℕ} (hℓ : q + 1 ≤ ℓ) :
    targetTrees q ℓ = treesCircleEq (q + 1) ∪ treesCircleRange (q + 1) ℓ := by
  ext T; simp only [mem_targetTrees_iff hℓ, Finset.mem_union, mem_treesCircleEq_iff,
    mem_treesCircleRange_iff]
  refine ⟨fun ⟨hA, hc, hge, hle, hno⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hge with h | h
    · exact Or.inl ⟨hA, hc, h.symm⟩
    · exact Or.inr ⟨hA, hc, h, hle, hno⟩
  · rcases h with ⟨hA, hc, heq⟩ | ⟨hA, hc, hgt, hle, hno⟩
    · exact ⟨hA, hc, heq.ge, by rw [heq]; exact Nat.mul_le_mul_left 2 hℓ,
        noLargeNBranch_of_adm_circ_le hA hc heq.le⟩
    · exact ⟨hA, hc, hgt.le, hle, hno⟩

private lemma bnf_base_case (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (∀ ℓ, 3 ≤ ℓ →
      bnfHamiltonian d N 1 ℓ =
        nlsH0 d + treeSum d N (treesResLt 3) + treeSum d N (treesCircleEq 3) +
          treeSum d N (treesCircleRange 3 ℓ)) ∧
    bnfGenerator d N 2 = treeSum d N (treesNonResEq 3) ∧
    fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 2) =
      -nonResPart N (treeSum d N (treesCircleEq 3)) := by
  have hdisj := disjoint_treesCircleEq_treesCircleRange 2
  have hS2 : symmFactor (.branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)) = 2 := by
    have heq : combTree (.leaf .k) (List.replicate 2 (.leaf .n)) =
        .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n) := by
      simp only [List.replicate_succ, List.replicate_zero, combTree_cons, combTree_nil]
    rw [← heq, symmFactor_combTree (s := 4)
      (fun B hB ↦ by rw [List.eq_of_mem_replicate hB, treeDeg_leaf_n])
      (by rintro ⟨_, _, h, _⟩; cases h)]
    simp [symmFactor_leaf, Nat.factorial_two]
  have htree3 : treeSum d N (treesCircleEq 3) =
      fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1) +
      (2 : ℂ)⁻¹ • fourierPoissonBracket
        (fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1)) (bnfGenerator d N 1) := by
    have hex_comb : combTree (.leaf .circ) [.leaf .n] = exampleTreeT := by
      have hmem : combTree (.leaf .circ) [.leaf .n] ∈ treesCircleEq 3 := by
        rw [mem_treesCircleEq_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [combTree_cons, combTree_nil, isAdmissibleTree_iff]
          exact ⟨(fun h ↦ by cases h), (fun _ _ h ↦ by cases h),
            (isSubtreeValid_branch .circ (.leaf .circ) (.leaf .n)).mpr
              (by simp [rootDec_leaf, treeDeg_leaf_circ, treeDeg_leaf_n])⟩
        · simp [combTree_cons, combTree_nil, rootDec_branch]
        · rw [treeDeg_combTree (s := 4) (fun B hB ↦ by rw [List.mem_singleton.mp hB]; simp)]
          simp [treeDeg_leaf_circ]
      rw [treesCircleEq_three, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso
        have hp := congrArg (fun T ↦ (peelRightOfDeg 4 T).1) h
        have h1 : (peelRightOfDeg 4 (combTree (.leaf .circ) [.leaf .n])).1 = .leaf .circ := by
          rw [peelRightOfDeg_combTree (s := 4)
            (fun B hB ↦ by rw [List.mem_singleton.mp hB, treeDeg_leaf_n])
            (by rintro ⟨_, _, h0, _⟩; cases h0)]
        have h2 : (peelRightOfDeg 4
            (.branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n))).1 = .leaf .k := by
          simp [peelRightOfDeg_branch_circ, peelRightOfDeg_leaf, treeDeg_leaf_n]
        rw [h1, h2] at hp; cases hp
    have hex : exampleTreeT = .branch .circ (.leaf .circ) (.leaf .n) := by
      rw [← hex_comb, combTree_cons, combTree_nil]
    have hne : (exampleTreeT : DecoratedTree) ≠
        .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n) := by
      intro h; rw [hex] at h; cases h
    rw [treeSum_def, treesCircleEq_three, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
      symmFactor_exampleTreeT, hS2, Nat.cast_one, inv_one, one_smul, Nat.cast_ofNat]
    rw [hex, evalTree_branch_circ, evalTree_leaf_circ, evalTree_leaf_n, evalTree_branch_circ,
      evalTree_branch_circ, evalTree_leaf_k, evalTree_leaf_n,
      bnfGenerator_one_eq_nonResPhaseFilter]
  have hres3 : treeSum d N (treesResLt 3) = resPart N (nlsH1 d) := by
    simp [treeSum_def, treesResLt_three]
  have hF2 : bnfGenerator d N 2 = treeSum d N (treesNonResEq 3) := by
    rw [bnfGenerator_two, nonResPhiBracket_def, nonResPhiBracket_def, ← nonResPhaseFilter_smul,
      ← nonResPhaseFilter_add, ← htree3, treeSum_treesNonResEq]
  have hhom2 : fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 2) =
      -nonResPart N (treeSum d N (treesCircleEq 3)) := by
    rw [hF2, treeSum_treesNonResEq, fourierPoissonBracket_nlsH0_nonResPhaseFilter hN]
  refine ⟨fun ℓ hℓ ↦ ?_, hF2, hhom2⟩
  have hF1_supp : IsSupportedFromDeg 4 (bnfGenerator d N 1) :=
    isSupportedFromDeg_bnfGenerator d N (le_refl 1)
  have hF1_mom : IsMomentumConserving (bnfGenerator d N 1) :=
    isMomentumConserving_bnfGenerator d N 1
  rw [bnfHamiltonian_def, bnfIteratedHamiltonian_succ, bnfIteratedHamiltonian_zero,
    truncDeg_formalFlowComp ℓ _ hF1_supp, truncatedFlowComp_def, nlsHamiltonian_def,
    ← resPart_add_nonResPart N (nlsH1 d), ← add_assoc]
  have hsplit : ∀ k ∈ Finset.range (ℓ + 1),
      iteratedBracket fourierPoissonBracket
        (nlsH0 d + resPart N (nlsH1 d) + nonResPart N (nlsH1 d)) (bnfGenerator d N 1) k =
      iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) k +
      iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 1) k +
      iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d)) (bnfGenerator d N 1) k :=
    fun k _ ↦ by
      rw [iteratedBracket_add_left_of_mom _ _ hF1_mom, iteratedBracket_add_left_of_mom _ _ hF1_mom]
  have hsum_rng : (Finset.range (ℓ + 1)).sum (fun p ↦ (p.factorial : ℂ)⁻¹ •
      iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p) =
      nlsH0 d - nonResPart N (nlsH1 d) + ∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p := by
    rw [show Finset.range (ℓ + 1) = insert 0 (insert 1 (Finset.Icc 2 ℓ)) by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [bnfGenerator_one, fourierPoissonBracket_nlsH0_nlsFirstGenerator d hN]; abel
  have hsum_H1 : ∀ (G : FourierSeries d),
      (Finset.range (ℓ + 1)).sum (fun p ↦ (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket G (bnfGenerator d N 1) p) =
      G + ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket G (bnfGenerator d N 1) p := fun G ↦ by
    rw [show Finset.range (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) by
      ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]; simp
  have h_recombine :
      (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        truncDeg ℓ (iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d))
          (bnfGenerator d N 1) p)) +
      (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        truncDeg ℓ (iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d))
          (bnfGenerator d N 1) p)) =
      ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        truncDeg ℓ (iteratedBracket fourierPoissonBracket (nlsH1 d)
          (bnfGenerator d N 1) p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hit : iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 1) p +
        iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d)) (bnfGenerator d N 1) p =
        iteratedBracket fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1) p := by
      rw [← iteratedBracket_add_left_of_mom _ _ hF1_mom, resPart_add_nonResPart]
    rw [← smul_add, ← truncDeg_add, hit]
  have hF1_deg : IsHomogeneousOfDeg 4 (bnfGenerator d N 1) :=
    isHomogeneousOfDeg_bnfGenerator d N (le_refl 1)
  have htrunc_H0 : (∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ
      (iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p)) =
      ∑ p ∈ Finset.Icc 2 (ℓ - 1), (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p := by
    rw [show Finset.Icc 2 ℓ = Finset.Icc 2 (ℓ - 1) ∪ {ℓ} by
      ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rw [Finset.mem_Icc] at hp1; rw [Finset.mem_singleton] at hp2; omega),
      Finset.sum_singleton]
    have htop0 : truncDeg ℓ (iteratedBracket fourierPoissonBracket
        (nlsH0 d) (bnfGenerator d N 1) ℓ) = 0 :=
      truncDeg_eq_zero_of_isHomogeneousOfDeg (by omega)
        (isHomogeneousOfDeg_iteratedBracket (le_refl 2) (by decide)
          (isHomogeneousOfDeg_nlsH0 d) hF1_deg ℓ)
    rw [htop0, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    rw [truncDeg_eq_self_of_isHomogeneousOfDeg (by omega)
      (isHomogeneousOfDeg_iteratedBracket (le_refl 2) (by decide)
        (isHomogeneousOfDeg_nlsH0 d) hF1_deg p)]
  have htrunc_H1 : (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ • truncDeg ℓ
      (iteratedBracket fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1) p)) =
      ∑ p ∈ Finset.Icc 1 (ℓ - 2), (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nlsH1 d) (bnfGenerator d N 1) p := by
    rw [show Finset.Icc 1 ℓ = Finset.Icc 1 (ℓ - 2) ∪ {ℓ - 1, ℓ} by
      ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega, Finset.sum_union (Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rw [Finset.mem_Icc] at hp1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2; omega),
      Finset.sum_pair (by omega)]
    have htop1 : truncDeg ℓ (iteratedBracket fourierPoissonBracket
        (nlsH1 d) (bnfGenerator d N 1) (ℓ - 1)) = 0 :=
      truncDeg_eq_zero_of_isHomogeneousOfDeg (by omega)
        (isHomogeneousOfDeg_iteratedBracket (by decide) (by decide)
          (isHomogeneousOfDeg_nlsH1 d) hF1_deg (ℓ - 1))
    have htop2 : truncDeg ℓ (iteratedBracket fourierPoissonBracket
        (nlsH1 d) (bnfGenerator d N 1) ℓ) = 0 :=
      truncDeg_eq_zero_of_isHomogeneousOfDeg (by omega)
        (isHomogeneousOfDeg_iteratedBracket (by decide) (by decide)
          (isHomogeneousOfDeg_nlsH1 d) hF1_deg ℓ)
    rw [htop1, htop2, smul_zero, smul_zero, add_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_Icc] at hp
    rw [truncDeg_eq_self_of_isHomogeneousOfDeg (by omega)
      (isHomogeneousOfDeg_iteratedBracket (by decide) (by decide)
        (isHomogeneousOfDeg_nlsH1 d) hF1_deg p)]
  have hsum_eq :
      (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
        (nlsH0 d + resPart N (nlsH1 d) + nonResPart N (nlsH1 d)) (bnfGenerator d N 1) k) =
      (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ •
        (iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) k +
         iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 1) k +
         iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d)) (bnfGenerator d N 1) k)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hsplit k hk]
  rw [hsum_eq]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_rng, hsum_H1 (resPart N (nlsH1 d)),
    hsum_H1 (nonResPart N (nlsH1 d))]
  have hcancel : nlsH0 d - nonResPart N (nlsH1 d) +
      (∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p) +
      (resPart N (nlsH1 d) + ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 1) p) +
      (nonResPart N (nlsH1 d) + ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d)) (bnfGenerator d N 1) p) =
      (nlsH0 d + resPart N (nlsH1 d)) +
      ((∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N 1) p) +
      ((∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (resPart N (nlsH1 d)) (bnfGenerator d N 1) p) +
      (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
        iteratedBracket fourierPoissonBracket (nonResPart N (nlsH1 d))
          (bnfGenerator d N 1) p))) := by
    abel
  rw [hcancel, truncDeg_add, truncDeg_add, truncDeg_add, truncDeg_add,
    truncDeg_eq_self_of_isHomogeneousOfDeg (by omega) (isHomogeneousOfDeg_nlsH0 d),
    truncDeg_eq_self_of_isHomogeneousOfDeg (by omega)
      (isHomogeneousOfDeg_resPart N (isHomogeneousOfDeg_nlsH1 d)),
    truncDeg_sum, truncDeg_sum, truncDeg_sum]
  simp_rw [truncDeg_smul]
  rw [h_recombine, htrunc_H0, htrunc_H1, ← treeSum_targetTrees_base_eq d N hℓ,
    targetTrees_eq_union hℓ, treeSum_def, Finset.sum_union (hdisj ℓ), ← treeSum_def,
    ← treeSum_def, ← hres3, show (2 + 1 : ℕ) = 3 from rfl]; abel

private lemma bnf_inductive_step (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (hm : 1 ≤ m)
    (ihH : ∀ ℓ, m + 2 ≤ ℓ →
      bnfHamiltonian d N m ℓ =
        nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
          treeSum d N (treesCircleRange (m + 2) ℓ))
    (ihF : bnfGenerator d N (m + 1) = treeSum d N (treesNonResEq (m + 2)))
    (ihHom : fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) =
      -nonResPart N (treeSum d N (treesCircleEq (m + 2)))) :
    (∀ ℓ, m + 3 ≤ ℓ →
      bnfHamiltonian d N (m + 1) ℓ =
        nlsH0 d + treeSum d N (treesResLt (m + 3)) + treeSum d N (treesCircleEq (m + 3)) +
          treeSum d N (treesCircleRange (m + 3) ℓ)) ∧
    bnfGenerator d N (m + 2) = treeSum d N (treesNonResEq (m + 3)) ∧
    fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 2)) =
      -nonResPart N (treeSum d N (treesCircleEq (m + 3))) := by
  have hH_all : ∀ ℓ, m + 3 ≤ ℓ →
      bnfHamiltonian d N (m + 1) ℓ =
        nlsH0 d + treeSum d N (treesResLt (m + 3)) + treeSum d N (treesCircleEq (m + 3)) +
          treeSum d N (treesCircleRange (m + 3) ℓ) := by
    intro ℓ hℓ
    have hFm1_mom := isMomentumConserving_bnfGenerator d N (m + 1)
    have hres_eq : treeSum d N (treesCircleEq (m + 2)) +
        fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) =
        resPart N (treeSum d N (treesCircleEq (m + 2))) := by
      have hadd := resPart_add_nonResPart N (treeSum d N (treesCircleEq (m + 2)))
      calc treeSum d N (treesCircleEq (m + 2)) +
            fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1))
          = (resPart N (treeSum d N (treesCircleEq (m + 2))) +
              nonResPart N (treeSum d N (treesCircleEq (m + 2)))) +
              -nonResPart N (treeSum d N (treesCircleEq (m + 2))) := by rw [ihHom, hadd]
        _ = resPart N (treeSum d N (treesCircleEq (m + 2))) := by abel
    have hsplit_p (G : FourierSeries d) :
        (Finset.range (ℓ + 1)).sum (fun p ↦ (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p) =
        G + ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p := by
      rw [show Finset.range (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) by
        ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]; simp
    have hsplit_p2 (G : FourierSeries d) :
        (Finset.range (ℓ + 1)).sum (fun p ↦ (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p) =
        G + fourierPoissonBracket G (bnfGenerator d N (m + 1)) +
          ∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p := by
      rw [show Finset.range (ℓ + 1) = insert 0 (insert 1 (Finset.Icc 2 ℓ)) by
        ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp; abel
    have hsplit_p0 (G : FourierSeries d) :
        (Finset.range (ℓ + 1)).sum (fun p ↦ (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p) =
        ∑ p ∈ Finset.Icc 0 ℓ, (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket G (bnfGenerator d N (m + 1)) p := by
      rw [show Finset.range (ℓ + 1) = Finset.Icc 0 ℓ by
        ext p; simp only [Finset.mem_range, Finset.mem_Icc]; omega]
    have hsum_add : ∀ k ∈ Finset.range (ℓ + 1),
        iteratedBracket fourierPoissonBracket
          (nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
            treeSum d N (treesCircleRange (m + 2) ℓ)) (bnfGenerator d N (m + 1)) k =
        iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) k +
        iteratedBracket fourierPoissonBracket
          (treeSum d N (treesResLt (m + 2))) (bnfGenerator d N (m + 1)) k +
        iteratedBracket fourierPoissonBracket
          (treeSum d N (treesCircleEq (m + 2))) (bnfGenerator d N (m + 1)) k +
        iteratedBracket fourierPoissonBracket
          (treeSum d N (treesCircleRange (m + 2) ℓ)) (bnfGenerator d N (m + 1)) k :=
      fun k _ ↦ by
        rw [iteratedBracket_add_left_of_mom _ _ hFm1_mom,
          iteratedBracket_add_left_of_mom _ _ hFm1_mom,
          iteratedBracket_add_left_of_mom _ _ hFm1_mom]
    rw [bnfHamiltonian_succ_eq_truncatedFlowComp, ihH ℓ (by omega), truncatedFlowComp_def]
    have hsum_eq :
        (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
          (nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
            treeSum d N (treesCircleRange (m + 2) ℓ)) (bnfGenerator d N (m + 1)) k) =
        (∑ k ∈ Finset.range (ℓ + 1), (k.factorial : ℂ)⁻¹ •
          (iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) k +
           iteratedBracket fourierPoissonBracket
             (treeSum d N (treesResLt (m + 2))) (bnfGenerator d N (m + 1)) k +
           iteratedBracket fourierPoissonBracket
             (treeSum d N (treesCircleEq (m + 2))) (bnfGenerator d N (m + 1)) k +
           iteratedBracket fourierPoissonBracket
             (treeSum d N (treesCircleRange (m + 2) ℓ)) (bnfGenerator d N (m + 1)) k)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hsum_add k hk]
    rw [hsum_eq]
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsplit_p2 (nlsH0 d), hsplit_p (treeSum d N (treesResLt (m + 2))),
      hsplit_p (treeSum d N (treesCircleEq (m + 2))),
      hsplit_p0 (treeSum d N (treesCircleRange (m + 2) ℓ))]
    have hrew :
        (nlsH0 d + fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) +
          ∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) p) +
        (treeSum d N (treesResLt (m + 2)) +
          ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (treeSum d N (treesResLt (m + 2)))
              (bnfGenerator d N (m + 1)) p) +
        (treeSum d N (treesCircleEq (m + 2)) +
          ∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (treeSum d N (treesCircleEq (m + 2)))
              (bnfGenerator d N (m + 1)) p) +
        (∑ p ∈ Finset.Icc 0 ℓ, (p.factorial : ℂ)⁻¹ •
          iteratedBracket fourierPoissonBracket (treeSum d N (treesCircleRange (m + 2) ℓ))
            (bnfGenerator d N (m + 1)) p) =
        (nlsH0 d + (treeSum d N (treesResLt (m + 2)) +
          (treeSum d N (treesCircleEq (m + 2)) +
            fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1))))) +
        (((∑ p ∈ Finset.Icc 2 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) p) +
          (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (treeSum d N (treesResLt (m + 2)))
              (bnfGenerator d N (m + 1)) p) +
          (∑ p ∈ Finset.Icc 1 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (treeSum d N (treesCircleEq (m + 2)))
              (bnfGenerator d N (m + 1)) p)) +
          (∑ p ∈ Finset.Icc 0 ℓ, (p.factorial : ℂ)⁻¹ •
            iteratedBracket fourierPoissonBracket (treeSum d N (treesCircleRange (m + 2) ℓ))
              (bnfGenerator d N (m + 1)) p)) := by abel
    rw [hrew, hres_eq, ← treeSum_treesResLt_succ d N (m + 2)]
    have htrunc_stem :
        truncDeg ℓ (nlsH0 d + treeSum d N (treesResLt (m + 3))) =
          nlsH0 d + treeSum d N (treesResLt (m + 3)) := by
      have hb : IsBoundedDeg (2 * ℓ) (nlsH0 d + treeSum d N (treesResLt (m + 3))) := by
        refine isBoundedDeg_add (isBoundedDeg_of_isHomogeneousOfDeg (by omega)
          (isHomogeneousOfDeg_nlsH0 d)) ?_
        rw [treeSum_def]
        exact isBoundedDeg_sum _ _ fun T hT ↦
          isBoundedDeg_smul _ (isBoundedDeg_of_isHomogeneousOfDeg
            ((mem_treesResLt_iff.mp hT).2.2.le.trans (by omega))
            (isHomogeneousOfDeg_evalTree d N T))
      ext μ; rw [coeff_truncDeg]; split_ifs with hle'
      · rfl
      · symm; by_contra hnz; exact hle' ((isBoundedDeg_iff _ _).mp hb μ hnz)
    rw [truncDeg_add, show m + 2 + 1 = m + 3 from rfl, htrunc_stem, truncDeg_add, truncDeg_add,
      truncDeg_add, truncDeg_sum, truncDeg_sum, truncDeg_sum, truncDeg_sum]
    simp_rw [truncDeg_smul, ihF]
    rw [← treeSum_targetTrees_eq d N (by omega : 3 ≤ m + 2) (by omega : m + 2 + 1 ≤ ℓ),
      targetTrees_eq_union (by omega : m + 2 + 1 ≤ ℓ),
      treeSum_def d N (treesCircleEq (m + 2 + 1) ∪ treesCircleRange (m + 2 + 1) ℓ),
      Finset.sum_union (disjoint_treesCircleEq_treesCircleRange (m + 2) ℓ),
      ← treeSum_def d N (treesCircleEq (m + 2 + 1)),
      ← treeSum_def d N (treesCircleRange (m + 2 + 1) ℓ),
      show m + 2 + 1 = m + 3 from rfl]; abel
  have hH_m3 := hH_all (m + 3) (le_refl (m + 3))
  have hF_succ : bnfGenerator d N (m + 2) = treeSum d N (treesNonResEq (m + 3)) := by
    have hdeg_hom : homogPart (2 * (m + 3)) (bnfIteratedHamiltonian d N (m + 1)) =
        homogPart (2 * (m + 3)) (bnfHamiltonian d N (m + 1) (m + 3)) := by
      ext μ; simp only [coeff_homogPart, bnfHamiltonian_def, coeff_truncDeg]
      split_ifs with h1 h2 <;> first | rfl | omega
    have hdeg_res : homogPart (2 * (m + 3)) (treeSum d N (treesResLt (m + 3))) = 0 := by
      rw [treeSum_def, homogPart_sum]; refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [homogPart_smul, homogPart_eq_zero_of_ne (mem_treesResLt_iff.mp hT).2.2.ne
        (isHomogeneousOfDeg_evalTree d N T), smul_zero]
    have hdeg_eq : homogPart (2 * (m + 3)) (treeSum d N (treesCircleEq (m + 3))) =
        treeSum d N (treesCircleEq (m + 3)) := by
      rw [treeSum_def, homogPart_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [homogPart_smul, homogPart_eq_self
        ((mem_treesCircleEq_iff.mp hT).2.2 ▸ isHomogeneousOfDeg_evalTree d N T)]
    have hdeg_rng : homogPart (2 * (m + 3)) (treeSum d N (treesCircleRange (m + 3) (m + 3))) =
        0 := by
      rw [treeSum_def, homogPart_sum]; refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hgt := (mem_treesCircleRange_iff.mp hT).2.2.1
      have hle := (mem_treesCircleRange_iff.mp hT).2.2.2.1
      omega
    rw [bnfGenerator_succ, show 2 * (m + 1) + 4 = 2 * (m + 3) by omega, hdeg_hom, hH_m3,
      homogPart_add, homogPart_add, homogPart_add,
      homogPart_eq_zero_of_ne (by omega) (isHomogeneousOfDeg_nlsH0 d),
      hdeg_res, hdeg_eq, hdeg_rng, zero_add, zero_add, add_zero, treeSum_treesNonResEq]
  have hHom_succ : fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 2)) =
      -nonResPart N (treeSum d N (treesCircleEq (m + 3))) := by
    rw [hF_succ, treeSum_treesNonResEq, fourierPoissonBracket_nlsH0_nonResPhaseFilter hN]
  exact ⟨hH_all, hF_succ, hHom_succ⟩

/-- Combined inductive invariant establishing Theorem 1 for all `m ≥ 1`
and `m + 2 ≤ ℓ`, together with `F_{m+1}` and `{H₀, F_{m+1}}`. -/
theorem main_theorem_inductive (d : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ∀ m, 1 ≤ m →
      (∀ ℓ, m + 2 ≤ ℓ →
        bnfHamiltonian d N m ℓ =
          nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
            treeSum d N (treesCircleRange (m + 2) ℓ)) ∧
      bnfGenerator d N (m + 1) = treeSum d N (treesNonResEq (m + 2)) ∧
      fourierPoissonBracket (nlsH0 d) (bnfGenerator d N (m + 1)) =
        -nonResPart N (treeSum d N (treesCircleEq (m + 2))) := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => exact bnf_base_case d hN
  | succ k ih =>
    have ihk := ih (by omega)
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl]
    exact bnf_inductive_step d hN (by omega) ihk.1 ihk.2.1 ihk.2.2

/-- Decorated-tree normal form Hamiltonian identity (`\label{main_theorem}`,
`Birkhoff_paper.tex:1819-1825`) for `1 ≤ m`, `m + 2 ≤ ℓ`, and `0 ≤ N`. -/
theorem main_theorem_hamiltonian (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {m ℓ : ℕ} (hm : 1 ≤ m)
    (hℓ : m + 2 ≤ ℓ) :
    bnfHamiltonian d N m ℓ =
      nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
        treeSum d N (treesCircleRange (m + 2) ℓ) :=
  (main_theorem_inductive d hN m hm).1 ℓ hℓ

/-- Companion normal form identity at the boundary `ℓ = m + 1` (`1 ≤ m`, `0 ≤ N`), where
`\mathscr{H}_m^{m+1}` equals the resonant normal form `H₀ + ∑_{T ∈ 𝒯_r^{< m + 2}} Π T / S(T)`
without the degree-`(2m + 4)` trees `𝒯_∘^{m+2}`. -/
theorem main_theorem_hamiltonian_at_succ (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {m : ℕ} (hm : 1 ≤ m) :
    bnfHamiltonian d N m (m + 1) = nlsH0 d + treeSum d N (treesResLt (m + 2)) := by
  have h1 := main_theorem_hamiltonian d hN hm (le_refl (m + 2))
  have htrunc := congrArg (truncDeg (m + 1)) h1
  have hleft : truncDeg (m + 1) (bnfHamiltonian d N m (m + 2)) = bnfHamiltonian d N m (m + 1) := by
    rw [bnfHamiltonian_def, bnfHamiltonian_def, truncDeg_truncDeg, min_eq_left (by omega)]
  have hres : truncDeg (m + 1) (treeSum d N (treesResLt (m + 2))) =
      treeSum d N (treesResLt (m + 2)) := by
    rw [treeSum_def, truncDeg_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [truncDeg_smul, truncDeg_eq_self_of_isHomogeneousOfDeg
      (by have := (mem_treesResLt_iff.mp hT).2.2; obtain ⟨k, hk⟩ := even_treeDeg T; omega)
      (isHomogeneousOfDeg_evalTree d N T)]
  have heq0 : truncDeg (m + 1) (treeSum d N (treesCircleEq (m + 2))) = 0 := by
    rw [treeSum_def, truncDeg_sum]; refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [truncDeg_smul, truncDeg_eq_zero_of_isHomogeneousOfDeg
      (by have := (mem_treesCircleEq_iff.mp hT).2.2; omega) (isHomogeneousOfDeg_evalTree d N T),
      smul_zero]
  have hrng0 : truncDeg (m + 1) (treeSum d N (treesCircleRange (m + 2) (m + 2))) = 0 := by
    rw [treeSum_def, truncDeg_sum]; refine Finset.sum_eq_zero fun T hT ↦ ?_
    have := (mem_treesCircleRange_iff.mp hT).2.2.1; have := (mem_treesCircleRange_iff.mp hT).2.2.2.1
    omega
  rw [hleft, truncDeg_add, truncDeg_add, truncDeg_add,
    truncDeg_eq_self_of_isHomogeneousOfDeg (by omega) (isHomogeneousOfDeg_nlsH0 d),
    hres, heq0, hrng0, add_zero, add_zero] at htrunc
  exact htrunc

/-- Decorated-tree representation of every Birkhoff symplectic generator `F_i` (`1 ≤ i`)
(`Birkhoff_paper.tex:1828`). -/
theorem main_theorem_generator (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {i : ℕ} (hi : 1 ≤ i) :
    bnfGenerator d N i = treeSum d N (treesNonResEq (i + 1)) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [bnfGenerator_one_eq_nonResPhaseFilter, treeSum_def, treesNonResEq_two,
      Finset.sum_singleton, symmFactor_leaf, Nat.cast_one, inv_one, one_smul, evalTree_leaf_n]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (main_theorem_inductive d hN m (by omega)).2.1

/-- Decorated-tree homological identity `{H₀, F_i} = -(∑_{T ∈ 𝒯_∘^{i+1}} Π T / S(T))^{non-res}`
for `1 ≤ i` and `0 ≤ N` (`Birkhoff_paper.tex:1828`). -/
theorem main_theorem_homological (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {i : ℕ} (hi : 1 ≤ i) :
    fourierPoissonBracket (nlsH0 d) (bnfGenerator d N i) =
      -nonResPart N (treeSum d N (treesCircleEq (i + 1))) := by
  rw [main_theorem_generator d hN hi, treeSum_treesNonResEq,
    fourierPoissonBracket_nlsH0_nonResPhaseFilter hN]

/-- Full statement of Theorem 1 (`\label{main_theorem}`, `Birkhoff_paper.tex:1819-1829`) for
`1 ≤ m`, `m + 2 ≤ ℓ`, `1 ≤ i`, and `0 ≤ N`. -/
theorem main_theorem (d : ℕ) {N : ℝ} (hN : 0 ≤ N) {m ℓ i : ℕ} (hm : 1 ≤ m) (hℓ : m + 2 ≤ ℓ)
    (hi : 1 ≤ i) :
    bnfHamiltonian d N m ℓ =
      nlsH0 d + treeSum d N (treesResLt (m + 2)) + treeSum d N (treesCircleEq (m + 2)) +
        treeSum d N (treesCircleRange (m + 2) ℓ) ∧
    bnfGenerator d N i = treeSum d N (treesNonResEq (i + 1)) ∧
    fourierPoissonBracket (nlsH0 d) (bnfGenerator d N i) =
      -nonResPart N (treeSum d N (treesCircleEq (i + 1))) :=
  ⟨main_theorem_hamiltonian d hN hm hℓ, main_theorem_generator d hN hi,
    main_theorem_homological d hN hi⟩

end Papers.arxiv_2505_04547

end
