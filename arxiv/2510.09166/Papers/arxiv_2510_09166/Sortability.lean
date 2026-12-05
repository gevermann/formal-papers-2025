module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Diego Laborda, Miguel
   Martínez-Antón, "On the Strength of Linear Relaxations in Ordered Optimization",
   arXiv:2510.09166 (v1), https://arxiv.org/abs/2510.09166. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09166.PrimalDual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Strongly Sortable Solutions, Equidistance, and Conic Weights

Formalization under standard Lean axioms of Sections 4.2 and 4.3 of V. Blanco, D. Laborda, and
M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`):

- **Section 4.2**: `IsStronglySortable`, `IsFreeOfEquidistance`, repaired `lemma:perm` and
  `prop:equidistance`, and counterexamples (`not_lemma_perm_euclidean_counterexample`,
  `not_prop_equidistance_p_two_euclidean_counterexample`).
- **Section 4.3**: Scaling and sum-closure (`isLpRecovered_smul`, `isStronglySortable_smul`,
  `isBepLpOptimal_add_of_antitone`, `isStronglySortable_add_of_common_binary_dual`,
  `isStronglySortable_add_of_freeOfEquidistance_one`) and
  `not_prop_weights_stronglySortable_euclidean_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Strong sortability and free-of-equidistance data -/

section StronglySortableAndEquidistance

/-- A mixed-integer optimal BEP solution `(y, z, u, v)` is strongly sortable when the dual LP
admits an optimal solution `(α, β, ω, σ)` whose rank matrix `σ` takes binary values in `{0, 1}`.
-/
def IsStronglySortable {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v ∧
    ∃ (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
      (σ : Matrix (Fin m) (Fin m) ℝ), IsBinaryMat σ ∧ IsDualOptimal d lam p α β ω σ

lemma isStronglySortable_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsStronglySortable d lam p y z u v ↔
      IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v ∧
        ∃ (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
          (σ : Matrix (Fin m) (Fin m) ℝ), IsBinaryMat σ ∧ IsDualOptimal d lam p α β ω σ := Iff.rfl

@[simp, grind =] lemma isStronglySortable_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (p : ℕ) (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsStronglySortable d lam p y z u v ↔
      IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v ∧
        ∃ (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ)
          (σ : Matrix (Fin m) (Fin m) ℝ), IsBinaryMat σ ∧ IsDualOptimal d lam p α β ω σ := Iff.rfl

lemma IsStronglySortable.isBepIpFeasible {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (h : IsStronglySortable d lam p y z u v) : IsBepIpFeasible d lam p y z u v := h.1

lemma IsStronglySortable.isBepLpOptimal {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (h : IsStronglySortable d lam p y z u v) : IsBepLpOptimal d lam p y z u v := h.2.1

lemma IsStronglySortable.isLpRecovered {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (h : IsStronglySortable d lam p y z u v) : IsLpRecovered d lam p :=
  (isLpRecovered_iff d lam p).2 ⟨y, z, u, v, h.1, h.2.1⟩

private lemma exists_unique_one_of_binary_sum_eq_one {n : ℕ} {v : Fin n → ℝ}
    (hv : IsBinaryVec v) (hsum : ∑ i : Fin n, v i = 1) :
    ∃ i₀ : Fin n, v i₀ = 1 ∧ ∀ i : Fin n, i ≠ i₀ → v i = 0 := by
  have hnot0 : ¬ ∀ i : Fin n, v i = 0 := fun h ↦ by
    have : ∑ i : Fin n, v i = 0 := by simp [h]
    linarith
  push Not at hnot0; obtain ⟨i₀, hi₀_ne⟩ := hnot0
  have hi₀ : v i₀ = 1 := ((isBinaryVec_iff v).1 hv i₀).resolve_left hi₀_ne
  refine ⟨i₀, hi₀, fun i hi ↦ ((isBinaryVec_iff v).1 hv i).resolve_right fun h1 ↦ ?_⟩
  linarith [((by rw [Finset.sum_pair hi.symm, hi₀, h1]; norm_num :
      (2 : ℝ) = ∑ k ∈ ({i₀, i} : Finset (Fin n)), v k).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ (hv.isUnitIntervalVec k).1))]

/-- Any binary doubly-stochastic matrix equals `sortingPermMatrix π` for a permutation `π`. -/
theorem exists_eq_sortingPermMatrix_of_isBinaryMat_of_mem_doublyStochastic {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hbin : IsBinaryMat M)
    (hds : M ∈ doublyStochastic ℝ (Fin m)) :
    ∃ π : Equiv.Perm (Fin m), M = sortingPermMatrix π := by
  choose f hf1 hf0 using fun r : Fin m ↦ exists_unique_one_of_binary_sum_eq_one
    (fun i ↦ (isBinaryMat_iff M).1 hbin i r) (sum_col_of_mem_doublyStochastic hds r)
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦ by_contra fun hne ↦ by
    linarith [sum_row_of_mem_doublyStochastic hds (f r₁),
      ((by rw [Finset.sum_pair hne, hf1 r₁, hEq, hf1 r₂]; norm_num :
          (2 : ℝ) = ∑ r ∈ ({r₁, r₂} : Finset (Fin m)), M (f r₁) r).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hds))]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj), ?_⟩
  ext i r; rw [sortingPermMatrix_apply]; change M i r = if f r = i then 1 else 0
  by_cases hir : f r = i <;> [ (subst hir; simp [hf1 r]); simp [hir, hf0 r i (Ne.symm hir)] ]

lemma sortingPermMatrix_injective {m : ℕ} : Function.Injective (sortingPermMatrix (m := m)) :=
  fun π₁ π₂ hEq ↦ Equiv.ext fun r ↦ by_contra fun hne ↦ by
    have h1 : sortingPermMatrix π₁ (π₁ r) r = sortingPermMatrix π₂ (π₁ r) r := by rw [hEq]
    simp only [sortingPermMatrix_apply, ↓reduceIte, Ne.symm hne] at h1; norm_num at h1

private lemma bepObj_eq_orderedMedianVec_of_isBepLpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hLp : IsBepLpOptimal d lam p y z u v) :
    bepObj u v = orderedMedianVec lam (assignedCost d z) := by
  obtain ⟨⟨hy, hz, hcon⟩, hmin⟩ := (isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp
  let δ : Fin m → ℝ := assignedCost d z
  exact le_antisymm
    ((hmin y z (bepDualU lam δ) (bepDualV lam δ) ((isBepLpFeasible_iff _ _ _ _ _ _ _).2
      ⟨hy, hz, ⟨((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1,
        mul_le_bepDualU_add_bepDualV hlam δ⟩⟩)).trans_eq (bepObj_bepDual_eq_orderedMedianVec lam δ))
    (orderedMedianVec_le_bepObj ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).2)

/-- Any permutation maximizing `\sum_r \lambda_r \delta_{\pi(r)}` for non-increasing `\lambda` can
be reordered on ties of `\delta` into a sorting permutation `\pi'` preserving every weight
`\lambda_{\pi'^{-1}(i)} = \lambda_{\pi^{-1}(i)}`. -/
theorem exists_isSortingPerm_comp_lam_eq {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (δ : Fin m → ℝ) (π : Equiv.Perm (Fin m))
    (hmax : ∑ r : Fin m, lam r * δ (π r) = orderedMedianVec lam δ) :
    ∃ π' : Equiv.Perm (Fin m),
      IsSortingPerm δ π' ∧ ∀ i : Fin m, lam (π'.symm i) = lam (π.symm i) := by
  classical
  have hmono := (sum_mul_comp_perm_eq_orderedMedianVec_iff_monovary hlam δ π).1 hmax
  let S : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦ ∀ i : Fin m, lam (τ.symm i) = lam (π.symm i)
  obtain ⟨τ, hτS, hτmin⟩ := Finset.exists_min_image S
    (fun τ : Equiv.Perm (Fin m) ↦ ∑ k : Fin m, (k : ℝ) * δ (τ k))
    ⟨π, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩
  have hτlam := (Finset.mem_filter.1 hτS).2
  refine ⟨τ, ?_, hτlam⟩
  rw [isSortingPerm_def]; intro r s hrs; by_contra hnot
  have hlt_val : δ (τ r) < δ (τ s) := lt_of_not_ge hnot
  have hrs_lt : r < s := lt_of_le_of_ne hrs fun hEq ↦ by subst hEq; exact lt_irrefl _ hlt_val
  have hlam_rs : lam r = lam s := le_antisymm (by
    have h1 := hmono (show (δ ∘ π) (π.symm (τ r)) < (δ ∘ π) (π.symm (τ s)) by simpa using hlt_val)
    have hr_eq : lam (π.symm (τ r)) = lam r := by simpa using (hτlam (τ r)).symm
    have hs_eq : lam (π.symm (τ s)) = lam s := by simpa using (hτlam (τ s)).symm
    linarith) (hlam hrs)
  let τ' : Equiv.Perm (Fin m) := τ * Equiv.swap r s
  have hτ'S : τ' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i ↦ by
    change lam (Equiv.swap r s (τ.symm i)) = lam (π.symm i)
    by_cases hir : τ.symm i = r
    · rw [hir, Equiv.swap_apply_left, ← hlam_rs, ← hir, hτlam]
    · by_cases his : τ.symm i = s
      · rw [his, Equiv.swap_apply_right, hlam_rs, ← his, hτlam]
      · rw [Equiv.swap_apply_of_ne_of_ne hir his, hτlam]⟩
  have hswap_lt : (∑ k : Fin m, (k : ℝ) * δ (τ' k)) < ∑ k : Fin m, (k : ℝ) * δ (τ k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hrs_lt.ne', Finset.mem_univ s⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hrs_lt.ne', Finset.mem_univ s⟩)]
    simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hsum_eq : ∑ k ∈ (Finset.univ.erase r).erase s, (k : ℝ) * δ (τ (Equiv.swap r s k)) =
        ∑ k ∈ (Finset.univ.erase r).erase s, (k : ℝ) * δ (τ k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]
    rw [hsum_eq]; have hidx : (r : ℝ) < (s : ℝ) := Nat.cast_lt.2 hrs_lt; nlinarith
  exact hswap_lt.not_ge (hτmin τ' hτ'S)

private lemma isDualOptimal_of_permWeight_eq {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ σ' : Matrix (Fin m) (Fin m) ℝ} (hopt : IsDualOptimal d lam p α β ω σ)
    (hds' : σ' ∈ doublyStochastic ℝ (Fin m))
    (hw : ∀ i : Fin m, permWeight lam σ' i = permWeight lam σ i) :
    IsDualOptimal d lam p α β ω σ' := by
  obtain ⟨hfeas, hmax⟩ := (isDualOptimal_iff _ _ _ _ _ _ _).1 hopt
  refine (isDualOptimal_iff _ _ _ _ _ _ _).2 ⟨(isDualFeasible_iff _ _ _ _ _ _).2
    ⟨fun i j ↦ ?_, hfeas.2.1, fun r ↦ sum_col_of_mem_doublyStochastic hds' r,
      fun i ↦ sum_row_of_mem_doublyStochastic hds' i, hfeas.2.2.2.2.1,
      fun _ _ ↦ nonneg_of_mem_doublyStochastic hds'⟩, hmax⟩
  rw [sum_lam_sigma_mul_eq_permWeight, hw i, ← sum_lam_sigma_mul_eq_permWeight]
  exact hfeas.1 i j

/-- Under non-increasing weights, a mixed-integer solution `(y, z, u, v)` is strongly sortable if
and only if the dual LP admits an optimal sorting-permutation matrix for `assignedCost d z`. -/
theorem isStronglySortable_iff_exists_isSortingPerm {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    {u v : Fin m → ℝ} :
    IsStronglySortable d lam p y z u v ↔
      IsBepIpFeasible d lam p y z u v ∧ IsBepLpOptimal d lam p y z u v ∧
        ∃ (α : Fin m → ℝ) (β : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) (π : Equiv.Perm (Fin m)),
          IsSortingPerm (assignedCost d z) π ∧
            IsDualOptimal d lam p α β ω (sortingPermMatrix π) := by
  refine ⟨fun ⟨hIp, hLp, α, β, ω, σ, hbin, hDual⟩ ↦ ?_, fun ⟨hIp, hLp, α, β, ω, π, _, hDual⟩ ↦
      ⟨hIp, hLp, α, β, ω, sortingPermMatrix π, isBinaryMat_sortingPermMatrix π, hDual⟩⟩
  obtain ⟨π, rfl⟩ := exists_eq_sortingPermMatrix_of_isBinaryMat_of_mem_doublyStochastic hbin
    hDual.1.mem_doublyStochastic
  have hcs4 := ((bepObj_eq_dualObj_iff_binary_compSlack hIp hDual.1).1
    (dualObj_eq_bepObj_of_optimal hLp hDual).symm).2.2.2
  have hsum_π : ∑ r : Fin m, lam r * assignedCost d z (π r) = bepObj u v := by
    simp_rw [fun r ↦ (by
      have h := hcs4 (π r) r; simp only [sortingPermMatrix_apply, ↓reduceIte, one_mul] at h
      linarith : lam r * assignedCost d z (π r) = u (π r) + v r),
      Finset.sum_add_distrib, Equiv.sum_comp π u, bepObj_def]
  obtain ⟨π', hπ'_sort, hlam_eq⟩ := exists_isSortingPerm_comp_lam_eq hlam _ π
    (hsum_π.trans (bepObj_eq_orderedMedianVec_of_isBepLpOptimal hlam hLp))
  exact ⟨hIp, hLp, α, β, ω, π', hπ'_sort, isDualOptimal_of_permWeight_eq hDual
    (sortingPermMatrix_mem_doublyStochastic π') fun i ↦ by
      rw [permWeight_sortingPermMatrix, permWeight_sortingPermMatrix, hlam_eq i]⟩

/-- Any sorting-permutation OCF certificate yields a strongly sortable solution. -/
theorem isStronglySortable_of_isOcfCertificate {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) {α : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (assignedCost d z) σ)
    (hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ)) :
    ∃ u' v' : Fin m → ℝ, IsStronglySortable d lam p y z u' v' :=
  let ⟨u', v', ω, hIp', hLp', _, hDual, _, _, _⟩ :=
    ocf_converse_dual_and_bepLpOptimal hlam hIp hσ hocf
  ⟨u', v', hIp', hLp', α, dualBeta d lam α (sortingPermMatrix σ), ω, sortingPermMatrix σ,
    isBinaryMat_sortingPermMatrix σ, hDual⟩

/-- A distance matrix `d` is free of equidistance when all entries strictly above the main
diagonal are pairwise distinct. -/
def IsFreeOfEquidistance {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ → d i₁ j₁ = d i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂

lemma isFreeOfEquidistance_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) :
    IsFreeOfEquidistance d ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ → d i₁ j₁ = d i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := Iff.rfl

@[simp, grind =] lemma isFreeOfEquidistance_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) :
    IsFreeOfEquidistance d ↔
      ∀ ⦃i₁ j₁ i₂ j₂ : Fin m⦄, i₁ < j₁ → i₂ < j₂ → d i₁ j₁ = d i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := Iff.rfl

/-- Under symmetry and free-of-equidistance, equal off-diagonal distances force equal unordered
pairs of endpoints. -/
theorem IsFreeOfEquidistance.eq_or_swap_of_ne {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d) {i₁ j₁ i₂ j₂ : Fin m}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (hEq : d i₁ j₁ = d i₂ j₂) :
    (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  rcases lt_or_gt_of_ne h₁ with hlt₁ | hgt₁ <;> rcases lt_or_gt_of_ne h₂ with hlt₂ | hgt₂
  · exact Or.inl (hfree hlt₁ hlt₂ hEq)
  · exact Or.inr (hfree hlt₁ hgt₂ (hEq.trans (hsym.apply j₂ i₂)))
  · have hp := hfree hgt₁ hlt₂ ((hsym.apply j₁ i₁).symm.trans hEq); exact Or.inr ⟨hp.2, hp.1⟩
  · have hp := hfree hgt₁ hgt₂ ((hsym.apply j₁ i₁).symm.trans (hEq.trans (hsym.apply j₂ i₂)))
    exact Or.inl ⟨hp.2, hp.1⟩

/-- Closest distances to a nonempty center set `Q` are injective on `[m] \ Q`. -/
theorem IsFreeOfEquidistance.closestDist_injOn_compl {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d) (Q : Finset (Fin m)) (hQ : Q.Nonempty)
    {i₁ i₂ : Fin m} (hi₁ : i₁ ∉ Q) (hi₂ : i₂ ∉ Q)
    (hEq : closestDist d Q hQ i₁ = closestDist d Q hQ i₂) : i₁ = i₂ := by
  obtain ⟨c₁, hc₁Q, hcd₁⟩ := exists_mem_eq_closestDist d hQ i₁
  obtain ⟨c₂, hc₂Q, hcd₂⟩ := exists_mem_eq_closestDist d hQ i₂
  rcases hfree.eq_or_swap_of_ne hsym (fun (h : i₁ = c₁) ↦ hi₁ (h ▸ hc₁Q))
      (fun (h : i₂ = c₂) ↦ hi₂ (h ▸ hc₂Q)) (hcd₁.trans (hEq.trans hcd₂.symm)) with
    ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact (hi₁ (h ▸ hc₂Q)).elim

/-- The closest distance of any non-center `i ∉ Q` is distinct from all other closest distances.
-/
theorem IsFreeOfEquidistance.closestDist_ne_of_notMem {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d) (hdiag : ∀ i : Fin m, d i i = 0)
    (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j) (Q : Finset (Fin m)) (hQ : Q.Nonempty)
    {i k : Fin m} (hi : i ∉ Q) (hki : k ≠ i) :
    closestDist d Q hQ k ≠ closestDist d Q hQ i := by
  intro hEq; by_cases hk : k ∈ Q
  · obtain ⟨c, hcQ, hcd⟩ := exists_mem_eq_closestDist d hQ i
    have hk0 : closestDist d Q hQ k = 0 := closestDist_eq_zero_of_mem hQ hk (hdiag k) fun c' _ ↦
      (eq_or_ne k c').elim (fun h ↦ h ▸ (hdiag k).symm.le) fun h ↦ (hpos k c' h).le
    have hpos_i : 0 < closestDist d Q hQ i := hcd ▸ hpos i c fun h ↦ hi (h ▸ hcQ)
    linarith
  · exact hki (hfree.closestDist_injOn_compl hsym Q hQ hk hi hEq)

/-- Every column `i ↦ d i j` of a symmetric free-of-equidistance matrix is injective. -/
theorem IsFreeOfEquidistance.col_injective {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d) (hdiag : ∀ i : Fin m, d i i = 0)
    (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j) (j : Fin m) :
    Function.Injective (fun i : Fin m ↦ d i j) := fun i₁ i₂ hEq ↦ by
  by_cases h1 : i₁ = j
  · subst h1; by_contra h2; linarith [hdiag i₁, hpos i₂ i₁ (Ne.symm h2)]
  · by_cases h2 : i₂ = j
    · subst h2; linarith [hdiag i₂, hpos i₁ i₂ h1]
    · exact (hfree.eq_or_swap_of_ne hsym h1 h2 hEq).elim (·.1) fun h ↦ (h1 h.1).elim

/-- An injective cost vector admits at most one sorting permutation. -/
theorem isSortingPerm_unique_of_injective {m : ℕ} {δ : Fin m → ℝ}
    (hinj : Function.Injective δ) {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h₁ : IsSortingPerm δ σ₁) (h₂ : IsSortingPerm δ σ₂) : σ₁ = σ₂ :=
  Equiv.ext fun r ↦ hinj <| congrFun ((sortedDescVec_eq_comp_of_isSortingPerm h₁).symm.trans
    (sortedDescVec_eq_comp_of_isSortingPerm h₂)) r

end StronglySortableAndEquidistance

/-! ### Sorting-permutation invariance (`lemma:perm`): repair and counterexample -/

section LemmaPerm

/-- Repaired sorting-permutation invariance when
`\lambda_{\sigma^{-1}(i)} = \lambda_{\sigma_0^{-1}(i)}` for every point `i`. -/
theorem exists_dualOptimal_of_isSortingPerm_of_lam_eq {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ₀ σ : Equiv.Perm (Fin m)}
    (hDual : IsDualOptimal d lam p α β ω (sortingPermMatrix σ₀))
    (hlam_eq : ∀ i : Fin m, lam (σ.symm i) = lam (σ₀.symm i)) :
    IsDualOptimal d lam p α β ω (sortingPermMatrix σ) :=
  isDualOptimal_of_permWeight_eq hDual (sortingPermMatrix_mem_doublyStochastic σ) fun i ↦ by
    rw [permWeight_sortingPermMatrix, permWeight_sortingPermMatrix, hlam_eq i]

/-- Repaired sorting-permutation invariance when `\lambda` is constant on ties of `\delta`. -/
theorem exists_dualOptimal_of_isSortingPerm_of_const_on_ties {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam δ : Fin m → ℝ} {α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ₀ σ : Equiv.Perm (Fin m)}
    (hDual : IsDualOptimal d lam p α β ω (sortingPermMatrix σ₀))
    (hσ₀ : IsSortingPerm δ σ₀) (hσ : IsSortingPerm δ σ)
    (hties : ∀ r s : Fin m, δ (σ₀ r) = δ (σ₀ s) → lam r = lam s) :
    IsDualOptimal d lam p α β ω (sortingPermMatrix σ) :=
  exists_dualOptimal_of_isSortingPerm_of_lam_eq hDual fun i ↦ hties (σ.symm i) (σ₀.symm i) (by
    have hc := (sortedDescVec_eq_comp_of_isSortingPerm hσ).symm.trans
      (sortedDescVec_eq_comp_of_isSortingPerm hσ₀)
    calc δ (σ₀ (σ.symm i)) = δ (σ (σ.symm i)) := (congrFun hc (σ.symm i)).symm
      _ = δ i := by simp
      _ = δ (σ₀ (σ₀.symm i)) := by simp)

/-- Single-center (`p = 1`) free-of-equidistance dual-sorting-permutation invariance. -/
theorem exists_dualOptimal_of_isSortingPerm_of_freeOfEquidistance_one {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d)
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j)
    {lam : Fin m → ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam 1 y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ₀ σ : Equiv.Perm (Fin m)}
    (hDual : IsDualOptimal d lam 1 α β ω (sortingPermMatrix σ₀))
    (hσ₀ : IsSortingPerm (assignedCost d z) σ₀) (hσ : IsSortingPerm (assignedCost d z) σ) :
    IsDualOptimal d lam 1 α β ω (sortingPermMatrix σ) := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1
    ((card_openCenterSet_of_isBinaryVec hy ((isLocAllocConstraints_iff 1 y z).1 hloc).2.2).symm ▸
      one_pos)
  obtain ⟨_, hz_col⟩ := openCenterSet_eq_singleton_and_col_eq_one_of_one hy hz hloc
    ((mem_openCenterSet_iff y j₀).1 hj₀)
  have hcost : assignedCost d z = fun i : Fin m ↦ d i j₀ := funext fun i ↦
    assignedCost_eq_of_isBinaryMat_eq_one hz ((isLocAllocConstraints_iff 1 y z).1 hloc).1 (hz_col i)
  exact (isSortingPerm_unique_of_injective
    (hcost ▸ hfree.col_injective hsym hdiag hpos j₀) hσ hσ₀) ▸ hDual

/-- Exact shifted-potential repair for `lemma:perm`: shifting `\alpha_i` by
`(\lambda_{\sigma^{-1}(i)} - \lambda_{\sigma_0^{-1}(i)}) \delta_i` preserves dual optimality
when `(\lambda_{\sigma^{-1}(i)} - \lambda_{\sigma_0^{-1}(i)}) (\delta_i - d_{ik}) \le 0` for
all `i, k`. -/
theorem exists_dualOptimal_shift_of_isSortingPerm {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam δ : Fin m → ℝ} {α : Fin m → ℝ}
    {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ₀ σ : Equiv.Perm (Fin m)}
    (hDual : IsDualOptimal d lam p α β ω (sortingPermMatrix σ₀))
    (hσ₀ : IsSortingPerm δ σ₀) (hσ : IsSortingPerm δ σ)
    (hshift : ∀ i k : Fin m, (lam (σ.symm i) - lam (σ₀.symm i)) * (δ i - d i k) ≤ 0) :
    let α' : Fin m → ℝ := fun i ↦ α i + (lam (σ.symm i) - lam (σ₀.symm i)) * δ i
    IsDualOptimal d lam p α' β ω (sortingPermMatrix σ) := by
  intro α'; obtain ⟨⟨hα, hβω, _, _, hβ0, _⟩, hmax⟩ := (isDualOptimal_iff _ _ _ _ _ _ _).1 hDual
  have hsum_perm : ∀ τ : Equiv.Perm (Fin m), IsSortingPerm δ τ →
      ∑ i : Fin m, lam (τ.symm i) * δ i = orderedMedianVec lam δ := fun τ hτ ↦
    ((Equiv.sum_comp τ fun i ↦ lam (τ.symm i) * δ i).symm.trans (by simp)).trans
      (orderedMedianVec_eq_sum_of_isSortingPerm lam δ hτ).symm
  have hobj_eq : dualObj p α' ω = dualObj p α ω := by
    simp only [dualObj_apply, α', Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
      hsum_perm σ hσ, hsum_perm σ₀ hσ₀, sub_self, add_zero]
  refine (isDualOptimal_iff _ _ _ _ _ _ _).2 ⟨(isDualFeasible_iff _ _ _ _ _ _).2
    ⟨fun i k ↦ ?_, hβω, sum_col_sortingPermMatrix σ, sum_row_sortingPermMatrix σ, hβ0,
      sortingPermMatrix_nonneg σ⟩, fun α'' β'' ω'' σ'' h'' ↦
        (hmax α'' β'' ω'' σ'' h'').trans_eq hobj_eq.symm⟩
  rw [sum_lam_sortingPermMatrix_mul]; have hi₀ := hα i k
  rw [sum_lam_sortingPermMatrix_mul] at hi₀; dsimp only [α']; linarith [hshift i k]

private lemma dist_xAxis {m : ℕ} (x : Fin m → ℝ) (i j : Fin m) :
    dist (!₂[x i, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) (!₂[x j, (0 : ℝ)]) = |x i - x j| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sub_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_sq_eq_abs]; simp

private lemma injective_xAxis {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) :
    Function.Injective (fun i : Fin m ↦ (!₂[x i, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) :=
  fun _ _ hij ↦ hx (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij)

private lemma isDualOptimal_of_singleCenter_xAxis {m : ℕ}
    (d : Matrix (Fin m) (Fin m) ℝ) {lam : Fin m → ℝ} (hlam : Antitone lam)
    (j : Fin m) (σ : Equiv.Perm (Fin m)) (hσ : IsSortingPerm (fun i : Fin m ↦ d i j) σ)
    (M : ℝ) (hM : ∀ i t : Fin m, lam (σ.symm t) * d t i ≤ M)
    (hsum : ∀ i : Fin m,
      ∑ t : Fin m, lam (σ.symm t) * d t j ≤ ∑ t : Fin m, lam (σ.symm t) * d t i) :
    ∃ u v : Fin m → ℝ, ∃ ω : ℝ,
      IsStronglySortable d lam 1 (centerIndicator {j})
        (Matrix.of fun _ k ↦ if k = j then 1 else 0) u v ∧
      IsDualOptimal d lam 1 (fun _ ↦ M)
        (dualBeta d lam (fun _ ↦ M) (sortingPermMatrix σ)) ω (sortingPermMatrix σ) ∧
      bepObj u v = orderedMedianVec lam (fun i : Fin m ↦ d i j) := by
  let y : Fin m → ℝ := centerIndicator {j}
  let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ k ↦ if k = j then 1 else 0
  let α : Fin m → ℝ := fun _ ↦ M
  have hcost : assignedCost d z = fun i : Fin m ↦ d i j := by
    ext i; rw [assignedCost_apply, Finset.sum_eq_single j (fun _ _ hk ↦ by simp [z, hk])
      (fun hm ↦ (hm (Finset.mem_univ j)).elim)]; simp [z]
  have hIp0 : IsBepIpFeasible d lam 1 y z (bepDualU lam (assignedCost d z))
      (bepDualV lam (assignedCost d z)) := (isBepIpFeasible_iff _ _ _ _ _ _ _).2
    ⟨isBinaryVec_centerIndicator {j}, fun _ k ↦ by by_cases hk : k = j <;> simp [z, hk],
      ⟨fun _ ↦ by simp [z], fun _ k ↦ by by_cases hk : k = j <;> simp [y, z, hk],
        by rw [sum_centerIndicator]; norm_num⟩, mul_le_bepDualU_add_bepDualV hlam _⟩
  have hsing : IsSingleCenterOcfCertificate d lam j α (sortingPermMatrix σ) :=
    (isSingleCenterOcfCertificate_iff _ _ _ _ _).2 ⟨fun i _ ↦ by
      simp only [orderedContribution_sortingPermMatrix, α]
      have hrew : ∀ k : Fin m, (∑ t : Fin m, max (M - lam (σ.symm t) * d t k) 0) =
          (m : ℝ) * M - ∑ t : Fin m, lam (σ.symm t) * d t k := fun k ↦ by
        simp_rw [fun t ↦ max_eq_left (sub_nonneg.2 (hM k t)), Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrew i, hrew j]; linarith [hsum i],
      fun t ↦ by rw [sum_lam_sortingPermMatrix_mul]; exact hM j t⟩
  obtain ⟨u, v, ω, hIp, hLp, _, hDual, _, hObjVal, _⟩ := ocf_converse_dual_and_bepLpOptimal hlam
    hIp0 (hcost ▸ hσ) ((isOcfCertificate_iff_isSingleCenterOcfCertificate_of_isBepIpFeasible hIp0
      (by simp [y]) α _).2 hsing)
  exact ⟨u, v, ω, ⟨hIp, hLp, α, dualBeta d lam α (sortingPermMatrix σ), ω, sortingPermMatrix σ,
    isBinaryMat_sortingPermMatrix σ, hDual⟩, hDual, hcost ▸ hObjVal⟩

/-- 4-point collinear Euclidean counterexample to `lemma:perm`: swapping two tied non-center
indices yields a valid sorting permutation `σ₁` for which no dual optimal tuple exists. -/
theorem not_lemma_perm_euclidean_counterexample :
    ∃ (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (lam : Fin 4 → ℝ) (y : Fin 4 → ℝ)
      (z : Matrix (Fin 4) (Fin 4) ℝ) (u v α : Fin 4 → ℝ) (β : Matrix (Fin 4) (Fin 4) ℝ)
      (ω : ℝ) (σ₀ σ₁ : Equiv.Perm (Fin 4)),
      Function.Injective P ∧ Antitone lam ∧ (∀ r : Fin 4, 0 ≤ lam r) ∧
      IsStronglySortable (pointDistMatrix P) lam 1 y z u v ∧
      IsDualOptimal (pointDistMatrix P) lam 1 α β ω (sortingPermMatrix σ₀) ∧
      IsSortingPerm (assignedCost (pointDistMatrix P) z) σ₀ ∧
      IsSortingPerm (assignedCost (pointDistMatrix P) z) σ₁ ∧
      ∀ α' : Fin 4 → ℝ, ∀ β' : Matrix (Fin 4) (Fin 4) ℝ, ∀ ω' : ℝ,
        ¬ IsDualOptimal (pointDistMatrix P) lam 1 α' β' ω' (sortingPermMatrix σ₁) := by
  let x : Fin 4 → ℝ := ![0, -1, 1, -4]
  let P : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ !₂[x i, 0]
  let d := pointDistMatrix P; let lam : Fin 4 → ℝ := ![5, 5, 4, 4]
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let σ₁ : Equiv.Perm (Fin 4) := σ₀ * Equiv.swap 1 2
  have hσ₀_ev : ∀ r : Fin 4, σ₀ r = ![3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₀_sy : ∀ r : Fin 4, σ₀.symm r = ![3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₁_ev : ∀ r : Fin 4, σ₁ r = ![3, 1, 2, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₁_sy : ∀ r : Fin 4, σ₁.symm r = ![3, 1, 2, 0] r := fun r ↦ by fin_cases r <;> decide
  have hd_eq : ∀ i j : Fin 4, d i j = |x i - x j| := fun i j ↦ dist_xAxis x i j
  have hlam_anti : Antitone lam := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;> norm_num [lam]
  have hcost : assignedCost d (Matrix.of fun _ j ↦ if j = 0 then 1 else 0) = fun i ↦ d i 0 := by
    ext i; rw [assignedCost_apply, Finset.sum_eq_single 0 (fun _ _ hj ↦ by simp [hj])
      (fun hm ↦ (hm (Finset.mem_univ 0)).elim)]; simp
  have hσ₀_sort : IsSortingPerm (fun i : Fin 4 ↦ d i 0) σ₀ := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;>
      simp only [Function.comp_apply, hσ₀_ev, hd_eq, x] <;> norm_num
  have hσ₁_sort : IsSortingPerm (assignedCost d (Matrix.of fun _ j ↦ if j = 0 then 1 else 0)) σ₁ :=
    fun r s h ↦ by
      fin_cases r <;> fin_cases s <;> simp at h <;>
        simp only [Function.comp_apply, hcost, hσ₁_ev, hd_eq, x] <;> norm_num
  obtain ⟨u, v, ω, hStrong, hDual, hObjVal⟩ := isDualOptimal_of_singleCenter_xAxis d hlam_anti 0
    σ₀ hσ₀_sort 100 (fun i t ↦ by fin_cases i <;> fin_cases t <;> simp only [hσ₀_sy] <;>
      norm_num [hd_eq, lam, x])
    (fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_four, hσ₀_sy] <;> norm_num [hd_eq, lam, x])
  refine ⟨P, lam, centerIndicator {0}, Matrix.of (fun _ j ↦ if j = 0 then 1 else 0), u, v,
    fun _ ↦ 100, dualBeta d lam (fun _ ↦ 100) (sortingPermMatrix σ₀), ω, σ₀, σ₁,
    injective_xAxis (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by norm_num [x])),
    hlam_anti, (fun r ↦ by fin_cases r <;> norm_num [lam]), hStrong, hDual, hcost ▸ hσ₀_sort,
    hσ₁_sort, fun α' β' ω' hDual' ↦ ?_⟩
  have hEq29 : dualObj 1 α' ω' = 29 := (dualObj_eq_bepObj_of_optimal hStrong.2.1 hDual').trans
    (by rw [hObjVal, orderedMedianVec_eq_sum_of_isSortingPerm lam _ hσ₀_sort, Fin.sum_univ_four]
        simp only [hσ₀_ev]; norm_num [hd_eq, lam, x])
  obtain ⟨hα', hβω', _, _, _, _⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hDual'.1
  have hsum1 : ∑ t : Fin 4, α' t ≤
      (∑ t : Fin 4, β' t 1) + ∑ t : Fin 4, lam (σ₁.symm t) * d t 1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ ↦ by
      have h := hα' t 1; rwa [sum_lam_sortingPermMatrix_mul] at h
  have hsum_d1 : ∑ t : Fin 4, lam (σ₁.symm t) * d t 1 = 27 := by
    rw [Fin.sum_univ_four]; simp only [hσ₁_sy]; norm_num [hd_eq, lam, x]
  rw [dualObj_apply, Nat.cast_one, one_mul] at hEq29; linarith [hβω' 1]

end LemmaPerm

/-! ### Free-of-equidistance sufficiency (`prop:equidistance`): repair and counterexample -/

section EquidistanceProp

private lemma sum_permWeight_mul_eq_orderedMedianVec_of_compSlack {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hLp : IsBepLpOptimal d lam p y z u v)
    {σ : Matrix (Fin m) (Fin m) ℝ} (hds : σ ∈ doublyStochastic ℝ (Fin m))
    (hcs4 : ∀ i r : Fin m, σ i r * (u i + v r - lam r * assignedCost d z i) = 0) :
    ∑ i : Fin m, permWeight lam σ i * assignedCost d z i =
      orderedMedianVec lam (assignedCost d z) := by
  calc ∑ i : Fin m, permWeight lam σ i * assignedCost d z i
      = ∑ i : Fin m, ∑ r : Fin m, σ i r * (lam r * assignedCost d z i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [permWeight_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = (∑ i : Fin m, ∑ r : Fin m, σ i r * u i) + ∑ i : Fin m, ∑ r : Fin m, σ i r * v r := by
        simp_rw [fun i r ↦ (by linarith [hcs4 i r] :
          σ i r * (lam r * assignedCost d z i) = σ i r * u i + σ i r * v r),
          Finset.sum_add_distrib]
    _ = bepObj u v := by
        rw [bepObj_def]; congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hds i, one_mul]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hds r, one_mul]
    _ = orderedMedianVec lam (assignedCost d z) :=
      bepObj_eq_orderedMedianVec_of_isBepLpOptimal hlam hLp

private lemma exists_compl_rank_ge_of_rank_lt {m p : ℕ} (Q : Finset (Fin m))
    (hcompl : (Finset.univ \ Q).card = m - p) (hmp : m - p < m)
    (π : Equiv.Perm (Fin m)) {i : Fin m} (hiQ : i ∈ Q) (hlt : (π.symm i : ℕ) < m - p) :
    ∃ k ∉ Q, m - p ≤ (π.symm k : ℕ) := by
  let T : Finset (Fin m) := Finset.Iio ⟨m - p, hmp⟩
  let U : Finset (Fin m) := (Finset.univ \ Q).image π.symm
  have hTU : ¬ (U ⊆ T) := fun hsub ↦ by
    have hsub' : U ⊆ T.erase (π.symm i) := fun s hs ↦ Finset.mem_erase.2
      ⟨by rintro rfl; obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.1 hs
          exact (Finset.mem_sdiff.1 hk).2 ((by simpa using congrArg π hkEq : k = i) ▸ hiQ),
        hsub hs⟩
    have hlt_card : U.card < T.card := (Finset.card_le_card hsub').trans_lt
      (Finset.card_erase_lt_of_mem (Finset.mem_Iio.2 (Fin.mk_lt_mk.2 hlt)))
    rw [Finset.card_image_of_injective _ π.symm.injective, hcompl, Fin.card_Iio] at hlt_card
    dsimp only at hlt_card; omega
  obtain ⟨_, hsU, hsT⟩ := Finset.not_subset.1 hTU
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hsU
  exact ⟨k, (Finset.mem_sdiff.1 hk).2, by simpa [T, Finset.mem_Iio, Fin.lt_def] using hsT⟩

/-- Repaired free-of-equidistance sufficiency for general `p`: under symmetry, free-of-
equidistance, zero diagonal, positive off-diagonal entries, closest assignment, and constant
bottom `p` weights, any LP-optimal mixed-integer BEP solution is strongly sortable. -/
theorem isStronglySortable_of_isFreeOfEquidistance_of_const_bottom {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d)
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j)
    {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hbot : ∀ r₁ r₂ : Fin m, m - p ≤ (r₁ : ℕ) → m - p ≤ (r₂ : ℕ) → lam r₁ = lam r₂)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hcl : IsClosestAssignment d y z) (hIp : IsBepIpFeasible d lam p y z u v)
    (hLp : IsBepLpOptimal d lam p y z u v) : IsStronglySortable d lam p y z u v := by
  classical
  obtain ⟨α, σ, ω, hσ_ds, hDual, _, _, _, hcs4⟩ :=
    bepLpOptimal_imp_exists_doublyStochastic_ocf hIp hLp
  by_cases hm : m = 0
  · subst hm; let σ₀ : Equiv.Perm (Fin 0) := Equiv.refl _
    exact ⟨hIp, hLp, α, dualBeta d lam α (sortingPermMatrix σ₀), ω, sortingPermMatrix σ₀,
      isBinaryMat_sortingPermMatrix σ₀, isDualOptimal_of_permWeight_eq hDual
      (sortingPermMatrix_mem_doublyStochastic σ₀) fun i ↦ Fin.elim0 i⟩
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  have hcard : (openCenterSet y).card = p :=
    card_openCenterSet_of_isBinaryVec hy ((isLocAllocConstraints_iff p y z).1 hloc).2.2
  have hp_pos : 1 ≤ p :=
    let ⟨j₀, hj₀Q, _, _⟩ := exists_unique_assigned_center hy hz hloc ⟨0, Nat.pos_of_ne_zero hm⟩
    (Finset.card_pos.2 ⟨j₀, hj₀Q⟩).trans_eq hcard
  have hmp_lt : m - p < m := by have := card_le_of_isBepLpFeasible hLp.1; omega
  let Q : Finset (Fin m) := openCenterSet y
  have hQ : Q.Nonempty := Finset.card_pos.1 (by rw [show Q.card = p from hcard]; exact hp_pos)
  have hass := assignedCost_eq_closestDist_of_isClosestAssignment d hy hz hloc hcl hQ
  let δ : Fin m → ℝ := assignedCost d z; let σ₀ : Equiv.Perm (Fin m) := sortDescPerm δ
  have heq := sum_permWeight_mul_eq_orderedMedianVec_of_compSlack hlam hLp hσ_ds hcs4
  have hδ_zero : ∀ i ∈ Q, δ i = 0 := fun i hi ↦ (congrFun hass i).trans
    (closestDist_eq_zero_of_mem hQ hi (hdiag i) fun c _ ↦
      (eq_or_ne i c).elim (fun h ↦ h ▸ (hdiag i).symm.le) fun h ↦ (hpos i c h).le)
  have hδ_pos : ∀ k ∉ Q, 0 < δ k := fun k hk ↦ by
    rw [show δ k = closestDist d Q hQ k from congrFun hass k]
    obtain ⟨c, hcQ, hcd⟩ := exists_mem_eq_closestDist d hQ k
    exact hcd ▸ hpos k c fun h ↦ hk (h ▸ hcQ)
  have hcompl_card : (Finset.univ \ Q).card = m - p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  have hbot_rank : ∀ i ∈ Q, m - p ≤ (σ₀.symm i : ℕ) := fun i hiQ ↦ by
    by_contra hlt; have hlt' : (σ₀.symm i : ℕ) < m - p := Nat.lt_of_not_ge hlt
    obtain ⟨k, hkQ, hk_ge⟩ := exists_compl_rank_ge_of_rank_lt Q hcompl_card hmp_lt σ₀ hiQ hlt'
    have hle_val : δ k ≤ δ i := by
      simpa [σ₀] using (isSortingPerm_sortDescPerm δ).antitone
        (show σ₀.symm i < σ₀.symm k from Fin.lt_def.2 (hlt'.trans_le hk_ge)).le
    linarith [hδ_zero i hiQ, hδ_pos k hkQ]
  have hw_eq : ∀ i : Fin m, permWeight lam σ i = lam (σ₀.symm i) := fun i ↦ by
    by_cases hi : i ∈ Q
    · refine permWeight_eq_of_forall_perm_maximizer hlam δ hσ_ds heq fun π hπ ↦ ?_
      have hmono := (sum_mul_comp_perm_eq_orderedMedianVec_iff_monovary hlam δ π).1 hπ
      by_cases hr_ge : m - p ≤ (π.symm i : ℕ)
      · exact hbot (π.symm i) (σ₀.symm i) hr_ge (hbot_rank i hi)
      · have hr_lt : (π.symm i : ℕ) < m - p := Nat.lt_of_not_ge hr_ge
        obtain ⟨k, hkQ, hk_ge⟩ := exists_compl_rank_ge_of_rank_lt Q hcompl_card hmp_lt π hi hr_lt
        have hlt_val : δ (π (π.symm i)) < δ (π (π.symm k)) := by
          simp only [Equiv.apply_symm_apply]; linarith [hδ_zero i hi, hδ_pos k hkQ]
        exact (le_antisymm (hmono hlt_val) (hlam (Fin.lt_def.2 (hr_lt.trans_le hk_ge)).le)).trans
          (hbot (π.symm k) (σ₀.symm i) hk_ge (hbot_rank i hi))
    · refine permWeight_eq_of_unique_dist hlam δ hσ_ds heq fun k hki ↦ ?_
      rw [show δ k = closestDist d Q hQ k from congrFun hass k,
        show δ i = closestDist d Q hQ i from congrFun hass i]
      exact hfree.closestDist_ne_of_notMem hsym hdiag hpos Q hQ hi hki
  exact ⟨hIp, hLp, α, dualBeta d lam α σ, ω, sortingPermMatrix σ₀, isBinaryMat_sortingPermMatrix σ₀,
    isDualOptimal_of_permWeight_eq hDual (sortingPermMatrix_mem_doublyStochastic σ₀) fun i ↦ by
      rw [permWeight_sortingPermMatrix, hw_eq i]⟩

/-- Under strictly positive non-increasing weights, any LP-optimal mixed-integer BEP solution
automatically assigns every point to a closest open center. -/
theorem isClosestAssignment_of_isBepLpOptimal_of_pos {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) (hlam_pos : ∀ r : Fin m, 0 < lam r)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v) :
    IsClosestAssignment d y z := by
  intro i₀ j₀ hj₀1 c hc1; by_contra hnot
  have hlt : d i₀ c < d i₀ j₀ := lt_of_not_ge hnot
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  let z' : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if i = i₀ then (if j = c then 1 else 0) else z i j
  have hz'_unit : IsUnitIntervalMat z' := fun i j ↦ by
    by_cases hi : i = i₀
    · by_cases hj : j = c <;> simp [z', hi, hj]
    · simp [z', hi, (hz.isUnitIntervalMat i j).1, (hz.isUnitIntervalMat i j).2]
  have hloc' : IsLocAllocConstraints p y z' :=
    ⟨fun i ↦ by
        by_cases hi : i = i₀ <;> simp [z', hi, ((isLocAllocConstraints_iff p y z).1 hloc).1 i],
      fun i j ↦ by
        by_cases hi : i = i₀
        · by_cases hj : j = c <;> simp [z', hi, hj, hc1, (hy.isUnitIntervalVec j).1]
        · simp [z', hi, ((isLocAllocConstraints_iff p y z).1 hloc).2.1 i j],
      ((isLocAllocConstraints_iff p y z).1 hloc).2.2⟩
  let δ := assignedCost d z; let δ' := assignedCost d z'
  have hδ'_lt : δ' i₀ < δ i₀ := by
    have h0 := assignedCost_eq_of_isBinaryMat_eq_one (d := d) hz
      ((isLocAllocConstraints_iff p y z).1 hloc).1 hj₀1
    have h1 : δ' i₀ = d i₀ c := by
      change (∑ j : Fin m, z' i₀ j * d i₀ j) = d i₀ c
      rw [Finset.sum_eq_single c (fun _ _ hj ↦ by simp [z', hj])
        (fun hm ↦ (hm (Finset.mem_univ c)).elim)]; simp [z']
    linarith
  have hδ'_eq : ∀ i : Fin m, i ≠ i₀ → δ' i = δ i := fun i hi ↦ by
    simp only [δ, δ', assignedCost_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [z', hi]
  let σ' : Equiv.Perm (Fin m) := sortDescPerm δ'
  have hstrict : orderedMedianVec lam δ' < orderedMedianVec lam δ := by
    rw [orderedMedianVec_eq_sum_of_isSortingPerm lam δ' (isSortingPerm_sortDescPerm δ')]
    refine (Finset.sum_lt_sum (fun r _ ↦ by
        by_cases hr : σ' r = i₀
        · rw [hr]; exact mul_le_mul_of_nonneg_left hδ'_lt.le (hlam_pos r).le
        · rw [hδ'_eq (σ' r) hr])
      ⟨σ'.symm i₀, Finset.mem_univ _, by
        dsimp only [σ']; rw [Equiv.apply_symm_apply]
        exact mul_lt_mul_of_pos_left hδ'_lt (hlam_pos _)⟩).trans_le
      (sum_mul_comp_perm_le_orderedMedianVec hlam δ σ')
  have hopt_le := ((isBepLpOptimal_iff _ _ _ _ _ _ _).1 hLp).2 y z' (bepDualU lam δ')
    (bepDualV lam δ') ((isBepLpFeasible_iff _ _ _ _ _ _ _).2
      ⟨hy.isUnitIntervalVec, hz'_unit, hloc', mul_le_bepDualU_add_bepDualV hlam δ'⟩)
  rw [bepObj_eq_orderedMedianVec_of_isBepLpOptimal hlam hLp,
    bepObj_bepDual_eq_orderedMedianVec] at hopt_le; linarith

/-- Unconditional single-center (`p = 1`) free-of-equidistance sufficiency for strong
sortability. -/
theorem isStronglySortable_of_isFreeOfEquidistance_one {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d)
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j)
    {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam 1 y z u v) (hLp : IsBepLpOptimal d lam 1 y z u v) :
    IsStronglySortable d lam 1 y z u v := by
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  have hcl : IsClosestAssignment d y z := fun i j hj c hc ↦ by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1
      ((card_openCenterSet_of_isBinaryVec hy ((isLocAllocConstraints_iff 1 y z).1 hloc).2.2).symm ▸
        one_pos)
    have hQ : openCenterSet y = {j₀} := (openCenterSet_eq_singleton_and_col_eq_one_of_one hy hz hloc
      ((mem_openCenterSet_iff y j₀).1 hj₀)).1
    obtain ⟨j₁, hj₁Q, _, hj₁0⟩ := exists_unique_assigned_center hy hz hloc i
    have hc_eq : c = j₀ := Finset.mem_singleton.1 (hQ ▸ (mem_openCenterSet_iff y c).2 hc)
    have hj₁_eq : j₁ = j₀ := Finset.mem_singleton.1 (hQ ▸ hj₁Q)
    have hj_eq : j = j₁ := by_contra fun hne ↦ by linarith [hj₁0 j hne]
    rw [hc_eq, hj_eq, hj₁_eq]
  exact isStronglySortable_of_isFreeOfEquidistance_of_const_bottom hsym hfree hdiag hpos hlam
    (fun r₁ r₂ _ _ ↦ congrArg lam (Fin.ext (by omega))) hcl hIp hLp

private def eqExCoords : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (16, 12) | 2 => (-35, 12)
  | 3 => (1000, 0) | 4 => (1032, 24) | 5 => (930, 24)

private noncomputable def eqExP (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((eqExCoords i).1 : ℝ), ((eqExCoords i).2 : ℝ)]

private def sqDistZ (i j : Fin 6) : ℤ :=
  ((eqExCoords i).1 - (eqExCoords j).1) ^ 2 + ((eqExCoords i).2 - (eqExCoords j).2) ^ 2

private lemma eqExP_dist_sq (i j : Fin 6) : dist (eqExP i) (eqExP j) ^ 2 = (sqDistZ i j : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [eqExP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs, sqDistZ]; push_cast; ring

private lemma eqExP_inj : Function.Injective eqExP :=
  have h0 : ∀ i j : Fin 6, sqDistZ i j = 0 ↔ i = j := by decide
  fun i j hij ↦ (h0 i j).1 (Int.cast_eq_zero.1 (by rw [← eqExP_dist_sq, hij, dist_self]; norm_num))

private lemma eqExP_free : IsFreeOfEquidistance (pointDistMatrix eqExP) :=
  have hZ : ∀ i₁ j₁ : Fin 6, i₁ < j₁ → ∀ i₂ j₂ : Fin 6, i₂ < j₂ →
      sqDistZ i₁ j₁ = sqDistZ i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ h₁
    fin_cases i₁ <;> fin_cases j₁ <;>
      first | exact absurd h₁ (by decide) | (dsimp only; decide)
  fun i₁ j₁ i₂ j₂ h₁ h₂ hEq ↦ hZ i₁ j₁ h₁ i₂ j₂ h₂ (Int.cast_injective (by
    rw [← eqExP_dist_sq, ← eqExP_dist_sq]; exact congrArg (· ^ 2) hEq))

private lemma eqExP_dist_of_sq {i j : Fin 6} {r : ℕ} (hr : sqDistZ i j = (r : ℤ) ^ 2) :
    pointDistMatrix eqExP i j = (r : ℝ) := by
  rw [pointDistMatrix_apply, ← Real.sqrt_sq (dist_nonneg (x := eqExP i) (y := eqExP j)),
    eqExP_dist_sq, hr]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg r)

private lemma eqExP_intra :
    pointDistMatrix eqExP 0 1 = 20 ∧ pointDistMatrix eqExP 1 0 = 20 ∧
    pointDistMatrix eqExP 0 2 = 37 ∧ pointDistMatrix eqExP 2 0 = 37 ∧
    pointDistMatrix eqExP 1 2 = 51 ∧ pointDistMatrix eqExP 2 1 = 51 ∧
    pointDistMatrix eqExP 3 4 = 40 ∧ pointDistMatrix eqExP 4 3 = 40 ∧
    pointDistMatrix eqExP 3 5 = 74 ∧ pointDistMatrix eqExP 5 3 = 74 ∧
    pointDistMatrix eqExP 4 5 = 102 ∧ pointDistMatrix eqExP 5 4 = 102 :=
  let s := pointDistMatrix_symm eqExP
  ⟨eqExP_dist_of_sq (by decide), (s 1 0).trans (eqExP_dist_of_sq (by decide)),
   eqExP_dist_of_sq (by decide), (s 2 0).trans (eqExP_dist_of_sq (by decide)),
   eqExP_dist_of_sq (by decide), (s 2 1).trans (eqExP_dist_of_sq (by decide)),
   eqExP_dist_of_sq (by decide), (s 4 3).trans (eqExP_dist_of_sq (by decide)),
   eqExP_dist_of_sq (by decide), (s 5 3).trans (eqExP_dist_of_sq (by decide)),
   eqExP_dist_of_sq (by decide), (s 5 4).trans (eqExP_dist_of_sq (by decide))⟩

private lemma eqExP_cross_ge_900 {i j : Fin 6}
    (hcross : ((i : ℕ) < 3 ∧ 3 ≤ (j : ℕ)) ∨ (3 ≤ (i : ℕ) ∧ (j : ℕ) < 3)) :
    900 ≤ pointDistMatrix eqExP i j := by
  have hZ : ∀ a b : Fin 6, ((a : ℕ) < 3 ∧ 3 ≤ (b : ℕ)) ∨ (3 ≤ (a : ℕ) ∧ (b : ℕ) < 3) →
      810000 ≤ sqDistZ a b := by decide
  have hsq : (900 : ℝ) ^ 2 ≤ dist (eqExP i) (eqExP j) ^ 2 := by
    rw [eqExP_dist_sq]; exact_mod_cast hZ i j hcross
  rw [pointDistMatrix_apply]; nlinarith [dist_nonneg (x := eqExP i) (y := eqExP j)]

private lemma eqExP_dual_impossible {α' : Fin 6 → ℝ} {β' : Matrix (Fin 6) (Fin 6) ℝ} {ω' : ℝ}
    {π : Equiv.Perm (Fin 6)}
    (hFeas' : IsDualFeasible (pointDistMatrix eqExP) (kSumWeights 6 5) α' β' ω'
      (sortingPermMatrix π)) : dualObj 2 α' ω' < 171 := by
  let lam := kSumWeights 6 5
  obtain ⟨_, hd10, _, hd20, _, hd21, _, hd43, _, hd53, _, hd54⟩ := eqExP_intra
  have hd_diag : ∀ i : Fin 6, pointDistMatrix eqExP i i = 0 := pointDistMatrix_diag eqExP
  obtain ⟨hα', hβω', _, _, hβ0, _⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hFeas'
  have hle_sum : ∀ (S : Finset (Fin 6)) (j : Fin 6), ∑ i ∈ S, α' i ≤
      (∑ i : Fin 6, β' i j) + ∑ i ∈ S, lam (π.symm i) * pointDistMatrix eqExP i j := fun S j ↦ by
    have h1 : ∑ i ∈ S, α' i ≤ ∑ i ∈ S, (β' i j + lam (π.symm i) * pointDistMatrix eqExP i j) :=
      Finset.sum_le_sum fun i _ ↦ by have h := hα' i j; rwa [sum_lam_sortingPermMatrix_mul] at h
    have h2 : ∑ i ∈ S, β' i j ≤ ∑ i : Fin 6, β' i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hβ0 i j
    rw [Finset.sum_add_distrib] at h1; linarith
  have hw_bin : ∀ i : Fin 6, lam (π.symm i) = if i = π 5 then 0 else 1 := fun i ↦ by
    by_cases hi : i = π 5
    · subst hi; simp [lam, kSumWeights_apply]
    · have hne : π.symm i ≠ 5 := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
      have hlt5 : (π.symm i : ℕ) < 5 := Nat.lt_of_le_of_ne
        (Nat.le_of_lt_succ (π.symm i).isLt) fun h ↦ hne (Fin.ext h)
      simp [lam, kSumWeights_apply, hi, hlt5]
  have hmul_le : ∀ (i : Fin 6) (c : ℝ), 0 ≤ c → lam (π.symm i) * c ≤ c := fun i c hc ↦
    mul_le_of_le_one_left hc (by rw [hw_bin]; split_ifs <;> norm_num)
  rw [dualObj_apply, show ∑ i : Fin 6, α' i = α' 0 + α' 1 + α' 2 + α' 3 + α' 4 + α' 5 by
      simp [Fin.sum_univ_six], Nat.cast_ofNat]
  have ha0 := hle_sum {0, 1, 2} 0; have hb3 := hle_sum {3, 4, 5} 3
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton, hd_diag, hd10, hd20, hd43, hd53] at ha0 hb3
  have hm1 := hmul_le 1 20 (by norm_num); have hm2 := hmul_le 2 37 (by norm_num)
  have hm4 := hmul_le 4 40 (by norm_num); have hm5 := hmul_le 5 74 (by norm_num)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 6, π 5 = i₀ := ⟨_, rfl⟩
  fin_cases i₀
  · have hw0 : lam (π.symm 0) = 0 := by rw [hw_bin, hi₀]; simp
    have ha := hle_sum {0, 3, 4, 5} 3; have hb := hle_sum {1, 2} 1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hw0, zero_mul, hd_diag, hd43, hd53,
      hd21] at ha hb
    linarith [hmul_le 2 51 (by norm_num), hβω' 3, hβω' 1, ha, hb, hm4, hm5]
  · rw [show lam (π.symm 1) = 0 from by rw [hw_bin, hi₀]; simp, zero_mul] at ha0
    linarith [hβω' 0, hβω' 3, ha0, hb3, hm2, hm4, hm5]
  · rw [show lam (π.symm 2) = 0 from by rw [hw_bin, hi₀]; simp, zero_mul] at ha0
    linarith [hβω' 0, hβω' 3, ha0, hb3, hm1, hm4, hm5]
  · have hw3 : lam (π.symm 3) = 0 := by rw [hw_bin, hi₀]; simp
    have ha := hle_sum {0, 1, 2, 3} 0; have hb := hle_sum {4, 5} 4
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hw3, zero_mul, hd_diag, hd10, hd20,
      hd54] at ha hb
    linarith [hmul_le 5 102 (by norm_num), hβω' 0, hβω' 4, ha, hb, hm1, hm2]
  · rw [show lam (π.symm 4) = 0 from by rw [hw_bin, hi₀]; simp, zero_mul] at hb3
    linarith [hβω' 0, hβω' 3, ha0, hb3, hm1, hm2, hm5]
  · rw [show lam (π.symm 5) = 0 from by rw [hw_bin, hi₀]; simp, zero_mul] at hb3
    linarith [hβω' 0, hβω' 3, ha0, hb3, hm1, hm2, hm4]

/-- 6-point non-collinear free-of-equidistance Euclidean counterexample showing that
`prop:equidistance` fails for `p = 2` and `5`-sum weights (`kSumWeights 6 5 = ![1,1,1,1,1,0]`):
`(y, z, u, v)` is mixed-integer BEP LP-optimal, yet no strongly sortable solution exists. -/
theorem not_prop_equidistance_p_two_euclidean_counterexample :
    ∃ (P : Fin 6 → EuclideanSpace ℝ (Fin 2)) (y : Fin 6 → ℝ)
      (z : Matrix (Fin 6) (Fin 6) ℝ) (u v : Fin 6 → ℝ),
      Function.Injective P ∧ IsFreeOfEquidistance (pointDistMatrix P) ∧
      Antitone (kSumWeights 6 5) ∧ (∀ r : Fin 6, 0 ≤ kSumWeights 6 5 r) ∧
      IsBepIpFeasible (pointDistMatrix P) (kSumWeights 6 5) 2 y z u v ∧
      IsBepLpOptimal (pointDistMatrix P) (kSumWeights 6 5) 2 y z u v ∧
      ∀ y' z' u' v',
        ¬ IsStronglySortable (pointDistMatrix P) (kSumWeights 6 5) 2 y' z' u' v' := by
  let d := pointDistMatrix eqExP; let lam := kSumWeights 6 5
  let y := centerIndicator ({0, 3} : Finset (Fin 6))
  let z : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j ↦ if ((i : ℕ) < 3 ∧ j = 0) ∨ (3 ≤ (i : ℕ) ∧ j = 3) then 1 else 0
  let δ := assignedCost d z; let u := bepDualU lam δ; let v := bepDualV lam δ
  obtain ⟨hd01, hd10, hd02, hd20, hd12, hd21, hd34, hd43, hd35, hd53, hd45, hd54⟩ := eqExP_intra
  have hd_diag : ∀ i : Fin 6, pointDistMatrix eqExP i i = 0 := pointDistMatrix_diag eqExP
  have hIp : IsBepIpFeasible d lam 2 y z u v := (isBepIpFeasible_iff _ _ _ _ _ _ _).2
    ⟨isBinaryVec_centerIndicator {0, 3},
      fun i j ↦ by by_cases h : ((i : ℕ) < 3 ∧ j = 0) ∨ (3 ≤ (i : ℕ) ∧ j = 3) <;> simp [z, h],
      ⟨fun i ↦ by fin_cases i <;> simp [z],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [y, z],
        by rw [sum_centerIndicator]; norm_num⟩,
      mul_le_bepDualU_add_bepDualV (antitone_kSumWeights 6 5) δ⟩
  have hcost_val : δ 0 = 0 ∧ δ 1 = 20 ∧ δ 2 = 37 ∧ δ 3 = 0 ∧ δ 4 = 40 ∧ δ 5 = 74 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [δ, d, assignedCost_apply, Fin.sum_univ_six,
      z, Matrix.of_apply, hd_diag, hd10, hd20, hd43, hd53]; norm_num
  let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 3 5 * Equiv.swap 1 3 * Equiv.swap 4 1
  have hσ₀_eval : ∀ r : Fin 6, σ₀ r = ![5, 4, 2, 1, 0, 3] r := fun r ↦ by fin_cases r <;> decide
  have hσ_sort : IsSortingPerm δ σ₀ := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp at hrs <;>
      simp only [Function.comp_apply, hσ₀_eval] <;> norm_num [hcost_val]
  have hObj171 : bepObj u v = 171 := by
    rw [bepObj_bepDual_eq_orderedMedianVec,
      orderedMedianVec_eq_sum_of_isSortingPerm lam _ hσ_sort, Fin.sum_univ_six]
    simp only [hσ₀_eval, lam, kSumWeights_apply]; norm_num [hcost_val]
  let σ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i r ↦
    if i = 0 ∧ (r = 4 ∨ r = 5) then 1 / 2 else if i = 3 ∧ (r = 4 ∨ r = 5) then 1 / 2
    else if (i = 1 ∧ r = 3) ∨ (i = 2 ∧ r = 2) ∨ (i = 4 ∧ r = 1) ∨ (i = 5 ∧ r = 0) then 1 else 0
  have hσ_ds : σ ∈ doublyStochastic ℝ (Fin 6) :=
    mem_doublyStochastic_iff_sum.2 ⟨fun i r ↦ by fin_cases i <;> fin_cases r <;> norm_num [σ],
      fun i ↦ by fin_cases i <;> simp [σ, Fin.sum_univ_six] <;> norm_num,
      fun r ↦ by fin_cases r <;> simp [σ, Fin.sum_univ_six] <;> norm_num⟩
  have hw_eq : ∀ i : Fin 6, permWeight lam σ i = if i = 0 ∨ i = 3 then (1 / 2 : ℝ) else 1 :=
    fun i ↦ by fin_cases i <;> simp [permWeight_apply, Fin.sum_univ_six, σ, lam, kSumWeights_apply]
  let α : Fin 6 → ℝ := ![60, 48, 50, 19, 96, 100]
  have hDualFeas : IsDualFeasible d lam α (dualBeta d lam α σ) 101 σ := by
    refine isDualFeasible_dualBeta_of_doublyStochastic d lam α hσ_ds fun j ↦ ?_
    rw [orderedContribution_eq_sum_max_sub_permWeight, Fin.sum_univ_six]
    have hcross : ∀ i k : Fin 6, (((i : ℕ) < 3 ∧ 3 ≤ (k : ℕ)) ∨ (3 ≤ (i : ℕ) ∧ (k : ℕ) < 3)) →
        max (α i - permWeight lam σ i * pointDistMatrix eqExP i k) 0 = 0 := fun i k hcr ↦
      max_eq_right (by
        have hα_le : α i ≤ 100 := by fin_cases i <;> norm_num [α]
        have hw_ge : (1 / 2 : ℝ) ≤ permWeight lam σ i := by rw [hw_eq i]; split_ifs <;> norm_num
        nlinarith [eqExP_cross_ge_900 hcr])
    dsimp only [d]; fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk]
    · rw [hcross 3 0 (by decide), hcross 4 0 (by decide), hcross 5 0 (by decide)]
      simp only [hw_eq, hd_diag, hd10, hd20]; norm_num [α]
    · rw [hcross 3 1 (by decide), hcross 4 1 (by decide), hcross 5 1 (by decide)]
      simp only [hw_eq, hd01, hd_diag, hd21]; norm_num [α]
    · rw [hcross 3 2 (by decide), hcross 4 2 (by decide), hcross 5 2 (by decide)]
      simp only [hw_eq, hd02, hd12, hd_diag]; norm_num [α]
    · rw [hcross 0 3 (by decide), hcross 1 3 (by decide), hcross 2 3 (by decide)]
      simp only [hw_eq, hd_diag, hd43, hd53]; norm_num [α]
    · rw [hcross 0 4 (by decide), hcross 1 4 (by decide), hcross 2 4 (by decide)]
      simp only [hw_eq, hd34, hd_diag, hd54]; norm_num [α]
    · rw [hcross 0 5 (by decide), hcross 1 5 (by decide), hcross 2 5 (by decide)]
      simp only [hw_eq, hd35, hd45, hd_diag]; norm_num [α]
  have hLpOpt : IsBepLpOptimal d lam 2 y z u v :=
    isBepLpOptimal_of_compSlack hIp.isBepLpFeasible hDualFeas
      (by rw [hObj171, dualObj_apply, Fin.sum_univ_six]; norm_num [α])
  refine ⟨eqExP, y, z, u, v, eqExP_inj, eqExP_free, antitone_kSumWeights 6 5,
    kSumWeights_nonneg 6 5, hIp, hLpOpt, fun y' z' u' v' hStrong ↦ ?_⟩
  obtain ⟨α', β', ω', σ_bin, hbin, hDual'⟩ := hStrong.2.2
  have hObj' : bepObj u' v' = 171 :=
    (le_antisymm (hStrong.2.1.2 y z u v hIp.isBepLpFeasible)
      (hLpOpt.2 y' z' u' v' hStrong.2.1.1)).trans hObj171
  have hEq171 : dualObj 2 α' ω' = 171 :=
    (dualObj_eq_bepObj_of_optimal hStrong.2.1 hDual').trans hObj'
  obtain ⟨π, rfl⟩ := exists_eq_sortingPermMatrix_of_isBinaryMat_of_mem_doublyStochastic hbin
    hDual'.1.mem_doublyStochastic
  exact (eqExP_dual_impossible hDual'.1).ne hEq171

end EquidistanceProp

/-! ### Section 4.3: Conic combinations of `\lambda`-weights -/

section ConicWeights

private lemma bepObj_smul {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    bepObj (c • u) (c • v) = c * bepObj u v := by
  simp only [bepObj_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private lemma isBepConstraints_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hcon : IsBepConstraints d lam p y z u v) :
    IsBepConstraints d (c • lam) p y z (c • u) (c • v) :=
  ⟨((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1, fun i r ↦ by
    have h := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).2 i r
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left h hc⟩

lemma isBepIpFeasible_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) : IsBepIpFeasible d (c • lam) p y z (c • u) (c • v) :=
  (isBepIpFeasible_iff _ _ _ _ _ _ _).2 ⟨hIp.1, hIp.2.1, isBepConstraints_smul hc hIp.2.2⟩

lemma isBepLpFeasible_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hP : IsBepLpFeasible d lam p y z u v) : IsBepLpFeasible d (c • lam) p y z (c • u) (c • v) :=
  (isBepLpFeasible_iff _ _ _ _ _ _ _).2 ⟨hP.1, hP.2.1, isBepConstraints_smul hc hP.2.2⟩

private lemma smul_obj_le {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {u v : Fin m → ℝ} {z' : Matrix (Fin m) (Fin m) ℝ} {u' v' : Fin m → ℝ}
    (hcon' : ∀ i r : Fin m, (c • lam) r * assignedCost d z' i ≤ u' i + v' r)
    (hpos_le : 0 < c → bepObj u v ≤ bepObj (c⁻¹ • u') (c⁻¹ • v')) :
    bepObj (c • u) (c • v) ≤ bepObj u' v' := by
  rw [bepObj_smul]; rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_mul]; exact (by rw [orderedMedianVec_smul_left, zero_mul] :
      (0 : ℝ) = orderedMedianVec ((0 : ℝ) • lam) (assignedCost d z')).trans_le
      (orderedMedianVec_le_bepObj hcon')
  · have hmul := mul_le_mul_of_nonneg_left ((hpos_le hcpos).trans_eq (bepObj_smul c⁻¹ u' v')) hc
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

/-- Positive scaling invariance of BEP LP optimality (`c \ge 0`). -/
theorem isBepLpOptimal_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hLp : IsBepLpOptimal d lam p y z u v) : IsBepLpOptimal d (c • lam) p y z (c • u) (c • v) :=
  (isBepLpOptimal_iff _ _ _ _ _ _ _).2 ⟨isBepLpFeasible_smul hc hLp.1, fun y' z' u' v' hP' ↦
    smul_obj_le hc hP'.2.2.2 fun hcpos ↦ hLp.2 y' z' (c⁻¹ • u') (c⁻¹ • v') (by
      have hsc := isBepLpFeasible_smul (inv_nonneg.2 hc) hP'
      rwa [inv_smul_smul₀ hcpos.ne'] at hsc)⟩

/-- Positive scaling invariance of BEP MILP optimality (`c \ge 0`). -/
theorem isBepIpOptimal_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpOptimal d lam p y z u v) : IsBepIpOptimal d (c • lam) p y z (c • u) (c • v) :=
  (isBepIpOptimal_iff _ _ _ _ _ _ _).2 ⟨isBepIpFeasible_smul hc hIp.1, fun y' z' u' v' hIp' ↦
    smul_obj_le hc hIp'.2.2.2 fun hcpos ↦ hIp.2 y' z' (c⁻¹ • u') (c⁻¹ • v') (by
      have hsc := isBepIpFeasible_smul (inv_nonneg.2 hc) hIp'
      rwa [inv_smul_smul₀ hcpos.ne'] at hsc)⟩

/-- Positive scaling invariance of LP integrality recovery (`c \ge 0`). -/
theorem isLpRecovered_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hrec : IsLpRecovered d lam p) : IsLpRecovered d (c • lam) p :=
  let ⟨y, z, u, v, hIp, hLp⟩ := hrec
  ⟨y, z, c • u, c • v, isBepIpFeasible_smul hc hIp, isBepLpOptimal_smul hc hLp⟩

private lemma isDualFeasible_smul {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hD : IsDualFeasible d lam α β ω σ) :
    IsDualFeasible d (c • lam) (c • α) (c • β) (c * ω) σ := by
  obtain ⟨hα, hβω, hσc, hσr, hβ0, hσ0⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hD
  refine (isDualFeasible_iff _ _ _ _ _ _).2 ⟨fun i j ↦ ?_, fun j ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hβω j) hc,
    hσc, hσr, fun i j ↦ mul_nonneg hc (hβ0 i j), hσ0⟩
  have hmul := mul_le_mul_of_nonneg_left (hα i j) hc
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum] at hmul ⊢
  exact hmul.trans_eq (by congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring)

/-- Positive scaling invariance of strong sortability (`c \ge 0`). -/
theorem isStronglySortable_smul {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hStrong : IsStronglySortable d lam p y z u v) :
    IsStronglySortable d (c • lam) p y z (c • u) (c • v) :=
  let ⟨hIp, hLp, α, β, ω, σ, hbin, hDual⟩ := hStrong
  ⟨isBepIpFeasible_smul hc hIp, isBepLpOptimal_smul hc hLp, c • α, c • β, c * ω, σ, hbin,
    isDualOptimal_of_compSlack (isBepIpFeasible_smul hc hIp).isBepLpFeasible
      (isDualFeasible_smul hc hDual.1) (by
        rw [bepObj_smul, show dualObj p (c • α) (c * ω) = c * dualObj p α ω by
            simp only [dualObj_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring,
          dualObj_eq_bepObj_of_optimal hLp hDual])⟩

private lemma isBepConstraints_add {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam mu : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u₁ v₁ u₂ v₂ : Fin m → ℝ}
    (h₁ : IsBepConstraints d lam p y z u₁ v₁) (h₂ : IsBepConstraints d mu p y z u₂ v₂) :
    IsBepConstraints d (lam + mu) p y z (u₁ + u₂) (v₁ + v₂) :=
  ⟨((isBepConstraints_def _ _ _ _ _ _ _).1 h₁).1, fun i r ↦ by
    have ha := ((isBepConstraints_def _ _ _ _ _ _ _).1 h₁).2 i r
    have hb := ((isBepConstraints_def _ _ _ _ _ _ _).1 h₂).2 i r
    simp only [Pi.add_apply, add_mul]; linarith⟩

lemma isBepIpFeasible_add {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {lam mu : Fin m → ℝ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u₁ v₁ u₂ v₂ : Fin m → ℝ}
    (h₁ : IsBepIpFeasible d lam p y z u₁ v₁) (h₂ : IsBepIpFeasible d mu p y z u₂ v₂) :
    IsBepIpFeasible d (lam + mu) p y z (u₁ + u₂) (v₁ + v₂) :=
  (isBepIpFeasible_iff _ _ _ _ _ _ _).2 ⟨h₁.1, h₁.2.1, isBepConstraints_add h₁.2.2 h₂.2.2⟩

/-- Sum closure of BEP LP optimality for any non-increasing weights `lam` and `mu` sharing an
optimal `(y, z)`. -/
theorem isBepLpOptimal_add_of_antitone {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam mu : Fin m → ℝ} (hlam : Antitone lam) (hmu : Antitone mu)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u₁ v₁ u₂ v₂ : Fin m → ℝ}
    (h₁ : IsBepLpOptimal d lam p y z u₁ v₁) (h₂ : IsBepLpOptimal d mu p y z u₂ v₂) :
    IsBepLpOptimal d (lam + mu) p y z (u₁ + u₂) (v₁ + v₂) := by
  refine (isBepLpOptimal_iff _ _ _ _ _ _ _).2 ⟨(isBepLpFeasible_iff _ _ _ _ _ _ _).2
    ⟨h₁.1.1, h₁.1.2.1, isBepConstraints_add h₁.1.2.2 h₂.1.2.2⟩, fun y' z' u' v' hP' ↦ ?_⟩
  let δ' : Fin m → ℝ := assignedCost d z'
  have hloc' := ((isBepConstraints_def _ _ _ _ _ _ _).1 hP'.2.2).1
  have hle1 := (h₁.2 y' z' (bepDualU lam δ') (bepDualV lam δ')
    ((isBepLpFeasible_iff _ _ _ _ _ _ _).2
      ⟨hP'.1, hP'.2.1, hloc', mul_le_bepDualU_add_bepDualV hlam δ'⟩)).trans_eq
    (bepObj_bepDual_eq_orderedMedianVec lam δ')
  have hle2 := (h₂.2 y' z' (bepDualU mu δ') (bepDualV mu δ') ((isBepLpFeasible_iff _ _ _ _ _ _ _).2
    ⟨hP'.1, hP'.2.1, hloc', mul_le_bepDualU_add_bepDualV hmu δ'⟩)).trans_eq
    (bepObj_bepDual_eq_orderedMedianVec mu δ')
  rw [show bepObj (u₁ + u₂) (v₁ + v₂) = bepObj u₁ v₁ + bepObj u₂ v₂ by
    simp only [bepObj_apply, Pi.add_apply, Finset.sum_add_distrib]; ring]
  calc bepObj u₁ v₁ + bepObj u₂ v₂
      ≤ orderedMedianVec lam δ' + orderedMedianVec mu δ' := add_le_add hle1 hle2
    _ = orderedMedianVec (lam + mu) δ' := (orderedMedianVec_add_left lam mu δ').symm
    _ ≤ bepObj u' v' := orderedMedianVec_le_bepObj hP'.2.2.2

/-- Sum-closure of strong sortability: if `(y, z)` extends to strongly sortable solutions for
non-increasing weights `lam` and `mu` admitting a **common** binary dual-optimal matrix `σ`, then
`(y, z)` is strongly sortable for `lam + mu`. -/
theorem isStronglySortable_add_of_common_binary_dual {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam mu : Fin m → ℝ}
    (hlam : Antitone lam) (hmu : Antitone mu)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u₁ v₁ u₂ v₂ : Fin m → ℝ}
    (hIp₁ : IsBepIpFeasible d lam p y z u₁ v₁) (hLp₁ : IsBepLpOptimal d lam p y z u₁ v₁)
    (hIp₂ : IsBepIpFeasible d mu p y z u₂ v₂) (hLp₂ : IsBepLpOptimal d mu p y z u₂ v₂)
    {α₁ α₂ : Fin m → ℝ} {β₁ β₂ : Matrix (Fin m) (Fin m) ℝ} {ω₁ ω₂ : ℝ}
    {σ : Matrix (Fin m) (Fin m) ℝ} (hbin : IsBinaryMat σ)
    (hDual₁ : IsDualOptimal d lam p α₁ β₁ ω₁ σ) (hDual₂ : IsDualOptimal d mu p α₂ β₂ ω₂ σ) :
    IsStronglySortable d (lam + mu) p y z (u₁ + u₂) (v₁ + v₂) := by
  obtain ⟨hα₁, hβω₁, hσc, hσr, hβ₁0, hσ0⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hDual₁.1
  obtain ⟨hα₂, hβω₂, _, _, hβ₂0, _⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hDual₂.1
  have hD : IsDualFeasible d (lam + mu) (α₁ + α₂) (β₁ + β₂) (ω₁ + ω₂) σ :=
    (isDualFeasible_iff _ _ _ _ _ _).2 ⟨fun i j ↦ by
        have ha := hα₁ i j; have hb := hα₂ i j
        simp only [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; linarith,
      fun j ↦ by
        simp only [Matrix.add_apply, Finset.sum_add_distrib]; exact add_le_add (hβω₁ j) (hβω₂ j),
      hσc, hσr, fun i j ↦ add_nonneg (hβ₁0 i j) (hβ₂0 i j), hσ0⟩
  exact ⟨isBepIpFeasible_add hIp₁ hIp₂, isBepLpOptimal_add_of_antitone hlam hmu hLp₁ hLp₂,
    α₁ + α₂, β₁ + β₂, ω₁ + ω₂, σ, hbin, isDualOptimal_of_compSlack
      (isBepIpFeasible_add hIp₁ hIp₂).isBepLpFeasible hD (by
        rw [show bepObj (u₁ + u₂) (v₁ + v₂) = bepObj u₁ v₁ + bepObj u₂ v₂ by
            simp only [bepObj_apply, Pi.add_apply, Finset.sum_add_distrib]; ring,
          show dualObj p (α₁ + α₂) (ω₁ + ω₂) = dualObj p α₁ ω₁ + dualObj p α₂ ω₂ by
            simp only [dualObj_apply, Pi.add_apply, Finset.sum_add_distrib]; ring,
          dualObj_eq_bepObj_of_optimal hLp₁ hDual₁, dualObj_eq_bepObj_of_optimal hLp₂ hDual₂])⟩

/-- Automatic strong-sortability sum closure for `p = 1` on free-of-equidistance data. -/
theorem isStronglySortable_add_of_freeOfEquidistance_one {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d)
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i j : Fin m, i ≠ j → 0 < d i j)
    {lam mu : Fin m → ℝ} (hlam : Antitone lam) (hmu : Antitone mu)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u₁ v₁ u₂ v₂ : Fin m → ℝ}
    (hIp₁ : IsBepIpFeasible d lam 1 y z u₁ v₁) (hLp₁ : IsBepLpOptimal d lam 1 y z u₁ v₁)
    (hIp₂ : IsBepIpFeasible d mu 1 y z u₂ v₂) (hLp₂ : IsBepLpOptimal d mu 1 y z u₂ v₂) :
    IsStronglySortable d (lam + mu) 1 y z (u₁ + u₂) (v₁ + v₂) :=
  isStronglySortable_of_isFreeOfEquidistance_one hsym hfree hdiag hpos (hlam.add hmu)
    (isBepIpFeasible_add hIp₁ hIp₂) (isBepLpOptimal_add_of_antitone hlam hmu hLp₁ hLp₂)

private lemma weightsEx_perm_cases (π : Equiv.Perm (Fin 6))
    (hmax : ∑ r : Fin 6, (![10, 7, 5, 5, 1, 1] : Fin 6 → ℝ) r *
      (![0, 1, 1, 2, 3, 4] : Fin 6 → ℝ) (π r) = 77) :
    let s : Fin 6 → ℝ := ![10, 7, 5, 5, 1, 1]
    s (π.symm 5) = 10 ∧ s (π.symm 4) = 7 ∧ s (π.symm 3) = 5 ∧ s (π.symm 0) = 1 ∧
      ((s (π.symm 1) = 5 ∧ s (π.symm 2) = 1) ∨ (s (π.symm 1) = 1 ∧ s (π.symm 2) = 5)) := by
  let s : Fin 6 → ℝ := ![10, 7, 5, 5, 1, 1]; let δ : Fin 6 → ℝ := ![0, 1, 1, 2, 3, 4]
  let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3
  have hσ₀_ev : ∀ r : Fin 6, σ₀ r = ![5, 4, 3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₀_sy : ∀ r : Fin 6, σ₀.symm r = ![5, 4, 3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hs_anti : Antitone s := fun r t hrt ↦ by
    fin_cases r <;> fin_cases t <;> simp at hrt <;> norm_num [s]
  have hδ_sort : IsSortingPerm δ σ₀ := fun r t hrt ↦ by
    fin_cases r <;> fin_cases t <;> simp at hrt <;>
      simp [Function.comp_apply, hσ₀_ev, δ] <;> norm_num
  have hom77 : orderedMedianVec s δ = 77 := by
    rw [orderedMedianVec_eq_sum_of_isSortingPerm s δ hδ_sort, Fin.sum_univ_six]
    simp only [hσ₀_ev]; norm_num [s, δ]
  have hunq : ∀ i : Fin 6, (∀ j : Fin 6, j ≠ i → δ j ≠ δ i) →
      s (π.symm i) = s (![5, 4, 3, 2, 1, 0] i) := fun i hi ↦ by
    have hlam := lam_eq_of_sum_mul_comp_perm_eq_of_unique hs_anti δ π (hmax.trans hom77.symm)
      (r := π.symm i) (by simpa using hi)
    have hcomp : δ (σ₀ ((sortDescPerm δ).symm i)) = δ i := by
      simpa using congrFun ((sortedDescVec_eq_comp_of_isSortingPerm hδ_sort).symm.trans
        (sortedDescVec_eq_comp_of_isSortingPerm (isSortingPerm_sortDescPerm δ)))
        ((sortDescPerm δ).symm i)
    have hrank : (sortDescPerm δ).symm i = σ₀.symm i :=
      (Equiv.symm_apply_apply σ₀ _).symm.trans (congrArg σ₀.symm (by_contra fun h ↦ hi _ h hcomp))
    rw [← hσ₀_sy]; simpa [hrank] using hlam
  have ⟨hw5, hw4, hw3, hw0⟩ :
      s (π.symm 5) = 10 ∧ s (π.symm 4) = 7 ∧ s (π.symm 3) = 5 ∧ s (π.symm 0) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hunq _ fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | norm_num [δ]]
       norm_num [s])
  refine ⟨hw5, hw4, hw3, hw0, ?_⟩
  have hsum_w : ∑ i : Fin 6, s (π.symm i) = 29 := by
    rw [Equiv.sum_comp π.symm s, Fin.sum_univ_six]; norm_num [s]
  rw [Fin.sum_univ_six, hw0, hw3, hw4, hw5] at hsum_w
  have h0 : π.symm 5 = 0 := by
    obtain ⟨r, hr⟩ : ∃ r, π.symm 5 = r := ⟨_, rfl⟩
    rw [hr]; fin_cases r <;> first | rfl | (rw [hr] at hw5; norm_num [s] at hw5)
  have h1 : π.symm 4 = 1 := by
    obtain ⟨r, hr⟩ : ∃ r, π.symm 4 = r := ⟨_, rfl⟩
    rw [hr]; fin_cases r <;> first | rfl | (rw [hr] at hw4; norm_num [s] at hw4)
  obtain ⟨r, hr⟩ : ∃ r : Fin 6, π.symm 1 = r := ⟨_, rfl⟩
  fin_cases r <;> first
    | exact absurd (π.symm.injective (hr.trans h0.symm)) (by decide)
    | exact absurd (π.symm.injective (hr.trans h1.symm)) (by decide)
    | (left; rw [hr] at hsum_w ⊢; exact ⟨by norm_num [s], by norm_num [s] at hsum_w; linarith⟩)
    | (right; rw [hr] at hsum_w ⊢; exact ⟨by norm_num [s], by norm_num [s] at hsum_w; linarith⟩)

/-- 6-point collinear Euclidean counterexample showing that `prop:weights` fails without a
common binary dual sorting matrix: `(y, z)` is strongly sortable for `lam` and `mu` (`p = 1`),
hence LP-optimal for `lam + mu`, yet no strongly sortable solution exists for `lam + mu`. -/
theorem not_prop_weights_stronglySortable_euclidean_counterexample :
    ∃ (P : Fin 6 → EuclideanSpace ℝ (Fin 2)) (lam mu : Fin 6 → ℝ) (y : Fin 6 → ℝ)
      (z : Matrix (Fin 6) (Fin 6) ℝ) (u₁ v₁ u₂ v₂ : Fin 6 → ℝ),
      Function.Injective P ∧ Antitone lam ∧ (∀ r : Fin 6, 0 ≤ lam r) ∧
      Antitone mu ∧ (∀ r : Fin 6, 0 ≤ mu r) ∧
      IsStronglySortable (pointDistMatrix P) lam 1 y z u₁ v₁ ∧
      IsStronglySortable (pointDistMatrix P) mu 1 y z u₂ v₂ ∧
      IsBepIpFeasible (pointDistMatrix P) (lam + mu) 1 y z (u₁ + u₂) (v₁ + v₂) ∧
      IsBepLpOptimal (pointDistMatrix P) (lam + mu) 1 y z (u₁ + u₂) (v₁ + v₂) ∧
      ∀ y' z' u' v',
        ¬ IsStronglySortable (pointDistMatrix P) (lam + mu) 1 y' z' u' v' := by
  let x : Fin 6 → ℝ := ![0, -1, 1, -2, -3, 4]
  let P : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i ↦ !₂[x i, 0]; let d := pointDistMatrix P
  let lam : Fin 6 → ℝ := ![5, 3, 1, 1, 0, 0]; let mu : Fin 6 → ℝ := ![5, 4, 4, 4, 1, 1]
  let σB : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 4 * Equiv.swap 2 3
  let σA : Equiv.Perm (Fin 6) := σB * Equiv.swap 3 4
  have hσA_ev : ∀ r : Fin 6, σA r = ![5, 4, 3, 1, 2, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσA_sy : ∀ r : Fin 6, σA.symm r = ![5, 3, 4, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσB_ev : ∀ r : Fin 6, σB r = ![5, 4, 3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσB_sy : ∀ r : Fin 6, σB.symm r = ![5, 4, 3, 2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hd_eq : ∀ i j : Fin 6, d i j = |x i - x j| := fun i j ↦ dist_xAxis x i j
  have hlam_anti : Antitone lam := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;> norm_num [lam]
  have hmu_anti : Antitone mu := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;> norm_num [mu]
  have hσA_sort : IsSortingPerm (fun i : Fin 6 ↦ d i 0) σA := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;>
      simp [Function.comp_apply, hσA_ev, hd_eq, x] <;> norm_num
  have hσB_sort : IsSortingPerm (fun i : Fin 6 ↦ d i 0) σB := fun r s h ↦ by
    fin_cases r <;> fin_cases s <;> simp at h <;>
      simp [Function.comp_apply, hσB_ev, hd_eq, x] <;> norm_num
  obtain ⟨u₁, v₁, _, hStrong₁, _, hVal₁⟩ := isDualOptimal_of_singleCenter_xAxis d hlam_anti 0 σA
    hσA_sort 100 (fun i t ↦ by fin_cases i <;> fin_cases t <;> simp only [hσA_sy] <;>
      norm_num [hd_eq, lam, x])
    (fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_six, hσA_sy] <;> norm_num [hd_eq, lam, x])
  obtain ⟨u₂, v₂, _, hStrong₂, _, hVal₂⟩ := isDualOptimal_of_singleCenter_xAxis d hmu_anti 0 σB
    hσB_sort 100 (fun i t ↦ by fin_cases i <;> fin_cases t <;> simp only [hσB_sy] <;>
      norm_num [hd_eq, mu, x])
    (fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_six, hσB_sy] <;> norm_num [hd_eq, mu, x])
  have hIpSum : IsBepIpFeasible d (lam + mu) 1 (centerIndicator {0})
      (Matrix.of (fun _ j ↦ if j = 0 then 1 else 0)) (u₁ + u₂) (v₁ + v₂) :=
    isBepIpFeasible_add hStrong₁.1 hStrong₂.1
  have hLpSum : IsBepLpOptimal d (lam + mu) 1 (centerIndicator {0})
      (Matrix.of (fun _ j ↦ if j = 0 then 1 else 0)) (u₁ + u₂) (v₁ + v₂) :=
    isBepLpOptimal_add_of_antitone hlam_anti hmu_anti hStrong₁.2.1 hStrong₂.2.1
  refine ⟨P, lam, mu, centerIndicator {0}, Matrix.of (fun _ j ↦ if j = 0 then 1 else 0),
    u₁, v₁, u₂, v₂, injective_xAxis (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by norm_num [x])),
    hlam_anti, (fun r ↦ by fin_cases r <;> norm_num [lam]), hmu_anti,
    (fun r ↦ by fin_cases r <;> norm_num [mu]), hStrong₁, hStrong₂, hIpSum, hLpSum,
    fun y' z' u' v' hSS ↦ ?_⟩
  obtain ⟨α', β', ω', σ_bin, hbin, hDual'⟩ := hSS.2.2
  have hObj' : bepObj u' v' = bepObj (u₁ + u₂) (v₁ + v₂) :=
    le_antisymm (hSS.2.1.2 _ _ _ _ hIpSum.isBepLpFeasible) (hLpSum.2 y' z' u' v' hSS.2.1.1)
  have hObj77 : bepObj (u₁ + u₂) (v₁ + v₂) = 77 := by
    rw [show bepObj (u₁ + u₂) (v₁ + v₂) = bepObj u₁ v₁ + bepObj u₂ v₂ by
        simp only [bepObj_apply, Pi.add_apply, Finset.sum_add_distrib]; ring,
      hVal₁, hVal₂, orderedMedianVec_eq_sum_of_isSortingPerm lam _ hσA_sort,
      orderedMedianVec_eq_sum_of_isSortingPerm mu _ hσB_sort, Fin.sum_univ_six, Fin.sum_univ_six]
    simp only [hσA_ev, hσB_ev]; norm_num [hd_eq, lam, mu, x]
  have hEq77 : dualObj 1 α' ω' = 77 :=
    (dualObj_eq_bepObj_of_optimal hSS.2.1 hDual').trans (hObj'.trans hObj77)
  obtain ⟨π, rfl⟩ := exists_eq_sortingPermMatrix_of_isBinaryMat_of_mem_doublyStochastic hbin
    hDual'.1.mem_doublyStochastic
  obtain ⟨hα', hβω', _, _, _, _⟩ := (isDualFeasible_iff _ _ _ _ _ _).1 hDual'.1
  let s : Fin 6 → ℝ := ![10, 7, 5, 5, 1, 1]; let δ : Fin 6 → ℝ := ![0, 1, 1, 2, 3, 4]
  have hs_eq : lam + mu = s := by ext r; fin_cases r <;> norm_num [s, lam, mu]
  have hδ_pt : ∀ i : Fin 6, d i 0 = δ i := fun i ↦ by fin_cases i <;> norm_num [δ, hd_eq, x]
  have hdual_le : ∀ j : Fin 6, 77 ≤ ∑ t : Fin 6, s (π.symm t) * d t j := fun j ↦ by
    have h1 : ∑ t : Fin 6, α' t ≤ (∑ t : Fin 6, β' t j) + ∑ t : Fin 6, s (π.symm t) * d t j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun t _ ↦ by
        have h := hα' t j; rwa [sum_lam_sortingPermMatrix_mul, hs_eq] at h
    rw [dualObj_apply, Nat.cast_one, one_mul] at hEq77; linarith [hβω' j]
  have hsum0 : ∑ t : Fin 6, s (π.symm t) * d t 0 = ∑ r : Fin 6, s r * δ (π r) := by
    simp_rw [hδ_pt]; simpa using (Equiv.sum_comp π fun t ↦ s (π.symm t) * δ t).symm
  have hs_anti : Antitone s := fun r t h ↦ by
    fin_cases r <;> fin_cases t <;> simp at h <;> norm_num [s]
  have hom77 : orderedMedianVec s δ = 77 := by
    rw [← funext hδ_pt, orderedMedianVec_eq_sum_of_isSortingPerm s _ hσA_sort, Fin.sum_univ_six]
    simp only [hσA_ev]; norm_num [s, hd_eq, x]
  rcases lt_or_eq_of_le (hom77 ▸ sum_mul_comp_perm_le_orderedMedianVec hs_anti δ π) with hlt | heq
  · linarith [hdual_le 0]
  · obtain ⟨hw5, hw4, hw3, hw0, hw12⟩ := weightsEx_perm_cases π heq
    rcases hw12 with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · have hd := hdual_le 1; dsimp only [s] at hd
      rw [Fin.sum_univ_six, hw0, hw1, hw2, hw3, hw4, hw5] at hd; norm_num [hd_eq, x] at hd
    · have hd := hdual_le 2; dsimp only [s] at hd
      rw [Fin.sum_univ_six, hw0, hw1, hw2, hw3, hw4, hw5] at hd; norm_num [hd_eq, x] at hd

end ConicWeights

end Papers.arxiv_2510_09166
