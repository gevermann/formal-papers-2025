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

public import Papers.arxiv_2510_09166.Sortability
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-Center Cluster Decomposition and Characterization

Formalization under standard Lean axioms of Section 4.4 of V. Blanco, D. Laborda, and
M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`):

- **Subproblem restriction and cluster decomposition (`prop:decomposition`)**:
  `subDistMatrix`, `subRankFinset`, `subRankEmb`, `subWeights`, `singleCenterAssign`,
  `isLpRecovered_subproblem_of_isDualOptimal_sortingPerm`, and
  `isLpRecovered_subproblem_of_isStronglySortable` (repaired for the dual-optimal sorting
  permutation `σ`), together with the Euclidean counterexample
  `not_prop_decomposition_universal_sigma_euclidean_counterexample` showing that cluster
  decomposition can fail when `σ` is replaced by an arbitrary sorting permutation across tied
  distances.
- **Single-center characterization (`th:characterization`)**:
  `exists_isSingleCenterOcfCertificate_iff_sum_le` and `singleCenter_lpRecovered_iff_sum_le`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Single-center decomposition and characterization -/

section SingleCenterDecomposition

/-- Restricted distance matrix on a cluster `Γ ⊆ Fin m` indexed monotonically by `Fin Γ.card`. -/
def subDistMatrix {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (Γ : Finset (Fin m)) :
    Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
  Matrix.of fun a b ↦ d (Γ.orderEmbOfFin rfl a) (Γ.orderEmbOfFin rfl b)

lemma subDistMatrix_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (Γ : Finset (Fin m)) :
    subDistMatrix d Γ = Matrix.of fun a b ↦ d (Γ.orderEmbOfFin rfl a) (Γ.orderEmbOfFin rfl b) := rfl

@[simp, grind =] lemma subDistMatrix_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (Γ : Finset (Fin m)) (a b : Fin Γ.card) :
    subDistMatrix d Γ a b = d (Γ.orderEmbOfFin rfl a) (Γ.orderEmbOfFin rfl b) := rfl

/-- Set `{r : Fin m | σ r ∈ Γ}` of ranks mapped into cluster `Γ` by permutation `σ`. -/
def subRankFinset {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun r : Fin m ↦ σ r ∈ Γ

lemma subRankFinset_def {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) :
    subRankFinset σ Γ = Finset.univ.filter fun r : Fin m ↦ σ r ∈ Γ := rfl

@[simp, grind =] lemma mem_subRankFinset_iff {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Γ : Finset (Fin m)) (r : Fin m) : r ∈ subRankFinset σ Γ ↔ σ r ∈ Γ :=
  by simp [subRankFinset_def]

lemma card_subRankFinset {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) :
    (subRankFinset σ Γ).card = Γ.card := Finset.card_bij (fun r _ ↦ σ r)
  (fun _ hr ↦ (mem_subRankFinset_iff σ Γ _).1 hr) (fun _ _ _ _ h ↦ σ.injective h)
  fun i hi ↦ ⟨σ.symm i, (mem_subRankFinset_iff σ Γ _).2 (by simpa using hi), by simp⟩

/-- Increasing enumeration of `σ⁻¹(Γ)` as an order embedding `Fin Γ.card ↪o Fin m`. -/
def subRankEmb {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) : Fin Γ.card ↪o Fin m :=
  (subRankFinset σ Γ).orderEmbOfFin (card_subRankFinset σ Γ)

lemma subRankEmb_def {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) :
    subRankEmb σ Γ = (subRankFinset σ Γ).orderEmbOfFin (card_subRankFinset σ Γ) := rfl

@[simp, grind =] lemma subRankEmb_apply {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Γ : Finset (Fin m)) (s : Fin Γ.card) :
    subRankEmb σ Γ s = (subRankFinset σ Γ).orderEmbOfFin (card_subRankFinset σ Γ) s := rfl

lemma subRankEmb_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) (s : Fin Γ.card) :
    σ (subRankEmb σ Γ s) ∈ Γ := (mem_subRankFinset_iff σ Γ _).1 (Finset.orderEmbOfFin_mem _ _ s)

/-- Restricted weight vector `\lambda_\Gamma = (\lambda_r)_{\sigma(r) \in \Gamma}` indexed in
increasing order of rank `r`. -/
def subWeights {m : ℕ} (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) :
    Fin Γ.card → ℝ := fun s ↦ lam (subRankEmb σ Γ s)

lemma subWeights_def {m : ℕ} (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) :
    subWeights lam σ Γ = fun s ↦ lam (subRankEmb σ Γ s) := rfl

@[simp, grind =] lemma subWeights_apply {m : ℕ} (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (Γ : Finset (Fin m)) (s : Fin Γ.card) : subWeights lam σ Γ s = lam (subRankEmb σ Γ s) := rfl

lemma antitone_subWeights {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) : Antitone (subWeights lam σ Γ) :=
  fun _ _ hrs ↦ hlam ((subRankEmb σ Γ).monotone hrs)

lemma subWeights_nonneg {m : ℕ} {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    (σ : Equiv.Perm (Fin m)) (Γ : Finset (Fin m)) (s : Fin Γ.card) : 0 ≤ subWeights lam σ Γ s :=
  hlam (subRankEmb σ Γ s)

/-- Canonical single-center assignment matrix placing all points at center `j`. -/
def singleCenterAssign (m : ℕ) (j : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ k ↦ if k = j then 1 else 0

lemma singleCenterAssign_def (m : ℕ) (j : Fin m) :
    singleCenterAssign m j = Matrix.of fun _ k ↦ if k = j then 1 else 0 := rfl

@[simp, grind =] lemma singleCenterAssign_apply (m : ℕ) (j i k : Fin m) :
    singleCenterAssign m j i k = if k = j then 1 else 0 := rfl

lemma isBinaryMat_singleCenterAssign (m : ℕ) (j : Fin m) : IsBinaryMat (singleCenterAssign m j) :=
  fun _ k ↦ by by_cases hk : k = j <;> simp [singleCenterAssign_apply, hk]

lemma assignedCost_singleCenterAssign {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    assignedCost d (singleCenterAssign m j) = fun i : Fin m ↦ d i j := by
  ext i; rw [assignedCost_apply, Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk])
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)]; simp

lemma isBepIpFeasible_singleCenter {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) {lam : Fin m → ℝ}
    (hlam : Antitone lam) (j : Fin m) :
    IsBepIpFeasible d lam 1 (centerIndicator {j}) (singleCenterAssign m j)
      (bepDualU lam (fun i : Fin m ↦ d i j)) (bepDualV lam (fun i : Fin m ↦ d i j)) :=
  (isBepIpFeasible_iff _ _ _ _ _ _ _).2 ⟨isBinaryVec_centerIndicator {j},
    isBinaryMat_singleCenterAssign m j, ⟨fun _ ↦ by simp, fun _ k ↦ by by_cases hk : k = j <;>
      simp [hk], by rw [sum_centerIndicator]; norm_num⟩,
    by rw [assignedCost_singleCenterAssign]; exact mul_le_bepDualU_add_bepDualV hlam _⟩

/-- Under closest assignment, zero diagonal, and positive off-diagonal distances, every open
center serves itself (`z j j = 1`). -/
lemma z_self_eq_one_of_isClosestAssignment {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i k : Fin m, i ≠ k → 0 < d i k)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z)
    (hcl : IsClosestAssignment d y z) {j : Fin m} (hj : j ∈ openCenterSet y) : z j j = 1 :=
  let ⟨j₀, _, hj₀1, _⟩ := exists_unique_assigned_center hy hz hloc j
  have hle := hcl j j₀ hj₀1 j ((mem_openCenterSet_iff y j).1 hj)
  by simpa [← (by_contra fun hne ↦ by linarith [hpos j j₀ hne, hdiag j] : j = j₀)] using hj₀1

/-- Extracts an `IsOcfCertificate` for a dual-optimal sorting permutation `σ`. -/
lemma isOcfCertificate_of_isDualOptimal_sortingPerm {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} {y : Fin m → ℝ}
    {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Equiv.Perm (Fin m)}
    (hDual : IsDualOptimal d lam p α β ω (sortingPermMatrix σ)) :
    IsOcfCertificate d lam y z α (sortingPermMatrix σ) ∧
      ∀ j ∈ openCenterSet y, orderedContribution d lam α (sortingPermMatrix σ) j = ω := by
  have hDual' := isDualOptimal_dualBeta hDual; have hDualFeas' := hDual'.1
  obtain ⟨hc1, hc2, hc3, _⟩ := (bepObj_eq_dualObj_iff_binary_compSlack hIp hDualFeas').1
    (dualObj_eq_bepObj_of_optimal hLp hDual').symm
  have hQ_eq : ∀ j ∈ openCenterSet y,
      orderedContribution d lam α (sortingPermMatrix σ) j = ω := fun j hj ↦ by
    rw [orderedContribution_eq_sum_dualBeta]; exact hc3 j ((mem_openCenterSet_iff y j).1 hj)
  refine ⟨(isOcfCertificate_iff _ _ _ _ _ _).2 ⟨fun j hj j' hj' ↦ by rw [hQ_eq j hj, hQ_eq j' hj'],
    fun i _ j hj ↦
      (orderedContribution_le_of_isDualFeasible hDualFeas' i).trans_eq (hQ_eq j hj).symm,
    fun j _ i hzij ↦ by linarith [hc2 i j hzij, dualBeta_nonneg d lam α (sortingPermMatrix σ) i j],
    fun j hj i hzne ↦ by
      have hz0 : z i j = 0 := ((isBinaryMat_iff z).1 hIp.2.1 i j).resolve_right hzne
      linarith [hc1 i j ((mem_openCenterSet_iff y j).1 hj) hz0, hDualFeas'.1 i j]⟩, hQ_eq⟩

/-- Cluster decomposition from an explicit dual sorting permutation: restricting a strongly
sortable solution to the cluster `Γ` allocated to an open center `j ∈ Γ` yields a strongly
sortable (hence LP-recovered) `1`-DOMP instance on `(subDistMatrix d Γ, subWeights lam σ Γ)`.
-/
theorem isLpRecovered_subproblem_of_isDualOptimal_sortingPerm {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hIp : IsBepIpFeasible d lam p y z u v) (hLp : IsBepLpOptimal d lam p y z u v)
    {α : Fin m → ℝ} {β : Matrix (Fin m) (Fin m) ℝ} {ω : ℝ} {σ : Equiv.Perm (Fin m)}
    (hσ : IsSortingPerm (assignedCost d z) σ)
    (hDual : IsDualOptimal d lam p α β ω (sortingPermMatrix σ))
    {j : Fin m} (hjQ : j ∈ openCenterSet y) (hjz : z j j = 1) :
    let Γ : Finset (Fin m) :=
      @Finset.filter (Fin m) (fun i ↦ z i j = 1) (Classical.decPred _) Finset.univ
    let jSub : Fin Γ.card :=
      (Γ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjz⟩⟩
    ∃ u' v' : Fin Γ.card → ℝ,
      IsStronglySortable (subDistMatrix d Γ) (subWeights lam σ Γ) 1
        (centerIndicator {jSub}) (singleCenterAssign Γ.card jSub) u' v' ∧
      IsLpRecovered (subDistMatrix d Γ) (subWeights lam σ Γ) 1 := by
  classical
  let Γ : Finset (Fin m) :=
    @Finset.filter (Fin m) (fun i ↦ z i j = 1) (Classical.decPred _) Finset.univ
  let emb : Fin Γ.card ↪o Fin m := Γ.orderEmbOfFin rfl
  let jSub : Fin Γ.card :=
    (Γ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjz⟩⟩
  have hjSub_eq : emb jSub = j := by
    change ((Γ.orderIsoOfFin rfl jSub : Γ) : Fin m) = j; simp [jSub]
  let f : Fin Γ.card → Fin Γ.card := fun s ↦
    (Γ.orderIsoOfFin rfl).symm ⟨σ (subRankEmb σ Γ s), subRankEmb_mem σ Γ s⟩
  let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun s₁ s₂ hEq ↦ by
    have h1 := congrArg (fun a : Fin Γ.card ↦ ((Γ.orderIsoOfFin rfl a : Γ) : Fin m)) hEq
    simp only [f, OrderIso.apply_symm_apply] at h1
    exact (subRankEmb σ Γ).injective (σ.injective h1))
  have hτ_emb : ∀ s : Fin Γ.card, emb (τ s) = σ (subRankEmb σ Γ s) := fun s ↦ by
    change ((Γ.orderIsoOfFin rfl (f s) : Γ) : Fin m) = σ (subRankEmb σ Γ s); simp [f]
  have hτ_symm : ∀ a : Fin Γ.card, subRankEmb σ Γ (τ.symm a) = σ.symm (emb a) := fun a ↦ by
    simpa using (congrArg σ.symm (hτ_emb (τ.symm a))).symm
  have hΓ_cost : ∀ a : Fin Γ.card, assignedCost d z (emb a) = d (emb a) j := fun a ↦
    assignedCost_eq_of_isBinaryMat_eq_one hIp.2.1
      ((isLocAllocConstraints_iff p y z).1 ((isBepConstraints_def _ _ _ _ _ _ _).1 hIp.2.2).1).1
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem Γ rfl a)).2
  have hτ_sort : IsSortingPerm (fun a : Fin Γ.card ↦ subDistMatrix d Γ a jSub) τ :=
    fun s₁ s₂ hs ↦ by
      change d (emb (τ s₂)) (emb jSub) ≤ d (emb (τ s₁)) (emb jSub)
      rw [hjSub_eq, ← hΓ_cost (τ s₁), ← hΓ_cost (τ s₂), hτ_emb s₁, hτ_emb s₂]
      exact hσ.antitone ((subRankEmb σ Γ).monotone hs)
  obtain ⟨h1, h2, h3, h4⟩ := (isOcfCertificate_iff _ _ _ _ _ _).1
    (isOcfCertificate_of_isDualOptimal_sortingPerm hIp hLp hDual).1
  let αSub : Fin Γ.card → ℝ := fun a ↦ α (emb a)
  have hsing : IsSingleCenterOcfCertificate (subDistMatrix d Γ) (subWeights lam σ Γ) jSub
      αSub (sortingPermMatrix τ) := (isSingleCenterOcfCertificate_iff _ _ _ _ _).2 ⟨fun b _ ↦ by
    have hterm : ∀ x a : Fin Γ.card,
        max (αSub a - subWeights lam σ Γ (τ.symm a) * subDistMatrix d Γ a x) 0 =
          max (α (emb a) - lam (σ.symm (emb a)) * d (emb a) (emb x)) 0 := fun x a ↦ by
      simp only [αSub, subWeights_apply, subDistMatrix_apply, hτ_symm a]; rfl
    have hsum_emb : ∀ k : Fin m,
        (∑ a : Fin Γ.card, max (α (emb a) - lam (σ.symm (emb a)) * d (emb a) k) 0) =
          ∑ i ∈ Γ, max (α i - lam (σ.symm i) * d i k) 0 := fun k ↦ by
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ Γ rfl]
      exact (Finset.sum_image (f := fun i ↦ max (α i - lam (σ.symm i) * d i k) 0)
        fun _ _ _ _ hEq ↦ emb.injective hEq).symm
    have hC_j : orderedContribution (subDistMatrix d Γ) (subWeights lam σ Γ) αSub
        (sortingPermMatrix τ) jSub = orderedContribution d lam α (sortingPermMatrix σ) j := by
      rw [orderedContribution_sortingPermMatrix, orderedContribution_sortingPermMatrix]
      simp_rw [hterm jSub, hjSub_eq, hsum_emb j, ← Finset.sum_sdiff (Finset.subset_univ Γ)]
      rw [show (∑ i ∈ Finset.univ \ Γ, max (α i - lam (σ.symm i) * d i j) 0) = 0 from
          Finset.sum_eq_zero fun i hi ↦ by
            have hle := h4 j hjQ i fun h1' ↦
              (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1'⟩)
            rw [sum_lam_sortingPermMatrix_mul] at hle; exact max_eq_right (sub_nonpos.2 hle),
        zero_add]
    have hC_b : orderedContribution (subDistMatrix d Γ) (subWeights lam σ Γ) αSub
        (sortingPermMatrix τ) b ≤ orderedContribution d lam α (sortingPermMatrix σ) (emb b) := by
      rw [orderedContribution_sortingPermMatrix, orderedContribution_sortingPermMatrix]
      simp_rw [hterm b, hsum_emb (emb b)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Γ)
        fun _ _ _ ↦ le_max_right _ _
    exact hC_b.trans ((if hbQ : emb b ∈ openCenterSet y then (h1 (emb b) hbQ j hjQ).le
      else h2 (emb b) hbQ j hjQ).trans_eq hC_j.symm),
    fun a ↦ by
      rw [sum_lam_sortingPermMatrix_mul, subWeights_apply, hτ_symm a, subDistMatrix_apply]
      change lam (σ.symm (emb a)) * d (emb a) (emb jSub) ≤ α (emb a); rw [hjSub_eq]
      have h3a := h3 j hjQ (emb a) (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem Γ rfl a)).2
      rwa [sum_lam_sortingPermMatrix_mul] at h3a⟩
  let hIpSub :=
    isBepIpFeasible_singleCenter (subDistMatrix d Γ) (antitone_subWeights hlam σ Γ) jSub
  let ⟨u', v', hStrong⟩ := isStronglySortable_of_isOcfCertificate
    (antitone_subWeights hlam σ Γ) hIpSub (assignedCost_singleCenterAssign _ jSub ▸ hτ_sort)
    ((isOcfCertificate_iff_isSingleCenterOcfCertificate_of_isBepIpFeasible hIpSub
      (by simp) αSub (sortingPermMatrix τ)).2 hsing)
  exact ⟨u', v', hStrong, hStrong.isLpRecovered⟩

/-- Cluster decomposition from `IsStronglySortable`: restricting a strongly sortable solution to
the cluster `Γ` allocated to an open center `j ∈ Γ` yields a strongly sortable `1`-DOMP
instance on `(subDistMatrix d Γ, subWeights lam σ Γ)`. -/
theorem isLpRecovered_subproblem_of_isStronglySortable {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hStrong : IsStronglySortable d lam p y z u v)
    {j : Fin m} (hjQ : j ∈ openCenterSet y) (hjz : z j j = 1) :
    let Γ : Finset (Fin m) :=
      @Finset.filter (Fin m) (fun i ↦ z i j = 1) (Classical.decPred _) Finset.univ
    let jSub : Fin Γ.card :=
      (Γ.orderIsoOfFin rfl).symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjz⟩⟩
    ∃ (σ : Equiv.Perm (Fin m)) (u' v' : Fin Γ.card → ℝ),
      IsSortingPerm (assignedCost d z) σ ∧
      IsStronglySortable (subDistMatrix d Γ) (subWeights lam σ Γ) 1
        (centerIndicator {jSub}) (singleCenterAssign Γ.card jSub) u' v' ∧
      IsLpRecovered (subDistMatrix d Γ) (subWeights lam σ Γ) 1 :=
  let ⟨hIp, hLp, _, _, _, σ, hσ, hDual⟩ :=
    (isStronglySortable_iff_exists_isSortingPerm hlam).1 hStrong
  let ⟨u', v', hStrongSub, hRecSub⟩ :=
    isLpRecovered_subproblem_of_isDualOptimal_sortingPerm hlam hIp hLp hσ hDual hjQ hjz
  ⟨σ, u', v', hσ, hStrongSub, hRecSub⟩

private def decompCoords : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (-10, 0) | 2 => (11, 0)
  | 3 => (1000, 1) | 4 => (1009, 1) | 5 => (1000, 13)

private noncomputable def decompP (i : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((decompCoords i).1 : ℝ), ((decompCoords i).2 : ℝ)]

private def decompSqDistZ (i j : Fin 6) : ℤ :=
  ((decompCoords i).1 - (decompCoords j).1) ^ 2 + ((decompCoords i).2 - (decompCoords j).2) ^ 2

private lemma decompP_dist_sq (i j : Fin 6) :
    dist (decompP i) (decompP j) ^ 2 = (decompSqDistZ i j : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [decompP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs, decompSqDistZ]; push_cast; ring

private lemma decompP_inj : Function.Injective decompP :=
  have h0 : ∀ i j : Fin 6, decompSqDistZ i j = 0 ↔ i = j := by decide
  fun i j hij ↦ (h0 i j).1 (Int.cast_eq_zero.1 (by
    rw [← decompP_dist_sq, hij, dist_self]; norm_num))

private lemma decompP_free : IsFreeOfEquidistance (pointDistMatrix decompP) :=
  have hZ : ∀ i₁ j₁ : Fin 6, i₁ < j₁ → ∀ i₂ j₂ : Fin 6, i₂ < j₂ →
      decompSqDistZ i₁ j₁ = decompSqDistZ i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ h₁
    fin_cases i₁ <;> fin_cases j₁ <;>
      first | exact absurd h₁ (by decide) | (dsimp only; decide)
  fun i₁ j₁ i₂ j₂ h₁ h₂ hEq ↦ hZ i₁ j₁ h₁ i₂ j₂ h₂ (Int.cast_injective (by
    rw [← decompP_dist_sq, ← decompP_dist_sq]; exact congrArg (· ^ 2) hEq))

private lemma decompP_dist_of_sq {i j : Fin 6} {r : ℕ} (hr : decompSqDistZ i j = (r : ℤ) ^ 2) :
    pointDistMatrix decompP i j = (r : ℝ) := by
  rw [pointDistMatrix_apply, ← Real.sqrt_sq (dist_nonneg (x := decompP i) (y := decompP j)),
    decompP_dist_sq, hr]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg r)

private lemma decompP_intra :
    pointDistMatrix decompP 0 1 = 10 ∧ pointDistMatrix decompP 1 0 = 10 ∧
    pointDistMatrix decompP 0 2 = 11 ∧ pointDistMatrix decompP 2 0 = 11 ∧
    pointDistMatrix decompP 1 2 = 21 ∧ pointDistMatrix decompP 2 1 = 21 ∧
    pointDistMatrix decompP 3 4 = 9 ∧ pointDistMatrix decompP 4 3 = 9 ∧
    pointDistMatrix decompP 3 5 = 12 ∧ pointDistMatrix decompP 5 3 = 12 ∧
    pointDistMatrix decompP 4 5 = 15 ∧ pointDistMatrix decompP 5 4 = 15 :=
  let s := pointDistMatrix_symm decompP
  ⟨decompP_dist_of_sq (by decide), (s 1 0).trans (decompP_dist_of_sq (by decide)),
   decompP_dist_of_sq (by decide), (s 2 0).trans (decompP_dist_of_sq (by decide)),
   decompP_dist_of_sq (by decide), (s 2 1).trans (decompP_dist_of_sq (by decide)),
   decompP_dist_of_sq (by decide), (s 4 3).trans (decompP_dist_of_sq (by decide)),
   decompP_dist_of_sq (by decide), (s 5 3).trans (decompP_dist_of_sq (by decide)),
   decompP_dist_of_sq (by decide), (s 5 4).trans (decompP_dist_of_sq (by decide))⟩

private lemma decompP_cross_ge_900 {i j : Fin 6}
    (hcross : ((i : ℕ) < 3 ∧ 3 ≤ (j : ℕ)) ∨ (3 ≤ (i : ℕ) ∧ (j : ℕ) < 3)) :
    900 ≤ pointDistMatrix decompP i j := by
  have hZ : ∀ a b : Fin 6, ((a : ℕ) < 3 ∧ 3 ≤ (b : ℕ)) ∨ (3 ≤ (a : ℕ) ∧ (b : ℕ) < 3) →
      810000 ≤ decompSqDistZ a b := by decide
  have hsq : (900 : ℝ) ^ 2 ≤ dist (decompP i) (decompP j) ^ 2 := by
    rw [decompP_dist_sq]; exact_mod_cast hZ i j hcross
  rw [pointDistMatrix_apply]; nlinarith [dist_nonneg (x := decompP i) (y := decompP j)]

private lemma not_isLpRecovered_three {k : ℕ} (hk : k = 3)
    {d' : Matrix (Fin k) (Fin k) ℝ} {lam' : Fin k → ℝ}
    (hd' : ∀ a b : Fin 3, d' (Fin.cast hk.symm a) (Fin.cast hk.symm b) =
      if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 9
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 12 else 15)
    (hlam' : ∀ s : Fin 3, lam' (Fin.cast hk.symm s) = (![1, 1, 0] : Fin 3 → ℝ) s) :
    ¬ IsLpRecovered d' lam' 1 := by
  subst hk
  rintro ⟨y, z, u, v, hIp, hLp⟩
  have hd_val : ∀ a b : Fin 3, d' a b =
      if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 9
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 12 else 15 := hd'
  have hlam_val : lam' = ![1, 1, 0] := funext hlam'
  subst hlam_val
  let y' : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let z' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ j ↦ y' j
  let δ' : Fin 3 → ℝ := assignedCost d' z'
  let τ' : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hτ'_ev : ∀ r : Fin 3, τ' r = ![2, 1, 0] r := fun r ↦ by fin_cases r <;> decide
  have hlam_anti : Antitone (![1, 1, 0] : Fin 3 → ℝ) := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp at hrs <;> norm_num
  have hδ'_val : δ' 0 = 9 / 2 ∧ δ' 1 = 9 / 2 ∧ δ' 2 = 27 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [δ', assignedCost_apply, Fin.sum_univ_three, z', Matrix.of_apply, y', hd_val]
        norm_num
  have hτ'_sort : IsSortingPerm δ' τ' := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp at hrs <;>
      simp only [Function.comp_apply, hτ'_ev] <;> norm_num [hδ'_val]
  have hFeas' : IsBepLpFeasible d' ![1, 1, 0] 1 y' z'
      (bepDualU ![1, 1, 0] δ') (bepDualV ![1, 1, 0] δ') :=
    (isBepLpFeasible_iff _ _ _ _ _ _ _).2 ⟨fun j ↦ by fin_cases j <;> norm_num [y'],
      fun _ j ↦ by fin_cases j <;> norm_num [z', y'],
      ⟨fun _ ↦ by simp [z', Fin.sum_univ_three, y']; norm_num,
        fun _ _ ↦ le_rfl, by simp [Fin.sum_univ_three, y']; norm_num⟩,
      mul_le_bepDualU_add_bepDualV hlam_anti δ'⟩
  have hle18 : bepObj u v ≤ 18 := by
    refine (hLp.2 y' z' (bepDualU ![1, 1, 0] δ') (bepDualV ![1, 1, 0] δ') hFeas').trans_eq ?_
    rw [bepObj_bepDual_eq_orderedMedianVec,
      orderedMedianVec_eq_sum_of_isSortingPerm ![1, 1, 0] δ' hτ'_sort, Fin.sum_univ_three]
    simp only [hτ'_ev]; norm_num [hδ'_val]
  obtain ⟨hy, hz, hcon⟩ := (isBepIpFeasible_iff _ _ _ _ _ _ _).1 hIp
  have hloc := ((isBepConstraints_def _ _ _ _ _ _ _).1 hcon).1
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1
    ((card_openCenterSet_of_isBinaryVec hy ((isLocAllocConstraints_iff 1 y z).1 hloc).2.2).symm ▸
      one_pos)
  obtain ⟨_, hz_col⟩ := openCenterSet_eq_singleton_and_col_eq_one_of_one hy hz hloc
    ((mem_openCenterSet_iff y j₀).1 hj₀)
  have hcost : assignedCost d' z = fun i : Fin 3 ↦ d' i j₀ := funext fun i ↦
    assignedCost_eq_of_isBinaryMat_eq_one hz ((isLocAllocConstraints_iff 1 y z).1 hloc).1 (hz_col i)
  have hge_om : orderedMedianVec ![1, 1, 0] (assignedCost d' z) ≤ 18 :=
    (orderedMedianVec_le_bepObj hIp.2.2.2).trans hle18
  rw [hcost] at hge_om
  fin_cases j₀
  · have h21 := (sum_mul_comp_perm_le_orderedMedianVec hlam_anti _ (Equiv.swap 0 2)).trans hge_om
    rw [Fin.sum_univ_three] at h21
    have hev : (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    simp only [hev, Fin.isValue, Fin.reduceFinMk, hd_val] at h21; norm_num at h21
  · have h24 := (sum_mul_comp_perm_le_orderedMedianVec hlam_anti _
      (Equiv.swap 0 2 * Equiv.swap 1 2)).trans hge_om
    rw [Fin.sum_univ_three] at h24
    have hev : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
        (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 0 := by decide
    simp only [hev, Fin.isValue, Fin.reduceFinMk, hd_val] at h24; norm_num at h24
  · have h27 := (sum_mul_comp_perm_le_orderedMedianVec hlam_anti _ (Equiv.swap 0 1)).trans hge_om
    rw [Fin.sum_univ_three] at h27
    have hev : (Equiv.swap (0 : Fin 3) 1) 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    simp only [hev, Fin.isValue, Fin.reduceFinMk, hd_val] at h27; norm_num at h27

/-- 6-point Euclidean counterexample to the universal sorting-permutation form of
`prop:decomposition`: `(P, lam, p)` with `p = 2` admits a strongly sortable solution `(y, z, u, v)`
with open center `j ∈ Γ`, and `σ₀`, `σ₁` both sort `assignedCost (pointDistMatrix P) z`. While
the dual-optimal sorting permutation `σ₀` yields an LP-recovered `1`-DOMP subproblem on `Γ`, the
valid tie-swapped sorting permutation `σ₁` induces a non-LP-recovered `1`-DOMP subproblem
`(subDistMatrix (pointDistMatrix P) Γ, subWeights lam σ₁ Γ, 1)`. -/
theorem not_prop_decomposition_universal_sigma_euclidean_counterexample :
    ∃ (P : Fin 6 → EuclideanSpace ℝ (Fin 2)) (lam : Fin 6 → ℝ) (y : Fin 6 → ℝ)
      (z : Matrix (Fin 6) (Fin 6) ℝ) (u v : Fin 6 → ℝ) (j : Fin 6)
      (σ₀ σ₁ : Equiv.Perm (Fin 6)),
      let d := pointDistMatrix P
      let Γ : Finset (Fin 6) :=
        @Finset.filter (Fin 6) (fun i ↦ z i j = 1) (Classical.decPred _) Finset.univ
      Function.Injective P ∧ IsFreeOfEquidistance d ∧
      Antitone lam ∧ (∀ r : Fin 6, 0 ≤ lam r) ∧
      IsStronglySortable d lam 2 y z u v ∧ j ∈ openCenterSet y ∧ z j j = 1 ∧
      IsSortingPerm (assignedCost d z) σ₀ ∧
      IsSortingPerm (assignedCost d z) σ₁ ∧
      IsLpRecovered (subDistMatrix d Γ) (subWeights lam σ₀ Γ) 1 ∧
      ¬ IsLpRecovered (subDistMatrix d Γ) (subWeights lam σ₁ Γ) 1 := by
  classical
  let d := pointDistMatrix decompP; let lam := kSumWeights 6 5
  let y := centerIndicator ({0, 3} : Finset (Fin 6))
  let z : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun i j ↦ if ((i : ℕ) < 3 ∧ j = 0) ∨ (3 ≤ (i : ℕ) ∧ j = 3) then 1 else 0
  let δ := assignedCost d z
  let σ₀ : Equiv.Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4
  let σ₁ : Equiv.Perm (Fin 6) := σ₀ * Equiv.swap 4 5
  have hσ₀_ev : ∀ r : Fin 6, σ₀ r = ![5, 2, 1, 4, 3, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₀_sy : ∀ r : Fin 6, σ₀.symm r = ![5, 2, 1, 4, 3, 0] r := fun r ↦ by fin_cases r <;> decide
  have hσ₁_ev : ∀ r : Fin 6, σ₁ r = ![5, 2, 1, 4, 0, 3] r := fun r ↦ by fin_cases r <;> decide
  obtain ⟨hd01, hd10, hd02, hd20, hd12, hd21, hd34, hd43, hd35, hd53, hd45, hd54⟩ := decompP_intra
  have hd_diag : ∀ i : Fin 6, pointDistMatrix decompP i i = 0 := pointDistMatrix_diag decompP
  have hIp0 : IsBepIpFeasible d lam 2 y z (bepDualU lam δ) (bepDualV lam δ) :=
    (isBepIpFeasible_iff _ _ _ _ _ _ _).2 ⟨isBinaryVec_centerIndicator {0, 3},
      fun i j ↦ by by_cases h : ((i : ℕ) < 3 ∧ j = 0) ∨ (3 ≤ (i : ℕ) ∧ j = 3) <;> simp [z, h],
      ⟨fun i ↦ by fin_cases i <;> simp [z],
        fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [y, z],
        by rw [sum_centerIndicator]; norm_num⟩,
      mul_le_bepDualU_add_bepDualV (antitone_kSumWeights 6 5) δ⟩
  have hcost_val : δ 0 = 0 ∧ δ 1 = 10 ∧ δ 2 = 11 ∧ δ 3 = 0 ∧ δ 4 = 9 ∧ δ 5 = 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [δ, d, assignedCost_apply, Fin.sum_univ_six,
      z, Matrix.of_apply, hd_diag, hd10, hd20, hd43, hd53]; norm_num
  have hσ₀_sort : IsSortingPerm δ σ₀ := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp at hrs <;>
      simp only [Function.comp_apply, hσ₀_ev] <;> norm_num [hcost_val]
  have hσ₁_sort : IsSortingPerm δ σ₁ := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp at hrs <;>
      simp only [Function.comp_apply, hσ₁_ev] <;> norm_num [hcost_val]
  let α : Fin 6 → ℝ := ![0, 21, 21, 9, 15, 18]
  have hα_le : ∀ i : Fin 6, α i ≤ 21 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hw_eq : ∀ i : Fin 6, lam (σ₀.symm i) = if i = 0 then 0 else 1 := fun i ↦ by
    fin_cases i <;> simp [hσ₀_sy, lam, kSumWeights_apply]
  have hcross_max : ∀ i j : Fin 6, (((i : ℕ) < 3 ∧ 3 ≤ (j : ℕ)) ∨ (3 ≤ (i : ℕ) ∧ (j : ℕ) < 3)) →
      max (α i - lam (σ₀.symm i) * d i j) 0 = 0 := fun i j hcr ↦ max_eq_right (by
    rw [hw_eq i]; split_ifs with hi0
    · subst hi0; simp [α]
    · have hle := hα_le i
      have hge := decompP_cross_ge_900 hcr
      dsimp only [d] at hge ⊢; linarith)
  have hocf_val : ∀ j : Fin 6, orderedContribution d lam α (sortingPermMatrix σ₀) j =
      if (j : ℕ) ≤ 3 then 21 else 18 := fun j ↦ by
    rw [orderedContribution_sortingPermMatrix, Fin.sum_univ_six]
    fin_cases j <;> (simp only [Fin.isValue, Fin.reduceFinMk]; dsimp only [d])
    · rw [hcross_max 3 0 (by decide), hcross_max 4 0 (by decide), hcross_max 5 0 (by decide)]
      simp only [hw_eq, hd_diag, hd10, hd20]; norm_num [α]
    · rw [hcross_max 3 1 (by decide), hcross_max 4 1 (by decide), hcross_max 5 1 (by decide)]
      simp only [hw_eq, hd01, hd_diag, hd21]; norm_num [α]
    · rw [hcross_max 3 2 (by decide), hcross_max 4 2 (by decide), hcross_max 5 2 (by decide)]
      simp only [hw_eq, hd02, hd12, hd_diag]; norm_num [α]
    · rw [hcross_max 0 3 (by decide), hcross_max 1 3 (by decide), hcross_max 2 3 (by decide)]
      simp only [hw_eq, hd_diag, hd43, hd53]; norm_num [α]
    · rw [hcross_max 0 4 (by decide), hcross_max 1 4 (by decide), hcross_max 2 4 (by decide)]
      simp only [hw_eq, hd34, hd_diag, hd54]; norm_num [α]
    · rw [hcross_max 0 5 (by decide), hcross_max 1 5 (by decide), hcross_max 2 5 (by decide)]
      simp only [hw_eq, hd35, hd45, hd_diag]; norm_num [α]
  have hocf0 : orderedContribution d lam α (sortingPermMatrix σ₀) 0 = 21 := by
    rw [hocf_val]; norm_num
  have hocf3 : orderedContribution d lam α (sortingPermMatrix σ₀) 3 = 21 := by
    rw [hocf_val]; norm_num
  have hocf_le : ∀ i : Fin 6, orderedContribution d lam α (sortingPermMatrix σ₀) i ≤ 21 :=
    fun i ↦ by
    rw [hocf_val]; split_ifs <;> norm_num
  have hocf : IsOcfCertificate d lam y z α (sortingPermMatrix σ₀) :=
    (isOcfCertificate_iff _ _ _ _ _ _).2 ⟨fun j hj j' hj' ↦ by
      have hjv : j = 0 ∨ j = 3 := by simpa [y, mem_openCenterSet_iff] using hj
      have hj'v : j' = 0 ∨ j' = 3 := by simpa [y, mem_openCenterSet_iff] using hj'
      rcases hjv with rfl | rfl <;> rcases hj'v with rfl | rfl <;> linarith [hocf0, hocf3],
    fun i _ j hj ↦ by
      have hjv : j = 0 ∨ j = 3 := by simpa [y, mem_openCenterSet_iff] using hj
      rcases hjv with rfl | rfl <;> linarith [hocf_le i, hocf0, hocf3],
    fun j hj i hij ↦ by
      rw [sum_lam_sortingPermMatrix_mul, hw_eq i]
      have hjv : j = 0 ∨ j = 3 := by simpa [y, mem_openCenterSet_iff] using hj
      rcases hjv with rfl | rfl
      · fin_cases i <;> simp [z] at hij <;>
            (simp only [Fin.isValue, Fin.reduceFinMk]; dsimp only [d])
        · rw [hd_diag]; norm_num [α]
        · rw [hd10]; norm_num [α]
        · rw [hd20]; norm_num [α]
      · fin_cases i <;> simp [z] at hij <;>
            (simp only [Fin.isValue, Fin.reduceFinMk]; dsimp only [d])
        · rw [hd_diag]; norm_num [α]
        · rw [hd43]; norm_num [α]
        · rw [hd53]; norm_num [α],
    fun j hj i hij ↦ by
      rw [sum_lam_sortingPermMatrix_mul, hw_eq i]
      have hjv : j = 0 ∨ j = 3 := by simpa [y, mem_openCenterSet_iff] using hj
      rcases hjv with rfl | rfl
      · fin_cases i <;> simp [z] at hij <;>
            (simp only [Fin.isValue, Fin.reduceFinMk]; dsimp only [d];
             rw [ite_eq_right (by decide), one_mul])
        · linarith [hα_le 3, decompP_cross_ge_900 (i := 3) (j := 0) (by decide)]
        · linarith [hα_le 4, decompP_cross_ge_900 (i := 4) (j := 0) (by decide)]
        · linarith [hα_le 5, decompP_cross_ge_900 (i := 5) (j := 0) (by decide)]
      · fin_cases i <;> simp [z] at hij <;>
            (simp only [Fin.isValue, Fin.reduceFinMk]; dsimp only [d])
        · simp [α]
        · rw [ite_eq_right (by decide), one_mul]
          linarith [hα_le 1, decompP_cross_ge_900 (i := 1) (j := 3) (by decide)]
        · rw [ite_eq_right (by decide), one_mul]
          linarith [hα_le 2, decompP_cross_ge_900 (i := 2) (j := 3) (by decide)]⟩
  obtain ⟨u, v, ω, hIp, hLp, _, hDual, _, _, _⟩ :=
    ocf_converse_dual_and_bepLpOptimal (antitone_kSumWeights 6 5) hIp0 hσ₀_sort hocf
  have hStrong : IsStronglySortable d lam 2 y z u v :=
    ⟨hIp, hLp, α, dualBeta d lam α (sortingPermMatrix σ₀), ω, sortingPermMatrix σ₀,
      isBinaryMat_sortingPermMatrix σ₀, hDual⟩
  have hjQ : (3 : Fin 6) ∈ openCenterSet y := by simp [y]
  have hjz : z 3 3 = 1 := by simp [z]
  let Γ : Finset (Fin 6) :=
    @Finset.filter (Fin 6) (fun i ↦ z i 3 = 1) (Classical.decPred _) Finset.univ
  have hΓ_eq : Γ = ({3, 4, 5} : Finset (Fin 6)) := by
    ext i; fin_cases i <;> simp [Γ, z]
  have hΓ_card : Γ.card = 3 := by rw [hΓ_eq]; decide
  have hemb_val : ∀ a : Fin 3, Γ.orderEmbOfFin rfl (Fin.cast hΓ_card.symm a) = ![3, 4, 5] a := by
    let e := fun a : Fin 3 ↦ Γ.orderEmbOfFin rfl (Fin.cast hΓ_card.symm a)
    have hmem : ∀ a : Fin 3, e a = 3 ∨ e a = 4 ∨ e a = 5 := fun a ↦ by
      have hm : e a ∈ ({3, 4, 5} : Finset (Fin 6)) := by
        rw [← hΓ_eq]; exact Finset.orderEmbOfFin_mem Γ rfl _
      simpa using hm
    have h01 : e 0 < e 1 := (Γ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by decide))
    have h12 : e 1 < e 2 := (Γ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (by decide))
    have h012 : e 0 = 3 ∧ e 1 = 4 ∧ e 2 = 5 := by
      rcases hmem 0 with ha | ha | ha <;> rcases hmem 1 with hb | hb | hb <;>
        rcases hmem 2 with hc | hc | hc <;> omega
    intro a; fin_cases a <;> simp [e, h012]
  have hrf_eq : subRankFinset σ₁ Γ = ({0, 3, 5} : Finset (Fin 6)) := by
    ext r; fin_cases r <;> simp [mem_subRankFinset_iff, hσ₁_ev, hΓ_eq]
  have hrank_val : ∀ s : Fin 3, subRankEmb σ₁ Γ (Fin.cast hΓ_card.symm s) = ![0, 3, 5] s := by
    let r := fun s : Fin 3 ↦ subRankEmb σ₁ Γ (Fin.cast hΓ_card.symm s)
    have hmem : ∀ s : Fin 3, r s = 0 ∨ r s = 3 ∨ r s = 5 := fun s ↦ by
      have hm : r s ∈ ({0, 3, 5} : Finset (Fin 6)) := by
        rw [← hrf_eq]
        exact Finset.orderEmbOfFin_mem (subRankFinset σ₁ Γ) (card_subRankFinset σ₁ Γ) _
      simpa using hm
    have h01 : r 0 < r 1 := (subRankEmb σ₁ Γ).strictMono (Fin.mk_lt_mk.2 (by decide))
    have h12 : r 1 < r 2 := (subRankEmb σ₁ Γ).strictMono (Fin.mk_lt_mk.2 (by decide))
    have h012 : r 0 = 0 ∧ r 1 = 3 ∧ r 2 = 5 := by
      rcases hmem 0 with ha | ha | ha <;> rcases hmem 1 with hb | hb | hb <;>
        rcases hmem 2 with hc | hc | hc <;> omega
    intro s; fin_cases s <;> simp [r, h012]
  obtain ⟨_, _, _, hRec₀⟩ :=
    isLpRecovered_subproblem_of_isDualOptimal_sortingPerm (antitone_kSumWeights 6 5)
      hIp hLp hσ₀_sort hDual hjQ hjz
  refine ⟨decompP, lam, y, z, u, v, 3, σ₀, σ₁, decompP_inj, decompP_free,
    antitone_kSumWeights 6 5, kSumWeights_nonneg 6 5, hStrong, hjQ, hjz, hσ₀_sort, hσ₁_sort,
    hRec₀, ?_⟩
  refine not_isLpRecovered_three hΓ_card (fun a b ↦ ?_) (fun s ↦ ?_)
  · change d (Γ.orderEmbOfFin rfl (Fin.cast hΓ_card.symm a))
      (Γ.orderEmbOfFin rfl (Fin.cast hΓ_card.symm b)) = _
    rw [hemb_val a, hemb_val b]; dsimp only [d]
    have hv : (![3, 4, 5] : Fin 3 → Fin 6) 0 = 3 ∧ (![3, 4, 5] : Fin 3 → Fin 6) 1 = 4 ∧
        (![3, 4, 5] : Fin 3 → Fin 6) 2 = 5 := by decide
    fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.reduceFinMk]
    · rw [hv.1, hd_diag]; norm_num
    · rw [hv.1, hv.2.1, hd34]; norm_num
    · rw [hv.1, hv.2.2, hd35]; norm_num
    · rw [hv.2.1, hv.1, hd43]; norm_num
    · rw [hv.2.1, hd_diag]; norm_num
    · rw [hv.2.1, hv.2.2, hd45]; norm_num
    · rw [hv.2.2, hv.1, hd53]; norm_num
    · rw [hv.2.2, hv.2.1, hd54]; norm_num
    · rw [hv.2.2, hd_diag]; norm_num
  · change lam (subRankEmb σ₁ Γ (Fin.cast hΓ_card.symm s)) = _
    rw [hrank_val s]
    fin_cases s <;> simp [lam, kSumWeights_apply]

/-- General algebraic equivalence for single-center OCF certificates. -/
theorem exists_isSingleCenterOcfCertificate_iff_sum_le {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hd_nonneg : ∀ i k : Fin m, 0 ≤ d i k)
    {lam : Fin m → ℝ} (hlam : Antitone lam) (j : Fin m) (σ : Equiv.Perm (Fin m)) :
    (∃ α : Fin m → ℝ, IsSingleCenterOcfCertificate d lam j α (sortingPermMatrix σ)) ↔
      ∀ i : Fin m,
        ∑ t : Fin m, lam (σ.symm t) * d t j ≤ ∑ t : Fin m, lam (σ.symm t) * d t i := by
  refine ⟨fun ⟨α, hsing⟩ i ↦ ?_, fun hsum ↦ ?_⟩
  · rw [isSingleCenterOcfCertificate_iff] at hsing
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · have hC : 0 ≤ orderedContribution d lam α (sortingPermMatrix σ) j -
          orderedContribution d lam α (sortingPermMatrix σ) i := sub_nonneg.2 (hsing.1 i hij)
      rw [orderedContribution_sortingPermMatrix, orderedContribution_sortingPermMatrix] at hC
      simp_rw [fun t ↦ max_eq_left (sub_nonneg.2 (by
        have ht := hsing.2 t; rwa [sum_lam_sortingPermMatrix_mul] at ht))] at hC
      have hsum_le : ∑ t : Fin m,
            (α t - lam (σ.symm t) * d t j - max (α t - lam (σ.symm t) * d t i) 0) ≤
          ∑ t : Fin m, (lam (σ.symm t) * d t i - lam (σ.symm t) * d t j) :=
        Finset.sum_le_sum fun t _ ↦ by linarith [le_max_left (α t - lam (σ.symm t) * d t i) 0]
      simp only [Finset.sum_sub_distrib] at hC hsum_le; linarith
  · let r₀ : Fin m := ⟨0, Fin.pos j⟩
    let M : ℝ := Finset.univ.sup' ⟨(j, j), Finset.mem_univ _⟩
      fun p : Fin m × Fin m ↦ lam r₀ * d p.1 p.2
    have hM_ge : ∀ t k : Fin m, lam (σ.symm t) * d t k ≤ M := fun t k ↦
      (mul_le_mul_of_nonneg_right (hlam (Nat.zero_le _ : r₀ ≤ σ.symm t)) (hd_nonneg t k)).trans
        (Finset.le_sup' (fun p : Fin m × Fin m ↦ lam r₀ * d p.1 p.2) (Finset.mem_univ (t, k)))
    refine ⟨fun _ ↦ M, (isSingleCenterOcfCertificate_iff _ _ _ _ _).2 ⟨fun i _ ↦ ?_,
      fun t ↦ by rw [sum_lam_sortingPermMatrix_mul]; exact hM_ge t j⟩⟩
    rw [orderedContribution_sortingPermMatrix, orderedContribution_sortingPermMatrix]
    have hrew : ∀ k : Fin m, (∑ t : Fin m, max (M - lam (σ.symm t) * d t k) 0) =
        (∑ _ : Fin m, M) - ∑ t : Fin m, lam (σ.symm t) * d t k := fun k ↦ by
      simp_rw [fun t ↦ max_eq_left (sub_nonneg.2 (hM_ge t k)), Finset.sum_sub_distrib]
    rw [hrew i, hrew j]; linarith [hsum i]

/-- Necessary and sufficient condition for single-center (`1`-DOMP) LP recovery: for a symmetric
free-of-equidistance distance matrix with zero diagonal and positive off-diagonal entries, `1`-DOMP
with non-increasing weights recovers integrality at center `j` if and only if
`\sum_t \lambda_{\sigma^{-1}(t)} d_{tj} \le \sum_t \lambda_{\sigma^{-1}(t)} d_{ti}` for all `i`,
where `\sigma` sorts column `j` in non-increasing order. -/
theorem singleCenter_lpRecovered_iff_sum_le {m : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (hsym : d.IsSymm) (hfree : IsFreeOfEquidistance d)
    (hdiag : ∀ i : Fin m, d i i = 0) (hpos : ∀ i k : Fin m, i ≠ k → 0 < d i k)
    {lam : Fin m → ℝ} (hlam : Antitone lam)
    (j : Fin m) (σ : Equiv.Perm (Fin m))
    (hσ : IsSortingPerm (fun i : Fin m ↦ d i j) σ) :
    (∃ u v : Fin m → ℝ,
      IsBepIpFeasible d lam 1 (centerIndicator {j}) (singleCenterAssign m j) u v ∧
      IsBepLpOptimal d lam 1 (centerIndicator {j}) (singleCenterAssign m j) u v) ↔
      ∀ i : Fin m,
        ∑ t : Fin m, lam (σ.symm t) * d t j ≤ ∑ t : Fin m, lam (σ.symm t) * d t i := by
  have hd_nonneg : ∀ i k : Fin m, 0 ≤ d i k := fun i k ↦
    (eq_or_ne i k).elim (fun h ↦ h ▸ (hdiag i).symm.le) fun h ↦ (hpos i k h).le
  rw [← exists_isSingleCenterOcfCertificate_iff_sum_le hd_nonneg hlam j σ]
  refine ⟨fun ⟨u, v, hIp, hLp⟩ ↦ ?_, fun ⟨α, hsing⟩ ↦
    let ⟨u', v', hIpOpt, hLpOpt⟩ := singleCenter_isBepLpOptimal_of_isSingleCenterOcfCertificate
      hlam (isBepIpFeasible_singleCenter d hlam j) (by simp) hσ hsing
    ⟨u', v', hIpOpt.1, hLpOpt⟩⟩
  obtain ⟨_, _, α, _, _, σ', hσ'_sort, hDual'⟩ :=
    (isStronglySortable_iff_exists_isSortingPerm hlam).1
      (isStronglySortable_of_isFreeOfEquidistance_one hsym hfree hdiag hpos hlam hIp hLp)
  obtain rfl : σ' = σ := isSortingPerm_unique_of_injective (hfree.col_injective hsym hdiag hpos j)
    (assignedCost_singleCenterAssign d j ▸ hσ'_sort) hσ
  exact ⟨α, (isOcfCertificate_iff_isSingleCenterOcfCertificate_of_isBepIpFeasible hIp (j := j)
    (by simp) α (sortingPermMatrix σ')).1
    (isOcfCertificate_of_isDualOptimal_sortingPerm hIp hLp hDual').1⟩

end SingleCenterDecomposition

end Papers.arxiv_2510_09166
