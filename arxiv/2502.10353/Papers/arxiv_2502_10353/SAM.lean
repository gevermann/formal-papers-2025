module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Raman, Holly Wiberg, "Matching with
   Choice: Menu Design for Patient--Provider Assignment", arXiv:2502.10353 (v3),
   https://arxiv.org/abs/2502.10353. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10353.Defs
public import Papers.arxiv_2502_10353.AssignmentLP

/-!
# Scenario-Averaged Marginals (SAM) Algorithm and Regret Analysis (`arXiv:2502.10353v3`, §5.1–5.3)

Formalization of `sections/policies.tex` (§5.1–5.3) and `appendix/sam_proofs.tex`:
- Algorithm 1 (`alg:sam`): `samShadowPrices`, `samMarginal`, `samDesignated`, `samMenu`.
- General loss bounds: `nearOptEdges`, `deficit`, `lem_menu_loss`, `lem_coordination_loss`,
  `cor_sufficient_conditions`.
- Market conditions `(C1)`–`(C3)`: `HasDualStability`, `HasBalancedDemand`,
  `HasSlackSupportedAlternatives`, `prop_slack`, `prop_sam_menu_loss`, `prop_sam_coordination`,
  and joint non-vacuity witness `sam_conditions_nonvacuous`.
-/

namespace Papers.arxiv_2502_10353

open scoped BigOperators Matrix

public noncomputable section

variable {N M S : ℕ}

/-! ## Section 1: Scenario-Averaged Marginals (SAM) Algorithm (`alg:sam`) -/

/-- Scenario-averaged shadow prices $\hat{\lambda}^{\mathrm{SAM}}_j = \frac{1}{S}\sum_{s=1}^S
\lambda^{(s)}_j$. -/
def samShadowPrices (lamScen : Fin S → Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, lamScen s j

theorem samShadowPrices_def (lamScen : Fin S → Fin M → ℝ) :
    samShadowPrices lamScen = fun j ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, lamScen s j := by
  unfold samShadowPrices; rfl

@[simp] theorem samShadowPrices_apply (lamScen : Fin S → Fin M → ℝ) (j : Fin M) :
    samShadowPrices lamScen j = (S : ℝ)⁻¹ * ∑ s : Fin S, lamScen s j := by
  unfold samShadowPrices; rfl

/-- Scenario-averaged net marginal utility $m_{i, j} = \frac{1}{S}\sum_{s=1}^S
\max\{\Delta^{(s)}_{i, j} - \hat{\lambda}_j, 0\}$. -/
def samMarginal (ΔScen : Fin S → Matrix (Fin N) (Fin M) ℝ) (lamHat : Fin M → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, max (ΔScen s i j - lamHat j) 0

theorem samMarginal_def (ΔScen : Fin S → Matrix (Fin N) (Fin M) ℝ) (lamHat : Fin M → ℝ) :
    samMarginal ΔScen lamHat =
      Matrix.of fun i j ↦ (S : ℝ)⁻¹ * ∑ s : Fin S, max (ΔScen s i j - lamHat j) 0 := by
  unfold samMarginal; rfl

@[simp] theorem samMarginal_apply (ΔScen : Fin S → Matrix (Fin N) (Fin M) ℝ) (lamHat : Fin M → ℝ)
    (i : Fin N) (j : Fin M) :
    samMarginal ΔScen lamHat i j = (S : ℝ)⁻¹ * ∑ s : Fin S, max (ΔScen s i j - lamHat j) 0 := by
  unfold samMarginal; rfl

theorem samMarginal_nonneg (ΔScen : Fin S → Matrix (Fin N) (Fin M) ℝ) (lamHat : Fin M → ℝ)
    (i : Fin N) (j : Fin M) : 0 ≤ samMarginal ΔScen lamHat i j := by
  rw [samMarginal_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S))
    (Finset.sum_nonneg fun s _ ↦ le_max_right _ _)

private def samBeats (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (ℓ j : Fin M) : Prop :=
  m i j < m i ℓ ∨ (m i ℓ = m i j ∧ tieP i ℓ < tieP i j)

private lemma samBeats_irrefl (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (j : Fin M) : ¬ samBeats m tieP i j j := by
      rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma samBeats_trans (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) {a b c : Fin M} (h1 : samBeats m tieP i a b)
    (h2 : samBeats m tieP i b c) : samBeats m tieP i a c := by
  rcases h1 with h1 | ⟨e1, t1⟩ <;> rcases h2 with h2 | ⟨e2, t2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, t1.trans t2⟩

private lemma samBeats_trichotomous (m : Matrix (Fin N) (Fin M) ℝ)
    (tieP : Fin N → Equiv.Perm (Fin M)) (i : Fin N) {a b : Fin M} (hne : a ≠ b) :
    samBeats m tieP i a b ∨ samBeats m tieP i b a := by
  rcases lt_trichotomy (m i b) (m i a) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_or_gt_of_ne (fun h ↦ hne ((tieP i).injective h)) with ht1 | ht2
    · exact Or.inl (Or.inr ⟨heq.symm, ht1⟩)
    · exact Or.inr (Or.inr ⟨heq, ht2⟩)
  · exact Or.inr (Or.inl hgt)

/-- Rank of provider `j` among strictly positive-score providers for patient `i`. -/
def samRank (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (j : Fin M) : ℕ := by
  classical
  exact (Finset.univ.filter fun ℓ : Fin M ↦ 0 < m i ℓ ∧ samBeats m tieP i ℓ j).card

private lemma samRank_lt_of_samBeats (m : Matrix (Fin N) (Fin M) ℝ)
    (tieP : Fin N → Equiv.Perm (Fin M)) (i : Fin N) {a b : Fin M}
    (ha : 0 < m i a) (hab : samBeats m tieP i a b) :
    samRank m tieP i a < samRank m tieP i b := by
  classical
  unfold samRank
  refine Finset.card_lt_card ⟨fun ℓ hℓ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hℓ ⊢; exact ⟨hℓ.1, hℓ.2.1, samBeats_trans m tieP i hℓ.2.2 hab⟩
  · exact samBeats_irrefl m tieP i a ((Finset.mem_filter.mp (hsub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hab⟩))).2.2)

private noncomputable def samMaxSet (m : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (hM : 0 < M) :
    Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun j : Fin M ↦ m i j =
    (Finset.univ.image (m i)).max' (Finset.Nonempty.image ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _)

private lemma samMaxSet_nonempty (m : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) (hM : 0 < M) :
    (samMaxSet m i hM).Nonempty := by
  classical
  unfold samMaxSet
  rcases Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (m i))
    (Finset.Nonempty.image ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _)) with ⟨j, _, hj⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Designated SAM maximizer $j^{\mathrm{SAM}}(i)$ maximizing $m_{i, j}$ with ties broken by
minimizing `tieP i j`. -/
def samDesignated (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (hM : 0 < M) : Fin M := by
  classical
  exact (tieP i).symm (((samMaxSet m i hM).image (tieP i)).min'
    ((samMaxSet_nonempty m i hM).image (tieP i)))

private lemma samDesignated_spec (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (hM : 0 < M) (ℓ : Fin M) :
    m i ℓ ≤ m i (samDesignated m tieP i hM) ∧
      (m i ℓ = m i (samDesignated m tieP i hM) →
        tieP i (samDesignated m tieP i hM) ≤ tieP i ℓ) := by
  classical
  unfold samDesignated
  set B := samMaxSet m i hM; have hB := samMaxSet_nonempty m i hM
  rcases Finset.mem_image.mp (Finset.min'_mem (B.image (tieP i)) (hB.image (tieP i))) with
    ⟨j₀, hj₀, hj₀eq⟩
  have hsym : (tieP i).symm ((B.image (tieP i)).min' (hB.image (tieP i))) = j₀ := by
    rw [← hj₀eq, Equiv.symm_apply_apply]
  have hj₀m : m i j₀ = (Finset.univ.image (m i)).max'
      (Finset.Nonempty.image ⟨⟨0, hM⟩, Finset.mem_univ _⟩ _) := by
    unfold B samMaxSet at hj₀; exact (Finset.mem_filter.mp hj₀).2
  rw [hsym, hj₀m]
  refine ⟨Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ ℓ)), fun heq ↦ ?_⟩
  have hℓB : ℓ ∈ B := by unfold B samMaxSet; exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, heq⟩
  simpa [← hj₀eq] using Finset.min'_le (B.image (tieP i)) (tieP i ℓ)
    (Finset.mem_image_of_mem (tieP i) hℓB)

theorem samDesignated_ge (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (i : Fin N) (hM : 0 < M) (ℓ : Fin M) : m i ℓ ≤ m i (samDesignated m tieP i hM) :=
  (samDesignated_spec m tieP i hM ℓ).1

theorem samDesignated_eq_of_strict_max (m : Matrix (Fin N) (Fin M) ℝ)
    (tieP : Fin N → Equiv.Perm (Fin M)) (i : Fin N) {j : Fin M}
    (hstrict : ∀ ℓ : Fin M, ℓ ≠ j → m i ℓ < m i j) : samDesignated m tieP i j.pos = j := by
  by_contra hne
  linarith [samDesignated_ge m tieP i j.pos j, hstrict (samDesignated m tieP i j.pos) hne]

/-- The SAM menu $\mathbf{X}^{\mathrm{SAM}} \in \{0, 1\}^{N \times M}$ offering each patient
$i$ up to $k$ providers with the largest strictly positive scores $m_{i, j}$. -/
def samMenu (m : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (tieP : Fin N → Equiv.Perm (Fin M)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if 0 < m i j ∧ samRank m tieP i j < k then 1 else 0

theorem samMenu_def (m : Matrix (Fin N) (Fin M) ℝ) (k : ℕ)
    (tieP : Fin N → Equiv.Perm (Fin M)) :
    samMenu m k tieP =
      Matrix.of fun i j ↦ if 0 < m i j ∧ samRank m tieP i j < k then 1 else 0 := by
  unfold samMenu; rfl

@[simp] theorem samMenu_apply (m : Matrix (Fin N) (Fin M) ℝ) (k : ℕ)
    (tieP : Fin N → Equiv.Perm (Fin M)) (i : Fin N) (j : Fin M) :
    samMenu m k tieP i j = if 0 < m i j ∧ samRank m tieP i j < k then 1 else 0 := by
  unfold samMenu; rfl

theorem isBinaryMenu_samMenu (m : Matrix (Fin N) (Fin M) ℝ) (k : ℕ)
    (tieP : Fin N → Equiv.Perm (Fin M)) : IsBinaryMenu (samMenu m k tieP) := by
  rw [isBinaryMenu_iff]; intro i j; simp only [samMenu_apply]; split_ifs <;> simp

theorem samMenu_eq_one_pos {m : Matrix (Fin N) (Fin M) ℝ} {k : ℕ}
    {tieP : Fin N → Equiv.Perm (Fin M)} {i : Fin N} {j : Fin M}
    (h : samMenu m k tieP i j = 1) : 0 < m i j := by
  rw [samMenu_apply] at h; split_ifs at h with hc
  · exact hc.1
  · norm_num at h

theorem isFeasibleMenu_samMenu (m : Matrix (Fin N) (Fin M) ℝ) (k : ℕ)
    (tieP : Fin N → Equiv.Perm (Fin M)) : IsFeasibleMenu k (samMenu m k tieP) := by
  classical
  refine isFeasibleMenu_iff.mpr ⟨isBinaryMenu_samMenu m k tieP, fun i ↦ ?_⟩
  rw [menuSize_def]
  let S : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ 0 < m i j ∧ samRank m tieP i j < k
  have hsum : (∑ j : Fin M, samMenu m k tieP i j) = (S.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [samMenu_apply]; split_ifs <;> simp
  have hinj : Set.InjOn (samRank m tieP i) (S : Set (Fin M)) := by
    intro a ha b hb heq; by_contra hne
    rcases samBeats_trichotomous m tieP i hne with hab | hba
    · exact absurd heq (ne_of_lt (samRank_lt_of_samBeats m tieP i (Finset.mem_filter.mp ha).2.1
        hab))
    · exact absurd heq.symm (ne_of_lt (samRank_lt_of_samBeats m tieP i
        (Finset.mem_filter.mp hb).2.1 hba))
  have hcard_le : S.card ≤ k := by
    calc S.card = (S.image (samRank m tieP i)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2
      _ = k := Finset.card_range k
  rw [hsum]; exact_mod_cast hcard_le

theorem samMenu_samDesignated {m : Matrix (Fin N) (Fin M) ℝ} {k : ℕ}
    (tieP : Fin N → Equiv.Perm (Fin M)) (hk : 1 ≤ k) {i : Fin N} (hM : 0 < M)
    (hpos : ∃ ℓ, 0 < m i ℓ) : samMenu m k tieP i (samDesignated m tieP i hM) = 1 := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hpos
  have hmpos : 0 < m i (samDesignated m tieP i hM) := hℓ.trans_le (samDesignated_ge m tieP i hM ℓ)
  have hrank : samRank m tieP i (samDesignated m tieP i hM) = 0 := by
    unfold samRank; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a _ ⟨_, hlt | ⟨heq, htie⟩⟩
    · linarith [(samDesignated_spec m tieP i hM a).1]
    · exact absurd htie (not_lt.mpr ((samDesignated_spec m tieP i hM a).2 heq))
  rw [samMenu_apply]; split_ifs with h
  · rfl
  · exfalso; exact h ⟨hmpos, by omega⟩

theorem samMenu_top_mem {m : Matrix (Fin N) (Fin M) ℝ} {k : ℕ}
    (tieP : Fin N → Equiv.Perm (Fin M)) (hk : 1 ≤ k) {i : Fin N} {j : Fin M}
    (hm : 0 < m i j) (hdes : j = samDesignated m tieP i j.pos) : samMenu m k tieP i j = 1 := by
  rw [hdes]; exact samMenu_samDesignated tieP hk j.pos ⟨j, hm⟩

/-- Rank upper bound: `samRank m tieP i j` is at most the number of other providers `ℓ ≠ j` with
strictly positive score `m i ℓ` and `m i j ≤ m i ℓ`. -/
theorem samRank_le_card_ge (m : Matrix (Fin N) (Fin M) ℝ)
    (tieP : Fin N → Equiv.Perm (Fin M)) (i : Fin N) (j : Fin M) :
    samRank m tieP i j ≤
      (Finset.univ.filter fun ℓ : Fin M ↦ ℓ ≠ j ∧ 0 < m i ℓ ∧ m i j ≤ m i ℓ).card := by
  classical
  unfold samRank
  refine Finset.card_le_card fun ℓ hℓ ↦ ?_
  rcases Finset.mem_filter.mp hℓ with ⟨_, hmpos, hlt | ⟨heq, htie⟩⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ℓ, fun h ↦ by subst h; exact lt_irrefl _ hlt, hmpos, hlt.le⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ ℓ, fun h ↦ by subst h; exact lt_irrefl _ htie, hmpos, heq.ge⟩

/-! ## Section 2: General Loss Bounds (`lem:menu_loss`, `lem:coordination_loss`) -/

/-- Near-optimal edge set $E_t(\mathbf{X}) = \{(i, j) : X_{i, j} = 1, \mu_i^* + \lambda_j^* -
\Delta_{i, j} \le t\}$. -/
def nearOptEdges (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (μStar : Fin N → ℝ)
    (lamStar : Fin M → ℝ) (X : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) : Finset (Fin N × Fin M) := by
  classical
  exact Finset.univ.filter fun p : Fin N × Fin M ↦
    X p.1 p.2 = 1 ∧ μStar p.1 + lamStar p.2 - utilityAdv θ p.1 p.2 ≤ t

@[simp] theorem mem_nearOptEdges {θ : Matrix (Fin N) (Fin (M + 1)) ℝ} {μStar : Fin N → ℝ}
    {lamStar : Fin M → ℝ} {X : Matrix (Fin N) (Fin M) ℝ} {t : ℝ} {p : Fin N × Fin M} :
    p ∈ nearOptEdges θ μStar lamStar X t ↔
      X p.1 p.2 = 1 ∧ μStar p.1 + lamStar p.2 - utilityAdv θ p.1 p.2 ≤ t := by
  classical
  unfold nearOptEdges; simp

/-- Edge-deficit function $\mathrm{Def}_t(\mathbf{X})$. -/
def deficit (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (μStar : Fin N → ℝ)
    (lamStar : Fin M → ℝ) (X : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) : ℝ :=
  menuLPVal (utilityAdvMat θ) cBar (allMenu N M) -
    menuLPVal (Matrix.of fun i j ↦ μStar i + lamStar j) cBar
      (menuOfPairs (nearOptEdges θ μStar lamStar X t))

theorem deficit_def (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ) (μStar : Fin N → ℝ)
    (lamStar : Fin M → ℝ) (X : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) :
    deficit θ cBar μStar lamStar X t =
      menuLPVal (utilityAdvMat θ) cBar (allMenu N M) -
        menuLPVal (Matrix.of fun i j ↦ μStar i + lamStar j) cBar
          (menuOfPairs (nearOptEdges θ μStar lamStar X t)) := by
  unfold deficit; rfl

theorem deficit_le_of_isCapLPFeasible {θ : Matrix (Fin N) (Fin (M + 1)) ℝ} {cBar : Fin M → ℕ}
    {μStar : Fin N → ℝ} {lamStar : Fin M → ℝ} {X y : Matrix (Fin N) (Fin M) ℝ} {t : ℝ}
    (hy : IsCapLPFeasible cBar (menuOfPairs (nearOptEdges θ μStar lamStar X t)) y) :
    deficit θ cBar μStar lamStar X t ≤
      menuLPVal (utilityAdvMat θ) cBar (allMenu N M) -
        lpPrimalObj (Matrix.of fun i j ↦ μStar i + lamStar j) y := by
  rw [deficit_def]; exact sub_le_sub_left (lpPrimalObj_le_menuLPVal hy) _

theorem deficit_nonneg {θ : Matrix (Fin N) (Fin (M + 1)) ℝ} {cBar : Fin M → ℕ}
    {μStar : Fin N → ℝ} {lamStar : Fin M → ℝ}
    (hopt : IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu N M) μStar lamStar)
    (X : Matrix (Fin N) (Fin M) ℝ) (t : ℝ) : 0 ≤ deficit θ cBar μStar lamStar X t := by
  have hd := (isCapDualOptimal_iff.mp hopt).1
  rw [deficit_def, sub_nonneg, ← lpDualObj_eq_menuLPVal_of_isCapDualOptimal hopt]
  obtain ⟨y, hy, hyeq⟩ := exists_integralCapMatching_eq_menuLPVal
    (Matrix.of fun i j ↦ μStar i + lamStar j) cBar (menuOfPairs (nearOptEdges θ μStar lamStar X t))
  rw [← hyeq, lpPrimalObj_def, lpDualObj_def]; simp only [Matrix.of_apply]
  have hsplit : (∑ i : Fin N, ∑ j : Fin M, (μStar i + lamStar j) * y i j) =
      (∑ i : Fin N, μStar i * ∑ j : Fin M, y i j) +
        ∑ j : Fin M, lamStar j * ∑ i : Fin N, y i j := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ lamStar j * y i j)
  rw [hsplit]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
  · simpa using mul_le_mul_of_nonneg_left (hy.isCapLPFeasible.row_sum_le i) (hd.mu_nonneg i)
  · rw [mul_comm (cBar j : ℝ)]
    exact mul_le_mul_of_nonneg_left (hy.isCapLPFeasible.col_sum_le j) (hd.lambda_nonneg j)

/-- **Lemma 2 (`lem:menu_loss`)**: for every menu $\mathbf{X}$ and $t \ge 0$, the menu loss is
bounded by $t C + \mathrm{Def}_t(\mathbf{X})$. -/
theorem lem_menu_loss (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (cBar : Fin M → ℕ)
    (μStar : Fin N → ℝ) (lamStar : Fin M → ℝ) (X : Matrix (Fin N) (Fin M) ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    menuLPVal (utilityAdvMat θ) cBar (allMenu N M) - menuLPVal (utilityAdvMat θ) cBar X ≤
      t * (totalCap cBar : ℝ) + deficit θ cBar μStar lamStar X t := by
  let wDual : Matrix (Fin N) (Fin M) ℝ := Matrix.of fun i j ↦ μStar i + lamStar j
  let Xt : Matrix (Fin N) (Fin M) ℝ := menuOfPairs (nearOptEdges θ μStar lamStar X t)
  obtain ⟨yt, hyt, hyteq⟩ := exists_integralCapMatching_eq_menuLPVal wDual cBar Xt
  have hyt_X : IsCapLPFeasible cBar X yt := hyt.isCapLPFeasible.mono_menu fun i j hXt ↦ by
    have hmem : (i, j) ∈ nearOptEdges θ μStar lamStar X t := by
      simp only [Xt, menuOfPairs_apply] at hXt; split_ifs at hXt with h
      · exact h
      · norm_num at hXt
    exact (mem_nearOptEdges.mp hmem).1
  have hLP := lpPrimalObj_le_menuLPVal (w := utilityAdvMat θ) hyt_X
  have hedge : lpPrimalObj wDual yt - t * ∑ i : Fin N, ∑ j : Fin M, yt i j ≤
      lpPrimalObj (utilityAdvMat θ) yt := by
    rw [lpPrimalObj_def, lpPrimalObj_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hmem : (i, j) ∈ nearOptEdges θ μStar lamStar X t
    · have hmul := mul_le_mul_of_nonneg_right
        (show μStar i + lamStar j - t ≤ utilityAdv θ i j by linarith [(mem_nearOptEdges.mp hmem).2])
        (hyt.isCapLPFeasible.nonneg i j)
      simp only [wDual, Matrix.of_apply, utilityAdvMat_apply] at hmul ⊢; linarith
    · have hne : Xt i j ≠ 1 := by
        simp only [Xt, menuOfPairs_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmem]; norm_num
      simp [hyt.isCapLPFeasible.eq_zero_of_ne_one hne]
  have hcap : ∑ i : Fin N, ∑ j : Fin M, yt i j ≤ (totalCap cBar : ℝ) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ yt i j),
      totalCap_def, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ ↦ hyt.isCapLPFeasible.col_sum_le j
  have htmul := mul_le_mul_of_nonneg_left hcap ht
  have hdef : menuLPVal wDual cBar Xt =
      menuLPVal (utilityAdvMat θ) cBar (allMenu N M) - deficit θ cBar μStar lamStar X t := by
    rw [deficit_def]; ring
  linarith

/-- **Lemma 3 (`lem:coordination_loss`)**: exact three-term characterization of coordination loss
under an optimal dual $(\boldsymbol{\mu}^\mathbf{X}, \boldsymbol{\lambda}^\mathbf{X})$, with
nonnegativity of each of the three terms. -/
theorem lem_coordination_loss (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) (σ : Equiv.Perm (Fin N))
    {μX : Fin N → ℝ} {lamX : Fin M → ℝ}
    (hopt : IsCapDualOptimal (utilityAdvMat θ) cBar X μX lamX) :
    (menuLPVal (utilityAdvMat θ) cBar X - relRealizedWelfare tie θ X cBar σ =
      (∑ i ∈ Finset.univ.filter (fun i ↦ finalChoice tie θ X cBar σ i = exitOpt M), μX i) +
        (∑ j : Fin M, lamX j * ((cBar j : ℝ) -
          ((Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card : ℝ))) +
        (∑ i : Fin N, match optToOption (finalChoice tie θ X cBar σ i) with
          | none => 0 | some j => μX i + lamX j - utilityAdv θ i j)) ∧
      (0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ finalChoice tie θ X cBar σ i = exitOpt M), μX i) ∧
      (0 ≤ ∑ j : Fin M, lamX j * ((cBar j : ℝ) -
        ((Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card : ℝ))) ∧
      (0 ≤ ∑ i : Fin N, match optToOption (finalChoice tie θ X cBar σ i) with
        | none => 0 | some j => μX i + lamX j - utilityAdv θ i j) := by
  classical
  have hd := (isCapDualOptimal_iff.mp hopt).1
  have hgap := capLP_duality_gap (utilityAdvMat θ) cBar (choiceMat tie θ X cBar σ) μX lamX
  rw [lpDualObj_eq_menuLPVal_of_isCapDualOptimal hopt, lpPrimalObj_choiceMat] at hgap
  have ht1 : (∑ i : Fin N, μX i * (1 - ∑ j : Fin M, choiceMat tie θ X cBar σ i j)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ finalChoice tie θ X cBar σ i = exitOpt M), μX i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j₀, hj₀⟩
    · simp [he]
    · have hrow : (∑ j : Fin M, choiceMat tie θ X cBar σ i j) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj; simp [hj₀, hj.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
      rw [hrow]; simp [hj₀]
  have ht2 : (∑ j : Fin M, lamX j * ((cBar j : ℝ) - ∑ i : Fin N, choiceMat tie θ X cBar σ i j)) =
      ∑ j : Fin M, lamX j * ((cBar j : ℝ) -
        ((Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [choiceMat_apply, Finset.sum_boole]
  have ht3 : (∑ i : Fin N, ∑ j : Fin M,
      (μX i + lamX j - utilityAdvMat θ i j) * choiceMat tie θ X cBar σ i j) =
      ∑ i : Fin N, match optToOption (finalChoice tie θ X cBar σ i) with
        | none => 0 | some j => μX i + lamX j - utilityAdv θ i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j₀, hj₀⟩
    · simp [he]
    · rw [hj₀, optToOption_providerOpt, Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj; simp [hj₀, hj.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
  refine ⟨by rw [hgap, ht1, ht2, ht3], Finset.sum_nonneg fun i _ ↦ hd.mu_nonneg i,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd.lambda_nonneg j) (sub_nonneg.mpr (by
      exact_mod_cast fill_le_cap tie θ X cBar σ j)), Finset.sum_nonneg fun i _ ↦ ?_⟩
  rcases eq_exitOpt_or_exists_providerOpt (finalChoice tie θ X cBar σ i) with he | ⟨j₀, hj₀⟩
  · simp [he]
  · rw [hj₀, optToOption_providerOpt]
    have hle := hd.le_add (menu_eq_one_of_finalChoice tie θ X cBar σ hj₀)
    simp only [utilityAdvMat_apply] at hle; linarith

/-- **Corollary 1 (`cor:sufficient_conditions`)**: overall regret bound combining Lemma 2
(`lem_menu_loss`) and Lemma 3 (`lem_coordination_loss`). -/
theorem cor_sufficient_conditions (tie : TieRule N M) (θ : Matrix (Fin N) (Fin (M + 1)) ℝ)
    (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (D : PMF (Equiv.Perm (Fin N))) (σ : Equiv.Perm (Fin N)) (μStar : Fin N → ℝ)
    (lamStar : Fin M → ℝ) {μX : Fin N → ℝ} {lamX : Fin M → ℝ}
    (hoptX : IsCapDualOptimal (utilityAdvMat θ) cBar X μX lamX) {t : ℝ} (ht : 0 ≤ t) :
    omniscientOpt tie θ cBar k D - realizedWelfare tie θ X cBar σ ≤
      t * (totalCap cBar : ℝ) + deficit θ cBar μStar lamStar X t +
        (∑ i ∈ Finset.univ.filter (fun i ↦ finalChoice tie θ X cBar σ i = exitOpt M), μX i) +
        (∑ j : Fin M, lamX j * ((cBar j : ℝ) -
          ((Finset.univ.filter fun i ↦ finalChoice tie θ X cBar σ i = providerOpt j).card : ℝ))) +
        (∑ i : Fin N, match optToOption (finalChoice tie θ X cBar σ i) with
          | none => 0 | some j => μX i + lamX j - utilityAdv θ i j) := by
  have hdec := (welfare_loss_decomposition tie θ X cBar hk D σ).1
  have hmenu := lem_menu_loss θ cBar μStar lamStar X ht
  have hcoord := (lem_coordination_loss tie θ X cBar σ hoptX).1; linarith

/-! ## Section 3: Structural Market Conditions `(C1)`–`(C3)` and SAM Regret Bounds -/

/-- Condition `(C1)` (**Dual Stability**): $\lVert \hat{\boldsymbol{\lambda}} -
\boldsymbol{\lambda}^* \rVert_\infty \le L_\lambda \varepsilon$. -/
def HasDualStability (lamHat lamStar : Fin M → ℝ) (L_lam ε : ℝ) : Prop :=
  ∀ j : Fin M, |lamHat j - lamStar j| ≤ L_lam * ε

@[simp, grind =] theorem hasDualStability_iff {lamHat lamStar : Fin M → ℝ} {L_lam ε : ℝ} :
    HasDualStability lamHat lamStar L_lam ε ↔ ∀ j : Fin M, |lamHat j - lamStar j| ≤ L_lam * ε := by
  unfold HasDualStability; rfl

/-- Condition `(C2)` (**Balanced Demand**): every patient $i \in I^*$ has some $m_{i, j} > 0$,
and $D_j = |\{i \in I^* : j^{\mathrm{SAM}}(i) = j\}| \le \bar{c}_j$ with equality whenever
$\lambda_j^* > 0$. -/
def HasBalancedDemand (m : Matrix (Fin N) (Fin M) ℝ) (tieP : Fin N → Equiv.Perm (Fin M))
    (cBar : Fin M → ℕ) (μStar : Fin N → ℝ) (lamStar : Fin M → ℝ) : Prop :=
  (∀ i : Fin N, 0 < μStar i → ∃ j : Fin M, 0 < m i j) ∧
    ∀ j : Fin M,
      (Finset.univ.filter fun i : Fin N ↦
        0 < μStar i ∧ samDesignated m tieP i j.pos = j).card ≤ cBar j ∧
      (0 < lamStar j →
        (Finset.univ.filter fun i : Fin N ↦
          0 < μStar i ∧ samDesignated m tieP i j.pos = j).card = cBar j)

@[simp, grind =] theorem hasBalancedDemand_iff {m : Matrix (Fin N) (Fin M) ℝ}
    {tieP : Fin N → Equiv.Perm (Fin M)} {cBar : Fin M → ℕ} {μStar : Fin N → ℝ}
    {lamStar : Fin M → ℝ} :
    HasBalancedDemand m tieP cBar μStar lamStar ↔
      ((∀ i : Fin N, 0 < μStar i → ∃ j : Fin M, 0 < m i j) ∧
        ∀ j : Fin M,
          (Finset.univ.filter fun i : Fin N ↦
            0 < μStar i ∧ samDesignated m tieP i j.pos = j).card ≤ cBar j ∧
          (0 < lamStar j →
            (Finset.univ.filter fun i : Fin N ↦
              0 < μStar i ∧ samDesignated m tieP i j.pos = j).card = cBar j)) := by
  unfold HasBalancedDemand; rfl

/-- Condition `(C3)` (**Slack-Supported Alternatives**): $|\{i : X_{i, j} = 1\}| \le \bar{c}_j$. -/
def HasSlackSupportedAlternatives (X : Matrix (Fin N) (Fin M) ℝ) (cBar : Fin M → ℕ) : Prop :=
  ∀ j : Fin M, (Finset.univ.filter fun i : Fin N ↦ X i j = 1).card ≤ cBar j

@[simp, grind =] theorem hasSlackSupportedAlternatives_iff {X : Matrix (Fin N) (Fin M) ℝ}
    {cBar : Fin M → ℕ} :
    HasSlackSupportedAlternatives X cBar ↔
      ∀ j : Fin M, (Finset.univ.filter fun i : Fin N ↦ X i j = 1).card ≤ cBar j := by
  unfold HasSlackSupportedAlternatives; rfl

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [ha, hb]
  · simp only [max_eq_right ha, max_eq_left hb, zero_sub]
    constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · simp only [max_eq_left ha, max_eq_right hb, sub_zero]
    constructor <;> linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  · simp only [max_eq_left ha, max_eq_left hb]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩

theorem samMarginal_sub_posPart_abs_le {θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ}
    {θScen : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ} {lamHat lamStar : Fin M → ℝ}
    {L_lam ε : ℝ} (hS : 1 ≤ S) (hθ : θ ∈ uncertBall θHat ε)
    (hScen : ∀ s, θScen s ∈ uncertBall θHat ε)
    (hC1 : HasDualStability lamHat lamStar L_lam ε) (i : Fin N) (j : Fin M) :
    |samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat i j -
        max (utilityAdv θ i j - lamStar j) 0| ≤ (4 + L_lam) * ε := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
  rw [samMarginal_apply]
  have hrewrite : (S : ℝ)⁻¹ * (∑ s : Fin S, max (utilityAdvMat (θScen s) i j - lamHat j) 0) -
      max (utilityAdv θ i j - lamStar j) 0 =
      (S : ℝ)⁻¹ * ∑ s : Fin S,
        (max (utilityAdv (θScen s) i j - lamHat j) 0 - max (utilityAdv θ i j - lamStar j) 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hSne]; simp [utilityAdvMat_apply]
  rw [hrewrite, abs_mul, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
  have hsum : |∑ s : Fin S,
      (max (utilityAdv (θScen s) i j - lamHat j) 0 - max (utilityAdv θ i j - lamStar j) 0)| ≤
      ∑ s : Fin S, (4 + L_lam) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have h1 := utilityAdv_sub_abs_le (hScen s) hθ i j; have h2 := hC1 j
    have htri : |(utilityAdv (θScen s) i j - lamHat j) - (utilityAdv θ i j - lamStar j)| ≤
        |utilityAdv (θScen s) i j - utilityAdv θ i j| + |lamHat j - lamStar j| := by
      rw [show (utilityAdv (θScen s) i j - lamHat j) - (utilityAdv θ i j - lamStar j) =
        (utilityAdv (θScen s) i j - utilityAdv θ i j) - (lamHat j - lamStar j) by ring]
      exact abs_sub _ _
    exact (abs_max_zero_sub_le _ _).trans (by linarith)
  calc (S : ℝ)⁻¹ * |∑ s : Fin S,
        (max (utilityAdv (θScen s) i j - lamHat j) 0 - max (utilityAdv θ i j - lamStar j) 0)|
      ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, (4 + L_lam) * ε :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hSpos.le)
    _ = (4 + L_lam) * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hSne]

private lemma exists_eq_maxNetValue (w : Matrix (Fin N) (Fin M) ℝ) (lam : Fin M → ℝ)
    (i : Fin N) (hM : 0 < M) : ∃ ℓ : Fin M, w i ℓ - lam ℓ = maxNetValue w lam i hM := by
  obtain ⟨ℓ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun j ↦ w i j - lam j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact ⟨ℓ, le_antisymm (le_maxNetValue w lam i ℓ) ((maxNetValue_le_iff w lam i hM).mpr fun j ↦
    hmax j (Finset.mem_univ j))⟩

/-- **Proposition 4 (`prop:slack`)**: under `(C1)`, (i) $|m_{i, j} - r_{i, j}^+| \le
\eta\varepsilon$ and (ii) every maximizing edge with $m_{i, j} > 0$ has dual slack
$g_{i, j} \le 3\eta\varepsilon$, where $\eta = 4 + L_\lambda$. -/
theorem prop_slack {θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ}
    {θScen : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ} {cBar : Fin M → ℕ}
    {lamHat lamStar : Fin M → ℝ} {μStar : Fin N → ℝ} {L_lam ε : ℝ}
    (hS : 1 ≤ S) (hθ : θ ∈ uncertBall θHat ε) (hScen : ∀ s, θScen s ∈ uncertBall θHat ε)
    (hopt : IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu N M) μStar lamStar)
    (hC1 : HasDualStability lamHat lamStar L_lam ε) :
    let m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat
    let η := 4 + L_lam
    (∀ i j, |m i j - max (utilityAdv θ i j - lamStar j) 0| ≤ η * ε) ∧
      (∀ i j, 0 < m i j → (∀ ℓ, m i ℓ ≤ m i j) →
        μStar i - (utilityAdv θ i j - lamStar j) ≤ 3 * η * ε) := by
  dsimp only
  refine ⟨fun i j ↦ samMarginal_sub_posPart_abs_le hS hθ hScen hC1 i j, ?_⟩
  intro i j hmpos hmax
  set m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat; set η := 4 + L_lam
  have hi_part : ∀ a, |m i a - max (utilityAdv θ i a - lamStar a) 0| ≤ η * ε :=
    fun a ↦ samMarginal_sub_posPart_abs_le hS hθ hScen hC1 i a
  have hηε_nonneg : 0 ≤ η * ε := (abs_nonneg _).trans (hi_part j)
  obtain ⟨ℓ, hℓ⟩ := exists_eq_maxNetValue (utilityAdvMat θ) lamStar i j.pos
  have hμ_eq : μStar i = max (utilityAdv θ i ℓ - lamStar ℓ) 0 := by
    rw [optimal_dual_mu_eq_max_of_pos hopt j.pos i, max_comm, ← hℓ, utilityAdvMat_apply]
  have hm_j := abs_le.mp (hi_part j); have hm_ℓ := abs_le.mp (hi_part ℓ)
  have hrplus_ge : μStar i - 2 * η * ε ≤ max (utilityAdv θ i j - lamStar j) 0 := by
    have h2 : m i ℓ ≤ m i j := hmax ℓ; linarith
  have hr_ge : - (η * ε) ≤ utilityAdv θ i j - lamStar j := by
    by_contra hlt; push Not at hlt
    have hall0 : ∀ s : Fin S, max (utilityAdv (θScen s) i j - lamHat j) 0 = 0 := fun s ↦ by
      have h1 := abs_le.mp (utilityAdv_sub_abs_le (hScen s) hθ i j); have h2 := abs_le.mp (hC1 j)
      exact max_eq_right (by linarith)
    have hm0 : m i j = 0 := by
      simp only [m, samMarginal_apply, utilityAdvMat_apply]
      rw [Finset.sum_eq_zero (fun s _ ↦ hall0 s), mul_zero]
    linarith
  by_cases hbig : 2 * η * ε < μStar i
  · have hpos_max : 0 < max (utilityAdv θ i j - lamStar j) 0 := by linarith
    have hr_pos : 0 < utilityAdv θ i j - lamStar j := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hpos_max; exact lt_irrefl _ hpos_max
    rw [max_eq_left hr_pos.le] at hrplus_ge; linarith
  · push Not at hbig; linarith

/-- **Proposition 5 (`prop:sam_menu_loss`)**: under `(C1)` and `(C2)`, the SAM menu incurs menu
loss at most $3\eta\varepsilon C$. -/
theorem prop_sam_menu_loss {θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ}
    {θScen : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ} {cBar : Fin M → ℕ}
    {lamHat lamStar : Fin M → ℝ} {μStar : Fin N → ℝ} {L_lam ε : ℝ} {k : ℕ}
    (tieP : Fin N → Equiv.Perm (Fin M)) (hk : 1 ≤ k) (hS : 1 ≤ S) (hε : 0 ≤ ε) (hL : 0 ≤ L_lam)
    (hθ : θ ∈ uncertBall θHat ε) (hScen : ∀ s, θScen s ∈ uncertBall θHat ε)
    (hopt : IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu N M) μStar lamStar)
    (hC1 : HasDualStability lamHat lamStar L_lam ε)
    (hC2 : HasBalancedDemand (samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat)
      tieP cBar μStar lamStar) :
    let m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat
    let X_SAM := samMenu m k tieP
    let η := 4 + L_lam
    menuLPVal (utilityAdvMat θ) cBar (allMenu N M) - menuLPVal (utilityAdvMat θ) cBar X_SAM ≤
      3 * η * ε * (totalCap cBar : ℝ) := by
  classical
  dsimp only
  have hd := (isCapDualOptimal_iff.mp hopt).1
  set m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat
  set X_SAM := samMenu m k tieP; set η := 4 + L_lam
  have hηε : 0 ≤ η * ε := mul_nonneg (by linarith) hε
  by_cases hM : 0 < M
  · have hps := prop_slack hS hθ hScen hopt hC1; dsimp only at hps
    let yDes : Matrix (Fin N) (Fin M) ℝ :=
      Matrix.of fun i j ↦ if 0 < μStar i ∧ samDesignated m tieP i hM = j then 1 else 0
    have hyDes_one : ∀ i, 0 < μStar i → ∑ j : Fin M, yDes i j = 1 := fun i hi ↦ by
      rw [Finset.sum_eq_single (samDesignated m tieP i hM)]
      · simp [yDes, hi]
      · intro j _ hj; simp [yDes, hi, hj.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hyDes_row : ∀ i, ∑ j : Fin M, yDes i j ≤ 1 := fun i ↦ by
      by_cases hi : 0 < μStar i
      · exact (hyDes_one i hi).le
      · simp [yDes, hi]
    have hyDes_col : ∀ j, ∑ i : Fin N, yDes i j ≤ (cBar j : ℝ) := fun j ↦ by
      have hcol : ∑ i : Fin N, yDes i j = ((Finset.univ.filter fun i : Fin N ↦
          0 < μStar i ∧ samDesignated m tieP i j.pos = j).card : ℝ) := by
        simp [yDes, Matrix.of_apply, Finset.sum_boole]
      rw [hcol]; exact_mod_cast (hC2.2 j).1
    have hyDes_supp : ∀ i j,
        menuOfPairs (nearOptEdges θ μStar lamStar X_SAM (3 * η * ε)) i j ≠ 1 → yDes i j = 0 := by
      intro i j hne; by_contra hy0
      have hcond : 0 < μStar i ∧ samDesignated m tieP i hM = j := by
        simp only [yDes, Matrix.of_apply] at hy0; split_ifs at hy0 with h
        · exact h
        · contradiction
      obtain ⟨j₀, hj₀⟩ := hC2.1 i hcond.1
      have hmpos : 0 < m i j := by
        rw [← hcond.2]; exact hj₀.trans_le (samDesignated_ge m tieP i hM j₀)
      have hmax : ∀ ℓ, m i ℓ ≤ m i j := fun ℓ ↦ by
        rw [← hcond.2]; exact samDesignated_ge m tieP i hM ℓ
      have hX1 : X_SAM i j = 1 := by
        rw [← hcond.2]; exact samMenu_samDesignated tieP hk hM ⟨j₀, hj₀⟩
      have hslack : μStar i + lamStar j - utilityAdv θ i j ≤ 3 * η * ε := by
        have h := hps.2 i j hmpos hmax; linarith
      have hmem : (i, j) ∈ nearOptEdges θ μStar lamStar X_SAM (3 * η * ε) :=
        mem_nearOptEdges.mpr ⟨hX1, hslack⟩
      exact hne (by simp only [menuOfPairs_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h])
    have hyDes_feas :
        IsCapLPFeasible cBar (menuOfPairs (nearOptEdges θ μStar lamStar X_SAM (3 * η * ε))) yDes :=
      isCapLPFeasible_iff.mpr
        ⟨(fun i j ↦ by simp only [yDes, Matrix.of_apply]; split_ifs <;> norm_num),
          hyDes_supp, hyDes_row, hyDes_col⟩
    have hmenu := lem_menu_loss θ cBar μStar lamStar X_SAM (t := 3 * η * ε) (by linarith)
    have hdef_le : deficit θ cBar μStar lamStar X_SAM (3 * η * ε) ≤ 0 := by
      refine (deficit_le_of_isCapLPFeasible hyDes_feas).trans ?_
      rw [← lpDualObj_eq_menuLPVal_of_isCapDualOptimal hopt, lpDualObj_def, lpPrimalObj_def]
      simp only [Matrix.of_apply]
      have hsplit : (∑ i : Fin N, ∑ j : Fin M, (μStar i + lamStar j) * yDes i j) =
          (∑ i : Fin N, μStar i * ∑ j : Fin M, yDes i j) +
            ∑ j : Fin M, lamStar j * ∑ i : Fin N, yDes i j := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
        exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j ↦ lamStar j * yDes i j)
      rw [hsplit]
      have hmu_eq : ∑ i : Fin N, μStar i * ∑ j : Fin M, yDes i j = ∑ i : Fin N, μStar i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 < μStar i
        · rw [hyDes_one i hi, mul_one]
        · simp [le_antisymm (not_lt.mp hi) (hd.mu_nonneg i)]
      have hlam_eq : ∑ j : Fin M, lamStar j * ∑ i : Fin N, yDes i j =
          ∑ j : Fin M, (cBar j : ℝ) * lamStar j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < lamStar j
        · have hcol : ∑ i : Fin N, yDes i j = ((Finset.univ.filter fun i : Fin N ↦
              0 < μStar i ∧ samDesignated m tieP i j.pos = j).card : ℝ) := by
            simp [yDes, Matrix.of_apply, Finset.sum_boole]
          rw [hcol, (hC2.2 j).2 hj, mul_comm]
        · simp [le_antisymm (not_lt.mp hj) (hd.lambda_nonneg j)]
      rw [hmu_eq, hlam_eq, sub_self]
    linarith
  · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM; subst hM0
    obtain ⟨y1, _, h1eq⟩ :=
      exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar (allMenu N 0)
    obtain ⟨y2, _, h2eq⟩ := exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar X_SAM
    have h01 : lpPrimalObj (utilityAdvMat θ) y1 = 0 := by simp [lpPrimalObj_def]
    have h02 : lpPrimalObj (utilityAdvMat θ) y2 = 0 := by simp [lpPrimalObj_def]
    have htot : totalCap cBar = 0 := by simp [totalCap_def]
    rw [htot, Nat.cast_zero, mul_zero]; linarith

private lemma foldl_stepSeq_cap_add_countP_menu (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) (X : Matrix (Fin N) (Fin M) ℝ)
    (L : List (Fin N)) (st : SimState N M) (j : Fin M) :
    st.cap j ≤ (L.foldl (stepSeq tie θ X) st).cap j + L.countP (fun a ↦ decide (X a j = 1)) := by
  induction L generalizing st with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, List.countP_cons]; have ih' := ih (stepSeq tie θ X st a)
      have hstep : st.cap j ≤ (stepSeq tie θ X st a).cap j +
          (if decide (X a j = 1) then 1 else 0) := by
        rw [stepSeq_cap, decCap_apply]
        by_cases ho : selectOption tie θ X st.cap a = providerOpt j
        · have h := selectOption_mem_availOptions tie θ X st.cap a
          rw [ho, providerOpt_mem_availOptions] at h; simp [ho, h.1]; omega
        · simp [ho]
      omega

private lemma cap_pos_of_slackSupported_prefix (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hC3 : HasSlackSupportedAlternatives X cBar) {i : Fin N} {j₀ : Fin M} (hj₀ : X i j₀ = 1)
    {pre post : List (Fin N)} (σ : Equiv.Perm (Fin N)) (hsplit : permList σ = pre ++ i :: post) :
    0 < (runList tie θ X cBar pre).cap j₀ := by
  have hnd : (pre ++ i :: post).Nodup := hsplit ▸ nodup_permList σ
  have hpre_nd : pre.Nodup := (List.nodup_append.mp hnd).1
  have hi_not_pre : i ∉ pre := fun him ↦
    (List.nodup_append.mp hnd).2.2 i him i List.mem_cons_self rfl
  have hbound := foldl_stepSeq_cap_add_countP_menu tie θ X pre ⟨cBar, fun _ ↦ exitOpt M⟩ j₀
  rw [← runList_def] at hbound; dsimp only at hbound
  have hcount : pre.countP (fun a ↦ decide (X a j₀ = 1)) + 1 ≤
      (Finset.univ.filter fun a : Fin N ↦ X a j₀ = 1).card := by
    have hce : pre.countP (fun a ↦ decide (X a j₀ = 1)) =
        (pre.toFinset.filter fun a : Fin N ↦ X a j₀ = 1).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hpre_nd.filter _)]
      congr 1; ext a; simp
    rw [hce, ← Finset.card_insert_of_notMem (a := i)
      (s := pre.toFinset.filter fun a : Fin N ↦ X a j₀ = 1) (by simp [hi_not_pre])]
    refine Finset.card_le_card fun a ha ↦ ?_
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hcard_le : (Finset.univ.filter fun a : Fin N ↦ X a j₀ = 1).card ≤ cBar j₀ := hC3 j₀
  omega

/-- Under Slack-Supported Alternatives `(C3)`, sequential choice incurs zero coordination loss. -/
theorem relRealizedWelfare_eq_menuLPVal_of_slack (tie : TieRule N M)
    (θ : Matrix (Fin N) (Fin (M + 1)) ℝ) {cBar : Fin M → ℕ} {X : Matrix (Fin N) (Fin M) ℝ}
    (hC3 : HasSlackSupportedAlternatives X cBar) (σ : Equiv.Perm (Fin N)) :
    relRealizedWelfare tie θ X cBar σ = menuLPVal (utilityAdvMat θ) cBar X := by
  refine le_antisymm (relRealizedWelfare_le_menuLPVal tie θ X cBar σ) ?_
  obtain ⟨yStar, hyStar, hyStarEq⟩ :=
    exists_integralCapMatching_eq_menuLPVal (utilityAdvMat θ) cBar X
  rw [← hyStarEq, lpPrimalObj_def, relRealizedWelfare_def, realizedWelfare_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hexit : 0 ≤ θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) :=
    sub_nonneg.mpr (exit_utility_le_finalChoice tie θ X cBar σ i)
  rcases List.append_of_mem (mem_permList σ i) with ⟨pre, post, hsplit⟩
  have hfc := finalChoice_eq_selectOption_of_split tie θ X cBar σ hsplit
  have hedge : ∀ j : Fin M, X i j = 1 →
      utilityAdv θ i j ≤ θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) := fun j hXij ↦ by
    have hpos := cap_pos_of_slackSupported_prefix tie θ hC3 hXij σ hsplit
    have hle := le_utility_selectOption tie θ X (runList tie θ X cBar pre).cap i
      ((providerOpt_mem_availOptions X _ i j).mpr ⟨hXij, hpos⟩)
    rw [← hfc] at hle; rw [utilityAdv_def]; linarith
  calc ∑ j : Fin M, utilityAdvMat θ i j * yStar i j
      ≤ ∑ j : Fin M, (θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M)) * yStar i j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hXij : X i j = 1
        · simpa [utilityAdvMat_apply] using
            mul_le_mul_of_nonneg_right (hedge j hXij) (hyStar.isCapLPFeasible.nonneg i j)
        · simp [hyStar.isCapLPFeasible.eq_zero_of_ne_one hXij]
    _ = (θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M)) * ∑ j : Fin M, yStar i j := by
        rw [Finset.mul_sum]
    _ ≤ (θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M)) * 1 :=
        mul_le_mul_of_nonneg_left (hyStar.isCapLPFeasible.row_sum_le i) hexit
    _ = θ i (finalChoice tie θ X cBar σ i) - θ i (exitOpt M) := mul_one _

/-- **Proposition 6 (`prop:sam_coordination`)**: under `(C1)`, `(C2)`, and `(C3)`, SAM achieves
overall regret at most $3\eta\varepsilon C$ for every response order $\boldsymbol{\sigma}$. -/
theorem prop_sam_coordination (tie : TieRule N M) {θ θHat : Matrix (Fin N) (Fin (M + 1)) ℝ}
    {θScen : Fin S → Matrix (Fin N) (Fin (M + 1)) ℝ} {cBar : Fin M → ℕ}
    {lamHat lamStar : Fin M → ℝ} {μStar : Fin N → ℝ} {L_lam ε : ℝ} {k : ℕ}
    (tieP : Fin N → Equiv.Perm (Fin M)) (D : PMF (Equiv.Perm (Fin N))) (hk : 1 ≤ k)
    (hS : 1 ≤ S) (hε : 0 ≤ ε) (hL : 0 ≤ L_lam) (hθ : θ ∈ uncertBall θHat ε)
    (hScen : ∀ s, θScen s ∈ uncertBall θHat ε)
    (hopt : IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu N M) μStar lamStar)
    (hC1 : HasDualStability lamHat lamStar L_lam ε)
    (hC2 : HasBalancedDemand (samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat)
      tieP cBar μStar lamStar)
    (hC3 : HasSlackSupportedAlternatives
      (samMenu (samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat) k tieP) cBar)
    (σ : Equiv.Perm (Fin N)) :
    let m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat
    let X_SAM := samMenu m k tieP
    let η := 4 + L_lam
    omniscientOpt tie θ cBar k D - realizedWelfare tie θ X_SAM cBar σ ≤
      3 * η * ε * (totalCap cBar : ℝ) := by
  dsimp only
  set m := samMarginal (fun s ↦ utilityAdvMat (θScen s)) lamHat
  set X_SAM := samMenu m k tieP
  have hdec := (welfare_loss_decomposition tie θ X_SAM cBar hk D σ).1
  have hmenu := prop_sam_menu_loss tieP hk hS hε hL hθ hScen hopt hC1 hC2
  have hcoord := relRealizedWelfare_eq_menuLPVal_of_slack tie θ hC3 σ
  dsimp only at hmenu; linarith

/-! ## Section 4: Non-Vacuity Joint-Hypothesis Witness (`(C1) ∧ (C2) ∧ (C3)`) -/

private def witnessThetaHat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 3 / 4 | 0, 1 => 1 / 8 | 1, 0 => 1 / 8 | 1, 1 => 3 / 4 | _, _ => 0

private def witnessThetaScen : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ := fun s ↦
  if s = 0 then
    Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 13 / 16 | 0, 1 => 1 / 8 | 1, 0 => 1 / 8 | 1, 1 => 3 / 4 | _, _ => 0
  else witnessThetaHat

private def witnessLamScen : Fin 2 → Fin 2 → ℝ := fun s j ↦
  if s = 0 then (if j = 0 then 5 / 16 else 1 / 4) else 1 / 4

/-- Non-vacuity joint-hypothesis witness: `(C1)`, `(C2)`, and `(C3)` hold simultaneously on a
nontrivial unit-capacity instance ($N = 2, M = 2, k = 2, S = 2, \varepsilon = 1/16 > 0$). -/
theorem sam_conditions_nonvacuous :
    ∃ (θ θHat : Matrix (Fin 2) (Fin 3) ℝ) (θScen : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ)
      (cBar : Fin 2 → ℕ) (lamScen : Fin 2 → Fin 2 → ℝ) (μStar lamStar : Fin 2 → ℝ) (L_lam ε : ℝ)
      (tieP : Fin 2 → Equiv.Perm (Fin 2)),
      0 < ε ∧ 0 ≤ L_lam ∧ θ ∈ uncertBall θHat ε ∧ (∀ s, θScen s ∈ uncertBall θHat ε) ∧
        (∀ i, 0 < μStar i) ∧ (∀ j, 0 < lamStar j) ∧
        IsCapDualOptimal (utilityAdvMat θ) cBar (allMenu 2 2) μStar lamStar ∧
        HasDualStability (samShadowPrices lamScen) lamStar L_lam ε ∧
        HasBalancedDemand (samMarginal (fun s ↦ utilityAdvMat (θScen s)) (samShadowPrices lamScen))
          tieP cBar μStar lamStar ∧
        HasSlackSupportedAlternatives
          (samMenu (samMarginal (fun s ↦ utilityAdvMat (θScen s)) (samShadowPrices lamScen)) 2
            tieP) cBar := by
  let cBar : Fin 2 → ℕ := fun _ ↦ 1; let μStar : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let lamStar : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let tieP : Fin 2 → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
  let lamHat := samShadowPrices witnessLamScen
  let m := samMarginal (fun s ↦ utilityAdvMat (witnessThetaScen s)) lamHat
  have hlam : ∀ j : Fin 2, lamHat j = if j = 0 then 9 / 32 else 1 / 4 := fun j ↦ by
    fin_cases j <;> dsimp [lamHat] <;> rw [samShadowPrices_apply, Fin.sum_univ_two] <;>
      dsimp [witnessLamScen] <;> norm_num
  have hm_eq : ∀ i j : Fin 2, m i j = if i = j then 1 / 2 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [m] <;>
      rw [samMarginal_apply, Fin.sum_univ_two, hlam] <;>
      simp only [utilityAdvMat_apply, utilityAdv_def, providerOpt_def, exitOpt_def] <;>
      dsimp [witnessThetaScen, witnessThetaHat] <;> norm_num
  refine ⟨witnessThetaHat, witnessThetaHat, witnessThetaScen, cBar, witnessLamScen, μStar, lamStar,
    1, 1 / 16, tieP, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_uncertBall_iff, isUtilityMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
      dsimp [witnessThetaHat] <;> norm_num
  · intro s; rw [mem_uncertBall_iff, isUtilityMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
      dsimp [witnessThetaScen, witnessThetaHat] <;> norm_num
  · intro _; dsimp [μStar]; norm_num
  · intro _; dsimp [lamStar]; norm_num
  · let y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    have hy : IsCapLPFeasible cBar (allMenu 2 2) y := by
      rw [isCapLPFeasible_iff]
      refine ⟨fun i j ↦ ?_, fun i j h ↦ absurd (allMenu_apply 2 2 i j) h, fun i ↦ ?_,
        fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> dsimp [y] <;> norm_num
      · fin_cases i <;> rw [Fin.sum_univ_two] <;> dsimp [y] <;> norm_num
      · fin_cases j <;> rw [Fin.sum_univ_two] <;> dsimp [y, cBar] <;> norm_num
    have hd : IsCapDualFeasible (utilityAdvMat witnessThetaHat) (allMenu 2 2) μStar lamStar := by
      rw [isCapDualFeasible_iff]
      refine ⟨fun _ ↦ by dsimp [μStar]; norm_num, fun _ ↦ by dsimp [lamStar]; norm_num,
        fun i j _ ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp only [utilityAdvMat_apply, utilityAdv_def, providerOpt_def, exitOpt_def] <;>
        dsimp [witnessThetaHat, μStar, lamStar] <;> norm_num
    have heq : lpPrimalObj (utilityAdvMat witnessThetaHat) y = lpDualObj cBar μStar lamStar := by
      rw [lpPrimalObj_def, lpDualObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [Fin.sum_univ_two]
      simp only [utilityAdvMat_apply, utilityAdv_def, providerOpt_def, exitOpt_def]
      dsimp [y, μStar, lamStar, cBar, witnessThetaHat]; norm_num
    exact isCapDualOptimal_of_eq_primal hy hd heq
  · rw [hasDualStability_iff]; intro j
    change |lamHat j - lamStar j| ≤ 1 * (1 / 16)
    rw [hlam]; fin_cases j <;> dsimp [lamStar] <;> norm_num
  · have hdes : ∀ (i : Fin 2) (hM : 0 < 2), samDesignated m tieP i hM = i := fun i hM ↦
      samDesignated_eq_of_strict_max m tieP i fun ℓ hℓ ↦ by
        rw [hm_eq i ℓ, hm_eq i i]; simp [hℓ.symm]
    rw [hasBalancedDemand_iff]
    refine ⟨fun i _ ↦ ⟨i, by change 0 < m i i; rw [hm_eq]; norm_num⟩, fun j ↦ ?_⟩
    have hf : (Finset.univ.filter fun i : Fin 2 ↦
        0 < μStar i ∧ samDesignated m tieP i j.pos = j) = {j} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [hdes i j.pos]; fin_cases i <;> fin_cases j <;> simp [μStar]
    rw [hf, Finset.card_singleton]; fin_cases j <;> dsimp [cBar] <;> norm_num
  · rw [hasSlackSupportedAlternatives_iff]; intro j
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦ samMenu m 2 tieP i j = 1) ⊆ {j} := by
      intro i hi; have hpos := samMenu_eq_one_pos (Finset.mem_filter.mp hi).2
      rw [hm_eq] at hpos; by_contra hne
      rw [Finset.mem_singleton] at hne; simp [hne] at hpos
    calc (Finset.univ.filter fun i : Fin 2 ↦ samMenu m 2 tieP i j = 1).card
        ≤ ({j} : Finset (Fin 2)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton j
      _ ≤ cBar j := by fin_cases j <;> dsimp [cBar] <;> norm_num

end
end Papers.arxiv_2502_10353
