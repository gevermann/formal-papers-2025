module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Commarginality
public import Papers.arxiv_2511_18064.MeanEnvelope
public import Papers.arxiv_2511_18064.UppermostMean

/-!
# Upper and Lower Densities on Discrete Commutative Groups

This module formalizes Section 9 ("Upper and lower densities") of Sz. Gy. Révész and I. Z. Ruzsa,
*Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 913–1078):

* `Papers.arxiv_2511_18064.inducedUpperDensity`,
  `Papers.arxiv_2511_18064.inducedLowerDensity`,
  `Papers.arxiv_2511_18064.IsUpperDensity`,
  `Papers.arxiv_2511_18064.IsLowerDensity`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_eq_one_sub_compl`:
  **Definition 9.1** and the conjugate density identity `dbar(A) = 1 - dunder(G \ A)`.
* `Papers.arxiv_2511_18064.IsPerturbation`,
  `Papers.arxiv_2511_18064.IsPerturbation.isCommarginal_indicator`:
  **Definition 9.2** (perturbation equivalence `A ≃ A'` of subsets of `G`).
* `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_empty`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_univ`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_mono`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_iUnion_disjoint_translates`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedLowerDensity_iUnion_disjoint_translates`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_union_le`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedLowerDensity_union_ge`,
  `Papers.arxiv_2511_18064.IsUpperMean.inducedUpperDensity_eq_of_isPerturbation`:
  **Statement 9.3** (properties (a)–(e) of upper and lower densities).
* `Papers.arxiv_2511_18064.isCommarginal_indicator_singleton_zero_empty_int`,
  `Papers.arxiv_2511_18064.not_isPerturbation_singleton_zero_empty_int`:
  **Problem 9.5** (`1_{0} ~ 1_∅` in `ℤ`, whereas `{0}` and `∅` are not perturbations of each other).
* `Papers.arxiv_2511_18064.IsUpperMean.apply_eq_sInf_inducedUpperDensity_of_mem_Icc`,
  `Papers.arxiv_2511_18064.IsUpperMean.apply_eq_sInf_inducedUpperDensity_of_nonneg`,
  `Papers.arxiv_2511_18064.IsUpperMean.apply_eq_sInf_inducedUpperDensity`:
  **Theorem 9.7** (`\label{meanfromdesity}`, reconstruction of an upper mean from its upper
  density via tiling and commarginality).
* `Papers.arxiv_2511_18064.IsUpperMean.eq_of_inducedUpperDensity_eq`:
  **Corollary 9.10** (an upper density uniquely determines the corresponding upper mean).
* `Papers.arxiv_2511_18064.upperDensityEnvelope`,
  `Papers.arxiv_2511_18064.lowerDensityEnvelope`,
  `Papers.arxiv_2511_18064.IsRegularUpperMean`,
  `Papers.arxiv_2511_18064.isRegularUpperMean_uppermostMean`,
  `Papers.arxiv_2511_18064.IsStronglyRegularUpperMean`:
  **Definitions 9.11, 9.13, and 9.15** (upper and lower density envelopes, regular and strongly
  regular upper means/densities, and regularity of the uppermost mean/density in **Example 9.14**).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Definition 9.1: Upper and lower densities -/

/-- **Definition 9.1** (`banach-ruzsa-v4.tex` lines 916–922):
The upper density `dbar(A) = Mbar(1_A)` induced on subsets `A ⊆ G` by a functional
`Mbar : ℓ^∞(G, ℝ) → ℝ`. -/
def inducedUpperDensity (Mbar : ℓ^∞(G, ℝ) → ℝ) (A : Set G) : ℝ :=
  Mbar (indicator A)

omit [AddCommGroup G] in
theorem inducedUpperDensity_def (Mbar : ℓ^∞(G, ℝ) → ℝ) (A : Set G) :
    inducedUpperDensity Mbar A = Mbar (indicator A) := by rfl

omit [AddCommGroup G] in
@[simp]
theorem inducedUpperDensity_apply (Mbar : ℓ^∞(G, ℝ) → ℝ) (A : Set G) :
    inducedUpperDensity Mbar A = Mbar (indicator A) := by rfl

/-- **Definition 9.1** (`banach-ruzsa-v4.tex` lines 916–922):
The lower density `dunder(A) = Munder(1_A)` induced on subsets `A ⊆ G` by a functional
`Munder : ℓ^∞(G, ℝ) → ℝ`. -/
def inducedLowerDensity (Munder : ℓ^∞(G, ℝ) → ℝ) (A : Set G) : ℝ :=
  Munder (indicator A)

omit [AddCommGroup G] in
theorem inducedLowerDensity_def (Munder : ℓ^∞(G, ℝ) → ℝ) (A : Set G) :
    inducedLowerDensity Munder A = Munder (indicator A) := by rfl

omit [AddCommGroup G] in
@[simp]
theorem inducedLowerDensity_apply (Munder : ℓ^∞(G, ℝ) → ℝ) (A : Set G) :
    inducedLowerDensity Munder A = Munder (indicator A) := by rfl

/-- **Definition 9.1** (`banach-ruzsa-v4.tex` lines 916–922):
A set function `dbar : Set G → ℝ` is an *upper density* if there exists an upper mean `Mbar` such
that `dbar(A) = Mbar(1_A)` for all `A ⊆ G`. -/
def IsUpperDensity (dbar : Set G → ℝ) : Prop :=
  ∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧ dbar = inducedUpperDensity Mbar

theorem isUpperDensity_def (dbar : Set G → ℝ) :
    IsUpperDensity dbar =
      (∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧ dbar = inducedUpperDensity Mbar) := by rfl

@[simp]
theorem isUpperDensity_iff {dbar : Set G → ℝ} :
    IsUpperDensity dbar ↔
      ∃ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar ∧ dbar = inducedUpperDensity Mbar := Iff.rfl

/-- **Definition 9.1** (`banach-ruzsa-v4.tex` lines 916–922):
A set function `dunder : Set G → ℝ` is a *lower density* if there exists a lower mean `Munder` such
that `dunder(A) = Munder(1_A)` for all `A ⊆ G`. -/
def IsLowerDensity (dunder : Set G → ℝ) : Prop :=
  ∃ Munder : ℓ^∞(G, ℝ) → ℝ, IsLowerMean Munder ∧ dunder = inducedLowerDensity Munder

theorem isLowerDensity_def (dunder : Set G → ℝ) :
    IsLowerDensity dunder =
      (∃ Munder : ℓ^∞(G, ℝ) → ℝ, IsLowerMean Munder ∧ dunder = inducedLowerDensity Munder) := by rfl

@[simp]
theorem isLowerDensity_iff {dunder : Set G → ℝ} :
    IsLowerDensity dunder ↔
      ∃ Munder : ℓ^∞(G, ℝ) → ℝ, IsLowerMean Munder ∧ dunder = inducedLowerDensity Munder :=
  Iff.rfl

theorem IsUpperMean.isUpperDensity_inducedUpperDensity {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (hM : IsUpperMean Mbar) : IsUpperDensity (inducedUpperDensity Mbar) := ⟨Mbar, hM, rfl⟩

theorem IsLowerMean.isLowerDensity_inducedLowerDensity {Munder : ℓ^∞(G, ℝ) → ℝ}
    (hM : IsLowerMean Munder) : IsLowerDensity (inducedLowerDensity Munder) := ⟨Munder, hM, rfl⟩

/-- Conjugate relation between upper and lower densities (`banach-ruzsa-v4.tex` lines 924–925):
`dbar(A) = 1 - dunder(G \ A)`. -/
theorem IsUpperMean.inducedUpperDensity_eq_one_sub_compl {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (hM : IsUpperMean Mbar) (A : Set G) :
    inducedUpperDensity Mbar A = 1 - inducedLowerDensity (conjugateMean Mbar) Aᶜ := by
  rw [inducedUpperDensity_apply, inducedLowerDensity_apply, conjugateMean_apply, indicator_compl]
  have heq : -(const G 1 - indicator A) = indicator A + const G (-1) := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [heq, hM.add_const]; ring

theorem IsUpperMean.inducedLowerDensity_eq_one_sub_compl {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (hM : IsUpperMean Mbar) (A : Set G) :
    inducedLowerDensity (conjugateMean Mbar) A = 1 - inducedUpperDensity Mbar Aᶜ := by
  have h := hM.inducedUpperDensity_eq_one_sub_compl Aᶜ
  rw [compl_compl] at h; linarith

theorem IsUpperMean.inducedLowerDensity_le_inducedUpperDensity {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (hM : IsUpperMean Mbar) (A : Set G) :
    inducedLowerDensity (conjugateMean Mbar) A ≤ inducedUpperDensity Mbar A :=
  hM.conjugateMean_le (indicator A)

/-! ### Definition 9.2 and Statement 9.3: Perturbations and properties of densities -/

/-- **Definition 9.2** (`banach-ruzsa-v4.tex` lines 940–942):
Two sets `A, A' ⊆ G` are *perturbations* of each other (`A ≃ A'`) if there exist a finite set
`B : Finset G` and a bijection `φ : A ≃ A'` such that `(φ x : G) - (x : G) ∈ B` for all
`x ∈ A`. -/
def IsPerturbation (A A' : Set G) : Prop :=
  ∃ (B : Finset G) (φ : A ≃ A'), ∀ x : A, (φ x : G) - (x : G) ∈ B

theorem isPerturbation_def (A A' : Set G) :
    IsPerturbation A A' =
      (∃ (B : Finset G) (φ : A ≃ A'), ∀ x : A, (φ x : G) - (x : G) ∈ B) := by rfl

@[simp]
theorem isPerturbation_iff {A A' : Set G} :
    IsPerturbation A A' ↔
      ∃ (B : Finset G) (φ : A ≃ A'), ∀ x : A, (φ x : G) - (x : G) ∈ B := Iff.rfl

theorem IsPerturbation.refl (A : Set G) : IsPerturbation A A :=
  ⟨{0}, Equiv.refl A, fun _ ↦ by simp⟩

theorem IsPerturbation.symm {A A' : Set G} (h : IsPerturbation A A') :
    IsPerturbation A' A := by
  classical
  obtain ⟨B, φ, hφ⟩ := h
  refine ⟨-B, φ.symm, fun y ↦ ?_⟩
  rw [Finset.mem_neg]
  have hy := hφ (φ.symm y)
  rw [φ.apply_symm_apply] at hy
  exact ⟨(y : G) - (φ.symm y : G), hy, by abel⟩

theorem IsPerturbation.trans {A A' A'' : Set G}
    (h₁ : IsPerturbation A A') (h₂ : IsPerturbation A' A'') :
    IsPerturbation A A'' := by
  classical
  obtain ⟨B₁, φ₁, hφ₁⟩ := h₁
  obtain ⟨B₂, φ₂, hφ₂⟩ := h₂
  refine ⟨B₂ + B₁, φ₁.trans φ₂, fun x ↦ ?_⟩
  change (φ₂ (φ₁ x) : G) - (x : G) ∈ B₂ + B₁
  have heq : (φ₂ (φ₁ x) : G) - (x : G) =
      ((φ₂ (φ₁ x) : G) - (φ₁ x : G)) + ((φ₁ x : G) - (x : G)) := by abel
  rw [heq]
  exact Finset.add_mem_add (hφ₂ (φ₁ x)) (hφ₁ x)

/-- Proof step in **Statement 9.3(e)** (`banach-ruzsa-v4.tex` lines 964–965):
If `A ≃ A'` (`IsPerturbation A A'`), then `1_A ~ 1_{A'}` (`IsCommarginal (indicator A)
(indicator A')`). -/
theorem IsPerturbation.isCommarginal_indicator {A A' : Set G} (h : IsPerturbation A A') :
    IsCommarginal (indicator A) (indicator A') := by
  classical
  obtain ⟨B, φ, hφ⟩ := h
  let F : G × G → ℝ := fun p ↦
    if hx : p.1 ∈ A then if p.2 = (φ ⟨p.1, hx⟩ : G) then 1 else 0 else 0
  rw [isCommarginal_iff]
  refine ⟨F, -B, ⟨1, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; dsimp [F]; split_ifs <;> norm_num
  · intro x y hne
    dsimp [F] at hne
    split_ifs at hne with hx hy
    · rw [hy, Finset.mem_neg]
      exact ⟨(φ ⟨x, hx⟩ : G) - x, hφ ⟨x, hx⟩, by abel⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro x
    by_cases hx : x ∈ A
    · have hF : ∀ y : G, F (x, y) = if y = (φ ⟨x, hx⟩ : G) then 1 else 0 :=
        fun y ↦ by simp [F, hx]
      simp_rw [hF, tsum_ite_eq, indicator_apply_of_mem hx]
    · have hF : ∀ y : G, F (x, y) = 0 := fun y ↦ by simp [F, hx]
      simp_rw [hF, tsum_zero, indicator_apply_of_notMem hx]
  · intro y
    by_cases hy : y ∈ A'
    · let a : A := φ.symm ⟨y, hy⟩
      have hF : ∀ x : G, F (x, y) = if x = (a : G) then 1 else 0 := fun x ↦ by
        by_cases hx : x ∈ A
        · dsimp [F]; rw [dite_eq_left hx]
          refine if_congr ⟨fun hxy ↦ ?_, fun hxa ↦ ?_⟩ rfl rfl
          · have h2 : (⟨y, hy⟩ : A') = φ ⟨x, hx⟩ := Subtype.ext hxy
            have h3 : a = ⟨x, hx⟩ := by dsimp [a]; rw [h2, φ.symm_apply_apply]
            exact (congr_arg Subtype.val h3).symm
          · have h2 : (⟨x, hx⟩ : A) = a := Subtype.ext hxa
            rw [h2]; change y = (φ (φ.symm ⟨y, hy⟩) : G); rw [φ.apply_symm_apply]
        · have hxa : x ≠ (a : G) := fun h ↦ hx (h ▸ a.2)
          simp [F, hx, hxa]
      simp_rw [hF, tsum_ite_eq, indicator_apply_of_mem hy]
    · have hF : ∀ x : G, F (x, y) = 0 := fun x ↦ by
        dsimp [F]
        split_ifs with hx hxy
        · exfalso; rw [hxy] at hy; exact hy (φ ⟨x, hx⟩).2
        · rfl
        · rfl
      simp_rw [hF, tsum_zero, indicator_apply_of_notMem hy]

private theorem indicator_image_add_right (A : Set G) (t : G) :
    indicator (A.image (· + t)) = translate (-t) (indicator A) := by
  ext x
  have hmem : x ∈ A.image (· + t) ↔ x + -t ∈ A := by
    simp only [mem_image]
    exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun hx ↦ ⟨x + -t, hx, by abel⟩⟩
  by_cases hx : x + -t ∈ A
  · rw [indicator_apply_of_mem (hmem.mpr hx), translate_apply, indicator_apply_of_mem hx]
  · rw [indicator_apply_of_notMem (mt hmem.mp hx), translate_apply, indicator_apply_of_notMem hx]

omit [AddCommGroup G] in
private theorem indicator_iUnion_of_pairwise_disjoint {n : ℕ} (S : Fin n → Set G)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    indicator (⋃ i : Fin n, S i) = ∑ i : Fin n, indicator (S i) := by
  ext x
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hx : x ∈ ⋃ i : Fin n, S i
  · rw [indicator_apply_of_mem hx]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    rw [Finset.sum_eq_single i₀]
    · exact (indicator_apply_of_mem hi₀).symm
    · intro j _ hji
      exact indicator_apply_of_notMem (Disjoint.notMem_of_mem_left (hdisj (Ne.symm hji)) hi₀)
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  · rw [indicator_apply_of_notMem hx, eq_comm]
    exact Finset.sum_eq_zero fun i _ ↦
      indicator_apply_of_notMem fun hi ↦ hx (mem_iUnion.mpr ⟨i, hi⟩)

/-- **Statement 9.3(a)** (`banach-ruzsa-v4.tex` line 947): `dbar(∅) = 0`. -/
theorem IsUpperMean.inducedUpperDensity_empty {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    inducedUpperDensity Mbar ∅ = 0 := by
  rw [inducedUpperDensity_apply, indicator_empty, hM.map_zero]

/-- **Statement 9.3(a)** (`banach-ruzsa-v4.tex` line 947): `dbar(G) = 1`. -/
theorem IsUpperMean.inducedUpperDensity_univ {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    inducedUpperDensity Mbar univ = 1 := by
  rw [inducedUpperDensity_apply, indicator_univ, hM.norming 1]

theorem IsLowerMean.inducedLowerDensity_empty {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    inducedLowerDensity Munder ∅ = 0 := by
  simpa [inducedLowerDensity_apply] using hM.norming 0

theorem IsLowerMean.inducedLowerDensity_univ {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    inducedLowerDensity Munder univ = 1 := by
  rw [inducedLowerDensity_apply, indicator_univ, hM.norming 1]

/-- **Statement 9.3(b)** (`banach-ruzsa-v4.tex` line 949):
Monotonicity of upper density: if `A ⊆ B`, then `dbar(A) ≤ dbar(B)`. -/
theorem IsUpperMean.inducedUpperDensity_mono {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    {A B : Set G} (hAB : A ⊆ B) :
    inducedUpperDensity Mbar A ≤ inducedUpperDensity Mbar B :=
  hM.mono (indicator_mono hAB)

theorem IsLowerMean.inducedLowerDensity_mono {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder)
    {A B : Set G} (hAB : A ⊆ B) :
    inducedLowerDensity Munder A ≤ inducedLowerDensity Munder B :=
  hM.mono (indicator_mono hAB)

/-- **Statement 9.3(c)** (`banach-ruzsa-v4.tex` lines 951–952):
Restricted additivity of upper density: if the translates `A + t_i` (`i ∈ Fin n`) are pairwise
disjoint, then `dbar(⋃_{i=1}^n (A + t_i)) = n * dbar(A)`. -/
theorem IsUpperMean.inducedUpperDensity_iUnion_disjoint_translates
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {n : ℕ} (A : Set G) (t : Fin n → G)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.image (· + t i)) (A.image (· + t j))) :
    inducedUpperDensity Mbar (⋃ i : Fin n, A.image (· + t i)) =
      (n : ℝ) * inducedUpperDensity Mbar A := by
  rw [inducedUpperDensity_apply, inducedUpperDensity_apply,
    indicator_iUnion_of_pairwise_disjoint _ hdisj]
  have heq : (∑ i : Fin n, indicator (A.image (· + t i))) =
      ∑ i : Fin n, (1 : ℝ) • translate (-t i) (indicator A) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [one_smul, indicator_image_add_right]
  have hsum : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  rw [heq, hM.general_restricted_additivity_finset Finset.univ (fun _ ↦ (1 : ℝ))
    (fun i ↦ -t i) (indicator A) (by rw [hsum]; positivity), hsum]

/-- **Statement 9.3(c)** for lower means (`banach-ruzsa-v4.tex` lines 951–952):
Restricted additivity of lower density: if the translates `A + t_i` (`i ∈ Fin n`) are pairwise
disjoint, then `dunder(⋃_{i=1}^n (A + t_i)) = n * dunder(A)`. -/
theorem IsLowerMean.inducedLowerDensity_iUnion_disjoint_translates
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) {n : ℕ} (A : Set G) (t : Fin n → G)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.image (· + t i)) (A.image (· + t j))) :
    inducedLowerDensity Munder (⋃ i : Fin n, A.image (· + t i)) =
      (n : ℝ) * inducedLowerDensity Munder A := by
  rw [inducedLowerDensity_apply, inducedLowerDensity_apply,
    indicator_iUnion_of_pairwise_disjoint _ hdisj]
  have heq : -(∑ i : Fin n, indicator (A.image (· + t i))) =
      ∑ i : Fin n, (1 : ℝ) • translate (-t i) (-indicator A) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_smul, indicator_image_add_right, translate_neg]
  have hsum : (∑ _i : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
  have hconj := hM.isUpperMean_conjugate.general_restricted_additivity_finset
    Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ -t i) (-indicator A) (by rw [hsum]; positivity)
  rw [← heq, hsum] at hconj
  simp only [conjugateMean_apply, neg_neg] at hconj
  linarith

/-- **Statement 9.3(c)** for the conjugate lower density (`banach-ruzsa-v4.tex` lines 951–952). -/
theorem IsUpperMean.inducedLowerDensity_iUnion_disjoint_translates
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {n : ℕ} (A : Set G) (t : Fin n → G)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.image (· + t i)) (A.image (· + t j))) :
    inducedLowerDensity (conjugateMean Mbar) (⋃ i : Fin n, A.image (· + t i)) =
      (n : ℝ) * inducedLowerDensity (conjugateMean Mbar) A :=
  hM.isLowerMean_conjugate.inducedLowerDensity_iUnion_disjoint_translates A t hdisj

/-- **Statement 9.3(d)** (`banach-ruzsa-v4.tex` line 954):
Subadditivity of upper density: `dbar(A ∪ B) ≤ dbar(A) + dbar(B)`. -/
theorem IsUpperMean.inducedUpperDensity_union_le
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) (A B : Set G) :
    inducedUpperDensity Mbar (A ∪ B) ≤
      inducedUpperDensity Mbar A + inducedUpperDensity Mbar B := by
  rw [inducedUpperDensity_apply, inducedUpperDensity_apply, inducedUpperDensity_apply]
  exact (hM.mono (indicator_union_le A B)).trans (hM.subadd (indicator A) (indicator B))

/-- **Statement 9.3(d)** (`banach-ruzsa-v4.tex` lines 954–955):
Superadditivity of lower density on disjoint sets: if `Disjoint A B`, then
`dunder(A) + dunder(B) ≤ dunder(A ∪ B)`. -/
theorem IsLowerMean.inducedLowerDensity_union_ge
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) {A B : Set G} (hdisj : Disjoint A B) :
    inducedLowerDensity Munder A + inducedLowerDensity Munder B ≤
      inducedLowerDensity Munder (A ∪ B) := by
  rw [inducedLowerDensity_apply, inducedLowerDensity_apply, inducedLowerDensity_apply,
    indicator_union_of_disjoint hdisj]
  exact hM.superadd (indicator A) (indicator B)

/-- **Statement 9.3(d)** for the conjugate lower density (`banach-ruzsa-v4.tex` lines 954–955). -/
theorem IsUpperMean.inducedLowerDensity_union_ge
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {A B : Set G} (hdisj : Disjoint A B) :
    inducedLowerDensity (conjugateMean Mbar) A + inducedLowerDensity (conjugateMean Mbar) B ≤
      inducedLowerDensity (conjugateMean Mbar) (A ∪ B) :=
  hM.isLowerMean_conjugate.inducedLowerDensity_union_ge hdisj

/-- **Statement 9.3(e)** (`banach-ruzsa-v4.tex` line 957):
Perturbation invariance of upper density: if `A ≃ A'`, then `dbar(A) = dbar(A')`. -/
theorem IsUpperMean.inducedUpperDensity_eq_of_isPerturbation
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {A A' : Set G} (h : IsPerturbation A A') :
    inducedUpperDensity Mbar A = inducedUpperDensity Mbar A' :=
  h.isCommarginal_indicator.upperMean_eq hM

theorem IsLowerMean.inducedLowerDensity_eq_of_isPerturbation
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) {A A' : Set G} (h : IsPerturbation A A') :
    inducedLowerDensity Munder A = inducedLowerDensity Munder A' :=
  h.isCommarginal_indicator.lowerMean_eq hM

/-! ### Problem 9.5: Commarginal sets need not be perturbations of each other -/

/-- **Problem 9.5** (`banach-ruzsa-v4.tex` lines 968–977):
In `G = ℤ`, the indicator functions `1_{0}` and `1_∅ = 0` are commarginal, witnessed by the kernel
`F(x, y) = 1` if `x = y ≥ 0`, `-1` if `x = y + 1 ≥ 1`, and `0` otherwise. -/
theorem isCommarginal_indicator_singleton_zero_empty_int :
    IsCommarginal (indicator ({0} : Set ℤ)) (indicator (∅ : Set ℤ)) := by
  rw [isCommarginal_iff_finset]
  let F : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = p.2 ∧ 0 ≤ p.1 then 1
    else if p.1 = p.2 + 1 ∧ 1 ≤ p.1 then -1
    else 0
  refine ⟨F, {0, 1}, ⟨1, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; dsimp [F]; split_ifs <;> norm_num
  · intro x y hne
    dsimp [F] at hne
    split_ifs at hne with h1 h2
    · rw [h1.1, sub_self]; simp
    · have hxy : x - y = 1 := by omega
      rw [hxy]; simp
    · exact (hne rfl).elim
  · intro x
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · have h0 : F (x, x - 0) = 0 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h1 : F (x, x - 1) = 0 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h0, h1, indicator_apply_of_notMem (by simp [ne_of_lt hxneg])]; ring
    · have h0 : F (0, 0 - 0) = 1 := rfl
      have h1 : F (0, 0 - 1) = 0 := rfl
      rw [h0, h1, indicator_apply_of_mem (by simp)]; ring
    · have h0 : F (x, x - 0) = 1 := by dsimp [F]; rw [ite_eq_left (by omega)]
      have h1 : F (x, x - 1) = -1 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h0, h1, indicator_apply_of_notMem (by simp [ne_of_gt hxpos])]; ring
  · intro y
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), indicator_empty, lp.coeFn_zero, Pi.zero_apply]
    by_cases hy : 0 ≤ y
    · have h0 : F (0 + y, y) = 1 := by dsimp [F]; rw [ite_eq_left (by omega)]
      have h1 : F (1 + y, y) = -1 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [h0, h1]; ring
    · have h0 : F (0 + y, y) = 0 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have h1 : F (1 + y, y) = 0 := by
        dsimp [F]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h0, h1]; ring

/-- **Problem 9.5** (`banach-ruzsa-v4.tex` lines 976–977):
The singleton `{0}` and the empty set `∅` in `ℤ` are not perturbations of each other. -/
theorem not_isPerturbation_singleton_zero_empty_int :
    ¬ IsPerturbation ({0} : Set ℤ) (∅ : Set ℤ) := by
  rintro ⟨_, φ, _⟩
  exact (φ ⟨0, rfl⟩).2

/-! ### Theorem 9.7 and Corollary 9.10: Upper mean from upper density -/

/-- **Theorem 9.7(c)** (`\label{meanfromdesity}`, `banach-ruzsa-v4.tex` lines 998–1000 and
1016–1025):
In an infinite commutative group `G`, if `Mbar` is an upper mean and `0 ≤ f ≤ 1`, then
`Mbar f = inf {dbar(A)}` over all sets `A ⊆ G` for which there exists `g ≥ f` with `g ~ 1_A`. -/
theorem IsUpperMean.apply_eq_sInf_inducedUpperDensity_of_mem_Icc [Infinite G]
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {f : ℓ^∞(G, ℝ)}
    (hf : ∀ x : G, 0 ≤ f x ∧ f x ≤ 1) :
    Mbar f = sInf {r : ℝ | ∃ (A : Set G) (g : ℓ^∞(G, ℝ)),
      (∀ x : G, f x ≤ g x) ∧ IsCommarginal g (indicator A) ∧
      r = inducedUpperDensity Mbar A} := by
  classical
  let S_set : Set ℝ := {r : ℝ | ∃ (A : Set G) (g : ℓ^∞(G, ℝ)),
    (∀ x : G, f x ≤ g x) ∧ IsCommarginal g (indicator A) ∧
    r = inducedUpperDensity Mbar A}
  have hS_ne : S_set.Nonempty := by
    refine ⟨inducedUpperDensity Mbar univ, univ, indicator univ, fun x ↦ ?_,
      IsCommarginal.refl (indicator univ), rfl⟩
    rw [indicator_univ, const_apply]; exact (hf x).2
  have hS_lower : ∀ r ∈ S_set, Mbar f ≤ r := by
    rintro _ ⟨A, g, hfg, hcomm, rfl⟩
    calc
      Mbar f ≤ Mbar g := hM.mono hfg
      _ = Mbar (indicator A) := hcomm.upperMean_eq hM
      _ = inducedUpperDensity Mbar A := rfl
  have hS_bdd : BddBelow S_set := ⟨Mbar f, fun _ hr ↦ hS_lower _ hr⟩
  apply le_antisymm (le_csInf hS_ne hS_lower)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Y, hY_tile, hY_gt⟩ := exists_tile_card_gt (G := G) ⌈1 / ε⌉₊
  obtain ⟨Z, hYZ⟩ := isTile_iff.mp hY_tile
  have hY_pos_nat : 0 < Y.card := hYZ.nonempty.card_pos
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY_pos_nat
  have hY_inv_le : 1 / (Y.card : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (⌈1 / ε⌉₊ : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY_gt
    rw [div_le_iff₀ hY_pos]
    linarith [(div_le_iff₀ hε).mp (h1.trans h2.le)]
  let S : G → ℝ := fun z ↦ ∑ y ∈ Y, f (y + z)
  let k : G → ℕ := fun z ↦ ⌈S z⌉₊
  have hS_nonneg : ∀ z : G, 0 ≤ S z := fun z ↦ Finset.sum_nonneg fun y _ ↦ (hf (y + z)).1
  have hS_le_card : ∀ z : G, S z ≤ (Y.card : ℝ) := fun z ↦ by
    calc
      S z ≤ ∑ _y ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ (hf (y + z)).2
      _ = (Y.card : ℝ) := by simp
  have hk_le_card : ∀ z : G, k z ≤ Y.card := fun z ↦ Nat.ceil_le.mpr (hS_le_card z)
  have hS_le_k : ∀ z : G, S z ≤ (k z : ℝ) := fun z ↦ Nat.le_ceil (S z)
  have hk_sub_S_le_one : ∀ z : G, (k z : ℝ) - S z ≤ 1 := fun z ↦
    by linarith [Nat.ceil_lt_add_one (hS_nonneg z)]
  have hAz_ex : ∀ z : G, ∃ Az : Finset G, Az ⊆ Y ∧ Az.card = k z := fun z ↦
    Finset.exists_subset_card_eq (hk_le_card z)
  let Az : G → Finset G := fun z ↦ Classical.choose (hAz_ex z)
  have hAz_sub : ∀ z : G, Az z ⊆ Y := fun z ↦ (Classical.choose_spec (hAz_ex z)).1
  have hAz_card : ∀ z : G, (Az z).card = k z := fun z ↦ (Classical.choose_spec (hAz_ex z)).2
  let A : Set G := {x : G | x - hYZ.tileCenter x ∈ Az (hYZ.tileCenter x)}
  have hA_iff : ∀ (y z : G), z ∈ Z → ((hYZ.tileCenter y = z ∧ y ∈ A) ↔ y - z ∈ Az z) := by
    intro y z hz
    refine ⟨by rintro ⟨rfl, hyA⟩; exact hyA, fun hyz ↦ ?_⟩
    have htc : hYZ.tileCenter y = z := (hYZ.tileCenter_eq_iff hz).mpr (hAz_sub z hyz)
    refine ⟨htc, ?_⟩
    change y - hYZ.tileCenter y ∈ Az (hYZ.tileCenter y)
    rwa [htc]
  let g_fun : G → ℝ := fun x ↦
    f x + ((k (hYZ.tileCenter x) : ℝ) - S (hYZ.tileCenter x)) / (Y.card : ℝ)
  have hg_nonneg : ∀ x : G, 0 ≤ g_fun x := fun x ↦
    add_nonneg (hf x).1 (div_nonneg (sub_nonneg.mpr (hS_le_k _)) hY_pos.le)
  have hg_le_two : ∀ x : G, g_fun x ≤ 2 := fun x ↦ by
    have h1 : ((k (hYZ.tileCenter x) : ℝ) - S (hYZ.tileCenter x)) / (Y.card : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hY_pos]
      have hcard1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY_pos_nat
      linarith [hk_sub_S_le_one (hYZ.tileCenter x)]
    linarith [(hf x).2]
  let g : ℓ^∞(G, ℝ) := ⟨g_fun, memℓp_infty ⟨2, by
    rintro _ ⟨x, rfl⟩
    change |g_fun x| ≤ 2
    rw [abs_of_nonneg (hg_nonneg x)]; exact hg_le_two x⟩⟩
  have hg_apply : ∀ x : G, g x = g_fun x := fun _ ↦ rfl
  have hfg : ∀ x : G, f x ≤ g x := fun x ↦ by
    rw [hg_apply x]; dsimp [g_fun]
    linarith [div_nonneg (sub_nonneg.mpr (hS_le_k (hYZ.tileCenter x))) hY_pos.le]
  have hg_le_f_add_eps : ∀ x : G, g x ≤ (f + const G ε) x := fun x ↦ by
    rw [hg_apply x, lp.coeFn_add, Pi.add_apply, const_apply]; dsimp [g_fun]
    have hdiv : ((k (hYZ.tileCenter x) : ℝ) - S (hYZ.tileCenter x)) / (Y.card : ℝ) ≤
        1 / (Y.card : ℝ) :=
      div_le_div_of_nonneg_right (hk_sub_S_le_one (hYZ.tileCenter x)) hY_pos.le
    linarith
  let F : G × G → ℝ := fun p ↦
    if hYZ.tileCenter p.1 = hYZ.tileCenter p.2 then
      g p.1 * indicator A p.2 / (k (hYZ.tileCenter p.1) : ℝ)
    else 0
  have hcomm : IsCommarginal g (indicator A) := by
    rw [isCommarginal_iff]
    refine ⟨F, Y - Y, ⟨2, ?_⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, rfl⟩; dsimp [F]
      split_ifs with htc
      · have hnum_nonneg : 0 ≤ g x * indicator A y :=
          mul_nonneg (hg_nonneg x) (indicator_nonneg A y)
        have hF_nonneg : 0 ≤ g x * indicator A y / (k (hYZ.tileCenter x) : ℝ) :=
          div_nonneg hnum_nonneg (Nat.cast_nonneg _)
        rw [abs_of_nonneg hF_nonneg]
        rcases Nat.eq_zero_or_pos (k (hYZ.tileCenter x)) with hk0 | hkpos
        · rw [hk0, Nat.cast_zero, div_zero]; norm_num
        · have hk1 : (1 : ℝ) ≤ (k (hYZ.tileCenter x) : ℝ) := by exact_mod_cast hkpos
          have hnum : g x * indicator A y ≤ 2 := by
            simpa using mul_le_mul (hg_le_two x) (indicator_le_one A y)
              (indicator_nonneg A y) (by norm_num)
          exact (div_le_self hnum_nonneg hk1).trans hnum
      · norm_num
    · intro x y hne; dsimp [F] at hne
      by_cases htc : hYZ.tileCenter x = hYZ.tileCenter y
      · have hxY : x - hYZ.tileCenter x ∈ Y := hYZ.sub_tileCenter_mem x
        have hyY : y - hYZ.tileCenter x ∈ Y := htc ▸ hYZ.sub_tileCenter_mem y
        have hxy : x - y = (x - hYZ.tileCenter x) - (y - hYZ.tileCenter x) := by abel
        rw [hxy]; exact Finset.sub_mem_sub hxY hyY
      · simp [htc] at hne
    · intro x
      let z := hYZ.tileCenter x
      have hz : z ∈ Z := hYZ.tileCenter_mem x
      let s : Finset G := (Az z).image (· + z)
      have hF_eq : ∀ y : G, F (x, y) = if y ∈ s then g x / (k z : ℝ) else 0 := by
        intro y
        have hmem_s : y ∈ s ↔ (hYZ.tileCenter y = z ∧ y ∈ A) := by
          rw [hA_iff y z hz]; simp only [s, Finset.mem_image]
          exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu,
            fun hyz ↦ ⟨y - z, hyz, sub_add_cancel y z⟩⟩
        by_cases hys : y ∈ s
        · obtain ⟨htc, hyA⟩ := hmem_s.mp hys
          dsimp [F, z]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hys).elim,
            ite_eq_left_iff.mpr fun h ↦ (h htc.symm).elim,
            indicator_apply_of_mem hyA, mul_one]
        · dsimp [F, z]
          rw [ite_eq_right_iff.mpr fun h ↦ (hys h).elim]
          split_ifs with htc
          · have hyA : y ∉ A := fun hyA ↦ hys (hmem_s.mpr ⟨htc.symm, hyA⟩)
            rw [indicator_apply_of_notMem hyA, mul_zero, zero_div]
          · rfl
      rw [tsum_eq_sum (s := s) fun y hy ↦ by
        rw [hF_eq y, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]]
      have hsum_s : (∑ y ∈ s, F (x, y)) = (k z : ℝ) * (g x / (k z : ℝ)) := by
        have hcongr : ∀ y ∈ s, F (x, y) = g x / (k z : ℝ) := fun y hy ↦ by
          rw [hF_eq y, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard_s : s.card = k z := by
          dsimp [s]; rw [Finset.card_image_of_injective _ (add_left_injective z), hAz_card z]
        rw [hcard_s]
      rw [hsum_s]
      rcases Nat.eq_zero_or_pos (k z) with hk0 | hkpos
      · have hSz0 : S z = 0 := by
          have hle : S z ≤ 0 := by have := hS_le_k z; rwa [hk0, Nat.cast_zero] at this
          exact le_antisymm hle (hS_nonneg z)
        have hfx0 : f x = 0 := by
          have hall0 : ∀ u ∈ Y, f (u + z) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ (hf (u + z)).1).mp hSz0
          simpa [sub_add_cancel] using hall0 (x - z) (hYZ.sub_tileCenter_mem x)
        have hgx0 : g x = 0 := by
          rw [hg_apply x]; dsimp [g_fun]
          rw [hfx0, hk0, Nat.cast_zero, hSz0, sub_self, zero_div, add_zero]
        rw [hk0, Nat.cast_zero, zero_mul, hgx0]
      · exact mul_div_cancel₀ (g x) (by exact_mod_cast hkpos.ne')
    · intro y
      let z := hYZ.tileCenter y
      have hz : z ∈ Z := hYZ.tileCenter_mem y
      by_cases hyA : y ∈ A
      · rw [indicator_apply_of_mem hyA]
        have hyz_mem : y - z ∈ Az z := (hA_iff y z hz).mp ⟨rfl, hyA⟩
        have hk_pos : 0 < k z := by
          rw [← hAz_card z]; exact Finset.card_pos.mpr ⟨y - z, hyz_mem⟩
        have hkne : (k z : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
        let s : Finset G := Y.image (· + z)
        have hF_eq : ∀ x : G, F (x, y) = if x ∈ s then g x / (k z : ℝ) else 0 := by
          intro x
          have hmem_s : x ∈ s ↔ hYZ.tileCenter x = z := by
            rw [hYZ.tileCenter_eq_iff hz]; simp only [s, Finset.mem_image]
            exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu,
              fun hxz ↦ ⟨x - z, hxz, sub_add_cancel x z⟩⟩
          by_cases hxs : x ∈ s
          · have htc : hYZ.tileCenter x = z := hmem_s.mp hxs
            dsimp [F]
            rw [ite_eq_left_iff.mpr fun h ↦ (h hxs).elim,
              ite_eq_left_iff.mpr fun h ↦ (h htc).elim, htc,
              indicator_apply_of_mem hyA, mul_one]
          · have htc : hYZ.tileCenter x ≠ z := mt hmem_s.mpr hxs
            dsimp [F]
            rw [ite_eq_right_iff.mpr fun h ↦ (hxs h).elim,
              ite_eq_right_iff.mpr fun h ↦ (htc h).elim]
        rw [tsum_eq_sum (s := s) fun x hx ↦ by
          rw [hF_eq x, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]]
        have hcongr : ∀ x ∈ s, F (x, y) = g x / (k z : ℝ) := fun x hx ↦ by
          rw [hF_eq x, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
        rw [Finset.sum_congr rfl hcongr]
        dsimp [s]
        rw [Finset.sum_image fun _ _ _ _ h ↦ add_left_injective z h, ← Finset.sum_div]
        have hsum_g : (∑ u ∈ Y, g (u + z)) = (k z : ℝ) := by
          have hterm : ∀ u ∈ Y,
              g (u + z) = f (u + z) + ((k z : ℝ) - S z) / (Y.card : ℝ) := by
            intro u hu
            have htc : hYZ.tileCenter (u + z) = z :=
              (hYZ.tileCenter_eq_iff hz).mpr (by simpa using hu)
            rw [hg_apply (u + z)]; dsimp [g_fun]; rw [htc]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          change S z + (Y.card : ℝ) * (((k z : ℝ) - S z) / (Y.card : ℝ)) = (k z : ℝ)
          rw [mul_div_cancel₀ _ (ne_of_gt hY_pos)]; ring
        rw [hsum_g, div_self hkne]
      · rw [indicator_apply_of_notMem hyA]
        have hF0 : ∀ x : G, F (x, y) = 0 := fun x ↦ by
          dsimp [F]; rw [indicator_apply_of_notMem hyA, mul_zero, zero_div, ite_self]
        simp_rw [hF0, tsum_zero]
  have hmem : inducedUpperDensity Mbar A ∈ S_set := ⟨A, g, hfg, hcomm, rfl⟩
  calc
    sInf S_set ≤ inducedUpperDensity Mbar A := csInf_le hS_bdd hmem
    _ = Mbar g := (hcomm.upperMean_eq hM).symm
    _ ≤ Mbar (f + const G ε) := hM.mono hg_le_f_add_eps
    _ = Mbar f + ε := hM.add_const f ε

/-- **Theorem 9.7(b)** (`\label{meanfromdesity}`, `banach-ruzsa-v4.tex` lines 994–996 and 1027):
In an infinite commutative group `G`, if `Mbar` is an upper mean and `f ≥ 0`, then
`Mbar f = inf {β * dbar(A)}` over `β ≥ 0` and sets `A ⊆ G` for which there exists `g ≥ f` with
`g ~ β • 1_A`. -/
theorem IsUpperMean.apply_eq_sInf_inducedUpperDensity_of_nonneg [Infinite G]
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) {f : ℓ^∞(G, ℝ)}
    (hf : ∀ x : G, 0 ≤ f x) :
    Mbar f = sInf {r : ℝ | ∃ (β : ℝ) (A : Set G) (g : ℓ^∞(G, ℝ)),
      0 ≤ β ∧ (∀ x : G, f x ≤ g x) ∧ IsCommarginal g (β • indicator A) ∧
      r = β * inducedUpperDensity Mbar A} := by
  let S_b : Set ℝ := {r : ℝ | ∃ (β : ℝ) (A : Set G) (g : ℓ^∞(G, ℝ)),
    0 ≤ β ∧ (∀ x : G, f x ≤ g x) ∧ IsCommarginal g (β • indicator A) ∧
    r = β * inducedUpperDensity Mbar A}
  let β₀ : ℝ := ‖f‖ + 1
  have hβ₀_pos : 0 < β₀ := by linarith [norm_nonneg f]
  have hS_ne : S_b.Nonempty := by
    refine ⟨β₀ * inducedUpperDensity Mbar univ, β₀, univ, β₀ • indicator univ, hβ₀_pos.le,
      fun x ↦ ?_, IsCommarginal.refl _, rfl⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, indicator_apply_of_mem (mem_univ x), mul_one]
    linarith [apply_le_norm f x]
  have hS_lower : ∀ r ∈ S_b, Mbar f ≤ r := by
    rintro _ ⟨β, A, g, hβ, hfg, hcomm, rfl⟩
    calc
      Mbar f ≤ Mbar g := hM.mono hfg
      _ = Mbar (β • indicator A) := hcomm.upperMean_eq hM
      _ = β * inducedUpperDensity Mbar A := hM.homog β (indicator A) hβ
  have hS_bdd : BddBelow S_b := ⟨Mbar f, fun _ hr ↦ hS_lower _ hr⟩
  apply le_antisymm (le_csInf hS_ne hS_lower)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let f₀ : ℓ^∞(G, ℝ) := β₀⁻¹ • f
  have hf₀_apply : ∀ x : G, f₀ x = β₀⁻¹ * f x := fun x ↦ by
    simp only [f₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hf₀ : ∀ x : G, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x ↦ by
    rw [hf₀_apply x]
    refine ⟨mul_nonneg (inv_nonneg.mpr hβ₀_pos.le) (hf x), ?_⟩
    rw [inv_mul_le_iff₀ hβ₀_pos, mul_one]; linarith [apply_le_norm f x]
  have hEq := hM.apply_eq_sInf_inducedUpperDensity_of_mem_Icc hf₀
  have hne₀ : {r : ℝ | ∃ (A : Set G) (g : ℓ^∞(G, ℝ)),
      (∀ x : G, f₀ x ≤ g x) ∧ IsCommarginal g (indicator A) ∧
      r = inducedUpperDensity Mbar A}.Nonempty := by
    refine ⟨inducedUpperDensity Mbar univ, univ, indicator univ, fun x ↦ ?_,
      IsCommarginal.refl _, rfl⟩
    rw [indicator_univ, const_apply]; exact (hf₀ x).2
  obtain ⟨_, ⟨A, g₀, hf₀g₀, hcomm₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne₀ (by rw [← hEq]; exact lt_add_of_pos_right _ (div_pos hε hβ₀_pos))
  have hmem : β₀ * inducedUpperDensity Mbar A ∈ S_b := by
    refine ⟨β₀, A, β₀ • g₀, hβ₀_pos.le, fun x ↦ ?_, hcomm₀.smul β₀, rfl⟩
    have hx := mul_le_mul_of_nonneg_left (hf₀g₀ x) hβ₀_pos.le
    rw [hf₀_apply x, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ₀_pos), one_mul] at hx
    rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hMf₀ : Mbar f₀ = β₀⁻¹ * Mbar f := hM.homog β₀⁻¹ f (inv_nonneg.mpr hβ₀_pos.le)
  calc
    sInf S_b ≤ β₀ * inducedUpperDensity Mbar A := csInf_le hS_bdd hmem
    _ ≤ β₀ * (Mbar f₀ + ε / β₀) := mul_le_mul_of_nonneg_left hlt.le hβ₀_pos.le
    _ = Mbar f + ε := by
      rw [hMf₀, mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ₀_pos), one_mul,
        mul_div_cancel₀ _ (ne_of_gt hβ₀_pos)]

/-- **Theorem 9.7(a)** (`\label{meanfromdesity}`, `banach-ruzsa-v4.tex` lines 990–992 and 1029):
In an infinite commutative group `G`, for any upper mean `Mbar` and bounded function
`f : ℓ^∞(G, ℝ)`, `Mbar f = inf {α + β * dbar(A)}` over `α ∈ ℝ`, `β > 0`, and sets `A ⊆ G` for
which there exists `g ≥ f` with `g ~ α + β • 1_A`. -/
theorem IsUpperMean.apply_eq_sInf_inducedUpperDensity [Infinite G]
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) (f : ℓ^∞(G, ℝ)) :
    Mbar f = sInf {r : ℝ | ∃ (α β : ℝ) (A : Set G) (g : ℓ^∞(G, ℝ)),
      0 < β ∧ (∀ x : G, f x ≤ g x) ∧
      IsCommarginal g (const G α + β • indicator A) ∧
      r = α + β * inducedUpperDensity Mbar A} := by
  let S_a : Set ℝ := {r : ℝ | ∃ (α β : ℝ) (A : Set G) (g : ℓ^∞(G, ℝ)),
    0 < β ∧ (∀ x : G, f x ≤ g x) ∧
    IsCommarginal g (const G α + β • indicator A) ∧
    r = α + β * inducedUpperDensity Mbar A}
  let α₀ : ℝ := -‖f‖
  let β₀ : ℝ := 2 * ‖f‖ + 1
  have hβ₀_pos : 0 < β₀ := by linarith [norm_nonneg f]
  have hS_ne : S_a.Nonempty := by
    refine ⟨α₀ + β₀ * inducedUpperDensity Mbar univ, α₀, β₀, univ,
      const G α₀ + β₀ • indicator univ, hβ₀_pos, fun x ↦ ?_, IsCommarginal.refl _, rfl⟩
    rw [lp.coeFn_add, Pi.add_apply, const_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      indicator_apply_of_mem (mem_univ x), mul_one]
    linarith [apply_le_norm f x, norm_nonneg f]
  have hS_lower : ∀ r ∈ S_a, Mbar f ≤ r := by
    rintro _ ⟨α, β, A, g, hβ, hfg, hcomm, rfl⟩
    calc
      Mbar f ≤ Mbar g := hM.mono hfg
      _ = Mbar (const G α + β • indicator A) := hcomm.upperMean_eq hM
      _ = Mbar (β • indicator A + const G α) := by rw [add_comm]
      _ = Mbar (β • indicator A) + α := hM.add_const _ α
      _ = α + β * inducedUpperDensity Mbar A := by
        rw [hM.homog β (indicator A) hβ.le, inducedUpperDensity_apply, add_comm]
  have hS_bdd : BddBelow S_a := ⟨Mbar f, fun _ hr ↦ hS_lower _ hr⟩
  apply le_antisymm (le_csInf hS_ne hS_lower)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let f₀ : ℓ^∞(G, ℝ) := β₀⁻¹ • (f - const G α₀)
  have hf₀_apply : ∀ x : G, f₀ x = β₀⁻¹ * (f x - α₀) := fun x ↦ by
    simp only [f₀, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
      const_apply]
  have hf₀ : ∀ x : G, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x ↦ by
    rw [hf₀_apply x]
    have h1 : 0 ≤ f x - α₀ := by linarith [neg_norm_le_apply f x]
    have h2 : f x - α₀ ≤ β₀ := by linarith [apply_le_norm f x]
    refine ⟨mul_nonneg (inv_nonneg.mpr hβ₀_pos.le) h1, ?_⟩
    rwa [inv_mul_le_iff₀ hβ₀_pos, mul_one]
  have hEq := hM.apply_eq_sInf_inducedUpperDensity_of_mem_Icc hf₀
  have hne₀ : {r : ℝ | ∃ (A : Set G) (g : ℓ^∞(G, ℝ)),
      (∀ x : G, f₀ x ≤ g x) ∧ IsCommarginal g (indicator A) ∧
      r = inducedUpperDensity Mbar A}.Nonempty := by
    refine ⟨inducedUpperDensity Mbar univ, univ, indicator univ, fun x ↦ ?_,
      IsCommarginal.refl _, rfl⟩
    rw [indicator_univ, const_apply]; exact (hf₀ x).2
  obtain ⟨_, ⟨A, g₀, hf₀g₀, hcomm₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne₀ (by rw [← hEq]; exact lt_add_of_pos_right _ (div_pos hε hβ₀_pos))
  have hmem : α₀ + β₀ * inducedUpperDensity Mbar A ∈ S_a := by
    refine ⟨α₀, β₀, A, const G α₀ + β₀ • g₀, hβ₀_pos, fun x ↦ ?_,
      (IsCommarginal.refl (const G α₀)).add (hcomm₀.smul β₀), rfl⟩
    rw [lp.coeFn_add, Pi.add_apply, const_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hx := mul_le_mul_of_nonneg_left (hf₀g₀ x) hβ₀_pos.le
    rw [hf₀_apply x, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ₀_pos), one_mul] at hx
    linarith
  have hMf₀ : Mbar f₀ = β₀⁻¹ * (Mbar f - α₀) := by
    rw [hM.homog β₀⁻¹ (f - const G α₀) (inv_nonneg.mpr hβ₀_pos.le), hM.sub_const]
  calc
    sInf S_a ≤ α₀ + β₀ * inducedUpperDensity Mbar A := csInf_le hS_bdd hmem
    _ ≤ α₀ + β₀ * (Mbar f₀ + ε / β₀) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hlt.le hβ₀_pos.le) α₀
    _ = Mbar f + ε := by
      rw [hMf₀, mul_add, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ₀_pos), one_mul,
        mul_div_cancel₀ _ (ne_of_gt hβ₀_pos)]
      ring

/-- **Corollary 9.10** (`banach-ruzsa-v4.tex` lines 1032–1034):
An upper density uniquely determines the corresponding upper mean. -/
theorem IsUpperMean.eq_of_inducedUpperDensity_eq [Infinite G]
    {Mbar₁ Mbar₂ : ℓ^∞(G, ℝ) → ℝ} (hM₁ : IsUpperMean Mbar₁) (hM₂ : IsUpperMean Mbar₂)
    (hd : inducedUpperDensity Mbar₁ = inducedUpperDensity Mbar₂) :
    Mbar₁ = Mbar₂ := by
  ext f
  rw [hM₁.apply_eq_sInf_inducedUpperDensity f, hM₂.apply_eq_sInf_inducedUpperDensity f, hd]

/-! ### Definitions 9.11, 9.13, and 9.15: Density envelopes and regularity -/

/-- **Definition 9.11** (`banach-ruzsa-v4.tex` lines 1038–1042):
The *upper density envelope* `d^e(A) = M^e(1_A)` induced by the upper envelope of a mean `M` on
`L`. -/
def upperDensityEnvelope (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) : Set G → ℝ :=
  inducedUpperDensity (upperEnvelope L M)

omit [AddCommGroup G] in
theorem upperDensityEnvelope_def (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) :
    upperDensityEnvelope L M = inducedUpperDensity (upperEnvelope L M) := by rfl

omit [AddCommGroup G] in
@[simp]
theorem upperDensityEnvelope_apply (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (A : Set G) :
    upperDensityEnvelope L M A = upperEnvelope L M (indicator A) := by rfl

/-- **Definition 9.11** (`banach-ruzsa-v4.tex` lines 1038–1042):
The *lower density envelope* `d_e(A) = M_e(1_A)` induced by the lower envelope of a mean `M` on
`L`. -/
def lowerDensityEnvelope (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) : Set G → ℝ :=
  inducedLowerDensity (lowerEnvelope L M)

omit [AddCommGroup G] in
theorem lowerDensityEnvelope_def (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) :
    lowerDensityEnvelope L M = inducedLowerDensity (lowerEnvelope L M) := by rfl

omit [AddCommGroup G] in
@[simp]
theorem lowerDensityEnvelope_apply (L : Submodule ℝ ℓ^∞(G, ℝ)) (M : L → ℝ) (A : Set G) :
    lowerDensityEnvelope L M A = lowerEnvelope L M (indicator A) := by rfl

theorem SatisfiesMeanCriteria.isUpperDensity_upperDensityEnvelope
    {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ} (hL : SatisfiesMeanCriteria L M) :
    IsUpperDensity (upperDensityEnvelope L M) :=
  ⟨upperEnvelope L M, hL.isUpperMean_upperEnvelope, rfl⟩

theorem SatisfiesMeanCriteria.isLowerDensity_lowerDensityEnvelope
    {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ} (hL : SatisfiesMeanCriteria L M) :
    IsLowerDensity (lowerDensityEnvelope L M) :=
  ⟨lowerEnvelope L M, hL.isLowerMean_lowerEnvelope, rfl⟩

/-- Extremality of the upper and lower density envelopes (`banach-ruzsa-v4.tex` line 1044):
For any upper mean `Mbar` inducing the mean `M` on `L`, `dbar(A) ≤ d^e(A)` and `d_e(A) ≤ dunder(A)`
for all `A ⊆ G`. -/
theorem le_upperDensityEnvelope_of_induces {L : Submodule ℝ ℓ^∞(G, ℝ)} {M : L →ₗ[ℝ] ℝ}
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (hmed : ∀ f : ℓ^∞(G, ℝ), IsMedial Mbar f ↔ f ∈ L)
    (heq : ∀ f : L, M f = Mbar f.1) (A : Set G) :
    inducedUpperDensity Mbar A ≤ upperDensityEnvelope L M A ∧
      lowerDensityEnvelope L M A ≤ inducedLowerDensity (conjugateMean Mbar) A :=
  le_upperEnvelope_of_induces hM hmed heq (indicator A)

/-- **Definition 9.13** (`banach-ruzsa-v4.tex` lines 1057–1059):
An upper mean `Mbar` is *regular* if `Mbar` coincides with the upper envelope `M^e` of its induced
mean on `medialSubmodule`. -/
def IsRegularUpperMean (Mbar : ℓ^∞(G, ℝ) → ℝ) : Prop :=
  ∃ hM : IsUpperMean Mbar, Mbar = upperEnvelope hM.medialSubmodule hM.inducedMean

theorem isRegularUpperMean_def (Mbar : ℓ^∞(G, ℝ) → ℝ) :
    IsRegularUpperMean Mbar =
      (∃ hM : IsUpperMean Mbar, Mbar = upperEnvelope hM.medialSubmodule hM.inducedMean) := by rfl

@[simp]
theorem isRegularUpperMean_iff {Mbar : ℓ^∞(G, ℝ) → ℝ} :
    IsRegularUpperMean Mbar ↔
      ∃ hM : IsUpperMean Mbar, Mbar = upperEnvelope hM.medialSubmodule hM.inducedMean := Iff.rfl

theorem IsRegularUpperMean.isUpperMean {Mbar : ℓ^∞(G, ℝ) → ℝ} (h : IsRegularUpperMean Mbar) :
    IsUpperMean Mbar := h.1

/-- Equivalence in **Definition 9.13** (`banach-ruzsa-v4.tex` line 1058):
In an infinite commutative group `G`, an upper mean `Mbar` is regular (`Mbar = M^e`) if and only if
its induced upper density coincides with its upper density envelope (`dbar = d^e`). -/
theorem IsUpperMean.isRegularUpperMean_iff_inducedUpperDensity_eq [Infinite G]
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    IsRegularUpperMean Mbar ↔
      inducedUpperDensity Mbar = upperDensityEnvelope hM.medialSubmodule hM.inducedMean := by
  constructor
  · rintro ⟨_, heq⟩
    ext A; rw [inducedUpperDensity_apply, upperDensityEnvelope_apply]
    exact congr_fun heq (indicator A)
  · intro hd
    exact ⟨hM, hM.eq_of_inducedUpperDensity_eq
      hM.satisfiesMeanCriteria.isUpperMean_upperEnvelope hd⟩

/-- **Example 9.14 (second part)** (`banach-ruzsa-v4.tex` lines 1062–1064):
The uppermost mean (and hence the uppermost density) is regular. -/
theorem isRegularUpperMean_uppermostMean : IsRegularUpperMean (uppermostMean (G := G)) := by
  refine ⟨isUpperMean_uppermostMean, funext fun f ↦ le_antisymm ?_ ?_⟩
  · exact (le_upperEnvelope_of_induces isUpperMean_uppermostMean
      (fun _ ↦ isUpperMean_uppermostMean.mem_medialSubmodule_iff.symm)
      (fun g ↦ isUpperMean_uppermostMean.inducedMean_apply g) f).1
  · exact isUpperMean_uppermostMean.satisfiesMeanCriteria.isUpperMean_upperEnvelope.le_uppermostMean
      f

/-- **Definition 9.15** (`banach-ruzsa-v4.tex` lines 1069–1072):
An upper mean/density `Mbar` is *strongly regular* if for every set `A ⊆ G` there exists a set
`B ⊇ A` having a density (`IsMedial Mbar (indicator B)`) such that `d(B) = dbar(A)`. -/
def IsStronglyRegularUpperMean (Mbar : ℓ^∞(G, ℝ) → ℝ) : Prop :=
  IsUpperMean Mbar ∧
    ∀ A : Set G, ∃ B : Set G,
      A ⊆ B ∧ IsMedial Mbar (indicator B) ∧
      inducedUpperDensity Mbar B = inducedUpperDensity Mbar A

theorem isStronglyRegularUpperMean_def (Mbar : ℓ^∞(G, ℝ) → ℝ) :
    IsStronglyRegularUpperMean Mbar =
      (IsUpperMean Mbar ∧
        ∀ A : Set G, ∃ B : Set G,
          A ⊆ B ∧ IsMedial Mbar (indicator B) ∧
          inducedUpperDensity Mbar B = inducedUpperDensity Mbar A) := by rfl

@[simp]
theorem isStronglyRegularUpperMean_iff {Mbar : ℓ^∞(G, ℝ) → ℝ} :
    IsStronglyRegularUpperMean Mbar ↔
      IsUpperMean Mbar ∧
        ∀ A : Set G, ∃ B : Set G,
          A ⊆ B ∧ IsMedial Mbar (indicator B) ∧
          inducedUpperDensity Mbar B = inducedUpperDensity Mbar A := Iff.rfl

theorem IsStronglyRegularUpperMean.isUpperMean {Mbar : ℓ^∞(G, ℝ) → ℝ}
    (h : IsStronglyRegularUpperMean Mbar) : IsUpperMean Mbar := h.1

theorem IsStronglyRegularUpperMean.inducedUpperDensity_eq_upperDensityEnvelope
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (h : IsStronglyRegularUpperMean Mbar) :
    inducedUpperDensity Mbar =
      upperDensityEnvelope h.isUpperMean.medialSubmodule h.isUpperMean.inducedMean := by
  ext A
  apply le_antisymm
  · exact (le_upperDensityEnvelope_of_induces h.isUpperMean
      (fun _ ↦ h.isUpperMean.mem_medialSubmodule_iff.symm)
      (fun f ↦ h.isUpperMean.inducedMean_apply f) A).1
  · obtain ⟨B, hAB, hBmed, hBeq⟩ := h.2 A
    have hBmem : indicator B ∈ h.isUpperMean.medialSubmodule :=
      h.isUpperMean.mem_medialSubmodule_iff.mpr hBmed
    calc
      upperDensityEnvelope h.isUpperMean.medialSubmodule h.isUpperMean.inducedMean A
          ≤ h.isUpperMean.inducedMean ⟨indicator B, hBmem⟩ :=
        h.isUpperMean.satisfiesMeanCriteria.upperEnvelope_le_of_le (indicator A)
          ⟨indicator B, hBmem⟩ (indicator_mono hAB)
      _ = inducedUpperDensity Mbar A := by
        rw [h.isUpperMean.inducedMean_apply]
        exact hBeq

/-- Every strongly regular upper mean on an infinite commutative group `G` is regular
(`banach-ruzsa-v4.tex` lines 1066–1072). -/
theorem IsStronglyRegularUpperMean.isRegularUpperMean [Infinite G]
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (h : IsStronglyRegularUpperMean Mbar) :
    IsRegularUpperMean Mbar :=
  (h.isUpperMean.isRegularUpperMean_iff_inducedUpperDensity_eq).mpr
    h.inducedUpperDensity_eq_upperDensityEnvelope

end Papers.arxiv_2511_18064
