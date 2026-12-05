module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Van Raamsdonk, "Finite entropy sums in
   quantum field theory", arXiv:2508.21276 (v1), https://arxiv.org/abs/2508.21276v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21276.InformationGenerators

/-!
# Möbius Orthogonal Complement and Spanning Theorem for Safe Entropy Sums

Formalization of Lemma 3.9 and Theorem 3.7 in
Section 3.2 of Mark Van Raamsdonk, *Finite entropy sums in quantum field theory*
(`arXiv:2508.21276v1`): subset Möbius-inversion proof that `(𝒯_G^*)^⊥ ≤ (ker ℰ)^⊥`, establishing
that the four classes of information-theoretic vectors span the entire safe subspace `𝒯_G`.

## Main declarations

* `Papers.arxiv_2508_21276.moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec`,
  `Papers.arxiv_2508_21276.moebiusCoeff_eq_zero_of_three_le_card`, and
  `Papers.arxiv_2508_21276.moebiusCoeff_pair_eq_zero_of_not_adj`: vanishing of Möbius
  coefficients `T̃(∅)`, `T̃(η)` (`|η| ≥ 3`), and non-edge `T̃({i, j})` for `T ∈ (𝒯_G^*)^⊥`.
* `Papers.arxiv_2508_21276.orthogonal_infoSubspace_le_orthogonal_ker_cutLinearMap` and
  `Papers.arxiv_2508_21276.orthogonal_infoSubspace_le_orthogonal_safeSubspace`:
  orthogonal-complement inclusion `(𝒯_G^*)^⊥ ≤ (ker ℰ)^⊥ = 𝒯_G^⊥`.
* `Papers.arxiv_2508_21276.infoSubspace_eq_safeSubspace` and
  `Papers.arxiv_2508_21276.infoSubspace_eq_ker_cutLinearMap`: `𝒯_G^* = 𝒯_G = ker ℰ`.

## Source correspondence

* Section 3.2, Lemma (`\label{complemma}`, `main.tex:397–400, 442–520`) and Theorem
  (`\label{thm:Möbius}`, `main.tex:388–391`):
  `orthogonal_infoSubspace_le_orthogonal_ker_cutLinearMap`,
  `orthogonal_infoSubspace_le_orthogonal_safeSubspace`, `infoSubspace_eq_safeSubspace`,
  `infoSubspace_eq_ker_cutLinearMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21276

section MoebiusOrthogonalComplement

private lemma sum_filter_subset_indicatorBasis {V : Type*} [Fintype V] [DecidableEq V]
    (α η : Finset V) :
    ∑ χ ∈ Finset.univ.filter (η ⊆ ·), indicatorBasis α χ = if η ⊆ α then 1 else 0 := by
  simp only [indicatorBasis_apply, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Step 1 of the Möbius orthogonal-complement characterization: orthogonality to `emptyInfoVec`
forces `T̃(∅) = 0`. -/
theorem moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec {V : Type*} [Fintype V]
    {T : EuclideanSpace ℝ (Finset V)} (h0 : inner ℝ emptyInfoVec T = 0) :
    moebiusCoeff T ∅ = 0 := by
  classical
  rw [inner_eq_sum_moebiusCoeff, emptyInfoVec_def] at h0
  simp_rw [sum_filter_subset_indicatorBasis, Finset.subset_empty] at h0
  simpa using h0

private lemma subset_union_iff_not_inter_nonempty {V : Type*} [DecidableEq V]
    {η a b c : Finset V} (hsub : η ⊆ a ∪ b ∪ c) (hab : Disjoint a b) (hac : Disjoint a c) :
    η ⊆ b ∪ c ↔ ¬(η ∩ a).Nonempty := by
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun h x hxη ↦ ?_⟩
  · obtain ⟨hxη, hxa⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp (h hxη)).elim (Finset.disjoint_left.mp hab hxa)
      (Finset.disjoint_left.mp hac hxa)
  · rcases Finset.mem_union.mp (hsub hxη) with hxab | hxc
    · exact (Finset.mem_union.mp hxab).elim
        (fun hxa ↦ False.elim (h ⟨x, Finset.mem_inter.mpr ⟨hxη, hxa⟩⟩))
        (Finset.mem_union_left _)
    · exact Finset.mem_union_right _ hxc

/-- Inclusion-exclusion sum of `tripartiteInfoVec σ τ υ` over supersets of `η` for pairwise
disjoint `σ, τ, υ`: equals `1` if `η = ∅` or `η ⊆ σ ∪ τ ∪ υ` meets all three of `σ, τ, υ`, and
`0` otherwise. -/
theorem sum_filter_subset_tripartiteInfoVec {V : Type*} [Fintype V] [DecidableEq V]
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ)
    (η : Finset V) :
    ∑ χ ∈ Finset.univ.filter (η ⊆ ·), tripartiteInfoVec σ τ υ χ =
      if η = ∅ ∨ (η ⊆ σ ∪ τ ∪ υ ∧ (η ∩ σ).Nonempty ∧ (η ∩ τ).Nonempty ∧ (η ∩ υ).Nonempty)
      then 1 else 0 := by
  rw [tripartiteInfoVec_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_filter_subset_indicatorBasis]
  by_cases hsub : η ⊆ σ ∪ τ ∪ υ
  · have h1 := subset_union_iff_not_inter_nonempty hsub hστ hσυ
    have h2 : η ⊆ σ ∪ υ ↔ ¬(η ∩ τ).Nonempty :=
      subset_union_iff_not_inter_nonempty (by simpa [Finset.union_comm σ τ] using hsub)
        hστ.symm hτυ
    have h3 : η ⊆ σ ∪ τ ↔ ¬(η ∩ υ).Nonempty :=
      subset_union_iff_not_inter_nonempty
        (by simpa [Finset.union_comm _ υ, Finset.union_assoc] using hsub) hσυ.symm hτυ.symm
    have h4 : η ⊆ σ ↔ ¬(η ∩ τ).Nonempty ∧ ¬(η ∩ υ).Nonempty := by
      rw [← h2, ← h3]
      refine ⟨fun h ↦ ⟨h.trans Finset.subset_union_left, h.trans Finset.subset_union_left⟩,
        fun ⟨ha, hb⟩ x hx ↦ (Finset.mem_union.mp (ha hx)).elim id fun hxυ ↦
          (Finset.mem_union.mp (hb hx)).elim id fun hxτ ↦
            False.elim (Finset.disjoint_left.mp hτυ hxτ hxυ)⟩
    have h5 : η ⊆ τ ↔ ¬(η ∩ σ).Nonempty ∧ ¬(η ∩ υ).Nonempty := by
      rw [← h1, ← h3]
      refine ⟨fun h ↦ ⟨h.trans Finset.subset_union_left, h.trans Finset.subset_union_right⟩,
        fun ⟨ha, hb⟩ x hx ↦ (Finset.mem_union.mp (ha hx)).elim id fun hxυ ↦
          (Finset.mem_union.mp (hb hx)).elim
            (fun hxσ ↦ False.elim (Finset.disjoint_left.mp hσυ hxσ hxυ)) id⟩
    have h6 : η ⊆ υ ↔ ¬(η ∩ σ).Nonempty ∧ ¬(η ∩ τ).Nonempty := by
      rw [← h1, ← h2]
      refine ⟨fun h ↦ ⟨h.trans Finset.subset_union_right, h.trans Finset.subset_union_right⟩,
        fun ⟨ha, hb⟩ x hx ↦ (Finset.mem_union.mp (ha hx)).elim
          (fun hxτ ↦ (Finset.mem_union.mp (hb hx)).elim
            (fun hxσ ↦ False.elim (Finset.disjoint_left.mp hστ hxσ hxτ)) id) id⟩
    have h0 : η = ∅ ↔ ¬(η ∩ σ).Nonempty ∧ ¬(η ∩ τ).Nonempty ∧ ¬(η ∩ υ).Nonempty := by
      rw [← h1, ← h2, ← h3]
      refine ⟨by rintro rfl; simp, fun ⟨ha, hb, hc⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro x hx
      exact (Finset.mem_union.mp (hc hx)).elim
        (fun hxσ ↦ (Finset.mem_union.mp (ha hx)).elim
          (Finset.disjoint_left.mp hστ hxσ) (Finset.disjoint_left.mp hσυ hxσ))
        (fun hxτ ↦ (Finset.mem_union.mp (hb hx)).elim
          (fun hxσ ↦ Finset.disjoint_left.mp hστ hxσ hxτ) (Finset.disjoint_left.mp hτυ hxτ))
    simp only [hsub, true_and, ↓reduceIte, h1, h2, h3, h4, h5, h6, h0]
    by_cases hs : (η ∩ σ).Nonempty <;> by_cases ht : (η ∩ τ).Nonempty <;>
      by_cases hu : (η ∩ υ).Nonempty <;> simp [hs, ht, hu]
  · have h0 : η ≠ ∅ := fun h ↦ hsub (h ▸ Finset.empty_subset _)
    have hnστ : ¬(η ⊆ σ ∪ τ) := fun h ↦ hsub (h.trans Finset.subset_union_left)
    have hnσυ : ¬(η ⊆ σ ∪ υ) := fun h ↦ hsub (h.trans (Finset.union_subset_union_left
      Finset.subset_union_left))
    have hnτυ : ¬(η ⊆ τ ∪ υ) := fun h ↦ hsub (h.trans (Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))
    have hnσ : ¬(η ⊆ σ) := fun h ↦ hnστ (h.trans Finset.subset_union_left)
    have hnτ : ¬(η ⊆ τ) := fun h ↦ hnστ (h.trans Finset.subset_union_right)
    have hnυ : ¬(η ⊆ υ) := fun h ↦ hnτυ (h.trans Finset.subset_union_right)
    simp only [hsub, h0, hnστ, hnσυ, hnτυ, hnσ, hnτ, hnυ, ↓reduceIte, false_and, or_false]
    ring

/-- Triple-nonempty-subset Möbius sum identity: when `T̃(∅) = 0` and `(T_{σ, τ, υ}, T) = 0` for
pairwise disjoint `σ, τ, υ`, the sum of `T̃(α ∪ β ∪ γ)` over nonempty `α ⊆ σ`, `β ⊆ τ`, `γ ⊆ υ`
vanishes. -/
theorem sum_moebiusCoeff_tripartite_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : EuclideanSpace ℝ (Finset V)} (h0 : moebiusCoeff T ∅ = 0)
    {σ τ υ : Finset V} (hστ : Disjoint σ τ) (hσυ : Disjoint σ υ) (hτυ : Disjoint τ υ)
    (htri : inner ℝ (tripartiteInfoVec σ τ υ) T = 0) :
    ∑ α ∈ σ.powerset.erase ∅, ∑ β ∈ τ.powerset.erase ∅, ∑ γ ∈ υ.powerset.erase ∅,
      moebiusCoeff T (α ∪ β ∪ γ) = 0 := by
  rw [inner_eq_sum_moebiusCoeff] at htri
  simp_rw [sum_filter_subset_tripartiteInfoVec hστ hσυ hτυ] at htri
  have hterm : ∀ η : Finset V,
      moebiusCoeff T η *
        (if η = ∅ ∨ (η ⊆ σ ∪ τ ∪ υ ∧ (η ∩ σ).Nonempty ∧ (η ∩ τ).Nonempty ∧ (η ∩ υ).Nonempty)
        then 1 else 0) =
        if η ⊆ σ ∪ τ ∪ υ ∧ (η ∩ σ).Nonempty ∧ (η ∩ τ).Nonempty ∧ (η ∩ υ).Nonempty
        then moebiusCoeff T η else 0 := by
    intro η
    split_ifs with h1 h2 h2
    · exact mul_one _
    · rcases h1 with rfl | h1'
      · simp [h0]
      · exact False.elim (h2 h1')
    · exact False.elim (h1 (Or.inr h2))
    · exact mul_zero _
  simp_rw [hterm, ← Finset.sum_filter] at htri
  have hinter : ∀ {α β γ : Finset V}, α ⊆ σ → β ⊆ τ → γ ⊆ υ →
      (α ∪ β ∪ γ) ∩ σ = α ∧ (α ∪ β ∪ γ) ∩ τ = β ∧ (α ∪ β ∪ γ) ∩ υ = γ := by
    intro α β γ hασ hβτ hγυ
    refine ⟨?_, ?_, ?_⟩ <;> (ext x; simp only [Finset.mem_inter, Finset.mem_union])
    · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ⟨Or.inl (Or.inl hx), hασ hx⟩⟩
      rcases h1 with (hx | hx) | hx
      · exact hx
      · exact False.elim (Finset.disjoint_left.mp hστ h2 (hβτ hx))
      · exact False.elim (Finset.disjoint_left.mp hσυ h2 (hγυ hx))
    · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ⟨Or.inl (Or.inr hx), hβτ hx⟩⟩
      rcases h1 with (hx | hx) | hx
      · exact False.elim (Finset.disjoint_left.mp hστ (hασ hx) h2)
      · exact hx
      · exact False.elim (Finset.disjoint_left.mp hτυ h2 (hγυ hx))
    · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hx ↦ ⟨Or.inr hx, hγυ hx⟩⟩
      rcases h1 with (hx | hx) | hx
      · exact False.elim (Finset.disjoint_left.mp hσυ (hασ hx) h2)
      · exact False.elim (Finset.disjoint_left.mp hτυ (hβτ hx) h2)
      · exact hx
  rw [← htri, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p ↦ p.1.1 ∪ p.1.2 ∪ p.2)
    (fun η ↦ ((η ∩ σ, η ∩ τ), η ∩ υ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨α, β⟩, γ⟩ hp
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨⟨hα0, hασ⟩, ⟨hβ0, hβτ⟩⟩, ⟨hγ0, hγυ⟩⟩
    obtain ⟨hiσ, hiτ, hiυ⟩ := hinter hασ hβτ hγυ
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.union_subset (Finset.union_subset
      (hασ.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (hβτ.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
      (hγυ.trans Finset.subset_union_right),
      hiσ.symm ▸ Finset.nonempty_iff_ne_empty.mpr hα0,
      hiτ.symm ▸ Finset.nonempty_iff_ne_empty.mpr hβ0,
      hiυ.symm ▸ Finset.nonempty_iff_ne_empty.mpr hγ0⟩
  · intro η hη
    obtain ⟨_, _, hησ, hητ, hηυ⟩ := Finset.mem_filter.mp hη
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset]
    exact ⟨⟨⟨hησ.ne_empty, Finset.inter_subset_right⟩,
      ⟨hητ.ne_empty, Finset.inter_subset_right⟩⟩,
      ⟨hηυ.ne_empty, Finset.inter_subset_right⟩⟩
  · rintro ⟨⟨α, β⟩, γ⟩ hp
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨⟨_, hασ⟩, ⟨_, hβτ⟩⟩, ⟨_, hγυ⟩⟩
    obtain ⟨hiσ, hiτ, hiυ⟩ := hinter hασ hβτ hγυ
    exact Prod.ext (Prod.ext hiσ hiτ) hiυ
  · intro η hη
    obtain ⟨_, hsub, _, _, _⟩ := Finset.mem_filter.mp hη
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
    have hmem := hsub hx; simp only [Finset.mem_union] at hmem
    rcases hmem with (hxσ | hxτ) | hxυ
    · exact Or.inl (Or.inl ⟨hx, hxσ⟩)
    · exact Or.inl (Or.inr ⟨hx, hxτ⟩)
    · exact Or.inr ⟨hx, hxυ⟩
  · intros; rfl

private lemma powerset_singleton_erase_empty {V : Type*} [DecidableEq V] (x : V) :
    ({x} : Finset V).powerset.erase ∅ = {{x}} := by
  ext s
  simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_singleton_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
    fun h ↦ ⟨h.symm ▸ Finset.singleton_ne_empty x, Or.inr h⟩⟩

/-- Strong induction on `|η| ≥ 3`: if `T̃(∅) = 0` and every subset `σ` of size `≥ 3` admits a
two-singleton split `{k₁}, {k₂}, σ \ ({k₁} ∪ {k₂})` whose tripartite information vector is
orthogonal to `T`, then `T̃(η) = 0` for all `|η| ≥ 3`. -/
theorem moebiusCoeff_eq_zero_of_three_le_card_of_split {V : Type*} [Fintype V]
    [DecidableEq V] {T : EuclideanSpace ℝ (Finset V)} (h0 : moebiusCoeff T ∅ = 0)
    (hsplit : ∀ σ : Finset V, 3 ≤ σ.card → ∃ k₁ ∈ σ, ∃ k₂ ∈ σ.erase k₁,
      inner ℝ (tripartiteInfoVec {k₁} {k₂} (σ \ ({k₁} ∪ {k₂}))) T = 0) :
    ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0 := by
  suffices h : ∀ m : ℕ, ∀ η : Finset V, η.card = m → 3 ≤ m → moebiusCoeff T η = 0 by
    intro η hη
    exact h η.card η rfl hη
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro η hcard hm
    obtain ⟨k₁, hk₁, k₂, hk₂, htri⟩ := hsplit η (hcard ▸ hm)
    have hk₂_mem : k₂ ∈ η := Finset.mem_of_mem_erase hk₂
    have hk₁₂ : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
    let υ : Finset V := η \ ({k₁} ∪ {k₂})
    have hdisj12 : Disjoint ({k₁} : Finset V) {k₂} := Finset.disjoint_singleton.mpr hk₁₂
    have hdisj1υ : Disjoint ({k₁} : Finset V) υ :=
      Finset.disjoint_left.mpr fun x hx hy ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
    have hdisj2υ : Disjoint ({k₂} : Finset V) υ :=
      Finset.disjoint_left.mpr fun x hx hy ↦
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hx)
    have h12sub : ({k₁} ∪ {k₂} : Finset V) ⊆ η :=
      Finset.union_subset (Finset.singleton_subset_iff.mpr hk₁)
        (Finset.singleton_subset_iff.mpr hk₂_mem)
    have hcard12 : ({k₁} ∪ {k₂} : Finset V).card = 2 := by
      rw [Finset.singleton_union, Finset.card_pair hk₁₂]
    have hcardυ : υ.card = m - 2 := by
      rw [Finset.card_sdiff_of_subset h12sub, hcard, hcard12]
    have hυ0 : υ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    have hsum := sum_moebiusCoeff_tripartite_eq_zero h0 hdisj12 hdisj1υ hdisj2υ htri
    rw [powerset_singleton_erase_empty k₁, powerset_singleton_erase_empty k₂,
      Finset.sum_singleton, Finset.sum_singleton] at hsum
    have hυmem : υ ∈ υ.powerset.erase ∅ :=
      Finset.mem_erase.mpr ⟨hυ0, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    rw [← Finset.add_sum_erase _ _ hυmem] at hsum
    have hunion : {k₁} ∪ {k₂} ∪ υ = η := Finset.union_sdiff_of_subset h12sub
    rw [hunion] at hsum
    have hrest : ∑ γ ∈ (υ.powerset.erase ∅).erase υ,
        moebiusCoeff T ({k₁} ∪ {k₂} ∪ γ) = 0 := by
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      obtain ⟨hγne, hγmem⟩ := Finset.mem_erase.mp hγ
      obtain ⟨hγ0, hγsub⟩ := Finset.mem_erase.mp hγmem
      rw [Finset.mem_powerset] at hγsub
      have hγpos : 1 ≤ γ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hγ0)
      have hγlt : γ.card < υ.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hγsub, hγne⟩)
      have hdisjγ : Disjoint ({k₁} ∪ {k₂} : Finset V) γ :=
        (Finset.disjoint_union_left.mpr ⟨hdisj1υ, hdisj2υ⟩).mono_right hγsub
      have hcard_union : ({k₁} ∪ {k₂} ∪ γ).card = 2 + γ.card := by
        rw [Finset.card_union_of_disjoint hdisjγ, hcard12]
      exact ih (2 + γ.card) (by omega) ({k₁} ∪ {k₂} ∪ γ) hcard_union (by omega)
    linarith

/-- Step 2 of the Möbius orthogonal-complement characterization: for `T ∈ (infoSubspace G)ᗮ`,
`T̃(η) = 0` for every subset `η` of cardinality at least `3`. -/
theorem moebiusCoeff_eq_zero_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ (infoSubspace G)ᗮ)
    {η : Finset V} (hη : 3 ≤ η.card) :
    moebiusCoeff T η = 0 := by
  classical
  have h0 : moebiusCoeff T ∅ = 0 :=
    moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec
      ((Submodule.mem_orthogonal (infoSubspace G) T).mp hT _ (emptyInfoVec_mem_infoSubspace G))
  refine moebiusCoeff_eq_zero_of_three_le_card_of_split h0 (fun σ hσ ↦ ?_) η hη
  obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
  have hcard1 : (σ.erase k₁).card = σ.card - 1 := Finset.card_erase_of_mem hk₁
  obtain ⟨k₂, hk₂⟩ := Finset.card_pos.mp (by omega : 0 < (σ.erase k₁).card)
  have hk₁₂ : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
  refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
  refine (Submodule.mem_orthogonal (infoSubspace G) T).mp hT _
    (tripartiteInfoVec_mem_infoSubspace G (Finset.disjoint_singleton.mpr hk₁₂) ?_ ?_)
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hx)
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ hx)

/-- Expansion of `T` purely over singletons and 2-element subsets once `T̃(∅) = 0` and `T̃(η) = 0`
for all `η` with `3 ≤ η.card`. -/
theorem eq_sum_singleton_add_sum_pair_moebiusBasis {V : Type*} [Fintype V]
    {T : EuclideanSpace ℝ (Finset V)} (h0 : moebiusCoeff T ∅ = 0)
    (hge3 : ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0) :
    T = (∑ i : V, moebiusCoeff T {i} • moebiusBasis {i}) +
      ∑ η ∈ Finset.univ.filter (fun η : Finset V ↦ η.card = 2),
        moebiusCoeff T η • moebiusBasis η := by
  classical
  conv_lhs => rw [eq_sum_moebiusCoeff_mul_moebiusBasis T]
  have h1 : (Finset.univ.filter (fun η : Finset V ↦ η.card = 1)) =
      Finset.univ.image (fun i : V ↦ ({i} : Finset V)) := by
    ext η
    simp [Finset.card_eq_one, eq_comm]
  have hsum1 : (∑ i : V, moebiusCoeff T {i} • moebiusBasis {i}) =
      ∑ η ∈ Finset.univ.filter (fun η : Finset V ↦ η.card = 1),
        moebiusCoeff T η • moebiusBasis η := by
    rw [h1, Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  rw [hsum1, ← Finset.sum_union (Finset.disjoint_filter.mpr (by omega))]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun η _ hnot ↦ ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
  obtain ⟨hcard1, hcard2⟩ := hnot
  by_cases hcard0 : η.card = 0
  · rw [Finset.card_eq_zero.mp hcard0, h0, zero_smul]
  · rw [hge3 η (by omega), zero_smul]

/-- Step 3 of the Möbius orthogonal-complement characterization: for distinct vertices `i ≠ j`,
orthogonality to `T_{{i}, {j}}` together with `T̃(∅) = 0` forces `T̃({i, j}) = 0`. -/
theorem moebiusCoeff_pair_eq_zero_of_inner_mutualInfoVec {V : Type*} [Fintype V] [DecidableEq V]
    {T : EuclideanSpace ℝ (Finset V)} (h0 : moebiusCoeff T ∅ = 0)
    {i j : V} (hij : i ≠ j) (hmut : inner ℝ (mutualInfoVec {i} {j}) T = 0) :
    moebiusCoeff T {i, j} = 0 := by
  rw [inner_eq_sum_moebiusCoeff, mutualInfoVec_def, Finset.singleton_union] at hmut
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_filter_subset_indicatorBasis] at hmut
  have hterm : ∀ η : Finset V,
      moebiusCoeff T η * ((if η ⊆ {i} then 1 else 0) + (if η ⊆ {j} then 1 else 0) -
        if η ⊆ {i, j} then 1 else 0) =
        if η = {i, j} then -moebiusCoeff T {i, j} else 0 := by
    intro η
    by_cases hsub : η ⊆ {i, j}
    · by_cases hi : i ∈ η <;> by_cases hj : j ∈ η
      · have heq : η = {i, j} := by
          ext x
          refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi
          · exact (Finset.mem_singleton.mp hx') ▸ hj
        have hni : ¬(η ⊆ {i}) := fun h ↦ hij (Finset.mem_singleton.mp (h hj)).symm
        have hnj : ¬(η ⊆ {j}) := fun h ↦ hij (Finset.mem_singleton.mp (h hi))
        simp only [hsub, hni, hnj, ↓reduceIte]
        rw [heq]
        simp only [↓reduceIte]
        ring
      · have hsubi : η ⊆ {i} := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact Finset.mem_singleton_self x
          · exact False.elim (hj ((Finset.mem_singleton.mp hx') ▸ hx))
        have hnj : ¬(η ⊆ {j}) := fun h ↦ hij (Finset.mem_singleton.mp (h hi))
        have hne : η ≠ {i, j} := fun h ↦ hj (h ▸ by simp)
        simp only [hsub, hsubi, hnj, hne, ↓reduceIte]
        ring
      · have hsubj : η ⊆ {j} := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact False.elim (hi hx)
          · exact hx'
        have hni : ¬(η ⊆ {i}) := fun h ↦ hij (Finset.mem_singleton.mp (h hj)).symm
        have hne : η ≠ {i, j} := fun h ↦ hi (h ▸ by simp)
        simp only [hsub, hsubj, hni, hne, ↓reduceIte]
        ring
      · have heq0 : η = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact hi hx
          · exact hj ((Finset.mem_singleton.mp hx') ▸ hx)
        have hne0 : (∅ : Finset V) ≠ {i, j} := (Finset.insert_ne_empty i {j}).symm
        rw [heq0, h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
    · have hni : ¬(η ⊆ {i}) :=
        fun h ↦ hsub (h.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j})))
      have hnj : ¬(η ⊆ {j}) := fun h ↦ hsub (h.trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))))
      have hne : η ≠ {i, j} := fun h ↦ hsub (h ▸ Finset.Subset.rfl)
      simp only [hsub, hni, hnj, hne, ↓reduceIte]
      ring
  simp_rw [hterm] at hmut
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hmut
  exact hmut

/-- Expansion of `T` over singletons and edges of `G` once `T̃(∅) = 0`, `T̃(η) = 0` for `3 ≤ |η|`,
and `T̃({i, j}) = 0` for distinct non-adjacent vertex pairs. -/
theorem eq_sum_singleton_add_sum_edge_moebiusBasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : EuclideanSpace ℝ (Finset V)} (h0 : moebiusCoeff T ∅ = 0)
    (hge3 : ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0)
    (hnoadj : ∀ i j : V, i ≠ j → ¬G.Adj i j → moebiusCoeff T {i, j} = 0) :
    T = (∑ i : V, moebiusCoeff T {i} • moebiusBasis {i}) +
      ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) • moebiusBasis (edgeVertices e.1) := by
  conv_lhs => rw [eq_sum_singleton_add_sum_pair_moebiusBasis h0 hge3]
  congr 1
  have hsub : edgeVertexFinsets G ⊆ Finset.univ.filter (fun η : Finset V ↦ η.card = 2) := by
    intro η hη
    obtain ⟨e, he, rfl⟩ := (mem_edgeVertexFinsets_iff G η).mp hη
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [edgeVertices_sym2, Finset.card_pair (G.ne_of_adj he)]⟩
  rw [← Finset.sum_subset hsub]
  · rw [edgeVertexFinsets_def, Finset.sum_image]
    · exact Finset.sum_subtype G.edgeFinset (fun e ↦ G.mem_edgeFinset)
        (fun e ↦ moebiusCoeff T (edgeVertices e) • moebiusBasis (edgeVertices e))
    · intro e₁ he₁ e₂ he₂ heq
      exact edgeVertices_injective_on_edgeSet G (G.mem_edgeFinset.mp he₁)
        (G.mem_edgeFinset.mp he₂) heq
  · intro η hη hnot
    obtain ⟨_, hcard2⟩ := Finset.mem_filter.mp hη
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hnadj : ¬G.Adj i j := fun hadj ↦
      hnot ((mem_edgeVertexFinsets_iff G {i, j}).mpr ⟨s(i, j), hadj, edgeVertices_sym2 i j⟩)
    rw [hnoadj i j hij hnadj, zero_smul]

/-- Orthogonality to `complDiffVec σ` (`T_σ = [σ] - [σᶜ]`) yields `T σ = T σᶜ`. -/
theorem apply_eq_compl_of_inner_complDiffVec {V : Type*} [Fintype V] [DecidableEq V]
    {T : EuclideanSpace ℝ (Finset V)} {σ : Finset V}
    (h : inner ℝ (complDiffVec σ) T = 0) :
    T σ = T σᶜ := by
  rw [complDiffVec_def, inner_sub_left, inner_indicatorBasis_left, inner_indicatorBasis_left,
    sub_eq_zero] at h
  exact h

/-- Reindexing identity equating the sum of `T̃({i, j})` over neighbors `j` of `i` in `G` with the
sum of `T̃(e)` over edges `e ∈ G.edgeSet` incident to `i`. -/
theorem sum_filter_adj_moebiusCoeff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : EuclideanSpace ℝ (Finset V)) (i : V) :
    ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j} =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ edgeVertices e.1),
        moebiusCoeff T (edgeVertices e.1) := by
  refine Finset.sum_bij (fun j hj ↦ (⟨s(i, j), (Finset.mem_filter.mp hj).2⟩ : G.edgeSet))
    ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp⟩
  · intro j₁ hj₁ j₂ _ heq
    have hadj : G.Adj i j₁ := (Finset.mem_filter.mp hj₁).2
    have hij₁ : i ≠ j₁ := G.ne_of_adj hadj
    have hs := Subtype.mk.inj heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (hij₁ rfl)
  · rintro ⟨e, he⟩ hmem
    have hi : i ∈ edgeVertices e := (Finset.mem_filter.mp hmem).2
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeVertices_sym2, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩, ?_⟩
        exact Subtype.ext Sym2.eq_swap
  · intro j _
    rw [edgeVertices_sym2]

/-- Complement-difference evaluation for any vector `T` supported in the Möbius basis on singletons
and graph edges of `G`. -/
theorem compl_sub_apply_of_singleton_edge_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : EuclideanSpace ℝ (Finset V)}
    (hexp : T = (∑ k : V, moebiusCoeff T {k} • moebiusBasis {k}) +
      ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) • moebiusBasis (edgeVertices e.1)) :
    (T (∅ : Finset V)ᶜ - T ∅ =
      (∑ k : V, moebiusCoeff T {k}) + ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1)) ∧
    ∀ i : V, T ({i} : Finset V)ᶜ - T {i} =
      ((∑ k : V, moebiusCoeff T {k}) + ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1)) -
        (2 * moebiusCoeff T {i} +
          ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j}) := by
  have hdiff : ∀ σ : Finset V,
      T σᶜ - T σ =
        (∑ k : V, moebiusCoeff T {k} * (1 - 2 * charVec σ k)) +
          ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) *
            (1 - ∑ k ∈ edgeVertices e.1, charVec σ k) := by
    intro σ
    have hval1 := congrArg (fun f : EuclideanSpace ℝ (Finset V) ↦ f σᶜ) hexp
    have hval2 := congrArg (fun f : EuclideanSpace ℝ (Finset V) ↦ f σ) hexp
    simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval1 hval2
    rw [hval1, hval2]
    have hsing : (∑ k : V, moebiusCoeff T {k} * moebiusBasis {k} σᶜ) -
        ∑ k : V, moebiusCoeff T {k} * moebiusBasis {k} σ =
        ∑ k : V, moebiusCoeff T {k} * (1 - 2 * charVec σ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [moebiusBasis_singleton_compl_apply, moebiusBasis_singleton_apply]
      ring
    have hedge : (∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) *
          moebiusBasis (edgeVertices e.1) σᶜ) -
        ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) *
          moebiusBasis (edgeVertices e.1) σ =
        ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) *
          (1 - ∑ k ∈ edgeVertices e.1, charVec σ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := G.ne_of_adj he
        rw [edgeVertices_sym2, Finset.sum_pair huv, moebiusBasis_pair_compl_apply,
          moebiusBasis_pair_apply]
        ring
    linarith
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hdiff ∅]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [charVec_apply]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [charVec_apply]
  · rw [hdiff {i}, sum_filter_adj_moebiusCoeff_eq]
    have hs1 : ∑ k : V, moebiusCoeff T {k} * (1 - 2 * charVec ({i} : Finset V) k) =
        (∑ k : V, moebiusCoeff T {k}) - 2 * moebiusCoeff T {i} := by
      have hsplit : ∀ k : V,
          moebiusCoeff T {k} * (1 - 2 * charVec ({i} : Finset V) k) =
            moebiusCoeff T {k} - if k = i then 2 * moebiusCoeff T {i} else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp [charVec_apply]
          ring
        · simp [charVec_apply, hki]
      simp_rw [hsplit]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs2 : ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) *
          (1 - ∑ k ∈ edgeVertices e.1, charVec ({i} : Finset V) k) =
        (∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1)) -
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ edgeVertices e.1),
            moebiusCoeff T (edgeVertices e.1) := by
      have hinner : ∀ e : G.edgeSet,
          ∑ k ∈ edgeVertices e.1, charVec ({i} : Finset V) k =
            if i ∈ edgeVertices e.1 then 1 else 0 := by
        intro e
        have hch : ∀ k : V, charVec ({i} : Finset V) k = if k = i then 1 else 0 := by
          intro k
          by_cases hki : k = i <;> simp [charVec_apply, hki]
        simp_rw [hch, Finset.sum_ite_eq']
      simp_rw [hinner]
      have hsplit : ∀ e : G.edgeSet,
          moebiusCoeff T (edgeVertices e.1) * (1 - if i ∈ edgeVertices e.1 then 1 else 0) =
            moebiusCoeff T (edgeVertices e.1) -
              if i ∈ edgeVertices e.1 then moebiusCoeff T (edgeVertices e.1) else 0 := by
        intro e
        split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter]
    linarith

/-- Step 4 vertex-edge Möbius balance equation: for `T ∈ (infoSubspace G)ᗮ` and every vertex `i`,
`2 * T̃({i}) + ∑_{j : G.Adj i j} T̃({i, j}) = 0`. -/
theorem two_mul_moebiusCoeff_singleton_add_sum_adj_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ (infoSubspace G)ᗮ) (i : V) :
    2 * moebiusCoeff T {i} + ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j} = 0 := by
  have horth := (Submodule.mem_orthogonal (infoSubspace G) T).mp hT
  have h0 : moebiusCoeff T ∅ = 0 :=
    moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec (horth _ (emptyInfoVec_mem_infoSubspace G))
  have hge3 : ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0 :=
    fun η hη ↦ moebiusCoeff_eq_zero_of_three_le_card hT hη
  have hnoadj : ∀ u v : V, u ≠ v → ¬G.Adj u v → moebiusCoeff T {u, v} = 0 := by
    intro u v huv hnadj
    refine moebiusCoeff_pair_eq_zero_of_inner_mutualInfoVec h0 huv (horth _ ?_)
    refine mutualInfoVec_mem_infoSubspace G (Finset.disjoint_singleton.mpr huv) ?_
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hnadj
  have hexp := eq_sum_singleton_add_sum_edge_moebiusBasis G h0 hge3 hnoadj
  obtain ⟨h0diff, hidiff⟩ := compl_sub_apply_of_singleton_edge_expansion G hexp
  have heq0 : T ∅ = T (∅ : Finset V)ᶜ :=
    apply_eq_compl_of_inner_complDiffVec (horth _ (complDiffVec_mem_infoSubspace G ∅))
  have heqi : T {i} = T ({i} : Finset V)ᶜ :=
    apply_eq_compl_of_inner_complDiffVec (horth _ (complDiffVec_mem_infoSubspace G {i}))
  have hi := hidiff i
  linarith

/-- Characteristic-vector formula for `edgeFourierDiff G e`: for `e = s(u, v) ∈ G.edgeSet`,
`χ̂_e(σ) = 2 * ((x_σ)_u (x_σ)_v - (x_σ)_u / 2 - (x_σ)_v / 2)`. -/
theorem edgeFourierDiff_sym2_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (he : s(u, v) ∈ G.edgeSet) (σ : Finset V) :
    edgeFourierDiff G ⟨s(u, v), he⟩ σ =
      2 * (charVec σ u * charVec σ v - charVec σ u / 2 - charVec σ v / 2) := by
  classical
  have hneg := congrArg (fun f : EuclideanSpace ℝ (Finset V) ↦ f σ)
    (edgeIndicator_eq_neg_edgeFourierDiff G ⟨s(u, v), he⟩)
  simp only [WithLp.ofLp_neg, Pi.neg_apply, edgeIndicator_apply, sym2_mem_cutMap_iff] at hneg
  have hadj : G.Adj u v := he
  by_cases hu : u ∈ σ <;> by_cases hv : v ∈ σ <;>
    simp only [charVec_apply, hadj, hu, hv, ↓reduceIte, true_and, iff_true, iff_false,
      not_true_eq_false, not_false_eq_true] at hneg ⊢ <;>
    linarith

private lemma moebiusBasis_edgeVertices_sub_half_sum_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    moebiusBasis (edgeVertices e.1) -
      (1 / 2 : ℝ) • ∑ k ∈ edgeVertices e.1, moebiusBasis {k} =
        (1 / 2 : ℝ) • edgeFourierDiff G e := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he
    ext σ
    rw [edgeVertices_sym2, Finset.sum_pair huv]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, moebiusBasis_pair_apply, moebiusBasis_singleton_apply,
      edgeFourierDiff_sym2_apply G he σ]
    ring

/-- Rewriting a singleton-plus-edge Möbius expansion satisfying the vertex balance equations
`2 T̃({i}) + ∑_{j ∼ i} T̃({i, j}) = 0` as `∑_{e ∈ E} (T̃(e) / 2) χ̂_e`. -/
theorem eq_sum_half_moebiusCoeff_smul_edgeFourierDiff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {T : EuclideanSpace ℝ (Finset V)}
    (hexp : T = (∑ i : V, moebiusCoeff T {i} • moebiusBasis {i}) +
      ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) • moebiusBasis (edgeVertices e.1))
    (hbal : ∀ i : V,
      2 * moebiusCoeff T {i} + ∑ j ∈ Finset.univ.filter (G.Adj i ·), moebiusCoeff T {i, j} = 0) :
    T = ∑ e : G.edgeSet, (moebiusCoeff T (edgeVertices e.1) / 2) • edgeFourierDiff G e := by
  have hsing : ∀ i : V,
      moebiusCoeff T {i} • moebiusBasis {i} =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ edgeVertices e.1),
          (-(1 / 2 : ℝ) * moebiusCoeff T (edgeVertices e.1)) • moebiusBasis {i} := by
    intro i
    have hi := hbal i
    rw [sum_filter_adj_moebiusCoeff_eq] at hi
    have hci : moebiusCoeff T {i} =
        -(1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ i ∈ edgeVertices e.1),
          moebiusCoeff T (edgeVertices e.1) := by
      linarith
    rw [hci, Finset.mul_sum, Finset.sum_smul]
  have hswap : (∑ i : V, moebiusCoeff T {i} • moebiusBasis {i}) =
      ∑ e : G.edgeSet, moebiusCoeff T (edgeVertices e.1) •
        (-(1 / 2 : ℝ) • ∑ i ∈ edgeVertices e.1, moebiusBasis {i}) := by
    simp_rw [hsing, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hfilt : (∑ i : V, if i ∈ edgeVertices e.1 then
          (-(1 / 2 : ℝ) * moebiusCoeff T (edgeVertices e.1)) • moebiusBasis {i} else 0) =
        ∑ i ∈ edgeVertices e.1,
          (-(1 / 2 : ℝ) * moebiusCoeff T (edgeVertices e.1)) • moebiusBasis {i} := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hfilt, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  conv_lhs => rw [hexp, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hcomb : moebiusCoeff T (edgeVertices e.1) •
        (-(1 / 2 : ℝ) • ∑ i ∈ edgeVertices e.1, moebiusBasis {i}) +
      moebiusCoeff T (edgeVertices e.1) • moebiusBasis (edgeVertices e.1) =
      moebiusCoeff T (edgeVertices e.1) •
        (moebiusBasis (edgeVertices e.1) -
          (1 / 2 : ℝ) • ∑ i ∈ edgeVertices e.1, moebiusBasis {i}) := by
    rw [← smul_add, neg_smul, sub_eq_add_neg, add_comm]
  rw [hcomb, moebiusBasis_edgeVertices_sub_half_sum_singleton, smul_smul]
  congr 1
  ring

/-- Explicit expansion of any `T ∈ (infoSubspace G)ᗮ` as a linear combination of the edge Fourier
difference vectors `χ̂_e`: `T = ∑_{e ∈ E} (T̃(e) / 2) • χ̂_e`. -/
theorem eq_sum_edgeFourierDiff_of_mem_orthogonal_infoSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : EuclideanSpace ℝ (Finset V)} (hT : T ∈ (infoSubspace G)ᗮ) :
    T = ∑ e : G.edgeSet, (moebiusCoeff T (edgeVertices e.1) / 2) • edgeFourierDiff G e := by
  classical
  have horth := (Submodule.mem_orthogonal (infoSubspace G) T).mp hT
  have h0 : moebiusCoeff T ∅ = 0 :=
    moebiusCoeff_empty_eq_zero_of_inner_emptyInfoVec (horth _ (emptyInfoVec_mem_infoSubspace G))
  have hge3 : ∀ η : Finset V, 3 ≤ η.card → moebiusCoeff T η = 0 :=
    fun η hη ↦ moebiusCoeff_eq_zero_of_three_le_card hT hη
  have hnoadj : ∀ u v : V, u ≠ v → ¬G.Adj u v → moebiusCoeff T {u, v} = 0 := by
    intro u v huv hnadj
    refine moebiusCoeff_pair_eq_zero_of_inner_mutualInfoVec h0 huv (horth _ ?_)
    refine mutualInfoVec_mem_infoSubspace G (Finset.disjoint_singleton.mpr huv) ?_
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hnadj
  exact eq_sum_half_moebiusCoeff_smul_edgeFourierDiff G
    (eq_sum_singleton_add_sum_edge_moebiusBasis G h0 hge3 hnoadj)
    (two_mul_moebiusCoeff_singleton_add_sum_adj_eq_zero G hT)

/-- Orthogonal-complement inclusion `(𝒯_G^*)^⊥ ≤ 𝒯_G^⊥`. -/
theorem orthogonal_infoSubspace_le_orthogonal_safeSubspace {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (infoSubspace G)ᗮ ≤ (safeSubspace G)ᗮ := by
  classical
  intro T hT
  rw [← span_edgeFourierDiff_eq_orthogonal,
    eq_sum_edgeFourierDiff_of_mem_orthogonal_infoSubspace G hT]
  exact Submodule.sum_smul_mem _ _ fun e _ ↦ Submodule.subset_span ⟨e, rfl⟩

/-- Orthogonal-complement inclusion `(𝒯_G^*)^⊥ ≤ (ker ℰ)^⊥`. -/
theorem orthogonal_infoSubspace_le_orthogonal_ker_cutLinearMap {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (infoSubspace G)ᗮ ≤ (LinearMap.ker (cutLinearMap G))ᗮ := by
  rw [← safeSubspace_eq_ker_cutLinearMap]
  exact orthogonal_infoSubspace_le_orthogonal_safeSubspace G

/-- The span `𝒯_G^*` of the four information-theoretic generator classes equals the
codimension-one safe subspace `𝒯_G`. -/
theorem infoSubspace_eq_safeSubspace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    infoSubspace G = safeSubspace G := by
  refine le_antisymm (infoSubspace_le_safeSubspace G) ?_
  have hle := Submodule.orthogonal_le (orthogonal_infoSubspace_le_orthogonal_safeSubspace G)
  simpa only [Submodule.orthogonal_orthogonal] using hle

/-- The span `𝒯_G^*` of the four information-theoretic generator classes equals `ker ℰ`. -/
theorem infoSubspace_eq_ker_cutLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    infoSubspace G = LinearMap.ker (cutLinearMap G) := by
  rw [infoSubspace_eq_safeSubspace, safeSubspace_eq_ker_cutLinearMap]

end MoebiusOrthogonalComplement

end Papers.arxiv_2508_21276
