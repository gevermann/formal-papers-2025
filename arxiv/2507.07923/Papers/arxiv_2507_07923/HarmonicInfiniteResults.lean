module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabhat Tamrakar, Bismark Bimpong, S. K.
   Katiyar, Sayandip Pandit, Mrinal Kanti Roychowdhury, "Optimal Sets and Quantization Errors
   under Geometric Constraints for Discrete Distributions", arXiv:2507.07923v2,
   https://arxiv.org/abs/2507.07923v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_07923.Basic
public import Papers.arxiv_2507_07923.RealQuantization
public import Papers.arxiv_2507_07923.HarmonicInfinite
public import Papers.arxiv_2507_07923.HarmonicInfiniteTail
public import Papers.arxiv_2507_07923.HarmonicInfiniteCluster
public import Papers.arxiv_2507_07923.HarmonicInfiniteOpt
public import Papers.arxiv_2507_07923.HarmonicInfiniteMain

/-!
# Dyadic Harmonic Distribution: Main Triangle Results & Errata (`§5.2`)

This module exposes the complete user-facing results of Section 5.2 of Tamrakar,
Bimpong, Katiyar, Pandit, and Roychowdhury (*"Optimal Sets and Quantization Errors under Geometric
Constraints for Discrete Distributions"*, `arXiv:2507.07923v2`), built on the universal constrained
and unconstrained classifications in `HarmonicInfiniteOpt` and `HarmonicInfiniteMain`:

- **Note `\label{note11}` & Equation `\label{eq1}`**: `harmTriR1`, `harmTriR2`, `harmTriR1Sub`,
  `harmTriR2Sub`, `harmU1`, `harmU2`, and their bijections onto `[0, 1]`.
- **Repaired Proposition `\label{propim}` & Equation `\label{eqim}`**: `HarmTriSideAligned`,
  `harmPropim_iff`, `harmTri_eqim`, and disproof `harmPropim_paper_counterexample`.
- **Proposition `\label{propD2}` & Remark**: `harmTri_error_two`, `harmTri_opt_two`,
  `harmTri_rem_two`.
- **Lemma `\label{lemma22}`**: `harmTri_inter_both_nonempty`.
- **Proposition `\label{propD3}` & Remark**: `harmTri_error_three`, `harmTri_opt_three`,
  `harmTri_rem_three`.
- **Lemma `\label{lemmaIm}`**: `harmTri_inter_right_card`.
- **Remark `\label{rem45}` & Equation `\label{eqM1}`**: `harmTri_rem45`.
- **Repaired universal Theorem `\label{theo1}` (resolving `n ≥ 2001`)**: `harmTri_theo1` and
  disproof `harmTri_theo1_paper_counterexample`.
-/

open MeasureTheory Filter Topology Set

@[expose] public section

namespace Papers.arxiv_2507_07923

/-! ### 1. Note `\label{note11}` and Equation `\label{eq1}`: `R₁`, `R₂`, `U₁`, `U₂` -/

/-- Right side `R₁ = BC = {(x, √3 (1 - x)) : 1/2 ≤ x ≤ 1}` of the unit-base triangle. -/
noncomputable def harmTriR1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  triRightSide 0 1

/-- Definitional equation for `harmTriR1`. -/
theorem harmTriR1_def : harmTriR1 = triRightSide 0 1 :=
  rfl

/-- Left side `R₂ = AC = {(x, √3 x) : 0 ≤ x ≤ 1/2}` of the unit-base triangle. -/
noncomputable def harmTriR2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  triLeftSide 0 1

/-- Definitional equation for `harmTriR2`. -/
theorem harmTriR2_def : harmTriR2 = triLeftSide 0 1 :=
  rfl

/-- Active right subsegment `R₁⁽¹⁾ = {(x, √3 (1 - x)) : 3/4 ≤ x ≤ 1}`. -/
noncomputable def harmTriR1Sub : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 3 / 4 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 ∧ p.ofLp 1 = Real.sqrt 3 * (1 - p.ofLp 0)}

/-- Definitional equation for `harmTriR1Sub`. -/
theorem harmTriR1Sub_def :
    harmTriR1Sub =
      {p | 3 / 4 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 ∧ p.ofLp 1 = Real.sqrt 3 * (1 - p.ofLp 0)} :=
  rfl

/-- Active left subsegment `R₂⁽²⁾ = {(x, √3 x) : 0 ≤ x ≤ 1/4}`. -/
noncomputable def harmTriR2Sub : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 / 4 ∧ p.ofLp 1 = Real.sqrt 3 * p.ofLp 0}

/-- Definitional equation for `harmTriR2Sub`. -/
theorem harmTriR2Sub_def :
    harmTriR2Sub =
      {p | 0 ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ 1 / 4 ∧ p.ofLp 1 = Real.sqrt 3 * p.ofLp 0} :=
  rfl

/-- Orthogonal lifting map `U₁(x) = ((3 + x)/4, √3 (1 - x)/4)` from `[0, 1]` to `R₁⁽¹⁾`. -/
noncomputable def harmU1 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  triRightPt 1 x

/-- Definitional equation for `harmU1`. -/
theorem harmU1_def (x : ℝ) : harmU1 x = triRightPt 1 x :=
  rfl

/-- Orthogonal lifting map `U₂(x) = (x/4, √3 x/4)` from `[0, 1]` to `R₂⁽²⁾`. -/
noncomputable def harmU2 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  triLeftPt 0 x

/-- Definitional equation for `harmU2`. -/
theorem harmU2_def (x : ℝ) : harmU2 x = triLeftPt 0 x :=
  rfl

/-- `U₁` maps `[0, 1]` bijectively onto `R₁⁽¹⁾` and `U₂` maps `[0, 1]` bijectively onto `R₂⁽²⁾`,
both inverted by `harmTriPullback`. -/
theorem harmTri_note11_bijections :
    Set.BijOn harmU1 (Set.Icc 0 1) harmTriR1Sub ∧
    Set.BijOn harmU2 (Set.Icc 0 1) harmTriR2Sub ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, harmTriPullback (harmU1 x) = x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, harmTriPullback (harmU2 x) = x) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [harmTriR1Sub_def, harmU1_def]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  · intro x _ y _ hxy
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) hxy
    simp only [harmU1_def, triRightPt_ofLp_zero] at h0
    linarith
  · intro p hp
    rw [harmTriR1Sub_def] at hp
    refine ⟨4 * p.ofLp 0 - 3, ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ?_⟩
    rw [harmU1_def, triRightPt_def]
    conv_rhs => rw [← mkPlane_ofLp p]
    rw [mkPlane_eq_iff]
    refine ⟨by ring, ?_⟩
    rw [hp.2.2]; ring
  · intro x hx
    rw [harmTriR2Sub_def, harmU2_def]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  · intro x _ y _ hxy
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) hxy
    simp only [harmU2_def, triLeftPt_ofLp_zero] at h0
    linarith
  · intro p hp
    rw [harmTriR2Sub_def] at hp
    refine ⟨4 * p.ofLp 0, ⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ?_⟩
    rw [harmU2_def, triLeftPt_def]
    conv_rhs => rw [← mkPlane_ofLp p]
    rw [mkPlane_eq_iff]
    refine ⟨by ring, ?_⟩
    rw [hp.2.2]; ring
  · intro x hx
    rw [harmU1_def]
    exact harmTriPullback_triRightPt (by linarith [hx.1])
  · intro x hx
    rw [harmU2_def]
    exact harmTriPullback_triLeftPt (by linarith [hx.2])

private theorem harmClusterAv_pair_mem_Ioo_res {n : ℕ} (hn : 6 ≤ n) :
    0 < harmClusterAv (n - 1) n ∧ harmClusterAv (n - 1) n < 1 / 2 := by
  have hcl := harmClusterAv_pair (k := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hcl
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
  have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1p : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : 0 < 3 * ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) :=
    mul_pos (mul_pos (by norm_num) hn1p) (by linarith)
  rw [hcl, hsub]
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_div_iff₀ hden (by norm_num)]
  nlinarith

/-- Every constrained optimal `n`-point set on `harmTriSet` (`n ≥ 1`) lies inside
`R₁⁽¹⁾ ∪ R₂⁽²⁾`. -/
theorem harmTri_opt_subset_subsegments {n : ℕ} (hn : 1 ≤ n)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hopt : IsConstrainedOptimalSet harmMeasure harmTriSet n γ) :
    (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriR1Sub ∪ harmTriR2Sub := by
  have hmemU1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → triRightPt 1 t ∈ harmTriR1Sub := fun h0 h1 ↦ by
    rw [harmTriR1Sub_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hmemU2 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → triLeftPt 0 t ∈ harmTriR2Sub := fun h0 h1 ↦ by
    rw [harmTriR2Sub_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmTri_opt_one] at hopt
    subst hopt
    intro p hp
    rw [Finset.coe_singleton, mem_singleton_iff] at hp
    subst hp
    exact Or.inl (hmemU1 (by linarith [harmTri_half_lt_log2])
      (by linarith [harmTri_two_mul_log2_lt]))
  · rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 hn2] at hopt
    rcases hopt with rfl | ⟨hn3, rfl⟩
    · intro p hp
      rw [Finset.mem_coe, harmTriSet1_def, ite_eq_right (by omega)] at hp
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton] at hp
        rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
        · exact Or.inl (hmemU1 zero_le_one le_rfl)
        · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          exact Or.inr (hmemU2 (by positivity) (div_le_one_of_le₀ hjR (by positivity)))
        · have hlt := harmTailAv_lt_one_div_opt hn
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact Or.inr (hmemU2 (harmTailAv_pos_opt hn).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)]))
      · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
        · exact Or.inl (hmemU1 zero_le_one le_rfl)
        · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          exact Or.inr (hmemU2 (by positivity) (div_le_one_of_le₀ hjR (by positivity)))
        · obtain ⟨h0, hhalf⟩ := harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)
          exact Or.inr (hmemU2 h0.le (by linarith))
        · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact Or.inr (hmemU2 (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)]))
    · intro p hp
      rw [Finset.mem_coe, harmTriSet2_def] at hp
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
        · exact Or.inl (hmemU1 zero_le_one le_rfl)
        · exact Or.inl (hmemU1 (by norm_num) (by norm_num))
        · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          exact Or.inr (hmemU2 (by positivity) (div_le_one_of_le₀ hjR (by positivity)))
        · have hlt := harmTailAv_lt_one_div_opt hn
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact Or.inr (hmemU2 (harmTailAv_pos_opt hn).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)]))
      · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
        · exact Or.inl (hmemU1 zero_le_one le_rfl)
        · exact Or.inl (hmemU1 (by norm_num) (by norm_num))
        · have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          exact Or.inr (hmemU2 (by positivity) (div_le_one_of_le₀ hjR (by positivity)))
        · obtain ⟨h0, hhalf⟩ := harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)
          exact Or.inr (hmemU2 h0.le (by linarith))
        · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact Or.inr (hmemU2 (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)]))

/-! ### 2. Repaired Proposition `\label{propim}`, Equation `\label{eqim}`, and Counterexample -/

/-- Side-alignment condition for lifting 1D codebooks to `harmTriSet`:
for `γ ⊆ R₁⁽¹⁾ ∪ R₂⁽²⁾` of size `n ≥ 1`, every point lies on `R₁⁽¹⁾` when `n = 1`, and for `n ≥ 2`
every point on `R₁⁽¹⁾` has pullback `1` (or `1 / 2` when `n ≥ 3`) while every point on `R₂⁽²⁾` has
pullback `≤ 1 / 2`. -/
def HarmTriSideAligned (n : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriR1Sub ∪ harmTriR2Sub ∧
  (n = 1 → (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriR1Sub) ∧
  (2 ≤ n → ∀ p ∈ γ,
    (p ∈ harmTriR1Sub → harmTriPullback p = 1 ∨ (3 ≤ n ∧ harmTriPullback p = 1 / 2)) ∧
    (p ∈ harmTriR2Sub → harmTriPullback p ≤ 1 / 2))

/-- Definitional equation for `HarmTriSideAligned`. -/
theorem harmTriSideAligned_def (n : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    HarmTriSideAligned n γ ↔
      (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriR1Sub ∪ harmTriR2Sub ∧
      (n = 1 → (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ harmTriR1Sub) ∧
      (2 ≤ n → ∀ p ∈ γ,
        (p ∈ harmTriR1Sub → harmTriPullback p = 1 ∨ (3 ≤ n ∧ harmTriPullback p = 1 / 2)) ∧
        (p ∈ harmTriR2Sub → harmTriPullback p ≤ 1 / 2)) :=
  Iff.rfl

private theorem harmTriR1Sub_disjoint_harmTriR2Sub :
    Disjoint harmTriR1Sub harmTriR2Sub := by
  rw [Set.disjoint_left]
  intro p h1 h2
  rw [harmTriR1Sub_def] at h1
  rw [harmTriR2Sub_def] at h2
  linarith [h1.1, h2.2.1]

private theorem mem_harmTriR1Sub_eq_triRightPt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ harmTriR1Sub) : p = triRightPt 1 (harmTriPullback p) := by
  have hsub : p ∈ harmTriSet := Or.inl ⟨by linarith [hp.1], hp.2.1, hp.2.2⟩
  exact eq_triRightPt_of_mem_harmTriSet hsub (by linarith [hp.1])

private theorem mem_harmTriR2Sub_eq_triLeftPt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ harmTriR2Sub) : p = triLeftPt 0 (harmTriPullback p) := by
  have hsub : p ∈ harmTriSet := Or.inr ⟨hp.1, by linarith [hp.2.1], by rw [hp.2.2]; ring⟩
  exact eq_triLeftPt_of_mem_harmTriSet hsub (by linarith [hp.2.1])

/-- For `n ≥ 1` and `γ` of cardinality `n`, `γ` is a constrained optimal `n`-point set on
`harmTriSet` if and only if `γ` satisfies `HarmTriSideAligned n γ` and its pullback image
`γ.image harmTriPullback` is an unconstrained optimal `n`-mean set for `harmMeasureℝ`. -/
theorem harmPropim_iff {n : ℕ} (hn : 1 ≤ n) {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : γ.card = n) :
    IsConstrainedOptimalSet harmMeasure harmTriSet n γ ↔
      HarmTriSideAligned n γ ∧
        IsUnconstrainedOptimalSet harmMeasureℝ n (γ.image harmTriPullback) := by
  constructor
  · intro hopt
    have hsub_seg := harmTri_opt_subset_subsegments hn hopt
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [harmTri_opt_one] at hopt
      subst hopt
      refine ⟨⟨hsub_seg, fun _ ↦ ?_, fun h ↦ absurd h (by omega)⟩, ?_⟩
      · intro p hp
        rw [Finset.coe_singleton, mem_singleton_iff] at hp
        subst hp
        rw [harmTriR1Sub_def]
        refine ⟨?_, ?_, ?_⟩ <;> simp <;>
          linarith [harmTri_half_lt_log2, harmTri_two_mul_log2_lt]
      · rw [harmUnconstrained_opt_all le_rfl, Finset.image_singleton,
          harmTriPullback_triRightPt (by linarith [harmTri_half_lt_log2]),
          canonRealSet_def, ite_eq_left le_rfl, harmTailAv_one]
    · rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 hn2] at hopt
      rcases hopt with rfl | ⟨hn3, rfl⟩
      · refine ⟨⟨hsub_seg, fun h ↦ absurd h (by omega), fun _ p hp ↦ ?_⟩, ?_⟩
        · refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
          · rw [harmTriSet1_def, ite_eq_right (by omega)] at hp
            by_cases hn5 : n ≤ 5
            · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_singleton] at hp
              rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
              · left; simp
              · exfalso
                have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
                have h1j : (j : ℝ)⁻¹ ≤ 1 / 2 := by
                  simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hjR
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hlt := harmTailAv_lt_one_div_opt hn
                have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                have h0 := hp1.1; simp at h0; linarith
            · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
              · left; simp
              · exfalso
                have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
                have h1j : (j : ℝ)⁻¹ ≤ 1 / 2 := by
                  simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hjR
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hcl_lt := (harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
                have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
                push_cast at hlt
                have h0 := hp1.1; simp at h0
                linarith [div_le_one_of_le₀ hnR (by positivity)]
          · rw [harmTriSet1_def, ite_eq_right (by omega)] at hp
            by_cases hn5 : n ≤ 5
            · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_singleton] at hp
              rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
                have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
                rw [harmTriPullback_triLeftPt (by linarith)]; exact h1j
              · have hlt := harmTailAv_lt_one_div_opt hn
                have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
            · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
                have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
                rw [harmTriPullback_triLeftPt (by linarith)]; exact h1j
              · have hcl_lt := (harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
              · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
                have hnR : (2 : ℝ) ≤ (n : ℝ) + 1 := by
                  have : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
                  linarith
                push_cast at hlt
                have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
        · rw [harmTriSet1_image_pullback hn2, harmUnconstrained_opt_all hn]
      · refine ⟨⟨hsub_seg, fun h ↦ absurd h (by omega), fun _ p hp ↦ ?_⟩, ?_⟩
        · refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
          · rw [harmTriSet2_def] at hp
            by_cases hn5 : n ≤ 5
            · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
              · left; simp
              · right; exact ⟨hn3, harmTriPullback_triRightPt (by norm_num)⟩
              · exfalso
                have hjR : (2 : ℝ) ≤ j := by
                  exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
                have h1j : (j : ℝ)⁻¹ ≤ 1 / 2 := by
                  simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hjR
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hlt := harmTailAv_lt_one_div_opt hn
                have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                have h0 := hp1.1; simp at h0; linarith
            · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
              · left; simp
              · right; exact ⟨hn3, harmTriPullback_triRightPt (by norm_num)⟩
              · exfalso
                have hjR : (2 : ℝ) ≤ j := by
                  exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
                have h1j : (j : ℝ)⁻¹ ≤ 1 / 2 := by
                  simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hjR
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hcl_lt := (harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2
                have h0 := hp1.1; simp at h0; linarith
              · exfalso
                have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
                have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
                push_cast at hlt
                have h0 := hp1.1; simp at h0
                linarith [div_le_one_of_le₀ hnR (by positivity)]
          · rw [harmTriSet2_def] at hp
            by_cases hn5 : n ≤ 5
            · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · have hjR : (2 : ℝ) ≤ j := by
                  exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
                have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
                rw [harmTriPullback_triLeftPt (by linarith)]; exact h1j
              · have hlt := harmTailAv_lt_one_div_opt hn
                have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
            · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · exfalso; have h0 := hp2.2.1; simp at h0; linarith
              · have hjR : (2 : ℝ) ≤ j := by
                  exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
                have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
                rw [harmTriPullback_triLeftPt (by linarith)]; exact h1j
              · have hcl_lt := (harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
              · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
                have hnR : (2 : ℝ) ≤ (n : ℝ) + 1 := by
                  have : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
                  linarith
                push_cast at hlt
                have h1n : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
                rw [harmTriPullback_triLeftPt (by linarith)]; linarith
        · rw [harmTriSet2_image_pullback hn3, harmUnconstrained_opt_all hn]
  · rintro ⟨⟨hsub_seg, h1seg, h2seg⟩, huopt⟩
    rw [harmUnconstrained_opt_all hn] at huopt
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [harmTri_opt_one]
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hcard
      have hp1 : p ∈ harmTriR1Sub := h1seg rfl (Finset.mem_singleton_self p)
      have hpull : harmTriPullback p = Real.log 2 := by
        rw [Finset.image_singleton, canonRealSet_def, ite_eq_left le_rfl, harmTailAv_one] at huopt
        exact Finset.singleton_injective huopt
      rw [mem_harmTriR1Sub_eq_triRightPt hp1, hpull]
    · rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 hn2]
      have hmem_of_lt : ∀ b ∈ canonRealSet n, b < 1 / 2 → triLeftPt 0 b ∈ γ := by
        intro b hb hlt
        rw [← huopt, Finset.mem_image] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        rcases hsub_seg hp with hp1 | hp2
        · rcases (h2seg hn2 p hp).1 hp1 with h1 | ⟨_, hhalf⟩ <;> linarith
        · rw [← mem_harmTriR2Sub_eq_triLeftPt hp2]; exact hp
      have hr1 : triRightPt 1 1 ∈ γ := by
        have h1mem : (1 : ℝ) ∈ canonRealSet n := by
          rw [canonRealSet_def, ite_eq_right (by omega)]
          by_cases hn5 : n ≤ 5
          · rw [ite_eq_left hn5]
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by norm_num⟩)
          · rw [ite_eq_right hn5]
            exact Finset.mem_union_left _ (Finset.mem_image.2
              ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by norm_num⟩)
        rw [← huopt, Finset.mem_image] at h1mem
        obtain ⟨p, hp, hpeq⟩ := h1mem
        rcases hsub_seg hp with hp1 | hp2
        · rw [mem_harmTriR1Sub_eq_triRightPt hp1, hpeq] at hp; exact hp
        · exfalso; have := (h2seg hn2 p hp).2 hp2; linarith
      by_cases hhalf_r : triRightPt 1 (1 / 2) ∈ γ
      · have hn3 : 3 ≤ n := by
          rcases (h2seg hn2 _ hhalf_r).1 (by
            rw [harmTriR1Sub_def]
            refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring_nf <;> norm_num) with h1 | ⟨h3, _⟩
          · rw [harmTriPullback_triRightPt (by norm_num)] at h1; norm_num at h1
          · exact h3
        right; refine ⟨hn3, ?_⟩
        have hsub2 : harmTriSet2 n ⊆ γ := by
          intro q hq
          rw [harmTriSet2_def] at hq
          by_cases hn5 : n ≤ 5
          · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
            · exact hr1
            · exact hhalf_r
            · have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
              refine hmem_of_lt (1 / (j : ℝ)) ?_
                (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
              exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨j, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega,
                  (Finset.mem_Icc.1 hj).2⟩, rfl⟩)
            · have hlt := harmTailAv_lt_one_div_opt hn
              have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
              have h1n := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
                (by linarith : (2 : ℝ) < n)
              refine hmem_of_lt (harmTailAv n) ?_ (by linarith)
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
            · exact hr1
            · exact hhalf_r
            · have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
              refine hmem_of_lt (1 / (j : ℝ)) ?_
                (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨j, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega,
                  (Finset.mem_Icc.1 hj).2⟩, rfl⟩)
            · refine hmem_of_lt (harmClusterAv (n - 1) n) ?_
                (harmClusterAv_pair_mem_Ioo_res (by omega)).2
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
              have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
              have h1n := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
                (by linarith : (2 : ℝ) < (n : ℝ) + 1)
              push_cast at hlt
              refine hmem_of_lt (harmTailAv (n + 1)) ?_ (by linarith)
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact (Finset.eq_of_subset_of_card_le hsub2
          (hcard.trans (harmTriSet2_card hn3).symm).le).symm
      · left
        have hsub1 : harmTriSet1 n ⊆ γ := by
          intro q hq
          rw [harmTriSet1_def, ite_eq_right (by omega)] at hq
          by_cases hn5 : n ≤ 5
          · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hq
            rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl
            · exact hr1
            · rcases eq_or_lt_of_le (Finset.mem_Icc.1 hj).1 with rfl | hj3
              · have hhalf_mem : (1 / 2 : ℝ) ∈ canonRealSet n := by
                  rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
                  exact Finset.mem_union_left _ (Finset.mem_image.2
                    ⟨2, Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hj).2⟩, by norm_num⟩)
                rw [← huopt, Finset.mem_image] at hhalf_mem
                obtain ⟨p, hp, hpeq⟩ := hhalf_mem
                rcases hsub_seg hp with hp1 | hp2
                · exfalso
                  have heq : p = triRightPt 1 (1 / 2) :=
                    (mem_harmTriR1Sub_eq_triRightPt hp1).trans (by rw [hpeq])
                  exact hhalf_r (heq ▸ hp)
                · have heq : p = triLeftPt 0 (1 / 2) :=
                    (mem_harmTriR2Sub_eq_triLeftPt hp2).trans (by rw [hpeq])
                  norm_num; exact heq ▸ hp
              · have hj3R : (3 : ℝ) ≤ j := by exact_mod_cast hj3
                refine hmem_of_lt (1 / (j : ℝ)) ?_
                  (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
                rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
                exact Finset.mem_union_left _ (Finset.mem_image.2
                  ⟨j, Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hj).2⟩, rfl⟩)
            · have hlt_half : harmTailAv n < 1 / 2 := by
                rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
                · rw [harmTailAv_two]; linarith [harmTri_two_mul_log2_lt]
                · have hlt := harmTailAv_lt_one_div_opt hn
                  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
                  have h1n := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
                    (by linarith : (2 : ℝ) < n)
                  linarith
              refine hmem_of_lt (harmTailAv n) ?_ hlt_half
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left hn5]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
            · exact hr1
            · rcases eq_or_lt_of_le (Finset.mem_Icc.1 hj).1 with rfl | hj3
              · have hhalf_mem : (1 / 2 : ℝ) ∈ canonRealSet n := by
                  rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
                  exact Finset.mem_union_left _ (Finset.mem_image.2
                    ⟨2, Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hj).2⟩, by norm_num⟩)
                rw [← huopt, Finset.mem_image] at hhalf_mem
                obtain ⟨p, hp, hpeq⟩ := hhalf_mem
                rcases hsub_seg hp with hp1 | hp2
                · exfalso
                  have heq : p = triRightPt 1 (1 / 2) :=
                    (mem_harmTriR1Sub_eq_triRightPt hp1).trans (by rw [hpeq])
                  exact hhalf_r (heq ▸ hp)
                · have heq : p = triLeftPt 0 (1 / 2) :=
                    (mem_harmTriR2Sub_eq_triLeftPt hp2).trans (by rw [hpeq])
                  norm_num; exact heq ▸ hp
              · have hj3R : (3 : ℝ) ≤ j := by exact_mod_cast hj3
                refine hmem_of_lt (1 / (j : ℝ)) ?_
                  (one_div_lt_one_div_of_lt (by norm_num) (by linarith))
                rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
                exact Finset.mem_union_left _ (Finset.mem_image.2
                  ⟨j, Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Icc.1 hj).2⟩, rfl⟩)
            · refine hmem_of_lt (harmClusterAv (n - 1) n) ?_
                (harmClusterAv_pair_mem_Ioo_res (by omega)).2
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
              have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
              have h1n := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
                (by linarith : (2 : ℝ) < (n : ℝ) + 1)
              push_cast at hlt
              refine hmem_of_lt (harmTailAv (n + 1)) ?_ (by linarith)
              rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_right hn5]
              exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact (Finset.eq_of_subset_of_card_le hsub1
          (hcard.trans (harmTriSet1_card hn).symm).le).symm

/-- Exact cluster/tail orthogonal identity relating the constrained distortion error `Q_n^{(c)}`
to the unconstrained error `Q_n^{(u)}` plus the perpendicular-squared offset
`(3 / 4) * ∑ W_j (1 - Av_j)^2` on `R₁` and `(3 / 4) * ∑ W_j Av_j^2` on `R₂`, stated both for
arbitrary clusters/tails and for `Q_n^{(c)}`. -/
theorem harmTri_eqim :
    (∀ (lo hi : ℕ), lo ≤ hi →
      (∑ m ∈ Finset.Icc lo hi,
        (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (harmU1 (harmClusterAv lo hi))) =
        harmClusterEr lo hi +
          (3 / 4 : ℝ) * harmClusterWeight lo hi * (1 - harmClusterAv lo hi) ^ 2) ∧
    (∀ (lo hi : ℕ), lo ≤ hi →
      (∑ m ∈ Finset.Icc lo hi,
        (1 / 2 : ℝ) ^ m * sqDistReal (1 / (m : ℝ)) (harmU2 (harmClusterAv lo hi))) =
        harmClusterEr lo hi +
          (3 / 4 : ℝ) * harmClusterWeight lo hi * (harmClusterAv lo hi) ^ 2) ∧
    (∀ (k : ℕ), 1 ≤ k →
      (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) *
        sqDistReal (1 / ((j : ℝ) + k)) (harmU1 (harmTailAv k))) =
        harmTailEr k + (3 / 4 : ℝ) * harmTailWeight k * (1 - harmTailAv k) ^ 2) ∧
    (∀ (k : ℕ), 1 ≤ k →
      (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + k) *
        sqDistReal (1 / ((j : ℝ) + k)) (harmU2 (harmTailAv k))) =
        harmTailEr k + (3 / 4 : ℝ) * harmTailWeight k * (harmTailAv k) ^ 2) ∧
    (∀ n, 2 ≤ n →
      constrainedQuantizationError harmMeasure harmTriSet n =
        unconstrainedQuantizationError harmMeasureℝ n +
          (if n ≤ 5 then
            (3 / 4 : ℝ) * ((∑ j ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
              harmTailWeight n * (harmTailAv n) ^ 2)
          else
            (3 / 4 : ℝ) * ((∑ j ∈ Finset.Icc 2 (n - 2), (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
              ((1 / 2 : ℝ) ^ (n - 1) + (1 / 2 : ℝ) ^ n) * (harmClusterAv (n - 1) n) ^ 2 +
              harmTailWeight (n + 1) * (harmTailAv (n + 1)) ^ 2))) := by
  refine ⟨fun _ _ h ↦ sum_harmCluster_sqDistReal_triRightPt h,
    fun _ _ h ↦ sum_harmCluster_sqDistReal_triLeftPt h,
    fun _ h ↦ tsum_harmTail_sqDistReal_triRightPt h,
    fun _ h ↦ tsum_harmTail_sqDistReal_triLeftPt h, fun n hn ↦ ?_⟩
  rw [harmTri_error_all (by omega), harmUnconstrained_error_all (by omega),
    harmTriErr_def, canonRealErr_def, ite_eq_right (by omega : ¬ n ≤ 1)]
  by_cases hn5 : n ≤ 5
  · rw [ite_eq_left hn5, ite_eq_left hn5, ite_eq_left hn5]
  · rw [ite_eq_right hn5, ite_eq_right hn5, ite_eq_right hn5]

/-- Counterexample refuting an unaligned converse from unconstrained to constrained optimality:
placing `n = 1` on `R₂⁽²⁾` (`{U₂(log 2)}`) or placing both `n = 2` elements on `R₁⁽¹⁾`
(`{U₁(1), U₁(2 log 2 - 1)}`) yields sets in `R₁⁽¹⁾ ∪ R₂⁽²⁾` whose pullbacks are unconstrained
optimal `n`-mean sets, yet neither is a constrained optimal `n`-point set on `harmTriSet`. -/
theorem harmPropim_paper_counterexample :
    (let γ₁ : Finset (EuclideanSpace ℝ (Fin 2)) := {harmU2 (Real.log 2)};
      (γ₁ : Set _) ⊆ harmTriR1Sub ∪ harmTriR2Sub ∧ γ₁.card = 1 ∧
      IsUnconstrainedOptimalSet harmMeasureℝ 1 (γ₁.image harmTriPullback) ∧
      ¬ IsConstrainedOptimalSet harmMeasure harmTriSet 1 γ₁) ∧
    (let γ₂ : Finset (EuclideanSpace ℝ (Fin 2)) := {harmU1 1, harmU1 (harmTailAv 2)};
      (γ₂ : Set _) ⊆ harmTriR1Sub ∪ harmTriR2Sub ∧ γ₂.card = 2 ∧
      IsUnconstrainedOptimalSet harmMeasureℝ 2 (γ₂.image harmTriPullback) ∧
      ¬ IsConstrainedOptimalSet harmMeasure harmTriSet 2 γ₂) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hlog_pos : 0 < Real.log 2 := by linarith [harmTri_half_lt_log2]
    have hlog_lt1 : Real.log 2 < 1 := by linarith [harmTri_two_mul_log2_lt]
    refine ⟨?_, Finset.card_singleton _, ?_, ?_⟩
    · intro p hp
      rw [Finset.coe_singleton, mem_singleton_iff] at hp
      subst hp
      refine Or.inr ?_
      rw [harmTriR2Sub_def, harmU2_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
    · rw [Finset.image_singleton, harmU2_def, harmTriPullback_triLeftPt (by linarith),
        harmUnconstrained_opt_all le_rfl, canonRealSet_def, ite_eq_left le_rfl, harmTailAv_one]
    · rw [harmTri_opt_one]
      intro h
      have heq := Finset.singleton_injective h
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) heq
      simp only [harmU2_def, triLeftPt_ofLp_zero, triRightPt_ofLp_zero] at h0
      linarith
  · dsimp only
    have h2_pos : 0 < harmTailAv 2 := harmTailAv_pos_opt (by omega)
    have h2_lt1 : harmTailAv 2 < 1 := by
      have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ 2); norm_num at hlt; linarith
    have hne_pt : harmU1 1 ≠ harmU1 (harmTailAv 2) := fun heq ↦ by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) heq
      simp only [harmU1_def, triRightPt_ofLp_zero] at h0; linarith
    refine ⟨?_, Finset.card_pair hne_pt, ?_, ?_⟩
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Or.inl
          (by rw [harmTriR1Sub_def, harmU1_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num)
      · exact Or.inl
          (by rw [harmTriR1Sub_def, harmU1_def]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith)
    · rw [Finset.image_insert, Finset.image_singleton, harmU1_def, harmU1_def,
        harmTriPullback_triRightPt (by norm_num), harmTriPullback_triRightPt (by linarith),
        harmUnconstrained_opt_all (by omega), canonRealSet_def, ite_eq_right (by omega),
        ite_eq_left (by omega)]
      ext x; simp
    · rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 le_rfl]
      rintro (h | ⟨h3, _⟩)
      · have hmem : harmU1 (harmTailAv 2) ∈ harmTriSet1 2 :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [harmTriSet1_def, ite_eq_right (by omega), ite_eq_left (by omega)] at hmem
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
          Finset.mem_singleton] at hmem
        rcases hmem with heq | ⟨j, hj, _⟩ | heq
        · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) heq
          simp only [harmU1_def, triRightPt_ofLp_zero] at h0; linarith
        · omega
        · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) heq
          simp only [harmU1_def, triRightPt_ofLp_zero, triLeftPt_ofLp_zero] at h0; linarith
      · omega

/-! ### 3. Propositions `\label{propD2}`, `\label{lemmaIm}` -/

/-- Exact `2`nd constrained quantization error
`Q_2^{(c)} = π^2 / 12 + (-5 - 8 (log 2)^2 + log 16) / 8` on `harmTriSet`. -/
theorem harmTri_error_two :
    constrainedQuantizationError harmMeasure harmTriSet 2 =
      Real.pi ^ 2 / 12 + (-5 - 8 * (Real.log 2) ^ 2 + Real.log 16) / 8 := by
  rw [harmTri_error_all (by omega), harmTriErr_def, ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hIcc : Finset.Icc 2 (2 - 1) = ∅ := by decide
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num
  have hEr2 : harmTailEr 2 =
      Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 - 1 / 2 - (1 / 2 : ℝ) * (2 * Real.log 2 - 1) ^ 2 := by
    have h1 := harmTailEr_eq_succ (k := 1) le_rfl
    rw [harmTailEr_one, harmTailAv_two] at h1
    have h2 : harmTailEr 2 = harmTailEr 1 - (1 / 2 : ℝ) ^ 2 * (1 - (2 * Real.log 2 - 1)) ^ 2 := by
      have := harmTailEr_eq_succ (k := 1) le_rfl
      rw [harmTailAv_two] at this; norm_num at this; linarith
    rw [h2, harmTailEr_one]; ring
  rw [hIcc, Finset.sum_empty, zero_add, harmTailWeight_eq (by omega), harmTailAv_two, hEr2, hlog16]
  ring

/-- Unique constrained optimal `2`-point set
`{(1, 0), ((2 log 2 - 1)/4, √3 (2 log 2 - 1)/4)}` on `harmTriSet`. -/
theorem harmTri_opt_two (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure harmTriSet 2 γ ↔
      γ = {mkPlane 1 0,
        mkPlane ((2 * Real.log 2 - 1) / 4) (Real.sqrt 3 * (2 * Real.log 2 - 1) / 4)} := by
  rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 le_rfl]
  have hfalse : ¬ (3 ≤ 2 ∧ γ = harmTriSet2 2) := fun h ↦ by omega
  rw [or_iff_left hfalse, harmTriSet1_def, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hIcc : Finset.Icc 2 (2 - 1) = ∅ := by decide
  rw [hIcc, Finset.image_empty, Finset.empty_union, harmTailAv_two]
  have h1 : triRightPt 1 1 = mkPlane 1 0 := by rw [triRightPt_def, mkPlane_eq_iff]; norm_num
  have h2 : triLeftPt 0 (2 * Real.log 2 - 1) =
      mkPlane ((2 * Real.log 2 - 1) / 4) (Real.sqrt 3 * (2 * Real.log 2 - 1) / 4) := by
    rw [triLeftPt_def, mkPlane_eq_iff]; constructor <;> ring
  rw [h1, h2]

/-- Pulling back `harmTriSet1 2` yields the unique unconstrained optimal `2`-mean set
`{1, 2 log 2 - 1}`. -/
theorem harmTri_rem_two :
    (harmTriSet1 2).image harmTriPullback = {1, 2 * Real.log 2 - 1} ∧
      IsUnconstrainedOptimalSet harmMeasureℝ 2 {1, 2 * Real.log 2 - 1} := by
  have heq : canonRealSet 2 = {1, 2 * Real.log 2 - 1} := by
    rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left (by omega), harmTailAv_two]
    ext x; simp
  refine ⟨(harmTriSet1_image_pullback le_rfl).trans heq, ?_⟩
  rw [harmUnconstrained_opt_all (by omega), heq]

/-- Every constrained optimal `n`-point set on `harmTriSet` for `n ≥ 2` meets both `R₁` and
`R₂`. -/
theorem harmTri_inter_both_nonempty {n : ℕ} (hn : 2 ≤ n)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hopt : IsConstrainedOptimalSet harmMeasure harmTriSet n γ) :
    ((γ : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).Nonempty ∧
    ((γ : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR2).Nonempty := by
  have hR1 : triRightPt 1 1 ∈ harmTriR1 := by
    rw [harmTriR1_def]; exact triRightPt_mem_triRightSide (by norm_num) le_rfl
  rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 hn] at hopt
  rcases hopt with rfl | ⟨hn3, rfl⟩
  · refine ⟨⟨triRightPt 1 1, ?_, hR1⟩, ?_⟩
    · rw [Finset.mem_coe, harmTriSet1_def, ite_eq_right (by omega)]
      split_ifs <;> exact Finset.mem_insert_self _ _
    · by_cases hn5 : n ≤ 5
      · refine ⟨triLeftPt 0 (harmTailAv n), ?_, ?_⟩
        · rw [Finset.mem_coe, harmTriSet1_def, ite_eq_right (by omega), ite_eq_left hn5]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · rw [harmTriR2_def]
          have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          exact triLeftPt_mem_triLeftSide (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)])
      · refine ⟨triLeftPt 0 (harmTailAv (n + 1)), ?_, ?_⟩
        · rw [Finset.mem_coe, harmTriSet1_def, ite_eq_right (by omega), ite_eq_right hn5]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · rw [harmTriR2_def]
          have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact triLeftPt_mem_triLeftSide (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)])
  · refine ⟨⟨triRightPt 1 1, ?_, hR1⟩, ?_⟩
    · rw [Finset.mem_coe, harmTriSet2_def]
      split_ifs <;> exact Finset.mem_insert_self _ _
    · by_cases hn5 : n ≤ 5
      · refine ⟨triLeftPt 0 (harmTailAv n), ?_, ?_⟩
        · rw [Finset.mem_coe, harmTriSet2_def, ite_eq_left hn5]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        · rw [harmTriR2_def]
          have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          exact triLeftPt_mem_triLeftSide (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)])
      · refine ⟨triLeftPt 0 (harmTailAv (n + 1)), ?_, ?_⟩
        · rw [Finset.mem_coe, harmTriSet2_def, ite_eq_right hn5]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · rw [harmTriR2_def]
          have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact triLeftPt_mem_triLeftSide (harmTailAv_pos_opt (by omega)).le
            (by linarith [div_le_one_of_le₀ hnR (by positivity)])

/-- Exact `3`rd constrained quantization error
`Q_3^{(c)} = (8 π^2 - 87 - 144 (log 2)^2 + 120 log 2) / 96` on `harmTriSet`. -/
theorem harmTri_error_three :
    constrainedQuantizationError harmMeasure harmTriSet 3 =
      (8 * Real.pi ^ 2 - 87 - 144 * (Real.log 2) ^ 2 + 120 * Real.log 2) / 96 := by
  rw [harmTri_error_all (by omega), harmTriErr_def, ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hIcc : Finset.Icc 2 (3 - 1) = {2} := by decide
  have hEr2 : harmTailEr 2 =
      Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 - 1 / 2 - (1 / 2 : ℝ) * (2 * Real.log 2 - 1) ^ 2 := by
    have h1 := harmTailEr_eq_succ (k := 1) le_rfl
    rw [harmTailEr_one, harmTailAv_two] at h1; norm_num at h1; linarith
  have hEr3 : harmTailEr 3 =
      harmTailEr 2 - (1 / 2 : ℝ) ^ 3 * (1 / 2 - (4 * Real.log 2 - 5 / 2)) ^ 2 := by
    have h2 := harmTailEr_eq_succ (k := 2) (by omega)
    rw [harmTailAv_three] at h2; norm_num at h2; linarith
  rw [hIcc, Finset.sum_singleton, harmTailWeight_eq (by omega), harmTailAv_three, hEr3, hEr2]
  norm_num; ring

/-- Exact pair of constrained optimal `3`-point sets on `harmTriSet`. -/
theorem harmTri_opt_three (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet harmMeasure harmTriSet 3 γ ↔
      γ = {mkPlane 1 0, mkPlane (7 / 8) (Real.sqrt 3 / 8),
        mkPlane ((8 * Real.log 2 - 5) / 8) (Real.sqrt 3 * (8 * Real.log 2 - 5) / 8)} ∨
      γ = {mkPlane 1 0, mkPlane (1 / 8) (Real.sqrt 3 / 8),
        mkPlane ((8 * Real.log 2 - 5) / 8) (Real.sqrt 3 * (8 * Real.log 2 - 5) / 8)} := by
  rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 (by omega)]
  have h1 : triRightPt 1 1 = mkPlane 1 0 := by rw [triRightPt_def, mkPlane_eq_iff]; norm_num
  have h2R : triRightPt 1 (1 / 2) = mkPlane (7 / 8) (Real.sqrt 3 / 8) := by
    rw [triRightPt_def, mkPlane_eq_iff]; constructor <;> ring
  have h2L : triLeftPt 0 (1 / 2) = mkPlane (1 / 8) (Real.sqrt 3 / 8) := by
    rw [triLeftPt_def, mkPlane_eq_iff]; constructor <;> ring
  have h3 : triLeftPt 0 (harmTailAv 3) =
      mkPlane ((8 * Real.log 2 - 5) / 8) (Real.sqrt 3 * (8 * Real.log 2 - 5) / 8) := by
    rw [harmTailAv_three, triLeftPt_def, mkPlane_eq_iff]; constructor <;> ring
  have hset1 : harmTriSet1 3 = {mkPlane 1 0, mkPlane (1 / 8) (Real.sqrt 3 / 8),
      mkPlane ((8 * Real.log 2 - 5) / 8) (Real.sqrt 3 * (8 * Real.log 2 - 5) / 8)} := by
    rw [harmTriSet1_def, ite_eq_right (by omega), ite_eq_left (by omega)]
    have hIcc : Finset.Icc 2 (3 - 1) = {2} := by decide
    rw [hIcc, Finset.image_singleton, h1, h3]
    have h2' : triLeftPt 0 (1 / ((2 : ℕ) : ℝ)) = mkPlane (1 / 8) (Real.sqrt 3 / 8) := by
      simpa using h2L
    rw [h2']; ext p; simp
  have hset2 : harmTriSet2 3 = {mkPlane 1 0, mkPlane (7 / 8) (Real.sqrt 3 / 8),
      mkPlane ((8 * Real.log 2 - 5) / 8) (Real.sqrt 3 * (8 * Real.log 2 - 5) / 8)} := by
    rw [harmTriSet2_def, ite_eq_left (by omega)]
    have hIcc : Finset.Icc 3 (3 - 1) = ∅ := by decide
    rw [hIcc, Finset.image_empty, Finset.empty_union, h1, h2R, h3]
  rw [hset1, hset2]
  tauto

/-- Pulling back either constrained optimal `3`-point set yields the unique unconstrained optimal
`3`-mean set `{1, 1/2, (8 log 2 - 5)/2}`. -/
theorem harmTri_rem_three :
    (harmTriSet1 3).image harmTriPullback = {1, 1 / 2, (8 * Real.log 2 - 5) / 2} ∧
    (harmTriSet2 3).image harmTriPullback = {1, 1 / 2, (8 * Real.log 2 - 5) / 2} ∧
    IsUnconstrainedOptimalSet harmMeasureℝ 3 {1, 1 / 2, (8 * Real.log 2 - 5) / 2} := by
  have heq : canonRealSet 3 = {1, 1 / 2, (8 * Real.log 2 - 5) / 2} := by
    rw [canonRealSet_def, ite_eq_right (by omega), ite_eq_left (by omega), harmTailAv_three]
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    rw [hIcc, Finset.image_insert, Finset.image_singleton]
    ext x; simp
  refine ⟨(harmTriSet1_image_pullback (by omega)).trans heq,
    (harmTriSet2_image_pullback le_rfl).trans heq, ?_⟩
  rw [harmUnconstrained_opt_all (by omega), heq]

/-- For every `n ≥ 3`, every constrained optimal `n`-point set `γ` on `harmTriSet` satisfies
`(γ ∩ R₁).ncard = 1` or `2`, and both counts are attained (by `harmTriSet1 n` and
`harmTriSet2 n`). -/
theorem harmTri_inter_right_card {n : ℕ} (hn : 3 ≤ n) :
    (∀ γ : Finset (EuclideanSpace ℝ (Fin 2)),
      IsConstrainedOptimalSet harmMeasure harmTriSet n γ →
      ((γ : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 1 ∨
      ((γ : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 2) ∧
    ((harmTriSet1 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 1 ∧
    ((harmTriSet2 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 2 := by
  have h1R1 : triRightPt 1 1 ∈ harmTriR1 := by
    rw [harmTriR1_def]; exact triRightPt_mem_triRightSide (by norm_num) le_rfl
  have h2R1 : triRightPt 1 (1 / 2) ∈ harmTriR1 := by
    rw [harmTriR1_def]; exact triRightPt_mem_triRightSide (by norm_num) (by norm_num)
  have hnotR1_left : ∀ {t : ℝ}, t < 2 → triLeftPt 0 t ∉ harmTriR1 := fun hlt hmem ↦ by
    rw [harmTriR1_def, triRightSide_def] at hmem
    have h0 := hmem.1; simp at h0; linarith
  have hinter1 :
      (harmTriSet1 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1 = {triRightPt 1 1} := by
    ext p
    simp only [mem_inter_iff, Finset.mem_coe, mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpR1⟩
      rw [harmTriSet1_def, ite_eq_right (by omega)] at hp
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_singleton] at hp
        rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl
        · rfl
        · exfalso
          have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
          have h1j := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR
          exact hnotR1_left (by linarith) hpR1
        · exfalso
          have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          exact hnotR1_left (by linarith [div_le_one_of_le₀ hnR (by positivity)]) hpR1
      · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | ⟨j, hj, rfl⟩ | rfl | rfl
        · rfl
        · exfalso
          have hjR : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
          have h1j := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR
          exact hnotR1_left (by linarith) hpR1
        · exfalso
          exact hnotR1_left (by linarith [(harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2])
            hpR1
        · exfalso
          have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact hnotR1_left (by linarith [div_le_one_of_le₀ hnR (by positivity)]) hpR1
    · rintro rfl
      refine ⟨?_, h1R1⟩
      rw [harmTriSet1_def, ite_eq_right (by omega)]
      split_ifs <;> exact Finset.mem_insert_self _ _
  have hinter2 : (harmTriSet2 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1 =
      {triRightPt 1 1, triRightPt 1 (1 / 2)} := by
    ext p
    simp only [mem_inter_iff, Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpR1⟩
      rw [harmTriSet2_def] at hp
      by_cases hn5 : n ≤ 5
      · rw [ite_eq_left hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hjR : (2 : ℝ) ≤ j := by
            exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          have h1j := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR
          exact hnotR1_left (by linarith) hpR1
        · exfalso
          have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
          have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          exact hnotR1_left (by linarith [div_le_one_of_le₀ hnR (by positivity)]) hpR1
      · rw [ite_eq_right hn5, Finset.mem_insert, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hjR : (2 : ℝ) ≤ j := by
            exact_mod_cast (by have := (Finset.mem_Icc.1 hj).1; omega)
          have h1j := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR
          exact hnotR1_left (by linarith) hpR1
        · exfalso
          exact hnotR1_left (by linarith [(harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2])
            hpR1
        · exfalso
          have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          exact hnotR1_left (by linarith [div_le_one_of_le₀ hnR (by positivity)]) hpR1
    · rintro (rfl | rfl)
      · refine ⟨?_, h1R1⟩
        rw [harmTriSet2_def]; split_ifs <;> exact Finset.mem_insert_self _ _
      · refine ⟨?_, h2R1⟩
        rw [harmTriSet2_def]
        split_ifs <;> exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc1 : ((harmTriSet1 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 1 := by
    rw [hinter1, Set.ncard_singleton]
  have hne12 : triRightPt 1 1 ≠ triRightPt 1 (1 / 2) := fun h ↦ by
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) h
    simp only [triRightPt_ofLp_zero] at h0; norm_num at h0
  have hc2 : ((harmTriSet2 n : Set (EuclideanSpace ℝ (Fin 2))) ∩ harmTriR1).ncard = 2 := by
    rw [hinter2, Set.ncard_pair hne12]
  refine ⟨fun γ hopt ↦ ?_, hc1, hc2⟩
  rw [isConstrainedOptimalSet_harmTri_iff_of_ge2 (by omega)] at hopt
  rcases hopt with rfl | ⟨_, rfl⟩
  · exact Or.inl hc1
  · exact Or.inr hc2

/-! ### 4. Remark `\label{rem45}` and Universal Theorem `\label{theo1}` -/

/-- For every `n ≥ 2`, lifting `1 ∈ canonRealSet n` via `U₁` and all remaining elements of
`canonRealSet n` via `U₂` produces the constrained optimal set `harmTriSet1 n` with exact
cardinality `n`, `1` point on `R₁`, and `n - 1` points on `R₂`. -/
theorem harmTri_rem45 {n : ℕ} (hn : 2 ≤ n) :
    insert (harmU1 1) (((canonRealSet n).erase 1).image harmU2) = harmTriSet1 n ∧
      IsConstrainedOptimalSet harmMeasure harmTriSet n (harmTriSet1 n) := by
  have hopt : IsConstrainedOptimalSet harmMeasure harmTriSet n (harmTriSet1 n) :=
    (isConstrainedOptimalSet_harmTri_iff_of_ge2 hn (harmTriSet1 n)).2 (Or.inl rfl)
  refine ⟨?_, hopt⟩
  simp only [harmTriSet1_def, canonRealSet_def, show ¬ n ≤ 1 by omega, ↓reduceIte]
  by_cases hn5 : n ≤ 5
  · simp only [hn5, ↓reduceIte]
    have herase : (((Finset.Icc 1 (n - 1)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
        {harmTailAv n}).erase 1 =
        ((Finset.Icc 2 (n - 1)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪ {harmTailAv n} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne1, ⟨j, ⟨hj1, hjn⟩, rfl⟩ | rfl⟩
        · left
          refine ⟨j, ⟨?_, hjn⟩, rfl⟩
          by_contra hlt2
          obtain rfl : j = 1 := by omega
          norm_num at hne1
        · exact Or.inr rfl
      · rintro (⟨j, ⟨hj2, hjn⟩, rfl⟩ | rfl)
        · refine ⟨?_, Or.inl ⟨j, ⟨by omega, hjn⟩, rfl⟩⟩
          have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
          have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
          linarith
        · refine ⟨?_, Or.inr rfl⟩
          have hlt := harmTailAv_lt_one_div_opt (by omega : 1 ≤ n)
          have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
          have h1n : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnR
          linarith
    rw [herase, Finset.image_union, Finset.image_image, Finset.image_singleton, harmU1_def]
    rfl
  · simp only [hn5, ↓reduceIte]
    have herase : (((Finset.Icc 1 (n - 2)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
        {harmClusterAv (n - 1) n, harmTailAv (n + 1)}).erase 1 =
        ((Finset.Icc 2 (n - 2)).image (fun j : ℕ ↦ 1 / (j : ℝ))) ∪
          {harmClusterAv (n - 1) n, harmTailAv (n + 1)} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne1, ⟨j, ⟨hj1, hjn⟩, rfl⟩ | rfl | rfl⟩
        · left
          refine ⟨j, ⟨?_, hjn⟩, rfl⟩
          by_contra hlt2
          obtain rfl : j = 1 := by omega
          norm_num at hne1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨j, ⟨hj2, hjn⟩, rfl⟩ | rfl | rfl)
        · refine ⟨?_, Or.inl ⟨j, ⟨by omega, hjn⟩, rfl⟩⟩
          have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
          have h1j : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hjR
          linarith
        · refine ⟨?_, Or.inr (Or.inl rfl)⟩
          linarith [(harmClusterAv_pair_mem_Ioo_res (by omega : 6 ≤ n)).2]
        · refine ⟨?_, Or.inr (Or.inr rfl)⟩
          have hlt := harmTailAv_lt_one_div_opt (k := n + 1) (by omega)
          have hnR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          push_cast at hlt
          linarith [div_le_one_of_le₀ hnR (by positivity)]
    rw [herase, Finset.image_union, Finset.image_image, Finset.image_insert, Finset.image_singleton,
      harmU1_def]
    rfl

/-- Universal unconstrained and constrained `n`-mean summary on `harmTriSet`:
for **every** `n ≥ 1`,
1. `canonRealSet n` is the unique unconstrained optimal `n`-mean set for `harmMeasureℝ` with error
   `canonRealErr n`;
2. `harmTriSet1 n` is a constrained optimal `n`-point set on `harmTriSet` (the unique one for
   `n = 1, 2`; paired with `harmTriSet2 n` for `n ≥ 3`);
3. the `n`th constrained quantization error is `harmTriErr n`. -/
theorem harmTri_theo1 {n : ℕ} (hn : 1 ≤ n) :
    IsUnconstrainedOptimalSet harmMeasureℝ n (canonRealSet n) ∧
    unconstrainedQuantizationError harmMeasureℝ n = canonRealErr n ∧
    IsConstrainedOptimalSet harmMeasure harmTriSet n (harmTriSet1 n) ∧
    (3 ≤ n → IsConstrainedOptimalSet harmMeasure harmTriSet n (harmTriSet2 n)) ∧
    constrainedQuantizationError harmMeasure harmTriSet n = harmTriErr n := by
  refine ⟨(harmUnconstrained_opt_all hn _).2 rfl, harmUnconstrained_error_all hn, ?_,
    fun hn3 ↦ (isConstrainedOptimalSet_harmTri_iff_of_ge2 (by omega) _).2 (Or.inr ⟨hn3, rfl⟩),
    harmTri_error_all hn⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [harmTri_opt_one, harmTriSet1_def, ite_eq_left le_rfl, harmTailAv_one]
  · exact (isConstrainedOptimalSet_harmTri_iff_of_ge2 hn2 _).2 (Or.inl rfl)

/-- Counterexamples refuting two alternative error formulas on `harmTriSet`:
1. At `n = 1`, `Er[1, ∞) + (3/4) (Av[1, ∞))^2` (the `R₂` offset) strictly exceeds
   `Q_1^{(c)} = Er[1, ∞) + (3/4) (1 - Av[1, ∞))^2`.
2. At `n = 6`, dropping the `2^{-6}` weight on `(Av[5, 6])^2` and substituting
   `W[6, ∞) (Av[6, ∞))^2` for `W[7, ∞) (Av[7, ∞))^2` yields a strictly smaller value than
   `Q_6^{(c)}`. -/
theorem harmTri_theo1_paper_counterexample :
    constrainedQuantizationError harmMeasure harmTriSet 1 ≠
      harmTailEr 1 + (3 / 4 : ℝ) * (harmTailWeight 1 * (harmTailAv 1) ^ 2) ∧
    constrainedQuantizationError harmMeasure harmTriSet 6 ≠
      harmClusterEr 5 6 + harmTailEr 7 + (3 / 4 : ℝ) *
        ((∑ j ∈ Finset.Icc (2 : ℕ) 4, (1 / 2 : ℝ) ^ j * (1 / (j : ℝ)) ^ 2) +
          (1 / 2 : ℝ) ^ 5 * (harmClusterAv 5 6) ^ 2 +
          harmTailWeight 6 * (harmTailAv 6) ^ 2) := by
  constructor
  · rw [harmTri_error_all le_rfl, harmTriErr_def, ite_eq_left le_rfl,
      harmTailWeight_eq le_rfl, harmTailAv_one]
    have hlog := harmTri_half_lt_log2
    intro h
    nlinarith
  · rw [harmTri_error_all (by omega), harmTriErr_def, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    have hAv6 : harmTailAv 6 = (1 / 6 + harmTailAv 7) / 2 := by
      have h := harmTailAv_eq_succ (k := 6) (by omega)
      norm_num at h; linarith
    have h7_gt : (1 / 8 : ℝ) < harmTailAv 7 := by
      have h := one_div_sub_harmTailAv_succ_lt_opt (k := 6) (by omega)
      norm_num at h; linarith
    have h7_lt : harmTailAv 7 < 1 / 7 := by
      have h := harmTailAv_lt_one_div_opt (k := 7) (by omega)
      norm_num at h; exact h
    have hcl56 : harmClusterAv 5 6 = 17 / 90 := by
      have h := harmClusterAv_pair (k := 5) (by omega)
      norm_num at h; exact h
    have hw6 : harmTailWeight 6 = 1 / 32 := by
      rw [harmTailWeight_eq (by omega)]; norm_num
    have hw7 : harmTailWeight 7 = 1 / 64 := by
      rw [harmTailWeight_eq (by omega)]; norm_num
    have hdiff : harmTailWeight 6 * (harmTailAv 6) ^ 2 <
        (1 / 2 : ℝ) ^ 6 * (harmClusterAv 5 6) ^ 2 +
        harmTailWeight 7 * (harmTailAv 7) ^ 2 := by
      rw [hw6, hw7, hcl56, hAv6]
      nlinarith
    intro h
    have hsub1 : (6 : ℕ) - 1 = 5 := rfl
    have hsub2 : (6 : ℕ) - 2 = 4 := rfl
    have hadd1 : (6 : ℕ) + 1 = 7 := rfl
    rw [hsub1, hsub2, hadd1] at h
    linarith

end Papers.arxiv_2507_07923
