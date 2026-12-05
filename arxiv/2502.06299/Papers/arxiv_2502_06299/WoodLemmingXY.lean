module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yolanda Cabrera Casado, Manuel Ladra,
   Andrés Pérez-Rodríguez, "Gonosomal algebras and operators associated to genetic systems with
   a single male genotype", arXiv:2502.06299, https://arxiv.org/abs/2502.06299. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06299.WoodLemmingFixedPoints
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Generalised Wood Lemming XY System: Invariant Subsets and Dynamics

Formalization of the normalised evolution operator, largest invariant subsets, convergence
theorems, and *Myopus schisticolor* / *Mus minutoides* example in Section 4.1 of Cabrera Casado,
Ladra, and Pérez-Rodríguez (`arXiv:2502.06299v1`), building on
`Papers.arxiv_2502_06299.WoodLemmingFixedPoints`.

## Main declarations

- `Papers.arxiv_2502_06299.normGenWoodLemmingOp`,
  `Papers.arxiv_2502_06299.mapsTo_normGenWoodLemmingOp_simplex_iff` (Lemma 4.4)
- `Papers.arxiv_2502_06299.woodLemmingR`, `Papers.arxiv_2502_06299.woodLemmingT`,
  `Papers.arxiv_2502_06299.genWoodLemming_largest_invariant_subset` (Proposition 4.5)
- `Papers.arxiv_2502_06299.normSimplified2DOp`, `Papers.arxiv_2502_06299.simplifiedSimplex2D`,
  `Papers.arxiv_2502_06299.normSimplified2DOp_tendsto` (Theorem 4.6)
- `Papers.arxiv_2502_06299.iterate_normGenWoodLemmingOp_eq_simplified2D` (Remark 4.7)
- `Papers.arxiv_2502_06299.normGenWoodLemmingOp_tendsto_of_all_nonneg`,
  `Papers.arxiv_2502_06299.normGenWoodLemmingOp_tendsto_of_fixedPoints_nonneg` (Corollary 4.8)
- `Papers.arxiv_2502_06299.woodLemmingExample_gamma_eq`,
  `Papers.arxiv_2502_06299.woodLemmingExample_gammaT_eq`,
  `Papers.arxiv_2502_06299.woodLemmingR_example_eq`,
  `Papers.arxiv_2502_06299.woodLemmingR_example_ne_eq`,
  `Papers.arxiv_2502_06299.woodLemming_example_tendsto` (Example 4.9)
-/

public section

namespace Papers.arxiv_2502_06299

open Filter NonAssocAlgebra Topology

section NormalizedAndInvariantSubsets

/-- The normalised generalised wood lemming gonosomal operator `\widetilde{V}_{γ₁,...,γₙ}`. -/
@[expose] noncomputable def normGenWoodLemmingOp {n : ℕ} [NeZero n] (γ : Fin n → ℝ)
    (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  normSingleMaleGonosomalOp (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) z

theorem normGenWoodLemmingOp_def {n : ℕ} [NeZero n] (γ : Fin n → ℝ) :
    normGenWoodLemmingOp γ =
      normSingleMaleGonosomalOp (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) :=
  rfl

@[simp]
theorem normGenWoodLemmingOp_apply {n : ℕ} [NeZero n] (γ : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) :
    normGenWoodLemmingOp γ z =
      normSingleMaleGonosomalOp (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) z :=
  rfl

private theorem normGenWoodLemmingOp_fst {n : ℕ} [NeZero n] (γ : Fin n → ℝ)
    (s : (Fin n → ℝ) × ℝ) (j : Fin n) :
    (normGenWoodLemmingOp γ s).1 j =
      (s.2 * ∑ i : Fin n, genWoodLemmingGamma γ i j * s.1 i) / (s.2 * ∑ i : Fin n, s.1 i) :=
  normSingleMaleGonosomalOp_fst (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) s.1 s.2 j

private theorem normGenWoodLemmingOp_snd {n : ℕ} [NeZero n] (γ : Fin n → ℝ)
    (s : (Fin n → ℝ) × ℝ) :
    (normGenWoodLemmingOp γ s).2 =
      (s.2 * ∑ i : Fin n, γ i * s.1 i) / (s.2 * ∑ i : Fin n, s.1 i) :=
  normSingleMaleGonosomalOp_snd (genWoodLemmingGamma γ) (genWoodLemmingGammaT γ) s.1 s.2

/-- **Lemma 4.4** (`lem:equiv_inv`): `\widetilde{V}_{γ₁,...,γₙ}` maps `S^{n,1}` into itself if
and only if `γᵢ ≠ 0` for every `i`. -/
theorem mapsTo_normGenWoodLemmingOp_simplex_iff {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) :
    Set.MapsTo (normGenWoodLemmingOp γ)
      (singleMaleGonosomalSimplex n) (singleMaleGonosomalSimplex n) ↔
      ∀ i : Fin n, γ i ≠ 0 := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have hγ_nonneg : ∀ i j, 0 ≤ genWoodLemmingGamma γ i j := by
    intro i j
    simp only [genWoodLemmingGamma_apply]
    split_ifs
    · exact (hγ i).1
    · exact div_nonneg (by linarith [(hγ i).2]) (le_of_lt hn1)
  have hγt_nonneg : ∀ i, 0 ≤ genWoodLemmingGammaT γ i := fun i ↦ (hγ i).1
  rw [normGenWoodLemmingOp_def,
    mapsTo_singleMaleGonosomalSimplex_iff _ _ hγ_nonneg hγt_nonneg (genWoodLemming_row_sum hn γ)]
  constructor
  · intro h i
    exact ne_of_gt (mem_singleMaleGonosomalSimplex_iff.mp (h i)).2.1
  · intro h i
    refine mem_singleMaleGonosomalSimplex_iff.mpr
      ⟨hγ_nonneg i, lt_of_le_of_ne (hγ i).1 (Ne.symm (h i)), ?_, genWoodLemming_row_sum hn γ i⟩
    have hsum := genWoodLemming_row_sum hn γ i
    simp only [genWoodLemmingGammaT_apply] at hsum
    linarith [(hγ i).2]

/-- The subset `R_{γ₁,...,γₙ} = {(x₁,...,xₙ,u) ∈ S^{n,1} | ∃ i, γᵢ xᵢ > 0}`. -/
@[expose] def woodLemmingR {n : ℕ} (γ : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {s ∈ singleMaleGonosomalSimplex n | ∃ i : Fin n, 0 < γ i * s.1 i}

theorem mem_woodLemmingR_iff {n : ℕ} (γ : Fin n → ℝ) (s : (Fin n → ℝ) × ℝ) :
    s ∈ woodLemmingR γ ↔ s ∈ singleMaleGonosomalSimplex n ∧ ∃ i : Fin n, 0 < γ i * s.1 i :=
  Iff.rfl

/-- The subset `T_{γ₁,...,γₙ} = {(x₁,...,xₙ,u) ∈ S^{n,1} | ∃ i, (1 - 2γᵢ) xᵢ > 0}`. -/
@[expose] def woodLemmingT {n : ℕ} (γ : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {s ∈ singleMaleGonosomalSimplex n | ∃ i : Fin n, 0 < (1 - 2 * γ i) * s.1 i}

theorem mem_woodLemmingT_iff {n : ℕ} (γ : Fin n → ℝ) (s : (Fin n → ℝ) × ℝ) :
    s ∈ woodLemmingT γ ↔
      s ∈ singleMaleGonosomalSimplex n ∧ ∃ i : Fin n, 0 < (1 - 2 * γ i) * s.1 i :=
  Iff.rfl

private theorem normGenWoodLemmingOp_mem_simplex_iff {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) {s : (Fin n → ℝ) × ℝ}
    (hs : s ∈ singleMaleGonosomalSimplex n) :
    normGenWoodLemmingOp γ s ∈ singleMaleGonosomalSimplex n ↔ s ∈ woodLemmingR γ := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  obtain ⟨hx_nonneg, hu_pos, hx_pos, _⟩ := mem_singleMaleGonosomalSimplex_iff.mp hs
  have hden_pos : 0 < s.2 * ∑ i : Fin n, s.1 i := mul_pos hu_pos hx_pos
  constructor
  · intro hs1
    refine ⟨hs, ?_⟩
    have h2 : 0 < (normGenWoodLemmingOp γ s).2 := (mem_singleMaleGonosomalSimplex_iff.mp hs1).2.1
    rw [normGenWoodLemmingOp_snd] at h2
    have hsum_pos : 0 < ∑ i : Fin n, γ i * s.1 i :=
      (mul_pos_iff_of_pos_left hu_pos).mp ((div_pos_iff_of_pos_right hden_pos).mp h2)
    by_contra! hall
    have hsum_le : ∑ i : Fin n, γ i * s.1 i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  · rintro ⟨_, i₀, hi₀⟩
    refine mem_singleMaleGonosomalSimplex_iff.mpr ⟨fun j ↦ ?_, ?_, ?_, ?_⟩
    · rw [normGenWoodLemmingOp_fst]
      refine div_nonneg (mul_nonneg (le_of_lt hu_pos) (Finset.sum_nonneg fun i _ ↦ ?_))
        (le_of_lt hden_pos)
      simp only [genWoodLemmingGamma_apply]; split_ifs
      · exact mul_nonneg (hγ i).1 (hx_nonneg i)
      · exact mul_nonneg (div_nonneg (by linarith [(hγ i).2]) (le_of_lt hn1)) (hx_nonneg i)
    · rw [normGenWoodLemmingOp_snd]
      exact div_pos (mul_pos hu_pos (lt_of_lt_of_le hi₀ (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hγ i).1 (hx_nonneg i)) (Finset.mem_univ i₀)))) hden_pos
    · simp only [normGenWoodLemmingOp_fst, ← Finset.sum_div, ← Finset.mul_sum]
      refine div_pos (mul_pos hu_pos ?_) hden_pos
      rw [Finset.sum_comm]
      have hterm : ∑ i : Fin n, ∑ j : Fin n, genWoodLemmingGamma γ i j * s.1 i =
          ∑ i : Fin n, (1 - γ i) * s.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
        have hrow := genWoodLemming_row_sum hn γ i
        simp only [genWoodLemmingGammaT_apply] at hrow
        rw [show ∑ j : Fin n, genWoodLemmingGamma γ i j = 1 - γ i by linarith]
      rw [hterm]
      have hhalf : (1 / 2 : ℝ) * ∑ i : Fin n, s.1 i ≤ ∑ i : Fin n, (1 - γ i) * s.1 i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (by linarith [(hγ i).2]) (hx_nonneg i)
      linarith
    · simp only [normGenWoodLemmingOp_fst, normGenWoodLemmingOp_snd,
        ← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← mul_add]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      have hcomb : ∑ i : Fin n,
          ((∑ j : Fin n, genWoodLemmingGamma γ i j * s.1 i) + γ i * s.1 i) =
          ∑ i : Fin n, s.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, ← add_mul]
        have hrow := genWoodLemming_row_sum hn γ i
        simp only [genWoodLemmingGammaT_apply] at hrow
        rw [hrow, one_mul]
      rw [hcomb]; exact div_self (ne_of_gt hden_pos)

/-- **Proposition 4.5** (`prop:inv_subsets`): Determination of the largest invariant subset of
`S^{n,1}` under `\widetilde{V}_{γ₁,...,γₙ}`: it is `R` when `γ₁ > 0`, and `R ∩ T` when `γ₁ = 0`. -/
theorem genWoodLemming_largest_invariant_subset {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) (hpos : ∃ i : Fin n, γ i ≠ 0) :
    (0 < γ 0 →
      Set.MapsTo (normGenWoodLemmingOp γ) (woodLemmingR γ) (woodLemmingR γ) ∧
      ∀ S : Set ((Fin n → ℝ) × ℝ), S ⊆ singleMaleGonosomalSimplex n →
        Set.MapsTo (normGenWoodLemmingOp γ) S S → S ⊆ woodLemmingR γ) ∧
    (γ 0 = 0 →
      Set.MapsTo (normGenWoodLemmingOp γ)
        (woodLemmingR γ ∩ woodLemmingT γ) (woodLemmingR γ ∩ woodLemmingT γ) ∧
      ∀ S : Set ((Fin n → ℝ) × ℝ), S ⊆ singleMaleGonosomalSimplex n →
        Set.MapsTo (normGenWoodLemmingOp γ) S S → S ⊆ woodLemmingR γ ∩ woodLemmingT γ) := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have h0_eq : ∀ s : (Fin n → ℝ) × ℝ,
      (normGenWoodLemmingOp γ s).1 0 = (normGenWoodLemmingOp γ s).2 := fun s ↦ by
    rw [normGenWoodLemmingOp_fst, normGenWoodLemmingOp_snd]; simp
  refine ⟨fun hγ0_pos ↦ ⟨fun s hs ↦ ?_, fun S hS_sub hS_inv s hs ↦
      (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ (hS_sub hs)).mp (hS_sub (hS_inv hs))⟩,
    fun hγ0_zero ↦ ?_⟩
  · have hs1 := (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ hs.1).mpr hs
    refine ⟨hs1, 0, ?_⟩
    rw [h0_eq]; exact mul_pos hγ0_pos (mem_singleMaleGonosomalSimplex_iff.mp hs1).2.1
  · obtain ⟨i₁, hi₁_ne⟩ := hpos
    have hi₁_ne0 : i₁ ≠ 0 := fun h0 ↦ hi₁_ne (h0 ▸ hγ0_zero)
    have hγi₁_pos : 0 < γ i₁ := lt_of_le_of_ne (hγ i₁).1 (Ne.symm hi₁_ne)
    refine ⟨?_, ?_⟩
    · rintro s ⟨hsR, hsT⟩
      have hs1 := (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ hsR.1).mpr hsR
      obtain ⟨hx_nonneg, hu_pos, hx_pos, _⟩ := mem_singleMaleGonosomalSimplex_iff.mp hsR.1
      obtain ⟨j₀, hj₀⟩ := hsT.2
      have hterm_nonneg : ∀ i : Fin n, 0 ≤ (1 - 2 * γ i) * s.1 i := fun i ↦
        mul_nonneg (by linarith [(hγ i).2]) (hx_nonneg i)
      have hsumT_pos : 0 < ∑ i : Fin n, (1 - 2 * γ i) * s.1 i :=
        lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ j₀))
      have hs1_i₁_pos : 0 < (normGenWoodLemmingOp γ s).1 i₁ := by
        simp only [normGenWoodLemmingOp_fst, genWoodLemmingGamma_apply, hi₁_ne0, ↓reduceIte]
        have hfactor : ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * s.1 i =
            (∑ i : Fin n, (1 - 2 * γ i) * s.1 i) / (n - 1) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfactor]; exact div_pos (mul_pos hu_pos (div_pos hsumT_pos hn1)) (mul_pos hu_pos hx_pos)
      refine ⟨⟨hs1, i₁, mul_pos hγi₁_pos hs1_i₁_pos⟩, ⟨hs1, 0, ?_⟩⟩
      rw [hγ0_zero, h0_eq]; linarith [(mem_singleMaleGonosomalSimplex_iff.mp hs1).2.1]
    · intro S hS_sub hS_inv s hs
      have hsR := (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ (hS_sub hs)).mp (hS_sub (hS_inv hs))
      refine ⟨hsR, ?_⟩
      by_contra hsT
      rw [mem_woodLemmingT_iff, not_and] at hsT
      have hall0 : ∀ i : Fin n, (1 - 2 * γ i) * s.1 i = 0 := fun i ↦
        le_antisymm (by by_contra! hpos_i; exact hsT hsR.1 ⟨i, hpos_i⟩)
          (mul_nonneg (by linarith [(hγ i).2])
            ((mem_singleMaleGonosomalSimplex_iff.mp (hS_sub hs)).1 i))
      let s₁ := normGenWoodLemmingOp γ s
      have hs₁_in : s₁ ∈ S := hS_inv hs
      obtain ⟨_, i₂, hi₂⟩ :=
        (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ (hS_sub hs₁_in)).mp (hS_sub (hS_inv hs₁_in))
      by_cases hi₂0 : i₂ = 0
      · rw [hi₂0, hγ0_zero, zero_mul] at hi₂; linarith
      · have hs₁_i₂ : s₁.1 i₂ = 0 := by
          simp only [s₁, normGenWoodLemmingOp_fst, genWoodLemmingGamma_apply, hi₂0, ↓reduceIte]
          have hsum0 : ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * s.1 i = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [show ((1 - 2 * γ i) / (n - 1)) * s.1 i =
                ((1 - 2 * γ i) * s.1 i) / (n - 1) by ring, hall0 i, zero_div]
          rw [hsum0, mul_zero, zero_div]
        rw [hs₁_i₂, mul_zero] at hi₂; linarith

end NormalizedAndInvariantSubsets

section Convergence

/-- The normalised simplified two-dimensional dynamical system `\widetilde{SV}_{n,γ,λ}`. -/
@[expose] noncomputable def normSimplified2DOp (n : ℕ) (γ l : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 * (γ * p.1 + l * p.2)) / (p.1 * (p.1 + (n - 1) * p.2)),
    (p.1 * ((1 - 2 * γ) * p.1 + (n - 1 - 2 * l) * p.2)) /
      (p.1 * (n - 1) * (p.1 + (n - 1) * p.2)))

theorem normSimplified2DOp_def (n : ℕ) (γ l : ℝ) :
    normSimplified2DOp n γ l = fun p ↦
      ((p.1 * (γ * p.1 + l * p.2)) / (p.1 * (p.1 + (n - 1) * p.2)),
        (p.1 * ((1 - 2 * γ) * p.1 + (n - 1 - 2 * l) * p.2)) /
          (p.1 * (n - 1) * (p.1 + (n - 1) * p.2))) := rfl

@[simp]
theorem normSimplified2DOp_apply (n : ℕ) (γ l : ℝ) (p : ℝ × ℝ) :
    normSimplified2DOp n γ l p =
      ((p.1 * (γ * p.1 + l * p.2)) / (p.1 * (p.1 + (n - 1) * p.2)),
        (p.1 * ((1 - 2 * γ) * p.1 + (n - 1 - 2 * l) * p.2)) /
          (p.1 * (n - 1) * (p.1 + (n - 1) * p.2))) := rfl

/-- The two-dimensional invariant simplex
`\widetilde{S^{n,1}} = {(x,y) ∈ ℝ² | x > 0, y ≥ 0, 2x + (n-1)y = 1}`. -/
@[expose] def simplifiedSimplex2D (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 ∧ 2 * p.1 + (n - 1) * p.2 = 1}

theorem mem_simplifiedSimplex2D_iff (n : ℕ) (p : ℝ × ℝ) :
    p ∈ simplifiedSimplex2D n ↔ 0 < p.1 ∧ 0 ≤ p.2 ∧ 2 * p.1 + (n - 1) * p.2 = 1 := Iff.rfl

private theorem simplifiedSimplex2D_den_pos {n : ℕ} (hn : 1 < n) {p : ℝ × ℝ}
    (hp : p ∈ simplifiedSimplex2D n) : 0 < p.1 + (n - 1) * p.2 :=
  add_pos_of_pos_of_nonneg hp.1 (mul_nonneg (le_of_lt (cast_sub_one_pos hn)) hp.2.1)

/-- `simplifiedSimplex2D n` is invariant under `normSimplified2DOp n γ l` when `1 < n`,
`0 < γ ≤ 1 / 2`, and `0 ≤ l ≤ (n - 1) / 2`. -/
theorem mapsTo_normSimplified2DOp_simplex {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ (n - 1) / 2) :
    Set.MapsTo (normSimplified2DOp n γ l) (simplifiedSimplex2D n) (simplifiedSimplex2D n) := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  intro p hp; have hden := simplifiedSimplex2D_den_pos hn hp; obtain ⟨hx, hy, _⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · simp only [normSimplified2DOp_apply]
    exact div_pos (mul_pos hx (add_pos_of_pos_of_nonneg (mul_pos hγ0 hx) (mul_nonneg hl0 hy)))
      (mul_pos hx hden)
  · simp only [normSimplified2DOp_apply]
    exact div_nonneg (mul_nonneg (le_of_lt hx) (add_nonneg (mul_nonneg (by linarith) (le_of_lt hx))
      (mul_nonneg (by linarith) hy)))
      (mul_nonneg (mul_nonneg (le_of_lt hx) (le_of_lt hn1)) (le_of_lt hden))
  · simp only [normSimplified2DOp_apply]
    field_simp [ne_of_gt hx, ne_of_gt hn1, ne_of_gt hden]; ring

private theorem normSimplified2DOp_eq_of_lin {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hlin : l = (n - 1) * γ) {p : ℝ × ℝ} (hp : p ∈ simplifiedSimplex2D n) :
    normSimplified2DOp n γ l p = (γ, (1 - 2 * γ) / (n - 1)) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  have hden_ne : p.1 + (n - 1) * p.2 ≠ 0 := ne_of_gt (simplifiedSimplex2D_den_pos hn hp)
  have hx_ne : p.1 ≠ 0 := ne_of_gt hp.1
  ext <;> (simp only [normSimplified2DOp_apply, hlin]; field_simp [hx_ne, hn1, hden_ne])

private theorem normSimplified2DOp_half_step {n : ℕ} (hn : 1 < n) (l : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ simplifiedSimplex2D n) :
    (normSimplified2DOp n (1 / 2) l p).2 =
      (2 * (n - 1 - 2 * l) * p.2) / ((n - 1) * (1 + (n - 1) * p.2)) := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have hden_half : p.1 + (n - 1) * p.2 = (1 + (n - 1) * p.2) / 2 := by linarith [hp.2.2]
  have hden2 : 1 + (n - 1) * p.2 ≠ 0 := by
    have : 0 ≤ (n - 1) * p.2 := mul_nonneg (le_of_lt hn1) hp.2.1; linarith
  simp only [normSimplified2DOp_apply]
  rw [hden_half]; field_simp [ne_of_gt hp.1, ne_of_gt hn1, hden2]; ring

private theorem rational_recurrence_lim_eq_zero_or_ystar {m l L : ℝ} (hm : 0 < m)
    {y : ℕ → ℝ} (hy_nonneg : ∀ k, 0 ≤ y k)
    (hy_step : ∀ k, y (k + 1) = (2 * (m - 2 * l) * y k) / (m * (1 + m * y k)))
    (hy_lim : Tendsto y atTop (nhds L)) :
    L = 0 ∨ L = (m - 4 * l) / m ^ 2 := by
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have h1 : Tendsto (fun k ↦ y (k + 1) * (m * (1 + m * y k))) atTop
      (nhds (L * (m * (1 + m * L)))) :=
    (hy_lim.comp (tendsto_add_atTop_nat 1)).mul
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hy_lim)))
  have h2 : Tendsto (fun k ↦ 2 * (m - 2 * l) * y k) atTop (nhds (2 * (m - 2 * l) * L)) :=
    tendsto_const_nhds.mul hy_lim
  have heq_seq : (fun k ↦ y (k + 1) * (m * (1 + m * y k))) =
      (fun k ↦ 2 * (m - 2 * l) * y k) := by
    ext k; rw [hy_step k]
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos hm (by
      have : 0 ≤ m * y k := mul_nonneg (le_of_lt hm) (hy_nonneg k); linarith)))
  rw [heq_seq] at h1
  have hfixL : L * (m * (1 + m * L)) = 2 * (m - 2 * l) * L := tendsto_nhds_unique h1 h2
  have hfac : m ^ 2 * L * (L - (m - 4 * l) / m ^ 2) = 0 := by field_simp [hm_ne]; linarith
  rcases mul_eq_zero.mp hfac with hmL | hLystar
  · rcases mul_eq_zero.mp hmL with hm0 | hL0
    · exact absurd hm0 (pow_ne_zero 2 hm_ne)
    · exact Or.inl hL0
  · exact Or.inr (sub_eq_zero.mp hLystar)

private theorem rational_recurrence_tendsto {m l : ℝ} (hm : 0 < m)
    {y : ℕ → ℝ} (hy_nonneg : ∀ k, 0 ≤ y k)
    (hy_step : ∀ k, y (k + 1) = (2 * (m - 2 * l) * y k) / (m * (1 + m * y k))) :
    (m / 4 ≤ l → Tendsto y atTop (nhds 0)) ∧
    (l < m / 4 →
      Tendsto y atTop (nhds (if y 0 = 0 then 0 else (m - 4 * l) / m ^ 2))) := by
  set ystar : ℝ := (m - 4 * l) / m ^ 2
  have hden_pos : ∀ k, 0 < 1 + m * y k := fun k ↦ by
    have : 0 ≤ m * y k := mul_nonneg (le_of_lt hm) (hy_nonneg k); linarith
  have hy_diff : ∀ k, y (k + 1) - y k = (m * y k * (ystar - y k)) / (1 + m * y k) := fun k ↦ by
    rw [hy_step k]; dsimp [ystar]; field_simp [ne_of_gt hm, ne_of_gt (hden_pos k)]; ring
  have hy_err : ∀ k, y (k + 1) - ystar = (y k - ystar) / (1 + m * y k) := fun k ↦ by
    rw [hy_step k]; dsimp [ystar]; field_simp [ne_of_gt hm, ne_of_gt (hden_pos k)]; ring
  have hanti_of_ge : (∀ k, ystar ≤ y k) → Antitone y := fun hge ↦
    antitone_nat_of_succ_le fun k ↦ by
      have hle0 : y (k + 1) - y k ≤ 0 := by
        rw [hy_diff k]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (le_of_lt hm) (hy_nonneg k)) (by linarith [hge k])) (le_of_lt (hden_pos k))
      linarith
  refine ⟨fun hl_ge ↦ ?_, fun hl_lt ↦ ?_⟩
  · have hystar_nonpos : ystar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg m)
    have hy_lim := tendsto_atTop_ciInf (hanti_of_ge fun k ↦ le_trans hystar_nonpos (hy_nonneg k))
      ⟨0, by rintro _ ⟨k, rfl⟩; exact hy_nonneg k⟩
    have hL_nonneg : 0 ≤ ⨅ k, y k := le_ciInf hy_nonneg
    rcases rational_recurrence_lim_eq_zero_or_ystar hm hy_nonneg hy_step hy_lim with h0 | hys
    · rwa [h0] at hy_lim
    · rw [hys] at hL_nonneg
      have h0' : ⨅ i, y i = 0 := hys.trans (le_antisymm hystar_nonpos hL_nonneg)
      rwa [h0'] at hy_lim
  · have hystar_pos : 0 < ystar := div_pos (by linarith) (sq_pos_of_pos hm)
    split_ifs with hy0_eq
    · have hy_zero : ∀ k, y k = 0 := fun k ↦ by
        induction k with | zero => exact hy0_eq | succ k ih => rw [hy_step k, ih]; simp
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ hy_zero k
    · have hy0_pos : 0 < y 0 := lt_of_le_of_ne (hy_nonneg 0) (Ne.symm hy0_eq)
      by_cases hy0_le : y 0 ≤ ystar
      · have hy_le : ∀ k, y k ≤ ystar := fun k ↦ by
          induction k with | zero => exact hy0_le | succ k ih =>
            have herr : y (k + 1) - ystar ≤ 0 := by
              rw [hy_err k]
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (hden_pos k))
            linarith
        have hy_mono : Monotone y := monotone_nat_of_le_succ fun k ↦ by
          have hge0 : 0 ≤ y (k + 1) - y k := by
            rw [hy_diff k]; exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hm) (hy_nonneg k))
              (by linarith [hy_le k])) (le_of_lt (hden_pos k))
          linarith
        have hy_bdd : BddAbove (Set.range y) := ⟨ystar, by rintro _ ⟨k, rfl⟩; exact hy_le k⟩
        have hlim := tendsto_atTop_ciSup hy_mono hy_bdd
        have hL_pos : 0 < ⨆ k, y k := lt_of_lt_of_le hy0_pos (le_ciSup hy_bdd 0)
        rcases rational_recurrence_lim_eq_zero_or_ystar hm hy_nonneg hy_step hlim with h0 | hys
        · exfalso; linarith
        · rwa [hys] at hlim
      · push Not at hy0_le
        have hy_ge : ∀ k, ystar ≤ y k := fun k ↦ by
          induction k with | zero => exact le_of_lt hy0_le | succ k ih =>
            have herr : 0 ≤ y (k + 1) - ystar := by
              rw [hy_err k]; exact div_nonneg (by linarith) (le_of_lt (hden_pos k))
            linarith
        have hy_bdd : BddBelow (Set.range y) := ⟨ystar, by rintro _ ⟨k, rfl⟩; exact hy_ge k⟩
        have hlim := tendsto_atTop_ciInf (hanti_of_ge hy_ge) hy_bdd
        have hL_pos : 0 < ⨅ k, y k := lt_of_lt_of_le hystar_pos (le_ciInf hy_ge)
        rcases rational_recurrence_lim_eq_zero_or_ystar hm hy_nonneg hy_step hlim with h0 | hys
        · exfalso; linarith
        · rwa [hys] at hlim

/-- **Theorem 4.6** (`th:lim_musminutoides_gen`): Convergence of the normalised simplified
two-dimensional system `\widetilde{SV}_{n,γ,λ}` whenever `γ = 1 / 2` or `λ = (n - 1) * γ`. -/
theorem normSimplified2DOp_tendsto {n : ℕ} (hn : 1 < n) {γ l : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hl0 : 0 ≤ l) (hl1 : l ≤ (n - 1) / 2)
    (hcond : γ = 1 / 2 ∨ l = (n - 1) * γ) {s : ℝ × ℝ} (hs : s ∈ simplifiedSimplex2D n) :
    (γ ≠ 1 / 2 →
      Tendsto (fun k ↦ (normSimplified2DOp n γ l)^[k] s) atTop
        (nhds (γ, (1 - 2 * γ) / (n - 1)))) ∧
    (γ = 1 / 2 → (n - 1) / 4 ≤ l →
      Tendsto (fun k ↦ (normSimplified2DOp n γ l)^[k] s) atTop (nhds (1 / 2, 0))) ∧
    (γ = 1 / 2 → l < (n - 1) / 4 →
      Tendsto (fun k ↦ (normSimplified2DOp n γ l)^[k] s) atTop
        (nhds (if s = (1 / 2, 0) then (1 / 2, 0)
          else (2 * l / (n - 1), (n - 1 - 4 * l) / (n - 1) ^ 2)))) := by
  have hn1 : (0 : ℝ) < n - 1 := cast_sub_one_pos hn
  have hmaps := mapsTo_normSimplified2DOp_simplex hn hγ0 hγ1 hl0 hl1
  have hinv : ∀ k : ℕ, (normSimplified2DOp n γ l)^[k] s ∈ simplifiedSimplex2D n := fun k ↦ by
    induction k with
    | zero => exact hs
    | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps ih
  refine ⟨?_, ?_, ?_⟩
  · intro hγ_ne
    have hlin : l = (n - 1) * γ := hcond.resolve_left hγ_ne
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Function.iterate_add_apply]; exact normSimplified2DOp_eq_of_lin hn hlin (hinv m)
  · intro hγ_half hl_ge
    subst hγ_half
    set m : ℝ := n - 1
    let y : ℕ → ℝ := fun k ↦ ((normSimplified2DOp n (1 / 2) l)^[k] s).2
    let x : ℕ → ℝ := fun k ↦ ((normSimplified2DOp n (1 / 2) l)^[k] s).1
    have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ (hinv k).2.1
    have hy_step : ∀ k, y (k + 1) = (2 * (m - 2 * l) * y k) / (m * (1 + m * y k)) := fun k ↦ by
      change ((normSimplified2DOp n (1 / 2) l)^[k + 1] s).2 = _
      rw [Function.iterate_succ']; exact normSimplified2DOp_half_step hn l (hinv k)
    have hy_lim := (rational_recurrence_tendsto hn1 hy_nonneg hy_step).1 hl_ge
    have hx_eq : x = fun k ↦ (1 - m * y k) / 2 := by
      ext k; have hsum := (hinv k).2.2; dsimp [x, y, m] at hsum ⊢; linarith
    have hx_lim : Tendsto x atTop (nhds (1 / 2)) := by
      rw [hx_eq]
      have h0 : Tendsto (fun k ↦ (1 - m * y k) / 2) atTop (nhds ((1 - m * 0) / 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := m)).mul hy_lim)).div_const 2
      simpa using h0
    exact hx_lim.prodMk_nhds hy_lim
  · intro hγ_half hl_lt
    subst hγ_half
    set m : ℝ := n - 1
    let y : ℕ → ℝ := fun k ↦ ((normSimplified2DOp n (1 / 2) l)^[k] s).2
    let x : ℕ → ℝ := fun k ↦ ((normSimplified2DOp n (1 / 2) l)^[k] s).1
    have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ (hinv k).2.1
    have hy_step : ∀ k, y (k + 1) = (2 * (m - 2 * l) * y k) / (m * (1 + m * y k)) := fun k ↦ by
      change ((normSimplified2DOp n (1 / 2) l)^[k + 1] s).2 = _
      rw [Function.iterate_succ']; exact normSimplified2DOp_half_step hn l (hinv k)
    have hy_lim := (rational_recurrence_tendsto hn1 hy_nonneg hy_step).2 hl_lt
    have hy0_iff : y 0 = 0 ↔ s = (1 / 2, 0) := by
      constructor
      · intro h0
        have hsum := hs.2.2; dsimp [y] at h0; rw [h0, mul_zero, add_zero] at hsum
        ext <;> (dsimp; linarith)
      · intro h0; simp [y, h0]
    have hx_eq : x = fun k ↦ (1 - m * y k) / 2 := by
      ext k; have hsum := (hinv k).2.2; dsimp [x, y, m] at hsum ⊢; linarith
    have hx_lim : Tendsto x atTop
        (nhds ((1 - m * (if y 0 = 0 then 0 else (m - 4 * l) / m ^ 2)) / 2)) := by
      rw [hx_eq]; exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hy_lim)).div_const 2
    have hlim_pair :
        ((1 - m * (if y 0 = 0 then 0 else (m - 4 * l) / m ^ 2)) / 2,
          if y 0 = 0 then 0 else (m - 4 * l) / m ^ 2) =
        if s = (1 / 2, 0) then (1 / 2, 0) else (2 * l / m, (m - 4 * l) / m ^ 2) := by
      by_cases hs0 : s = (1 / 2, 0)
      · have hy0 : y 0 = 0 := hy0_iff.mpr hs0
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim), ite_eq_left_iff.mpr (fun h ↦ (h hs0).elim)]
        ext
        · dsimp; ring
        · rfl
      · have hy0 : y 0 ≠ 0 := fun h ↦ hs0 (hy0_iff.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hy0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hs0 h).elim)]
        ext
        · dsimp; field_simp [ne_of_gt hn1]; ring
        · rfl
    have hpair := hx_lim.prodMk_nhds hy_lim
    rwa [hlim_pair] at hpair

private theorem normGenWoodLemmingOp_step_mem_simplex2D {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) {s : (Fin n → ℝ) × ℝ}
    (hs : s ∈ woodLemmingR γ) :
    let s₁ := normGenWoodLemmingOp γ s
    s₁ = embed2D n (s₁.1 0, s₁.1 ⟨1, hn⟩) ∧
      (s₁.1 0, s₁.1 ⟨1, hn⟩) ∈ simplifiedSimplex2D n := by
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  have hs₁ := (normGenWoodLemmingOp_mem_simplex_iff hn γ hγ hs.1).mpr hs
  obtain ⟨hx1_nonneg, hu1_pos, _, hsum⟩ := mem_singleMaleGonosomalSimplex_iff.mp hs₁
  have h0_eq : (normGenWoodLemmingOp γ s).1 0 = (normGenWoodLemmingOp γ s).2 := by
    rw [normGenWoodLemmingOp_fst, normGenWoodLemmingOp_snd]; simp
  have heq : normGenWoodLemmingOp γ s =
      embed2D n ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩) := by
    ext j
    · simp only [embed2D_fst]
      split_ifs with hj
      · subst hj; rfl
      · rw [normGenWoodLemmingOp_fst, normGenWoodLemmingOp_fst]; simp [hj, h1ne]
    · exact h0_eq.symm
  refine ⟨heq, ?_, hx1_nonneg ⟨1, hn⟩, ?_⟩
  · rw [h0_eq]; exact hu1_pos
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))] at hsum
    have herase : ∑ j ∈ Finset.univ.erase (0 : Fin n), (normGenWoodLemmingOp γ s).1 j =
        (n - 1) * (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩ := by
      have hconst : ∀ j ∈ Finset.univ.erase (0 : Fin n),
          (normGenWoodLemmingOp γ s).1 j = (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩ := fun j hj ↦ by
        rw [normGenWoodLemmingOp_fst, normGenWoodLemmingOp_fst]
        simp [Finset.ne_of_mem_erase hj, h1ne]
      rw [Finset.sum_congr rfl hconst, sum_erase_zero_const hn]
    rw [herase, h0_eq] at hsum; linarith

private theorem normGenWoodLemmingOp_embed2D {n : ℕ} [NeZero n] (hn : 1 < n) (γ : Fin n → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ simplifiedSimplex2D n) :
    normGenWoodLemmingOp γ (embed2D n p) =
      embed2D n (normSimplified2DOp n (γ 0) (∑ i ∈ Finset.univ.erase 0, γ i) p) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := ne_of_gt (cast_sub_one_pos hn)
  have hx_ne : p.1 ≠ 0 := ne_of_gt hp.1
  have hden_ne : p.1 + (n - 1) * p.2 ≠ 0 := ne_of_gt (simplifiedSimplex2D_den_pos hn hp)
  have hsum_x : ∑ i : Fin n, (if i = 0 then p.1 else p.2) = p.1 + (n - 1) * p.2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    simp only [↓reduceIte]
    have hconst : ∀ i ∈ Finset.univ.erase (0 : Fin n),
        (if i = 0 then p.1 else p.2) = p.2 := fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [Finset.sum_congr rfl hconst, sum_erase_zero_const hn]
  have hg : ∑ i : Fin n, γ i * (if i = 0 then p.1 else p.2) =
      γ 0 * p.1 + (∑ i ∈ Finset.univ.erase 0, γ i) * p.2 := embed2D_sum_gamma γ p
  have hc : ∑ i : Fin n, ((1 - 2 * γ i) / (n - 1)) * (if i = 0 then p.1 else p.2) =
      ((1 - 2 * γ 0) * p.1 + (n - 1 - 2 * ∑ i ∈ Finset.univ.erase 0, γ i) * p.2) / (n - 1) :=
    embed2D_sum_complement hn γ p
  ext j
  · simp only [normGenWoodLemmingOp_fst, normSimplified2DOp_apply,
      genWoodLemmingGamma_apply, embed2D_fst, embed2D_snd]
    split_ifs
    · rw [hsum_x, hg]
    · rw [hsum_x, hc]; field_simp [hx_ne, hn1, hden_ne]
  · simp only [normGenWoodLemmingOp_snd, normSimplified2DOp_apply, embed2D_fst, embed2D_snd]
    rw [hsum_x, hg]

private theorem iterate_normGenWoodLemmingOp_embed2D {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) (hγ0 : 0 < γ 0)
    {s : (Fin n → ℝ) × ℝ} (hs : s ∈ woodLemmingR γ) (k : ℕ) :
    (normGenWoodLemmingOp γ)^[k + 1] s =
      embed2D n
        ((normSimplified2DOp n (γ 0) (∑ i ∈ Finset.univ.erase 0, γ i))^[k]
          ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩)) := by
  set l := ∑ i ∈ Finset.univ.erase 0, γ i
  set s₁ := normGenWoodLemmingOp γ s
  have hmaps := mapsTo_normSimplified2DOp_simplex hn hγ0 (hγ 0).2
    (Finset.sum_nonneg fun i _ ↦ (hγ i).1) (sum_erase_le_half hn γ hγ)
  obtain ⟨hs₁_eq, hp₀⟩ := normGenWoodLemmingOp_step_mem_simplex2D hn γ hγ hs
  have hpk : ∀ r : ℕ, (normSimplified2DOp n (γ 0) l)^[r] (s₁.1 0, s₁.1 ⟨1, hn⟩) ∈
      simplifiedSimplex2D n := fun r ↦ by
    induction r with
    | zero => exact hp₀
    | succ r ihr => rw [Function.iterate_succ_apply']; exact hmaps ihr
  induction k with
  | zero => simpa [s₁] using hs₁_eq
  | succ k ih =>
      rw [Function.iterate_succ_apply' (normGenWoodLemmingOp γ) (k + 1) s,
        ih, normGenWoodLemmingOp_embed2D hn γ (hpk k)]
      dsimp only [l]; exact congr_arg (embed2D n) (Function.iterate_succ_apply' _ k _).symm

/-- **Remark 4.7** (`rem:aclaracion`): On `R`, the `(k + 1)`-st iterate of
`\widetilde{V}_{γ₁,...,γₙ}` agrees in its first two coordinates with the `k`-th iterate of
`\widetilde{SV}_{n,γ,λ}` starting from `(x₁^{(1)}, x₂^{(1)})`. -/
theorem iterate_normGenWoodLemmingOp_eq_simplified2D {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) (hγ0 : 0 < γ 0)
    {s : (Fin n → ℝ) × ℝ} (hs : s ∈ woodLemmingR γ) (k : ℕ) :
    let l := ∑ i ∈ Finset.univ.erase 0, γ i
    (normSimplified2DOp n (γ 0) l)^[k]
        ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩) =
      (((normGenWoodLemmingOp γ)^[k + 1] s).1 0,
        ((normGenWoodLemmingOp γ)^[k + 1] s).1 ⟨1, hn⟩) := by
  have h1ne : (⟨1, hn⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  rw [iterate_normGenWoodLemmingOp_embed2D hn γ hγ hγ0 hs k]; simp [h1ne]

private theorem continuous_embed2D (n : ℕ) [NeZero n] : Continuous (embed2D n) := by
  refine Continuous.prodMk (continuous_pi fun j ↦ ?_) continuous_fst
  split_ifs
  · exact continuous_fst
  · exact continuous_snd

/-- **Corollary 4.8** (`cor:NGO`): Whenever `γ 0 = 1 / 2` or
`∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0`, for every initial point `s ∈ R`, the sequence
`\widetilde{V}_{γ₁,...,γₙ}^k(s)` converges as `k → ∞`. -/
theorem normGenWoodLemmingOp_tendsto_of_all_nonneg {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2)
    (hcond : γ 0 = 1 / 2 ∨ ∑ i ∈ Finset.univ.erase 0, γ i = (n - 1) * γ 0)
    {s : (Fin n → ℝ) × ℝ} (hs : s ∈ woodLemmingR γ) :
    ∃ z_lim : (Fin n → ℝ) × ℝ,
      Tendsto (fun k ↦ (normGenWoodLemmingOp γ)^[k] s) atTop (nhds z_lim) := by
  set l := ∑ i ∈ Finset.univ.erase 0, γ i
  have hl0 : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ (hγ i).1
  have hl1 : l ≤ (n - 1) / 2 := sum_erase_le_half hn γ hγ
  have hγ0_pos : 0 < γ 0 := by
    rcases hcond with hhalf | hlin
    · linarith
    · obtain ⟨_, i₀, hi₀⟩ := hs
      have hγi₀_pos : 0 < γ i₀ := by
        by_contra! hle; rw [le_antisymm hle (hγ i₀).1, zero_mul] at hi₀; linarith
      by_contra! hle
      have h0 : γ 0 = 0 := le_antisymm hle (hγ 0).1
      have hl_zero : l = 0 := by rw [hlin, h0, mul_zero]
      by_cases hi₀0 : i₀ = 0
      · rw [hi₀0, h0] at hγi₀_pos; linarith
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hγ i).1).mp hl_zero i₀
          (Finset.mem_erase.mpr ⟨hi₀0, Finset.mem_univ _⟩)
        linarith
  obtain ⟨_, hp₀⟩ := normGenWoodLemmingOp_step_mem_simplex2D hn γ hγ hs
  obtain ⟨ht1, ht2a, ht2b⟩ := normSimplified2DOp_tendsto hn hγ0_pos (hγ 0).2 hl0 hl1 hcond hp₀
  have hex_2d : ∃ p_lim : ℝ × ℝ,
      Tendsto (fun k ↦ (normSimplified2DOp n (γ 0) l)^[k]
        ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩))
        atTop (nhds p_lim) := by
    by_cases hhalf : γ 0 = 1 / 2
    · by_cases hquarter : (n - 1) / 4 ≤ l
      · exact ⟨_, ht2a hhalf hquarter⟩
      · push Not at hquarter; exact ⟨_, ht2b hhalf hquarter⟩
    · exact ⟨_, ht1 hhalf⟩
  obtain ⟨p_lim, hp_lim⟩ := hex_2d
  refine ⟨embed2D n p_lim, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun k ↦ (normGenWoodLemmingOp γ)^[k + 1] s) =
      (fun k ↦ embed2D n ((normSimplified2DOp n (γ 0) l)^[k]
        ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩))) := by
    funext k; dsimp only [l]; exact iterate_normGenWoodLemmingOp_embed2D hn γ hγ hγ0_pos hs k
  rw [heq]; exact (continuous_embed2D n).continuousAt.tendsto.comp hp_lim

/-- **Corollary 4.8** (`cor:NGO`, literal hypothesis): If every non-zero fixed point of
`V_{γ₁,...,γₙ}` is non-negative, then for every initial point `s ∈ R`, the trajectory
`\widetilde{V}_{γ₁,...,γₙ}^k(s)` converges as `k → ∞`. -/
theorem normGenWoodLemmingOp_tendsto_of_fixedPoints_nonneg {n : ℕ} [NeZero n] (hn : 1 < n)
    (γ : Fin n → ℝ) (hγ : ∀ i : Fin n, 0 ≤ γ i ∧ γ i ≤ 1 / 2) (hpos : ∃ i : Fin n, γ i ≠ 0)
    (hfp : ∀ z : (Fin n → ℝ) × ℝ, z ≠ 0 → Function.IsFixedPt (genWoodLemmingOp γ) z →
      (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 ≤ z.2)
    {s : (Fin n → ℝ) × ℝ} (hs : s ∈ woodLemmingR γ) :
    ∃ z_lim : (Fin n → ℝ) × ℝ,
      Tendsto (fun k ↦ (normGenWoodLemmingOp γ)^[k] s) atTop (nhds z_lim) := by
  have hcond := (genWoodLemmingOp_all_fixedPoints_nonneg_iff hn γ hγ hpos).mp hfp
  exact normGenWoodLemmingOp_tendsto_of_all_nonneg hn γ hγ (hcond.imp And.left id) hs

end Convergence

section Example49

/-- In Example 4.9 (`n = 3`, `γ = ![1 / 2, 1 / 4, 0]`), the female structure constants match the
*Myopus schisticolor* / *Mus minutoides* gonosomal algebra table. -/
theorem woodLemmingExample_gamma_eq :
    genWoodLemmingGamma ![1 / 2, 1 / 4, 0] =
      ![![1 / 2, 0, 0], ![1 / 4, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genWoodLemmingGamma_apply] <;> norm_num

/-- In Example 4.9, the male structure constants are `![1 / 2, 1 / 4, 0]`. -/
theorem woodLemmingExample_gammaT_eq :
    genWoodLemmingGammaT ![1 / 2, 1 / 4, 0] = ![1 / 2, 1 / 4, 0] :=
  genWoodLemmingGammaT_def _

/-- In Example 4.9, `woodLemmingR ![1 / 2, 1 / 4, 0]` is the subset of `S^{3,1}` where
`0 < x₁` or `0 < x₂`. -/
theorem woodLemmingR_example_eq :
    woodLemmingR ![1 / 2, 1 / 4, 0] =
      {s ∈ singleMaleGonosomalSimplex 3 | 0 < s.1 0 ∨ 0 < s.1 1} := by
  ext s
  simp only [mem_woodLemmingR_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, i, hi⟩
    fin_cases i
    · exact ⟨hs, Or.inl (by norm_num at hi; linarith)⟩
    · exact ⟨hs, Or.inr (by norm_num at hi; linarith)⟩
    · exfalso; norm_num at hi
  · rintro ⟨hs, h0 | h1⟩
    · exact ⟨hs, 0, by norm_num; linarith⟩
    · exact ⟨hs, 1, by norm_num; linarith⟩

/-- Equivalent non-zero form of `woodLemmingR_example_eq`: `s.1 0 ≠ 0 ∨ s.1 1 ≠ 0` on `S^{3,1}`. -/
theorem woodLemmingR_example_ne_eq :
    woodLemmingR ![1 / 2, 1 / 4, 0] =
      {s ∈ singleMaleGonosomalSimplex 3 | s.1 0 ≠ 0 ∨ s.1 1 ≠ 0} := by
  rw [woodLemmingR_example_eq]
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, h0 | h1⟩
    · exact ⟨hs, Or.inl (ne_of_gt h0)⟩
    · exact ⟨hs, Or.inr (ne_of_gt h1)⟩
  · rintro ⟨hs, h0 | h1⟩
    · have hnn := (mem_singleMaleGonosomalSimplex_iff.mp hs).1
      exact ⟨hs, Or.inl (lt_of_le_of_ne (hnn 0) (Ne.symm h0))⟩
    · have hnn := (mem_singleMaleGonosomalSimplex_iff.mp hs).1
      exact ⟨hs, Or.inr (lt_of_le_of_ne (hnn 1) (Ne.symm h1))⟩

/-- **Example 4.9** (`al_musminutoides`, `op_musminutoides`): For `n = 3` and
`γ = ![1 / 2, 1 / 4, 0]` (modelling *Myopus schisticolor* and *Mus minutoides*),
`woodLemmingR γ` is the largest invariant subset of `singleMaleGonosomalSimplex 3`, and every
trajectory starting in `woodLemmingR γ` converges to `(![1 / 2, 0, 0], 1 / 2)` if
`s.1 1 = 0 ∧ s.1 2 = 0` and to `(![1 / 4, 1 / 4, 1 / 4], 1 / 4)` otherwise. -/
theorem woodLemming_example_tendsto :
    let γ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 0]
    (Set.MapsTo (normGenWoodLemmingOp γ) (woodLemmingR γ) (woodLemmingR γ) ∧
      ∀ S : Set ((Fin 3 → ℝ) × ℝ), S ⊆ singleMaleGonosomalSimplex 3 →
        Set.MapsTo (normGenWoodLemmingOp γ) S S → S ⊆ woodLemmingR γ) ∧
    ∀ s ∈ woodLemmingR γ,
      Tendsto (fun k ↦ (normGenWoodLemmingOp γ)^[k] s) atTop
        (nhds (if s.1 1 = 0 ∧ s.1 2 = 0 then (![1 / 2, 0, 0], 1 / 2)
          else (![1 / 4, 1 / 4, 1 / 4], 1 / 4))) := by
  intro γ
  have hn : 1 < 3 := by omega
  have hγ : ∀ i : Fin 3, 0 ≤ γ i ∧ γ i ≤ 1 / 2 := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hpos : ∃ i : Fin 3, γ i ≠ 0 := ⟨0, by norm_num [γ]⟩
  have hγ0_pos : 0 < γ 0 := by norm_num [γ]
  refine ⟨(genWoodLemming_largest_invariant_subset hn γ hγ hpos).1 hγ0_pos, ?_⟩
  intro s hs
  set l := ∑ i ∈ Finset.univ.erase (0 : Fin 3), γ i
  have hl_val : l = 1 / 4 := by
    have huniv : Finset.univ.erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by decide
    dsimp [l]; rw [huniv]; norm_num [γ]
  have hγ0_half : γ 0 = 1 / 2 := by norm_num [γ]
  obtain ⟨_, hp₀⟩ := normGenWoodLemmingOp_step_mem_simplex2D hn γ hγ hs
  have h2d := (normSimplified2DOp_tendsto hn hγ0_pos (hγ 0).2 (by linarith)
    (by linarith) (Or.inl hγ0_half) hp₀).2.2 hγ0_half (by linarith)
  have hcond_iff :
      ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩) = (1 / 2, 0) ↔
        s.1 1 = 0 ∧ s.1 2 = 0 := by
    obtain ⟨hx_nonneg, hu_pos, hx_pos, _⟩ := mem_singleMaleGonosomalSimplex_iff.mp hs.1
    have hden_ne : s.2 * ∑ i : Fin 3, s.1 i ≠ 0 := ne_of_gt (mul_pos hu_pos hx_pos)
    have hs1_snd : (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩ =
        (s.2 * ((1 / 4) * s.1 1 + (1 / 2) * s.1 2)) / (s.2 * ∑ i : Fin 3, s.1 i) := by
      simp only [normGenWoodLemmingOp_fst, genWoodLemmingGamma_apply, Fin.sum_univ_three]
      norm_num [γ]
    constructor
    · intro hp
      have hy0 : (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩ = 0 := congr_arg Prod.snd hp
      rw [hs1_snd, div_eq_zero_iff] at hy0
      have hnum0 : (1 / 4 : ℝ) * s.1 1 + (1 / 2 : ℝ) * s.1 2 = 0 :=
        (mul_eq_zero.mp (hy0.resolve_right hden_ne)).resolve_left (ne_of_gt hu_pos)
      exact ⟨by linarith [hx_nonneg 1, hx_nonneg 2], by linarith [hx_nonneg 1, hx_nonneg 2]⟩
    · rintro ⟨hx1, hx2⟩
      ext
      · simp only [normGenWoodLemmingOp_fst, genWoodLemmingGamma_apply, ↓reduceIte,
          Fin.sum_univ_three, hx1, hx2]
        have hs0_ne : s.1 0 ≠ 0 := by rw [Fin.sum_univ_three, hx1, hx2] at hx_pos; linarith
        norm_num [γ]; field_simp [ne_of_gt hu_pos, hs0_ne]
      · change (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩ = 0; rw [hs1_snd, hx1, hx2]; ring
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun k ↦ (normGenWoodLemmingOp γ)^[k + 1] s) =
      (fun k ↦ embed2D 3 ((normSimplified2DOp 3 (γ 0) l)^[k]
        ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩))) := by
    funext k; dsimp only [l]; exact iterate_normGenWoodLemmingOp_embed2D hn γ hγ hγ0_pos hs k
  rw [heq]
  have hlim_eq :
      (if s.1 1 = 0 ∧ s.1 2 = 0 then (![1 / 2, 0, 0], 1 / 2)
        else (![1 / 4, 1 / 4, 1 / 4], 1 / 4)) =
      embed2D 3
        (if ((normGenWoodLemmingOp γ s).1 0, (normGenWoodLemmingOp γ s).1 ⟨1, hn⟩) = (1 / 2, 0)
          then (1 / 2, 0)
          else (2 * l / ((3 : ℕ) - 1), ((3 : ℕ) - 1 - 4 * l) / ((3 : ℕ) - 1) ^ 2)) := by
    by_cases hcase : s.1 1 = 0 ∧ s.1 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcase).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (hcond_iff.mpr hcase)).elim)]
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      fin_cases i <;> simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hcase h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hcase (hcond_iff.mp h)).elim), hl_val]
      rw [show (2 * (1 / 4 : ℝ) / ((3 : ℕ) - 1),
        ((3 : ℕ) - 1 - 4 * (1 / 4 : ℝ)) / ((3 : ℕ) - 1) ^ 2) = (1 / 4, 1 / 4) by norm_num]
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      fin_cases i <;> simp
  rw [hlim_eq]; exact (continuous_embed2D 3).continuousAt.tendsto.comp h2d

end Example49

end Papers.arxiv_2502_06299
