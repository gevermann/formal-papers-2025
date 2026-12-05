module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11054.Defs
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import TauCeti.Probability.McDiarmid.Basic

/-!
# Rademacher Complexity and Finite-Sample Generalisation Bounds

Formalises the product-quantiser cell partition, induced ranking loss class, empirical Rademacher
complexity bound (`lem:rad-bound`), McDiarmid concentration for empirical Rademacher complexity,
and the unconditional finite-sample excess-distortion generalisation bounds (`thm:finite` and
`eq:excess-final`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_11054.productQuantizerCell`,
  `Papers.arxiv_2509_11054.productQuantizerCell_pairwiseDisjoint`,
  `Papers.arxiv_2509_11054.iUnion_productQuantizerCell_eq_univ`.
- `Papers.arxiv_2509_11054.rankingLossOfPair`,
  `Papers.arxiv_2509_11054.rankingLossOfPair_nonneg`,
  `Papers.arxiv_2509_11054.rankingLossOfPair_le_one`.
- `Papers.arxiv_2509_11054.productQuantizer_rademacher_bound`.
- `Papers.arxiv_2509_11054.abs_empiricalRademacherComplexity_sub_le_of_bdd`,
  `Papers.arxiv_2509_11054.measureReal_population_sub_empiricalRademacher_ge_le`,
  `Papers.arxiv_2509_11054.finite_sample_excess_distortion_bound`,
  `Papers.arxiv_2509_11054.finite_sample_excess_distortion_productQuantizer`.
- `Papers.arxiv_2509_11054.productQuantizerIndex`,
  `Papers.arxiv_2509_11054.mem_productQuantizerCell_productQuantizerIndex`,
  `Papers.arxiv_2509_11054.productQuantizerIndex_eq_of_mem`,
  `Papers.arxiv_2509_11054.measurable_productQuantizerIndex`,
  `Papers.arxiv_2509_11054.measurable_rankingLossOfPair_productQuantizer`,
  `Papers.arxiv_2509_11054.productQuantizerLossFinset`,
  `Papers.arxiv_2509_11054.productQuantizer_cellClass_rademacher_bound`,
  `Papers.arxiv_2509_11054.finite_sample_excess_distortion_of_cellDecoders`.

## Source correspondence

Corresponds to `sec/2_formatting.tex`.

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for the finite-class
restriction on `lem:rad-bound` and overall source notes.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2509_11054

/-! ### Product Quantiser Cell Partition and Loss Class -/

section ProductQuantizerClass

/-- Product quantiser cell $B^{(\mathbf{k})} = \prod_{m=1}^M B_m^{(k_m)}$ indexed by cell tuple
`k : ∀ m : Fin M, Fin (K m)`. -/
@[expose] def productQuantizerCell {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)) (k : ∀ m : Fin M, Fin (K m)) :
    Set (∀ m : Fin M, 𝒳 m) :=
  {x | ∀ m, x m ∈ B m (k m)}

/-- Definitional unfolding of `productQuantizerCell`. -/
lemma productQuantizerCell_def {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)) (k : ∀ m : Fin M, Fin (K m)) :
    productQuantizerCell B k = {x | ∀ m, x m ∈ B m (k m)} := rfl

/-- Membership characterisation for `productQuantizerCell`. -/
@[simp, grind =]
theorem mem_productQuantizerCell_iff {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)} {k : ∀ m : Fin M, Fin (K m)}
    {x : ∀ m : Fin M, 𝒳 m} :
    x ∈ productQuantizerCell B k ↔ ∀ m, x m ∈ B m (k m) := Iff.rfl

/-- Distinct product quantiser cells are pairwise disjoint whenever each marginal partition
`B m` is pairwise disjoint. -/
theorem productQuantizerCell_pairwiseDisjoint {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB : ∀ m : Fin M, Pairwise (Disjoint on B m)) :
    Pairwise (Disjoint on productQuantizerCell B) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ m, k₁ m ≠ k₂ m := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨m, hm⟩ := hex
  exact Set.disjoint_left.mp (hB m hm) (hx₁ m) (hx₂ m)

/-- Product quantiser cells cover the joint query space whenever each marginal family covers
`Set.univ`. -/
theorem iUnion_productQuantizerCell_eq_univ {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB : ∀ m : Fin M, ⋃ j : Fin (K m), B m j = Set.univ) :
    (⋃ k : ∀ m : Fin M, Fin (K m), productQuantizerCell B k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_productQuantizerCell_iff, Set.mem_univ, iff_true]
  have hx : ∀ m : Fin M, ∃ j : Fin (K m), x m ∈ B m j := fun m ↦ by
    have hmem : x m ∈ ⋃ j : Fin (K m), B m j := by rw [hB m]; exact Set.mem_univ _
    exact Set.mem_iUnion.mp hmem
  choose k hk using hx
  exact ⟨k, hk⟩

/-- Loss function $\ell_{(f, g)}(x, y) = d((x, y), g(f(x)))$ induced by a deterministic encoder
`enc : 𝒳 → C` and permutation decoder `dec : C → Equiv.Perm (Fin N)`. -/
@[expose] def rankingLossOfPair {𝒳 : Type*} {N : ℕ} {C : Type*}
    (enc : 𝒳 → C) (dec : C → Equiv.Perm (Fin N)) (z : 𝒳 × Fin N) : ℝ :=
  rankingDistortion (dec (enc z.1)) z.2

/-- Definitional unfolding of `rankingLossOfPair`. -/
lemma rankingLossOfPair_def {𝒳 : Type*} {N : ℕ} {C : Type*}
    (enc : 𝒳 → C) (dec : C → Equiv.Perm (Fin N)) (z : 𝒳 × Fin N) :
    rankingLossOfPair enc dec z = rankingDistortion (dec (enc z.1)) z.2 := rfl

/-- Evaluation lemma for `rankingLossOfPair`. -/
@[simp, grind =]
theorem rankingLossOfPair_apply {𝒳 : Type*} {N : ℕ} {C : Type*}
    (enc : 𝒳 → C) (dec : C → Equiv.Perm (Fin N)) (x : 𝒳) (y : Fin N) :
    rankingLossOfPair enc dec (x, y) = rankingDistortion (dec (enc x)) y := rfl

/-- `rankingLossOfPair` is nonnegative. -/
theorem rankingLossOfPair_nonneg {𝒳 : Type*} {N : ℕ} {C : Type*}
    (enc : 𝒳 → C) (dec : C → Equiv.Perm (Fin N)) (z : 𝒳 × Fin N) :
    0 ≤ rankingLossOfPair enc dec z :=
  rankingDistortion_nonneg (dec (enc z.1)) z.2

/-- `rankingLossOfPair` is bounded above by `1`. -/
theorem rankingLossOfPair_le_one {𝒳 : Type*} {N : ℕ} {C : Type*}
    (enc : 𝒳 → C) (dec : C → Equiv.Perm (Fin N)) (z : 𝒳 × Fin N) :
    rankingLossOfPair enc dec z ≤ 1 :=
  rankingDistortion_le_one (dec (enc z.1)) z.2

end ProductQuantizerClass

/-! ### Rademacher Complexity of Product Quantiser Classes (Lemma 6.1) -/

section RademacherBound

private lemma sqrt_add_le_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **Lemma 6.1 (`lem:rad-bound`)**: Empirical Rademacher complexity bound for a finite
`[0, 1]`-valued product-quantiser loss class `ℒ` of cardinality at most
$(\prod_{m=1}^M K_m) D_{\max}$. -/
theorem productQuantizer_rademacher_bound {𝒳 : Type*} {M N n Dmax : ℕ} {K : Fin M → ℕ}
    (hK : ∀ m : Fin M, 1 ≤ K m) (hD : 1 ≤ Dmax) (hn : 1 ≤ n)
    (ℒ : Finset ((𝒳 × Fin N) → ℝ)) (hℒ : ℒ.Nonempty)
    (hℒ_bdd : ∀ ℓ ∈ ℒ, ∀ z : 𝒳 × Fin N, 0 ≤ ℓ z ∧ ℓ z ≤ 1)
    (hℒ_card : ℒ.card ≤ (∏ m : Fin M, K m) * Dmax)
    (S : Fin n → 𝒳 × Fin N) :
    empiricalRademacherComplexity (ℒ : Set ((𝒳 × Fin N) → ℝ)) S ≤
      Real.sqrt (2 / (n : ℝ)) *
        (Real.sqrt (∑ m : Fin M, Real.log (K m : ℝ)) + Real.sqrt (Real.log (Dmax : ℝ))) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrad_massart :
      empiricalRademacherComplexity (ℒ : Set ((𝒳 × Fin N) → ℝ)) S ≤
        Real.sqrt (2 * Real.log (ℒ.card : ℝ) / (n : ℝ)) := by
    have hb : ∀ ℓ ∈ ℒ, ∀ i : Fin n, |ℓ (S i)| ≤ 1 := fun ℓ hℓ i ↦ by
      obtain ⟨h0, h1⟩ := hℒ_bdd ℓ hℓ (S i)
      rwa [abs_of_nonneg h0]
    simpa only [one_mul, Fintype.card_fin] using
      empiricalRademacherComplexity_finset_le ℒ hℒ S zero_le_one hb
  have hK_pos : ∀ m : Fin M, (0 : ℝ) < (K m : ℝ) := fun m ↦ by exact_mod_cast hK m
  have hD_pos : (0 : ℝ) < (Dmax : ℝ) := by exact_mod_cast hD
  have hcard_pos : (0 : ℝ) < (ℒ.card : ℝ) := Nat.cast_pos.mpr hℒ.card_pos
  have hcard_le : (ℒ.card : ℝ) ≤ (∏ m : Fin M, (K m : ℝ)) * (Dmax : ℝ) := by
    exact_mod_cast hℒ_card
  have hlog_card :
      Real.log (ℒ.card : ℝ) ≤ (∑ m : Fin M, Real.log (K m : ℝ)) + Real.log (Dmax : ℝ) := by
    calc
      Real.log (ℒ.card : ℝ)
        ≤ Real.log ((∏ m : Fin M, (K m : ℝ)) * (Dmax : ℝ)) := Real.log_le_log hcard_pos hcard_le
      _ = Real.log (∏ m : Fin M, (K m : ℝ)) + Real.log (Dmax : ℝ) :=
          Real.log_mul (Finset.prod_ne_zero_iff.mpr fun m _ ↦ (hK_pos m).ne') hD_pos.ne'
      _ = (∑ m : Fin M, Real.log (K m : ℝ)) + Real.log (Dmax : ℝ) := by
          rw [Real.log_prod fun m _ ↦ (hK_pos m).ne']
  set Λ : ℝ := ∑ m : Fin M, Real.log (K m : ℝ)
  set d : ℝ := Real.log (Dmax : ℝ)
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun m _ ↦ Real.log_nonneg (by exact_mod_cast hK m)
  have hd_nn : 0 ≤ d := Real.log_nonneg (by exact_mod_cast hD)
  have hsqrt_le :
      Real.sqrt (2 * Real.log (ℒ.card : ℝ) / (n : ℝ)) ≤
        Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Λ + Real.sqrt d) := by
    calc
      Real.sqrt (2 * Real.log (ℒ.card : ℝ) / (n : ℝ))
        ≤ Real.sqrt ((2 / (n : ℝ)) * (Λ + d)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_card zero_le_two)
            hn_pos.le
      _ = Real.sqrt (2 / (n : ℝ)) * Real.sqrt (Λ + d) := Real.sqrt_mul (by positivity) (Λ + d)
      _ ≤ Real.sqrt (2 / (n : ℝ)) * (Real.sqrt Λ + Real.sqrt d) :=
          mul_le_mul_of_nonneg_left (sqrt_add_le_aux hΛ_nn hd_nn) (Real.sqrt_nonneg _)
  exact hrad_massart.trans hsqrt_le

end RademacherBound

/-! ### Bounded Differences and Finite-Sample Generalisation Bounds (Theorem 6.2) -/

section FiniteSampleGeneralization

private lemma abs_csSup_image_sub_le_aux {ι : Type*} {S : Set ι} {u v : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hu : BddAbove (u '' S)) (hv : BddAbove (v '' S))
    (hdiff : ∀ f ∈ S, |u f - v f| ≤ c) :
    |sSup (u '' S) - sSup (v '' S)| ≤ c := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hc
  · refine abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (csSup_le (hne.image u) ?_),
       sub_le_iff_le_add.mpr (csSup_le (hne.image v) ?_)⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).1] : u f ≤ c + v f).trans
        (add_le_add_right (le_csSup hv ⟨f, hf, rfl⟩) c)
    · rintro _ ⟨f, hf, rfl⟩
      exact (by linarith [(abs_sub_le_iff.mp (hdiff f hf)).2] : v f ≤ c + u f).trans
        (add_le_add_right (le_csSup hu ⟨f, hf, rfl⟩) c)

private lemma abs_unit_mul_aux (u : ℤˣ) (r : ℝ) : |((u : ℤ) : ℝ) * r| = |r| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bddAbove_rad_image_of_unit_bdd {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℒ : Set (α → ℝ)} (hbdd : ∀ f ∈ ℒ, ∀ a : α, 0 ≤ f a ∧ f a ≤ 1)
    (ε : κ → ℤˣ) (x : κ → α) :
    BddAbove ((fun f : α → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((ε j : ℤ) : ℝ) * f (x j)) '' ℒ) := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  have hsum : |∑ j : κ, ((ε j : ℤ) : ℝ) * f (x j)| ≤ (Fintype.card κ : ℝ) := by
    calc
      |∑ j : κ, ((ε j : ℤ) : ℝ) * f (x j)|
        ≤ ∑ j : κ, |((ε j : ℤ) : ℝ) * f (x j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : κ, |f (x j)| := Finset.sum_congr rfl fun j _ ↦ abs_unit_mul_aux (ε j) (f (x j))
      _ ≤ ∑ _j : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨h0, h1⟩ := hbdd f hf (x j)
          rwa [abs_of_nonneg h0]
      _ = (Fintype.card κ : ℝ) := by simp
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel₀ hp.ne')

/-- Bounded-differences stability of `empiricalRademacherComplexity`: changing a single sample
coordinate changes $\widehat{\mathfrak{R}}_x(\mathcal{L})$ by at most $1 / |\kappa|$ for any
`[0, 1]`-valued class `ℒ`. -/
theorem abs_empiricalRademacherComplexity_sub_le_of_bdd {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℒ : Set (α → ℝ)} (hbdd : ∀ f ∈ ℒ, ∀ a : α, 0 ≤ f a ∧ f a ≤ 1)
    {i : κ} {x x' : κ → α} (hxx' : ∀ l, l ≠ i → x l = x' l) :
    |empiricalRademacherComplexity ℒ x - empiricalRademacherComplexity ℒ x'| ≤
      1 / (Fintype.card κ : ℝ) := by
  let _ := Classical.decEq κ
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let u (ε : κ → ℤˣ) (f : α → ℝ) : ℝ :=
    (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ((ε j : ℤ) : ℝ) * f (x j)
  let v (ε : κ → ℤˣ) (f : α → ℝ) : ℝ :=
    (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ((ε j : ℤ) : ℝ) * f (x' j)
  have hpt : ∀ ε : κ → ℤˣ, |sSup (u ε '' ℒ) - sSup (v ε '' ℒ)| ≤ 1 / (Fintype.card κ : ℝ) := by
    intro ε
    refine abs_csSup_image_sub_le_aux (by positivity)
      (bddAbove_rad_image_of_unit_bdd hbdd ε x)
      (bddAbove_rad_image_of_unit_bdd hbdd ε x') fun f hf ↦ ?_
    have hdiff_eq : u ε f - v ε f =
        (Fintype.card κ : ℝ)⁻¹ * (((ε i : ℤ) : ℝ) * (f (x i) - f (x' i))) := by
      dsimp only [u, v]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine (Finset.sum_eq_single i (fun l _ hli ↦ ?_) (by simp)).trans ?_
      · rw [hxx' l hli, sub_self]
      · ring
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hp), abs_unit_mul_aux, one_div]
    obtain ⟨hx0, hx1⟩ := hbdd f hf (x i)
    obtain ⟨hx'0, hx'1⟩ := hbdd f hf (x' i)
    have habs : |f (x i) - f (x' i)| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hp.le)).trans_eq (mul_one _)
  rw [← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card]
  have hcard_u : (0 : ℝ) < Fintype.card (κ → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hcard_u, div_le_iff₀ hcard_u]
  calc
    |∑ ε : κ → ℤˣ, (sSup (u ε '' ℒ) - sSup (v ε '' ℒ))|
      ≤ ∑ ε : κ → ℤˣ, |sSup (u ε '' ℒ) - sSup (v ε '' ℒ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ε : κ → ℤˣ, (1 / (Fintype.card κ : ℝ)) :=
        Finset.sum_le_sum fun ε _ ↦ hpt ε
    _ = (1 / (Fintype.card κ : ℝ)) * (Fintype.card (κ → ℤˣ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- McDiarmid lower-tail concentration for empirical Rademacher complexity: for any countable
measurable `[0, 1]`-valued class `ℒ` and `t ≥ 0`,
$\mathbb{P}(\mathfrak{R}_{\kappa, P}(\mathcal{L}) - \widehat{\mathfrak{R}}_X(\mathcal{L}) \ge t)
\le \exp(-2 |\kappa| t^2)$. -/
theorem measureReal_population_sub_empiricalRademacher_ge_le {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℒ : Set (α → ℝ)} (hcount : ℒ.Countable) (hmeas : ∀ f ∈ ℒ, Measurable f)
    (hbdd : ∀ f ∈ ℒ, ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real
      {x : κ → α | t ≤ populationRademacherComplexity κ P ℒ - empiricalRademacherComplexity ℒ x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2) := by
  have hsub := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ : κ ↦ P)
    (empiricalRademacherComplexity ℒ)
    (measurable_empiricalRademacherComplexity hcount hmeas)
    (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))
    (fun _ _ _ hxx' ↦ abs_empiricalRademacherComplexity_sub_le_of_bdd hbdd hxx')
  have hset :
      {x : κ → α | t ≤ populationRademacherComplexity κ P ℒ - empiricalRademacherComplexity ℒ x} =
      {x : κ → α | t ≤ (-(fun y : κ → α ↦ empiricalRademacherComplexity ℒ y -
        ∫ z, empiricalRademacherComplexity ℒ z ∂Measure.pi (fun _ : κ ↦ P))) x} := by
    ext x
    simp [populationRademacherComplexity_def]
  rw [hset]
  refine (hsub.neg.measure_ge_le ht).trans_eq ?_
  congr 1
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar :
      (((∑ _ : κ, (1 / (Fintype.card κ : ℝ)).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
        1 / (4 * (Fintype.card κ : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
  rw [hvar]
  field_simp
  ring

/-- **Theorem 6.2 (`thm:finite`)**: Unconditional finite-sample excess-distortion generalisation
bound for any countable measurable `[0, 1]`-valued loss class `ℒ` on `𝒳 × Fin N`. With probability
at least `1 - δ` over an i.i.d. sample `S` of size `n ≥ 1`, every loss `ℓ ∈ ℒ` satisfies
$\mathbb{E}_P[\ell] \le \widehat{\mathbb{E}}_S[\ell] + 4 \widehat{\mathfrak{R}}_S(\mathcal{L})
+ 3 \sqrt{\frac{\log(2/\delta)}{2n}}$. -/
theorem finite_sample_excess_distortion_bound {𝒳 : Type*} [MeasurableSpace 𝒳] {N n : ℕ}
    (hn : 1 ≤ n) (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    {ℒ : Set ((𝒳 × Fin N) → ℝ)} (hcount : ℒ.Countable)
    (hmeas : ∀ ℓ ∈ ℒ, Measurable ℓ)
    (hbdd : ∀ ℓ ∈ ℒ, ∀ z : 𝒳 × Fin N, 0 ≤ ℓ z ∧ ℓ z ≤ 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → 𝒳 × Fin N | ∀ ℓ ∈ ℒ,
        ∫ z, ℓ z ∂P ≤ empiricalExpectation S ℓ + 4 * empiricalRademacherComplexity ℒ S +
          3 * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have hfin_ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_one : δ < 1 := hδ.2
  have h2δ_gt_one : 1 < 2 / δ := by
    rw [one_lt_div hδ_pos]
    linarith
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos h2δ_gt_one
  set μ : Measure (Fin n → 𝒳 × Fin N) := Measure.pi fun _ : Fin n ↦ P
  set t : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_t : Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2) = δ / 2 := by
    rw [Fintype.card_fin]
    dsimp only [t]
    rw [Real.sq_sqrt (by positivity)]
    have harg : -2 * (n : ℝ) * (Real.log (2 / δ) / (2 * (n : ℝ))) = -Real.log (2 / δ) := by
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let ℒneg : Set ((𝒳 × Fin N) → ℝ) := (-·) '' ℒ
  have hcount_neg : ℒneg.Countable := hcount.image _
  have hmeas_neg : ∀ g ∈ ℒneg, Measurable g := by
    rintro g ⟨ℓ, hℓ, rfl⟩
    exact (hmeas ℓ hℓ).neg
  have hbdd_abs : ∀ ℓ ∈ ℒ, ∀ z : 𝒳 × Fin N, |ℓ z| ≤ 1 := fun ℓ hℓ z ↦ by
    obtain ⟨h0, h1⟩ := hbdd ℓ hℓ z
    rwa [abs_of_nonneg h0]
  have hbdd_neg : ∀ g ∈ ℒneg, ∀ z : 𝒳 × Fin N, |g z| ≤ 1 := by
    rintro g ⟨ℓ, hℓ, rfl⟩ z
    simpa only [Pi.neg_apply, abs_neg] using hbdd_abs ℓ hℓ z
  have hint_neg : ∀ g ∈ ℒneg, Integrable g P := fun g hg ↦
    Integrable.of_bound (hmeas_neg g hg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd_neg g hg z))
  have hosc_neg : ∀ g ∈ ℒneg, ∀ a b : 𝒳 × Fin N, |g a - g b| ≤ 1 := by
    rintro g ⟨ℓ, hℓ, rfl⟩ a b
    obtain ⟨ha0, ha1⟩ := hbdd ℓ hℓ a
    obtain ⟨hb0, hb1⟩ := hbdd ℓ hℓ b
    dsimp only
    simp only [Pi.neg_apply]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let E₁ : Set (Fin n → 𝒳 × Fin N) :=
    {S | t ≤ empiricalSupExcess P ℒneg S - ∫ y, empiricalSupExcess P ℒneg y ∂μ}
  let E₂ : Set (Fin n → 𝒳 × Fin N) :=
    {S | t ≤ populationRademacherComplexity (Fin n) P ℒ - empiricalRademacherComplexity ℒ S}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le measurable_const
      ((measurable_empiricalSupExcess P hcount_neg hmeas_neg).sub measurable_const)
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le measurable_const
      (measurable_const.sub (measurable_empiricalRademacherComplexity hcount hmeas))
  have hE₁_le : μ.real E₁ ≤ δ / 2 := by
    have h1 := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) P hcount_neg
      hmeas_neg hint_neg zero_lt_one hosc_neg ht_nn
    simpa only [one_pow, div_one, hexp_t] using h1
  have hE₂_le : μ.real E₂ ≤ δ / 2 :=
    (measureReal_population_sub_empiricalRademacher_ge_le (κ := Fin n) P hcount
      hmeas hbdd ht_nn).trans_eq hexp_t
  have hE_union : μ.real (E₁ ∪ E₂) ≤ δ := by
    calc
      μ.real (E₁ ∪ E₂) ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
      _ ≤ δ / 2 + δ / 2 := add_le_add hE₁_le hE₂_le
      _ = δ := add_halves δ
  have hsymm :
      ∫ y, empiricalSupExcess P ℒneg y ∂μ ≤ 2 * populationRademacherComplexity (Fin n) P ℒ := by
    have h1 := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hcount_neg
      hmeas_neg zero_le_one hbdd_neg
    have hrad_neg :
        populationRademacherComplexity (Fin n) P ℒneg =
          populationRademacherComplexity (Fin n) P ℒ := by
      dsimp only [ℒneg]
      simp_rw [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]
    rw [hrad_neg] at h1
    exact h1
  have hsub_good :
      (E₁ ∪ E₂)ᶜ ⊆
        {S : Fin n → 𝒳 × Fin N | ∀ ℓ ∈ ℒ,
          ∫ z, ℓ z ∂P ≤ empiricalExpectation S ℓ + 4 * empiricalRademacherComplexity ℒ S +
            3 * t} := by
    intro S hS ℓ hℓ
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hS
    have hS₁ : empiricalSupExcess P ℒneg S - ∫ y, empiricalSupExcess P ℒneg y ∂μ < t :=
      not_le.mp hS.1
    have hS₂ :
        populationRademacherComplexity (Fin n) P ℒ - empiricalRademacherComplexity ℒ S < t :=
      not_le.mp hS.2
    have hneg_mem : (-ℓ) ∈ ℒneg := ⟨ℓ, hℓ, rfl⟩
    have hle_sup :
        ∫ z, ℓ z ∂P - empiricalExpectation S ℓ ≤ empiricalSupExcess P ℒneg S := by
      have hdiff :
          empiricalExpectation S (-ℓ) - ∫ z, (-ℓ) z ∂P =
            ∫ z, ℓ z ∂P - empiricalExpectation S ℓ := by
        rw [Pi.neg_def, empiricalExpectation_neg, integral_neg]
        ring
      rw [← hdiff]
      exact le_empiricalSupExcess
        (bddAbove_empiricalSupExcess_of_osc P hint_neg hosc_neg S) hneg_mem
    have hrad_nn : 0 ≤ empiricalRademacherComplexity ℒ S :=
      empiricalRademacherComplexity_nonneg ⟨1, fun f hf i ↦ hbdd_abs f hf (S i)⟩
    linarith
  calc
    1 - δ ≤ 1 - μ.real (E₁ ∪ E₂) := sub_le_sub_left hE_union 1
    _ = μ.real (E₁ ∪ E₂)ᶜ := by
        rw [measureReal_compl (hE₁_meas.union hE₂_meas), probReal_univ]
    _ ≤ μ.real
          {S : Fin n → 𝒳 × Fin N | ∀ ℓ ∈ ℒ,
            ∫ z, ℓ z ∂P ≤ empiricalExpectation S ℓ + 4 * empiricalRademacherComplexity ℒ S +
              3 * t} :=
        measureReal_mono hsub_good

/-- **Equation (20) (`eq:excess-final`)**: Finite-sample excess-distortion bound instantiated on
a finite `[0, 1]`-valued product-quantiser loss class `ℒ` of cardinality at most
$(\prod_{m=1}^M K_m) D_{\max}$. -/
theorem finite_sample_excess_distortion_productQuantizer {𝒳 : Type*} [MeasurableSpace 𝒳]
    {M N n Dmax : ℕ} {K : Fin M → ℕ}
    (hK : ∀ m : Fin M, 1 ≤ K m) (hD : 1 ≤ Dmax) (hn : 1 ≤ n)
    (P : Measure (𝒳 × Fin N)) [IsProbabilityMeasure P]
    (ℒ : Finset ((𝒳 × Fin N) → ℝ)) (hℒ : ℒ.Nonempty)
    (hmeas : ∀ ℓ ∈ ℒ, Measurable ℓ)
    (hℒ_bdd : ∀ ℓ ∈ ℒ, ∀ z : 𝒳 × Fin N, 0 ≤ ℓ z ∧ ℓ z ≤ 1)
    (hℒ_card : ℒ.card ≤ (∏ m : Fin M, K m) * Dmax)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → 𝒳 × Fin N | ∀ ℓ ∈ ℒ,
        ∫ z, ℓ z ∂P ≤ empiricalExpectation S ℓ +
          4 * (Real.sqrt (2 / (n : ℝ)) *
            (Real.sqrt (∑ m : Fin M, Real.log (K m : ℝ)) + Real.sqrt (Real.log (Dmax : ℝ)))) +
          3 * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have hbase := finite_sample_excess_distortion_bound hn P ℒ.countable_toSet hmeas hℒ_bdd hδ
  refine hbase.trans (measureReal_mono fun S hS ℓ hℓ ↦ ?_)
  have hSℓ := hS ℓ hℓ
  have hrad := productQuantizer_rademacher_bound hK hD hn ℒ hℒ hℒ_bdd hℒ_card S
  linarith

end FiniteSampleGeneralization

/-! ### Cell-Indexed Product Quantisers and Finite-Sample Bounds -/

section ProductQuantizerCellSpecialization

private lemma exists_mem_productQuantizerCell {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ) (x : ∀ m, 𝒳 m) :
    ∃ k : ∀ m : Fin M, Fin (K m), x ∈ productQuantizerCell B k := by
  rw [← Set.mem_iUnion, iUnion_productQuantizerCell_eq_univ hB_cov]
  exact Set.mem_univ x

/-- Cell index vector `productQuantizerIndex B hB_cov x : ∀ m, Fin (K m)` assigning each
multimodal query `x` to a covering product-quantiser cell `productQuantizerCell B k`. -/
def productQuantizerIndex {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ) (x : ∀ m, 𝒳 m) :
    ∀ m : Fin M, Fin (K m) :=
  Classical.choose (exists_mem_productQuantizerCell hB_cov x)

/-- Every query `x` belongs to the product-quantiser cell indexed by
`productQuantizerIndex B hB_cov x`. -/
theorem mem_productQuantizerCell_productQuantizerIndex {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ) (x : ∀ m, 𝒳 m) :
    x ∈ productQuantizerCell B (productQuantizerIndex B hB_cov x) :=
  Classical.choose_spec (exists_mem_productQuantizerCell hB_cov x)

/-- Under pairwise-disjoint marginal partitions, `productQuantizerIndex B hB_cov x` uniquely
identifies the cell `k` containing `x`. -/
theorem productQuantizerIndex_eq_of_mem {M : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (hB_disj : ∀ m : Fin M, Pairwise (Disjoint on B m))
    {k : ∀ m : Fin M, Fin (K m)} {x : ∀ m, 𝒳 m} (hx : x ∈ productQuantizerCell B k) :
    productQuantizerIndex B hB_cov x = k := by
  by_contra hne
  have hdisj := productQuantizerCell_pairwiseDisjoint hB_disj hne
  exact Set.disjoint_left.mp hdisj (mem_productQuantizerCell_productQuantizerIndex hB_cov x) hx

/-- Under measurable pairwise-disjoint covering marginal partitions, `productQuantizerIndex`
is measurable with respect to the product $\sigma$-algebra on `∀ m, 𝒳 m`. -/
theorem measurable_productQuantizerIndex {M : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (hB_meas : ∀ m : Fin M, ∀ j : Fin (K m), MeasurableSet (B m j))
    (hB_disj : ∀ m : Fin M, Pairwise (Disjoint on B m)) :
    Measurable (productQuantizerIndex B hB_cov) := by
  rw [measurable_pi_iff]
  intro m
  refine measurable_to_countable' fun j ↦ ?_
  have hpre :
      (fun x : ∀ i, 𝒳 i ↦ productQuantizerIndex B hB_cov x m) ⁻¹' {j} =
        (fun x : ∀ i, 𝒳 i ↦ x m) ⁻¹' B m j := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hxm
      have hx := mem_productQuantizerCell_productQuantizerIndex hB_cov x m
      rwa [hxm] at hx
    · intro hxm
      by_contra hne
      have hx := mem_productQuantizerCell_productQuantizerIndex hB_cov x m
      exact Set.disjoint_left.mp (hB_disj m hne) hx hxm
  rw [hpre]
  exact (hB_meas m j).preimage (measurable_pi_apply m)

/-- Ranking loss induced by a cell-indexed product quantiser and decoder `dec` is measurable
whenever each marginal cell is measurable and pairwise disjoint. -/
theorem measurable_rankingLossOfPair_productQuantizer {M N : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (hB_meas : ∀ m : Fin M, ∀ j : Fin (K m), MeasurableSet (B m j))
    (hB_disj : ∀ m : Fin M, Pairwise (Disjoint on B m))
    (dec : (∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N)) :
    Measurable (rankingLossOfPair (productQuantizerIndex B hB_cov) dec) := by
  have hcomp :
      rankingLossOfPair (productQuantizerIndex B hB_cov) dec =
        (fun p : (∀ m : Fin M, Fin (K m)) × Fin N ↦ rankingDistortion (dec p.1) p.2) ∘
          Prod.map (productQuantizerIndex B hB_cov) id := rfl
  rw [hcomp]
  exact (measurable_of_finite _).comp
    ((measurable_productQuantizerIndex hB_cov hB_meas hB_disj).prodMap measurable_id)

/-- Finite loss class induced by a cell-indexed product quantiser `productQuantizerIndex B hB_cov`
and a finite family of cell decoders `Decs`. -/
def productQuantizerLossFinset {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))) :
    Finset (((∀ m, 𝒳 m) × Fin N) → ℝ) :=
  let _ := Classical.decEq (((∀ m, 𝒳 m) × Fin N) → ℝ)
  Decs.image (fun dec ↦ rankingLossOfPair (productQuantizerIndex B hB_cov) dec)

/-- Membership characterisation for `productQuantizerLossFinset`. -/
theorem mem_productQuantizerLossFinset_iff {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    {hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ}
    {Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))}
    {ℓ : ((∀ m, 𝒳 m) × Fin N) → ℝ} :
    ℓ ∈ productQuantizerLossFinset B hB_cov Decs ↔
      ∃ dec ∈ Decs, rankingLossOfPair (productQuantizerIndex B hB_cov) dec = ℓ := by
  let _ := Classical.decEq (((∀ m, 𝒳 m) × Fin N) → ℝ)
  exact Finset.mem_image

/-- Every decoder `dec ∈ Decs` induces a loss function belonging to
`productQuantizerLossFinset B hB_cov Decs`. -/
theorem mem_productQuantizerLossFinset_of_mem {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    {Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))}
    {dec : (∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N)} (hdec : dec ∈ Decs) :
    rankingLossOfPair (productQuantizerIndex B hB_cov) dec ∈
      productQuantizerLossFinset B hB_cov Decs :=
  mem_productQuantizerLossFinset_iff.mpr ⟨dec, hdec, rfl⟩

/-- `productQuantizerLossFinset` is nonempty whenever `Decs` is nonempty. -/
theorem productQuantizerLossFinset_nonempty {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    {B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m)}
    {hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ}
    {Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))}
    (hDecs : Decs.Nonempty) :
    (productQuantizerLossFinset B hB_cov Decs).Nonempty := by
  obtain ⟨dec, hdec⟩ := hDecs
  exact ⟨_, mem_productQuantizerLossFinset_of_mem B hB_cov hdec⟩

/-- The cardinality of `productQuantizerLossFinset` is at most `Decs.card`. -/
theorem productQuantizerLossFinset_card_le {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))) :
    (productQuantizerLossFinset B hB_cov Decs).card ≤ Decs.card := by
  let _ := Classical.decEq (((∀ m, 𝒳 m) × Fin N) → ℝ)
  exact Finset.card_image_le

/-- Coercion of `productQuantizerLossFinset` to `Set` as the image of `Decs`. -/
theorem coe_productQuantizerLossFinset {M N : ℕ} {𝒳 : Fin M → Type*} {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))) :
    (productQuantizerLossFinset B hB_cov Decs : Set (((∀ m, 𝒳 m) × Fin N) → ℝ)) =
      (fun dec ↦ rankingLossOfPair (productQuantizerIndex B hB_cov) dec) '' (Decs : Set _) := by
  ext ℓ
  simp only [Finset.mem_coe, mem_productQuantizerLossFinset_iff, Set.mem_image]

/-- **Lemma 6.1 (`lem:rad-bound`) for cell-indexed product quantisers**: Empirical Rademacher
complexity bound for the induced loss class `productQuantizerLossFinset B hB_cov Decs` of a
cell-indexed product quantiser with at most $(\prod_{m=1}^M K_m) D_{\max}$ decoders. -/
theorem productQuantizer_cellClass_rademacher_bound {M N n Dmax : ℕ} {𝒳 : Fin M → Type*}
    {K : Fin M → ℕ} (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (hK : ∀ m : Fin M, 1 ≤ K m) (hD : 1 ≤ Dmax) (hn : 1 ≤ n)
    (Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))) (hDecs : Decs.Nonempty)
    (hDecs_card : Decs.card ≤ (∏ m : Fin M, K m) * Dmax)
    (S : Fin n → (∀ m, 𝒳 m) × Fin N) :
    empiricalRademacherComplexity
        (productQuantizerLossFinset B hB_cov Decs : Set (((∀ m, 𝒳 m) × Fin N) → ℝ)) S ≤
      Real.sqrt (2 / (n : ℝ)) *
        (Real.sqrt (∑ m : Fin M, Real.log (K m : ℝ)) + Real.sqrt (Real.log (Dmax : ℝ))) := by
  refine productQuantizer_rademacher_bound hK hD hn (productQuantizerLossFinset B hB_cov Decs)
    (productQuantizerLossFinset_nonempty hDecs) ?_ ?_ S
  · intro ℓ hℓ z
    obtain ⟨dec, -, rfl⟩ := mem_productQuantizerLossFinset_iff.mp hℓ
    exact ⟨rankingLossOfPair_nonneg _ dec z, rankingLossOfPair_le_one _ dec z⟩
  · exact (productQuantizerLossFinset_card_le B hB_cov Decs).trans hDecs_card

/-- **Theorem 6.2 (`thm:finite`, `eq:excess-final`) for cell-indexed product quantisers**:
With probability at least `1 - δ` over an i.i.d. sample `S` of size `n ≥ 1`, every decoder
`dec ∈ Decs` paired with the cell-index encoder `productQuantizerIndex B hB_cov` satisfies the
finite-sample excess-distortion bound. -/
theorem finite_sample_excess_distortion_of_cellDecoders {M N n Dmax : ℕ} {𝒳 : Fin M → Type*}
    [∀ m, MeasurableSpace (𝒳 m)] {K : Fin M → ℕ}
    (B : ∀ m : Fin M, Fin (K m) → Set (𝒳 m))
    (hB_cov : ∀ m : Fin M, (⋃ j : Fin (K m), B m j) = Set.univ)
    (hB_meas : ∀ m : Fin M, ∀ j : Fin (K m), MeasurableSet (B m j))
    (hB_disj : ∀ m : Fin M, Pairwise (Disjoint on B m))
    (hK : ∀ m : Fin M, 1 ≤ K m) (hD : 1 ≤ Dmax) (hn : 1 ≤ n)
    (P : Measure ((∀ m, 𝒳 m) × Fin N)) [IsProbabilityMeasure P]
    (Decs : Finset ((∀ m : Fin M, Fin (K m)) → Equiv.Perm (Fin N))) (hDecs : Decs.Nonempty)
    (hDecs_card : Decs.card ≤ (∏ m : Fin M, K m) * Dmax)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → (∀ m, 𝒳 m) × Fin N | ∀ dec ∈ Decs,
        ∫ z, rankingLossOfPair (productQuantizerIndex B hB_cov) dec z ∂P ≤
          empiricalExpectation S (rankingLossOfPair (productQuantizerIndex B hB_cov) dec) +
            4 * (Real.sqrt (2 / (n : ℝ)) *
              (Real.sqrt (∑ m : Fin M, Real.log (K m : ℝ)) +
                Real.sqrt (Real.log (Dmax : ℝ)))) +
            3 * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  have hbase := finite_sample_excess_distortion_productQuantizer hK hD hn P
    (productQuantizerLossFinset B hB_cov Decs)
    (productQuantizerLossFinset_nonempty hDecs)
    (fun ℓ hℓ ↦ by
      obtain ⟨dec, -, rfl⟩ := mem_productQuantizerLossFinset_iff.mp hℓ
      exact measurable_rankingLossOfPair_productQuantizer hB_cov hB_meas hB_disj dec)
    (fun ℓ hℓ z ↦ by
      obtain ⟨dec, -, rfl⟩ := mem_productQuantizerLossFinset_iff.mp hℓ
      exact ⟨rankingLossOfPair_nonneg _ dec z, rankingLossOfPair_le_one _ dec z⟩)
    ((productQuantizerLossFinset_card_le B hB_cov Decs).trans hDecs_card)
    hδ
  refine hbase.trans (measureReal_mono fun S hS dec hdec ↦ ?_)
  exact hS (rankingLossOfPair (productQuantizerIndex B hB_cov) dec)
    (mem_productQuantizerLossFinset_of_mem B hB_cov hdec)

end ProductQuantizerCellSpecialization

end Papers.arxiv_2509_11054

end
