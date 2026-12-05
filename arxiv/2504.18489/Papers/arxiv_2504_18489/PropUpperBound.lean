module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasin Manurangsi, Raghu Meka, "Tight Lower
   Bound for Multicolor Discrepancy", arXiv:2504.18489, https://arxiv.org/abs/2504.18489, DOI:
   https://doi.org/10.46298/theoretics.26.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18489.Allocation
public import Papers.arxiv_2504_18489.MulticolorDiscrepancy

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proportionality Upper Bound via Asymmetric Discrepancy

Formalization of the $O(\sqrt{n_1})$ upper bound on the worst-case proportionality threshold
$c^{\mathrm{PROP}}(n_1, \dots, n_k)$ via asymmetric $k$-color discrepancy from Section 5 and
Section 5.2 of Pasin Manurangsi and Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy*
(`arXiv:2504.18489`).

## Main declarations

- `FairDivision.isPROPBound_of_ge`: dummy-good zero-padding reduction showing that proving
  $\mathrm{PROP}c$ existence for all sufficiently large item counts $m' \ge M$ implies
  `IsPROPBound sizes c` for all $m \in \mathbb{N}$.
- `FairDivision.bundleUtility_add_sdiff_le` and `FairDivision.exists_top_subsets_prop_bounds`:
  nonnegative additive utility disjoint-union inequality and top-$r$ sorted subset averaging
  bounds ($2H$ and $kH$ most valuable items).
- `FairDivision.one_div_le_maxAsymDiscrepancy_of_exists_pos` and
  `FairDivision.one_le_ceil_maxAsymDiscrepancy_of_exists_pos`: single-good lower bound showing
  $1/k \le \mathrm{exodisc}(n_1, \dots, n_k)$ and $1 \le \lceil \mathrm{exodisc}(n_1, \dots, n_k)
  \rceil$ whenever $k \ge 2$ and at least one group is nonempty.
- `FairDivision.isPROPBound_two_mul_ceil_maxAsymDiscrepancy` and
  `FairDivision.cPROP_le_two_mul_ceil_maxAsymDiscrepancy`: general upper bound
  $c^{\mathrm{PROP}}(n_1, \dots, n_k) \le 2 \lceil \mathrm{exodisc}(n_1, \dots, n_k) \rceil$ for
  all $k \ge 1$ and arbitrary group sizes.
- `FairDivision.cPROP_le_const_mul_sqrt`, `FairDivision.exists_pos_cPROP_le_mul_sqrt`, and
  `FairDivision.cPROP_const_le_const_mul_sqrt_div`: explicit and asymptotic $O(\sqrt{n_1})$
  proportionality upper bounds, together with the equal-group specialization $O(\sqrt{n/k})$.
- `FairDivision.witness_cPROP_upper_bound_eight_four_two`: intended-domain non-vacuity and
  non-degeneracy witness for $k = 3$ and strictly decreasing group sizes $(8, 4, 2)$.

## Source correspondence

- `content.tex`, Section 5 (`\label{thm:odisc-to-prop}`,
  lines 267–269, and Section 5.2, lines 352–397): `FairDivision.isPROPBound_of_ge`,
  `FairDivision.bundleUtility_add_sdiff_le`, `FairDivision.exists_top_subsets_prop_bounds`,
  `FairDivision.one_div_le_maxAsymDiscrepancy_of_exists_pos`,
  `FairDivision.one_le_ceil_maxAsymDiscrepancy_of_exists_pos`,
  `FairDivision.isPROPBound_two_mul_ceil_maxAsymDiscrepancy`,
  `FairDivision.cPROP_le_two_mul_ceil_maxAsymDiscrepancy`.
- `content.tex`, Section 5 (`\label{cor:prop-ub-main}`,
  lines 249–252): `FairDivision.cPROP_le_const_mul_sqrt`,
  `FairDivision.exists_pos_cPROP_le_mul_sqrt`, `FairDivision.cPROP_const_le_const_mul_sqrt_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace FairDivision

open scoped Matrix

/-! ### Zero-utility dummy-good padding -/

section DummyPadding

/-- Restricting a bundle partition of `Fin m'` along `Fin.castLE` yields a bundle partition of
`Fin m`. -/
lemma isBundlePartition_restrict_castLE {k m m' : ℕ} (hle : m ≤ m')
    {A' : Fin k → Finset (Fin m')} (hA' : IsBundlePartition A') :
    IsBundlePartition (fun i ↦ Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ A' i) := by
  rw [isBundlePartition_iff]
  refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, fun g ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact Finset.disjoint_left.mp (hA'.disjoint hne) hg₁ hg₂
  · obtain ⟨i, hi⟩ := hA'.exists_mem (Fin.castLE hle g)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩⟩

/-- Extending an item utility `v : Fin m → ℝ` by `0` on `Fin m'` (`m ≤ m'`) preserves the utility
of every subset under `Fin.castLE` preimage restriction. -/
lemma bundleUtility_padZero_filter {m m' : ℕ} (hle : m ≤ m') (v : Fin m → ℝ)
    (S : Finset (Fin m')) :
    bundleUtility (fun g : Fin m' ↦ if hg : g.1 < m then v ⟨g.1, hg⟩ else 0) S =
      bundleUtility v (Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ S) := by
  let f : Fin m ↪ Fin m' := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let R : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ S
  have hsub : R.map f ⊆ S := by
    intro g' hg'
    obtain ⟨g, hgR, rfl⟩ := Finset.mem_map.mp hg'
    exact (Finset.mem_filter.mp hgR).2
  have hzero : ∀ g' ∈ S, g' ∉ R.map f →
      (if hg : g'.1 < m then v ⟨g'.1, hg⟩ else 0) = 0 := by
    intro g' hg'S hg'not
    by_cases hg : g'.1 < m
    · exfalso
      apply hg'not
      refine Finset.mem_map.mpr ⟨⟨g'.1, hg⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castLE] using hg'S⟩
    · simp [hg]
  rw [bundleUtility_apply, bundleUtility_apply, ← Finset.sum_subset hsub hzero,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [f]

/-- Restricting a $\mathrm{PROP}c$ bundle partition for a zero-padded utility profile on `Fin m'`
(`m ≤ m'`) yields a $\mathrm{PROP}c$ bundle partition on `Fin m`. -/
theorem isPROPAllocation_restrict_padZero {k m m' c : ℕ} (hle : m ≤ m') {sizes : Fin k → ℕ}
    (u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ) {A' : Fin k → Finset (Fin m')}
    (hPR' : IsPROPAllocation sizes
      (fun i j (g : Fin m') ↦ if hg : g.1 < m then u i j ⟨g.1, hg⟩ else 0) A' c) :
    IsPROPAllocation sizes u
      (fun i ↦ Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ A' i) c := by
  classical
  rw [isPROPAllocation_iff] at hPR' ⊢
  intro i j
  obtain ⟨B', hB'sub, hB'card, hB'ineq⟩ := hPR' i j
  let f : Fin m ↪ Fin m' := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let R : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ B'
  refine ⟨R, fun g hg ↦ ?_, ?_, ?_⟩
  · have hgB' : Fin.castLE hle g ∈ B' := (Finset.mem_filter.mp hg).2
    have hg_not_A' : Fin.castLE hle g ∉ A' i := (Finset.mem_sdiff.mp (hB'sub hgB')).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, fun hgA ↦
      hg_not_A' (Finset.mem_filter.mp hgA).2⟩
  · have hRf : R.map f ⊆ B' := by
      intro g' hg'
      obtain ⟨g, hgR, rfl⟩ := Finset.mem_map.mp hg'
      exact (Finset.mem_filter.mp hgR).2
    calc
      R.card = (R.map f).card := (Finset.card_map f).symm
      _ ≤ B'.card := Finset.card_le_card hRf
      _ ≤ c := hB'card
  · have huniv_eq : (Finset.univ.filter fun g : Fin m ↦
        Fin.castLE hle g ∈ (Finset.univ : Finset (Fin m'))) = Finset.univ := by
      ext g; simp
    rw [← bundleUtility_padZero_filter hle (u i j) (A' i),
      ← bundleUtility_padZero_filter hle (u i j) B']
    have huniv_u := bundleUtility_padZero_filter hle (u i j) Finset.univ
    rw [huniv_eq] at huniv_u
    rwa [← huniv_u]

/-- To establish `IsPROPBound sizes c`, it suffices to prove the existence of $\mathrm{PROP}c$
bundle partitions for all good counts $m' \ge M$ above a given threshold $M$. -/
theorem isPROPBound_of_ge {k : ℕ} {sizes : Fin k → ℕ} {c : ℕ} (M : ℕ)
    (h : ∀ m' : ℕ, M ≤ m' → ∀ u' : ∀ i : Fin k, Fin (sizes i) → Fin m' → ℝ,
      (∀ i j g, 0 ≤ u' i j g) →
        ∃ A' : Fin k → Finset (Fin m'), IsBundlePartition A' ∧ IsPROPAllocation sizes u' A' c) :
    IsPROPBound sizes c := by
  rw [isPROPBound_iff]
  intro m u hu
  let m' : ℕ := max m M
  have hm : m ≤ m' := le_max_left m M
  have hM : M ≤ m' := le_max_right m M
  let u' : ∀ i : Fin k, Fin (sizes i) → Fin m' → ℝ :=
    fun i j g ↦ if hg : g.1 < m then u i j ⟨g.1, hg⟩ else 0
  have hu' : ∀ i j g, 0 ≤ u' i j g := fun i j g ↦ by
    dsimp [u']; split_ifs with hg
    · exact hu i j ⟨g.1, hg⟩
    · exact le_rfl
  obtain ⟨A', hA', hPR'⟩ := h m' hM u' hu'
  exact ⟨fun i ↦ Finset.univ.filter fun g : Fin m ↦ Fin.castLE hm g ∈ A' i,
    isBundlePartition_restrict_castLE hm hA', isPROPAllocation_restrict_padZero hm u hPR'⟩

end DummyPadding

/-! ### Top-$r$ subset sorting, averaging, and disjoint-union inequalities -/

section TopSubsets

/-- For nonnegative item utilities $v$ and subsets $S \subseteq T$ and $X$ of a finite bundle,
$v(S) + v(X \setminus T) \le v(X) + v(S \setminus X)$. -/
lemma bundleUtility_add_sdiff_le {G : Type*} [DecidableEq G] {v : G → ℝ}
    (hv : ∀ g, 0 ≤ v g) {S T : Finset G} (hST : S ⊆ T) (X : Finset G) :
    bundleUtility v S + bundleUtility v (X \ T) ≤
      bundleUtility v X + bundleUtility v (S \ X) := by
  have hdisjL : Disjoint S (X \ T) := Finset.disjoint_left.mpr fun g hgS hgXT ↦
    (Finset.mem_sdiff.mp hgXT).2 (hST hgS)
  have hdisjR : Disjoint X (S \ X) := disjoint_sdiff_self_right
  have hsub : S ∪ (X \ T) ⊆ X ∪ (S \ X) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgS | hgXT
    · by_cases hgX : g ∈ X
      · exact Finset.mem_union_left _ hgX
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hgS, hgX⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hgXT).1
  rw [← bundleUtility_union_disjoint v hdisjL, ← bundleUtility_union_disjoint v hdisjR]
  exact bundleUtility_mono hv hsub

private lemma rankFilter_card {m' t : ℕ} (ht : t ≤ m') :
    (Finset.univ.filter (fun r : Fin m' ↦ r.1 < t)).card = t := by
  have himg : (Finset.univ : Finset (Fin t)).map ⟨Fin.castLE ht, Fin.castLE_injective ht⟩ =
      Finset.univ.filter (fun r : Fin m' ↦ r.1 < t) := by
    ext r
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩; exact x.isLt
    · intro hr; exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
  rw [← himg, Finset.card_map, Finset.card_fin]

private lemma bundleUtility_large_div_le_top_div_two {m' H k : ℕ} (hH : 1 ≤ H) (hk : 2 ≤ k)
    (v : Fin m' → ℝ) {S_top S_large : Finset (Fin m')} (hsub : S_top ⊆ S_large)
    (hcard_top : S_top.card = 2 * H) (hcard_large : S_large.card = k * H)
    (hdom : ∀ g₁ ∈ S_top, ∀ g₂ ∈ S_large \ S_top, v g₂ ≤ v g₁) :
    bundleUtility v S_large / (k : ℝ) ≤ bundleUtility v S_top / 2 := by
  have hcard_diff : (S_large \ S_top).card = (k - 2) * H := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_large, hcard_top, Nat.sub_mul]
  have hdouble : (2 * H : ℝ) * bundleUtility v (S_large \ S_top) ≤
      ((k - 2 : ℕ) * H : ℝ) * bundleUtility v S_top := by
    have hsum1 : ∑ g₁ ∈ S_top, ∑ g₂ ∈ S_large \ S_top, v g₂ ≤
        ∑ g₁ ∈ S_top, ∑ g₂ ∈ S_large \ S_top, v g₁ :=
      Finset.sum_le_sum fun g₁ hg₁ ↦ Finset.sum_le_sum fun g₂ hg₂ ↦ hdom g₁ hg₁ g₂ hg₂
    have hL : ∑ _g₁ ∈ S_top, ∑ g₂ ∈ S_large \ S_top, v g₂ =
        (2 * H : ℝ) * bundleUtility v (S_large \ S_top) := by
      simp [bundleUtility_apply, hcard_top]
    have hR : ∑ g₁ ∈ S_top, ∑ _g₂ ∈ S_large \ S_top, v g₁ =
        ((k - 2 : ℕ) * H : ℝ) * bundleUtility v S_top := by
      simp [bundleUtility_apply, hcard_diff, Finset.mul_sum]
    linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk]; norm_num
  have hdiff_le : 2 * bundleUtility v (S_large \ S_top) ≤
      ((k : ℝ) - 2) * bundleUtility v S_top := by
    have hmul : (H : ℝ) * (2 * bundleUtility v (S_large \ S_top)) ≤
        (H : ℝ) * (((k : ℝ) - 2) * bundleUtility v S_top) := by
      rw [hcast] at hdouble
      linarith
    exact le_of_mul_le_mul_left hmul hH_pos
  have hunion : bundleUtility v S_large =
      bundleUtility v S_top + bundleUtility v (S_large \ S_top) := by
    rw [← bundleUtility_union_disjoint v disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hsub]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Given nonnegative item utilities $v : \mathrm{Fin}\,m' \to \mathbb{R}$ and parameters
$1 \le H$, $2 \le k$ with $k H \le m'$, sorting items in nonincreasing order of utility produces
subsets $S_{\mathrm{top}} \subseteq S_{\mathrm{large}}$ of cardinalities $2H$ and $kH$ and a
threshold $p \ge 0$ separating $S_{\mathrm{large}}$ from its complement such that
$H \cdot p \le v(S_{\mathrm{top}}) / 2$ and $v(S_{\mathrm{large}}) / k \le
v(S_{\mathrm{top}}) / 2$. -/
theorem exists_top_subsets_prop_bounds {m' H k : ℕ} (hH : 1 ≤ H) (hk : 2 ≤ k)
    (hm' : k * H ≤ m') {v : Fin m' → ℝ} (hv : ∀ g, 0 ≤ v g) :
    ∃ S_top S_large : Finset (Fin m'), ∃ p : ℝ,
      0 ≤ p ∧ S_top ⊆ S_large ∧ S_top.card = 2 * H ∧ S_large.card = k * H ∧
      (∀ g ∈ S_large, p ≤ v g) ∧ (∀ g ∉ S_large, v g ≤ p) ∧
      (H : ℝ) * p ≤ bundleUtility v S_top / 2 ∧
      bundleUtility v S_large / (k : ℝ) ≤ bundleUtility v S_top / 2 := by
  let π : Equiv.Perm (Fin m') := Tuple.sortDesc v
  have hanti : Antitone (v ∘ π) := Tuple.antitone_sortDesc v
  let S_large : Finset (Fin m') :=
    (Finset.univ.filter fun r : Fin m' ↦ r.1 < k * H).map π.toEmbedding
  let S_top : Finset (Fin m') :=
    (Finset.univ.filter fun r : Fin m' ↦ r.1 < 2 * H).map π.toEmbedding
  have hkH_pos : 1 ≤ k * H := by nlinarith
  have hidx_lt : k * H - 1 < m' := by omega
  let idx₀ : Fin m' := ⟨k * H - 1, hidx_lt⟩
  let p : ℝ := v (π idx₀)
  have h2H_le : 2 * H ≤ k * H := Nat.mul_le_mul_right H hk
  have hsub : S_top ⊆ S_large := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hg
    have hr' : r.1 < 2 * H := (Finset.mem_filter.mp hr).2
    exact Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr'.trans_le h2H_le⟩,
      rfl⟩
  have hcard_top : S_top.card = 2 * H := by
    rw [Finset.card_map, rankFilter_card (h2H_le.trans hm')]
  have hcard_large : S_large.card = k * H := by
    rw [Finset.card_map, rankFilter_card hm']
  have hge_p : ∀ g ∈ S_large, p ≤ v g := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hg
    have hr_lt : r.1 < k * H := (Finset.mem_filter.mp hr).2
    have hr_le : r.1 ≤ idx₀.1 := Nat.le_pred_of_lt hr_lt
    exact hanti (Fin.le_def.mpr hr_le)
  have hle_p : ∀ g ∉ S_large, v g ≤ p := by
    intro g hg
    have hr_not : ¬ (π.symm g).1 < k * H := fun hr_lt ↦ hg (Finset.mem_map.mpr
      ⟨π.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, π.apply_symm_apply g⟩)
    have hr_ge : idx₀.1 ≤ (π.symm g).1 :=
      (Nat.sub_le (k * H) 1).trans (Nat.le_of_not_lt hr_not)
    simpa using hanti (Fin.le_def.mpr hr_ge)
  have hp_bound : (H : ℝ) * p ≤ bundleUtility v S_top / 2 := by
    have hsum : (S_top.card : ℝ) * p ≤ bundleUtility v S_top := by
      rw [bundleUtility_apply, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun g hg ↦ hge_p g (hsub hg)
    rw [hcard_top, Nat.cast_mul, Nat.cast_ofNat] at hsum
    linarith
  have hdom : ∀ g₁ ∈ S_top, ∀ g₂ ∈ S_large \ S_top, v g₂ ≤ v g₁ := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_map.mp hg₁
    have hr₁_lt : r₁.1 < 2 * H := (Finset.mem_filter.mp hr₁).2
    have hg₂_not_top : g₂ ∉ S_top := (Finset.mem_sdiff.mp hg₂).2
    have hr₂_not : ¬ (π.symm g₂).1 < 2 * H := fun hr₂_lt ↦ hg₂_not_top (Finset.mem_map.mpr
      ⟨π.symm g₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂_lt⟩, π.apply_symm_apply g₂⟩)
    have hr₁₂ : r₁.1 ≤ (π.symm g₂).1 := hr₁_lt.le.trans (Nat.le_of_not_lt hr₂_not)
    simpa using hanti (Fin.le_def.mpr hr₁₂)
  exact ⟨S_top, S_large, p, hv (π idx₀), hsub, hcard_top, hcard_large, hge_p, hle_p,
    hp_bound, bundleUtility_large_div_le_top_div_two hH hk v hsub hcard_top hcard_large hdom⟩

end TopSubsets

/-! ### From asymmetric discrepancy to proportionality -/

section OdiscToProp

/-- Whenever $k \ge 2$ and at least one group is nonempty, testing the $1$-column all-ones matrix
tuple yields $1 / k \le \mathrm{exodisc}(n_1, \dots, n_k)$. -/
theorem one_div_le_maxAsymDiscrepancy_of_exists_pos {k : ℕ} (hk : 2 ≤ k) (sizes : Fin k → ℕ)
    (hex : ∃ i₀ : Fin k, 1 ≤ sizes i₀) :
    1 / (k : ℝ) ≤ Discrepancy.maxAsymDiscrepancy sizes := by
  obtain ⟨i₀, hi₀⟩ := hex
  let A : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  have hA : ∀ s i j, A s i j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hA_lb : 1 / (k : ℝ) ≤ Discrepancy.asymDiscrepancy A := by
    rw [Discrepancy.le_asymDiscrepancy_iff (by omega : 1 ≤ k)]
    intro χ
    let r₀ : Fin (sizes i₀) := ⟨0, hi₀⟩
    have hcoord : 1 / (k : ℝ) ≤
        ‖(A i₀ *ᵥ fun j ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ i₀ j) r₀‖ := by
      rw [Real.norm_eq_abs]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, one_mul,
        Discrepancy.colorIndicator_apply]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      by_cases hχ : χ 0 = i₀
      · simp only [hχ, ↓reduceIte]
        have hle1 : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
        rw [abs_of_nonpos (by linarith)]
        have h2div : 2 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk2
        linarith [show 2 / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) by ring]
      · simp only [hχ, ↓reduceIte, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
        exact le_rfl
    exact hcoord.trans ((norm_le_pi_norm _ r₀).trans
      (norm_le_pi_norm (fun s : Fin k ↦ A s *ᵥ fun j ↦
        (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s j) i₀))
  exact hA_lb.trans (Discrepancy.asymDiscrepancy_le_maxAsymDiscrepancy (by omega : 1 ≤ k) hA)

/-- Whenever $k \ge 2$ and at least one group is nonempty,
$1 \le \lceil \mathrm{exodisc}(n_1, \dots, n_k) \rceil$. -/
theorem one_le_ceil_maxAsymDiscrepancy_of_exists_pos {k : ℕ} (hk : 2 ≤ k) (sizes : Fin k → ℕ)
    (hex : ∃ i₀ : Fin k, 1 ≤ sizes i₀) :
    1 ≤ ⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊ := by
  have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  exact Nat.ceil_pos.mpr
    (hk_pos.trans_le (one_div_le_maxAsymDiscrepancy_of_exists_pos hk sizes hex))

private lemma bundleUtility_ite_not_mem {G : Type*} [DecidableEq G] (v : G → ℝ)
    (S T : Finset G) :
    bundleUtility (fun g ↦ if g ∉ T then v g else 0) S = bundleUtility v (S \ T) := by
  rw [bundleUtility_apply, bundleUtility_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun g _ ↦ rfl
  ext g; simp [Finset.mem_sdiff]

private lemma isPROPBound_of_forall_sizes_eq_zero {k : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    (hzero : ∀ i : Fin k, sizes i = 0) (c : ℕ) : IsPROPBound sizes c := by
  rw [isPROPBound_iff]
  intro m _u _hu
  let i₀ : Fin k := ⟨0, hk⟩
  let A : Fin k → Finset (Fin m) := fun i ↦ if i = i₀ then Finset.univ else ∅
  refine ⟨A, ⟨fun i₁ i₂ hne ↦ ?_, fun g ↦ ⟨i₀, by simp [A]⟩⟩, ?_⟩
  · by_cases h₁ : i₁ = i₀
    · have h₂ : i₂ ≠ i₀ := fun h ↦ hne (h₁.trans h.symm)
      simp [A, h₂]
    · simp [A, h₁]
  · rw [isPROPAllocation_iff]
    intro i j
    exact (Nat.not_lt_zero j.1 (hzero i ▸ j.isLt)).elim

private lemma isPROPAllocation_from_smallGood_discrepancy {k m' H : ℕ}
    {sizes : Fin k → ℕ} (u' : ∀ i : Fin k, Fin (sizes i) → Fin m' → ℝ)
    (hu' : ∀ i j g, 0 ≤ u' i j g)
    (S_top S_large : ∀ i : Fin k, Fin (sizes i) → Finset (Fin m'))
    (p : ∀ i : Fin k, Fin (sizes i) → ℝ)
    (hsub : ∀ i j, S_top i j ⊆ S_large i j)
    (hcard_top : ∀ i j, (S_top i j).card = 2 * H)
    (hle_p : ∀ i j, ∀ g ∉ S_large i j, u' i j g ≤ p i j)
    (hp_bound : ∀ i j, (H : ℝ) * p i j ≤ bundleUtility (u' i j) (S_top i j) / 2)
    (havg : ∀ i j, bundleUtility (u' i j) (S_large i j) / (k : ℝ) ≤
      bundleUtility (u' i j) (S_top i j) / 2)
    (χ : Fin m' → Fin k)
    (hdisc : ∀ (i : Fin k) (j : Fin (sizes i)),
      (∑ g : Fin m', (if g ∉ S_large i j ∧ 0 < p i j then u' i j g / p i j else 0) *
        (1 / (k : ℝ) - Discrepancy.colorIndicator χ i g)) ≤ (H : ℝ)) :
    IsPROPAllocation sizes u' (fun i ↦ Finset.univ.filter fun g : Fin m' ↦ χ g = i) (2 * H) := by
  classical
  rw [isPROPAllocation_iff]
  intro i j
  let A'i : Finset (Fin m') := Finset.univ.filter fun g : Fin m' ↦ χ g = i
  let B' : Finset (Fin m') := S_top i j \ A'i
  refine ⟨B', fun g hg ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, (Finset.mem_sdiff.mp hg).2⟩,
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard_top i j), ?_⟩
  have huniv_split : bundleUtility (u' i j) Finset.univ =
      bundleUtility (u' i j) (S_large i j) +
        bundleUtility (u' i j) (Finset.univ \ S_large i j) := by
    rw [← bundleUtility_union_disjoint (u' i j) disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ (S_large i j))]
  have hset_ineq : bundleUtility (u' i j) (S_top i j) +
      bundleUtility (u' i j) (A'i \ S_large i j) ≤
      bundleUtility (u' i j) A'i + bundleUtility (u' i j) B' :=
    bundleUtility_add_sdiff_le (hu' i j) (hsub i j) A'i
  have hsmall_bound : bundleUtility (u' i j) (Finset.univ \ S_large i j) / (k : ℝ) -
      bundleUtility (u' i j) (A'i \ S_large i j) ≤ bundleUtility (u' i j) (S_top i j) / 2 := by
    by_cases hp_pos : 0 < p i j
    · let v : Fin m' → ℝ := fun g ↦ if g ∉ S_large i j then u' i j g else 0
      have hv_univ : bundleUtility v Finset.univ =
          bundleUtility (u' i j) (Finset.univ \ S_large i j) :=
        bundleUtility_ite_not_mem (u' i j) Finset.univ (S_large i j)
      have hv_Ai : bundleUtility v A'i = bundleUtility (u' i j) (A'i \ S_large i j) :=
        bundleUtility_ite_not_mem (u' i j) A'i (S_large i j)
      have hmul_eq : p i j * (∑ g : Fin m',
            (if g ∉ S_large i j ∧ 0 < p i j then u' i j g / p i j else 0) *
              (1 / (k : ℝ) - Discrepancy.colorIndicator χ i g)) =
          ∑ g : Fin m', v g * (1 / (k : ℝ) - if g ∈ A'i then 1 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hmem : (g ∈ A'i) ↔ χ g = i := by simp [A'i]
        by_cases hg : g ∉ S_large i j
        · simp [v, hg, hp_pos, hmem, ← mul_assoc, mul_div_cancel₀ _ hp_pos.ne']
        · simp [hg, v]
      have hsum_eq := bundleUtility_univ_div_sub_eq_sum v A'i k
      rw [hv_univ, hv_Ai, ← hmul_eq] at hsum_eq
      have hmul_le : p i j * (∑ g : Fin m',
            (if g ∉ S_large i j ∧ 0 < p i j then u' i j g / p i j else 0) *
              (1 / (k : ℝ) - Discrepancy.colorIndicator χ i g)) ≤ p i j * (H : ℝ) :=
        mul_le_mul_of_nonneg_left (hdisc i j) hp_pos.le
      linarith [hp_bound i j]
    · have hp_zero : ∀ g ∉ S_large i j, u' i j g = 0 := fun g hg ↦
        le_antisymm ((hle_p i j g hg).trans (not_lt.mp hp_pos)) (hu' i j g)
      have hu1 : bundleUtility (u' i j) (Finset.univ \ S_large i j) = 0 := by
        rw [bundleUtility_apply]
        exact Finset.sum_eq_zero fun g hg ↦ hp_zero g (Finset.mem_sdiff.mp hg).2
      have hu2 : bundleUtility (u' i j) (A'i \ S_large i j) = 0 := by
        rw [bundleUtility_apply]
        exact Finset.sum_eq_zero fun g hg ↦ hp_zero g (Finset.mem_sdiff.mp hg).2
      have htop_nn : 0 ≤ bundleUtility (u' i j) (S_top i j) :=
        bundleUtility_nonneg (hu' i j) (S_top i j)
      rw [hu1, hu2, zero_div, sub_zero]; linarith
  have hk_div : bundleUtility (u' i j) Finset.univ / (k : ℝ) =
      bundleUtility (u' i j) (S_large i j) / (k : ℝ) +
        bundleUtility (u' i j) (Finset.univ \ S_large i j) / (k : ℝ) := by
    rw [huniv_split, add_div]
  linarith [havg i j]

/-- For every $k \ge 1$ and group size tuple `sizes : Fin k → ℕ`, there always exists a
$\mathrm{PROP}(2 \lceil \mathrm{exodisc}(n_1, \dots, n_k) \rceil)$ bundle partition. -/
theorem isPROPBound_two_mul_ceil_maxAsymDiscrepancy {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    IsPROPBound sizes (2 * ⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊) := by
  by_cases hk1 : k = 1
  · subst hk1
    exact isPROPBound_mono (isPROPBound_zero_of_eq_one sizes) (Nat.zero_le _)
  · have hk2 : 2 ≤ k := by omega
    by_cases hex : ∃ i₀ : Fin k, 1 ≤ sizes i₀
    · let H : ℕ := ⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊
      have hH : 1 ≤ H := one_le_ceil_maxAsymDiscrepancy_of_exists_pos hk2 sizes hex
      refine isPROPBound_of_ge (k * H) fun m' hm' u' hu' ↦ ?_
      choose S_top S_large p hp_nn hsub hcard_top hcard_large _ hle_p hp_bound havg using
        fun (i : Fin k) (j : Fin (sizes i)) ↦
          exists_top_subsets_prop_bounds hH hk2 hm' (hu' i j)
      let M : ∀ s : Fin k, Matrix (Fin (sizes s)) (Fin m') ℝ := fun s ↦
        Matrix.of fun j g ↦ if g ∉ S_large s j ∧ 0 < p s j then u' s j g / p s j else 0
      have hM : ∀ s j g, M s j g ∈ Set.Icc (0 : ℝ) 1 := fun s j g ↦ by
        dsimp [M]; split_ifs with hg
        · exact ⟨div_nonneg (hu' s j g) hg.2.le, (div_le_one hg.2).mpr (hle_p s j g hg.1)⟩
        · exact ⟨le_rfl, zero_le_one⟩
      obtain ⟨χ, hχ⟩ := Discrepancy.exists_asymDiscrepancy_eq hk M
      have hχ_le : ‖fun s : Fin k ↦
            M s *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g‖ ≤ (H : ℝ) :=
        hχ.le.trans ((Discrepancy.asymDiscrepancy_le_maxAsymDiscrepancy hk hM).trans
          (Nat.le_ceil _))
      have hdisc : ∀ (i : Fin k) (j : Fin (sizes i)),
          (∑ g : Fin m', (if g ∉ S_large i j ∧ 0 < p i j then u' i j g / p i j else 0) *
            (1 / (k : ℝ) - Discrepancy.colorIndicator χ i g)) ≤ (H : ℝ) := by
        intro i j
        have hcoord :
            |(M i *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ i g) j| ≤ (H : ℝ) := by
          rw [← Real.norm_eq_abs]
          exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun s : Fin k ↦
            M s *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g) i)).trans hχ_le
        simpa [Matrix.mulVec, dotProduct, M] using (le_abs_self _).trans hcoord
      let A' : Fin k → Finset (Fin m') := fun i ↦ Finset.univ.filter fun g : Fin m' ↦ χ g = i
      have hA' : IsBundlePartition A' := by
        rw [isBundlePartition_iff]
        refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, fun g ↦ ⟨χ g, ?_⟩⟩
        · simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
          exact hne (hg₁.symm.trans hg₂)
        · simp [A']
      exact ⟨A', hA', isPROPAllocation_from_smallGood_discrepancy u' hu' S_top S_large p hsub
        hcard_top hle_p hp_bound havg χ hdisc⟩
    · push Not at hex
      exact isPROPBound_of_forall_sizes_eq_zero hk (fun i ↦ Nat.lt_one_iff.mp (hex i)) _

/-- Asymmetric discrepancy upper bound for proportionality: for every $k \ge 1$ and arbitrary group
sizes `sizes : Fin k → ℕ` (without requiring positivity or monotonicity),
$c^{\mathrm{PROP}}(n_1, \dots, n_k) \le 2 \lceil \mathrm{exodisc}(n_1, \dots, n_k) \rceil$. -/
theorem cPROP_le_two_mul_ceil_maxAsymDiscrepancy {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    cPROP sizes ≤ 2 * ⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊ :=
  cPROP_le_of_isPROPBound (isPROPBound_two_mul_ceil_maxAsymDiscrepancy hk sizes)

end OdiscToProp

/-! ### Explicit and asymptotic $O(\sqrt{n_1})$ proportionality upper bounds -/

section AsymptoticUpperBound

/-- Explicit-constant $O(\sqrt{n_1})$ upper bound on $c^{\mathrm{PROP}}$: for $k \ge 1$ nonempty
nonincreasing groups ($n_1 \ge \dots \ge n_k \ge 1$),
$c^{\mathrm{PROP}}(n_1, \dots, n_k) \le 32202 \sqrt{n_1}$. -/
theorem cPROP_le_const_mul_sqrt {k : ℕ} (hk : 1 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) (hanti : Antitone sizes) :
    (cPROP sizes : ℝ) ≤ 32202 * √(sizes ⟨0, hk⟩ : ℝ) := by
  have hc : (cPROP sizes : ℝ) ≤ 2 * (⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊ : ℝ) := by
    exact_mod_cast cPROP_le_two_mul_ceil_maxAsymDiscrepancy hk sizes
  have hceil : (⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊ : ℝ) ≤
      Discrepancy.maxAsymDiscrepancy sizes + 1 :=
    (Nat.ceil_lt_add_one (Discrepancy.maxAsymDiscrepancy_nonneg sizes)).le
  have hodisc : Discrepancy.maxAsymDiscrepancy sizes ≤ 16100 * √(sizes ⟨0, hk⟩ : ℝ) :=
    Discrepancy.maxAsymDiscrepancy_le_const_mul_sqrt hk hanti
  have hsqrt_ge : (1 : ℝ) ≤ √(sizes ⟨0, hk⟩ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (sizes ⟨0, hk⟩ : ℝ) := by exact_mod_cast hpos ⟨0, hk⟩
    simpa using Real.sqrt_le_sqrt h1
  linarith

/-- Asymptotic $O(\sqrt{n_1})$ proportionality upper bound: there exists an absolute constant
$C > 0$ such that for all integers $k \ge 2$ and $n_1 \ge \dots \ge n_k \ge 1$,
$c^{\mathrm{PROP}}(n_1, \dots, n_k) \le C \sqrt{n_1}$. -/
theorem exists_pos_cPROP_le_mul_sqrt :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (hk : 2 ≤ k) (sizes : Fin k → ℕ),
        (∀ i : Fin k, 1 ≤ sizes i) → Antitone sizes →
          (cPROP sizes : ℝ) ≤ C * √(sizes ⟨0, by omega⟩ : ℝ) :=
  ⟨32202, by norm_num, fun _ hk _ hpos hanti ↦ cPROP_le_const_mul_sqrt (by omega) hpos hanti⟩

/-- Equal-group specialization of the proportionality upper bound: when all $k \ge 1$ groups have
common size $m \ge 1$ (so total agent count is $n = km$),
$c^{\mathrm{PROP}}(m, \dots, m) \le 32202 \sqrt{km / k}$. -/
theorem cPROP_const_le_const_mul_sqrt_div {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (cPROP (fun _ : Fin k ↦ m) : ℝ) ≤ 32202 * √((k * m : ℝ) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (k * m : ℝ) / (k : ℝ) = (m : ℝ) := mul_div_cancel_left₀ (m : ℝ) hk_ne
  rw [hdiv]
  exact cPROP_le_const_mul_sqrt hk (fun _ ↦ hm) (fun _ _ _ ↦ le_rfl)

end AsymptoticUpperBound

/-! ### Intended-domain non-vacuity and non-degeneracy witness -/

section Witnesses

/-- Joint intended-domain non-vacuity and non-degeneracy witness for $k = 3$ and strictly
decreasing group sizes `![8, 4, 2]`: verifies joint satisfiability of the main hypotheses,
nontriviality $1 \le c^{\mathrm{PROP}}(8, 4, 2)$, and both the discrepancy and $32202 \sqrt{8}$
upper bounds. -/
theorem witness_cPROP_upper_bound_eight_four_two :
    let sizes : Fin 3 → ℕ := ![8, 4, 2]
    2 ≤ 3 ∧ (∀ i : Fin 3, 1 ≤ sizes i) ∧ Antitone sizes ∧
      1 ≤ cPROP sizes ∧
      cPROP sizes ≤ 2 * ⌈Discrepancy.maxAsymDiscrepancy sizes⌉₊ ∧
      (cPROP sizes : ℝ) ≤ 32202 * √(8 : ℝ) := by
  intro sizes
  have hpos : ∀ i : Fin 3, 1 ≤ sizes i := fun i ↦ by fin_cases i <;> decide
  have hanti : Antitone sizes := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sizes]
  have hne : {c : ℕ | IsPROPBound sizes c}.Nonempty :=
    ⟨_, isPROPBound_two_mul_ceil_maxAsymDiscrepancy (by decide) sizes⟩
  have h1 : 1 ≤ cPROP sizes := (le_cPROP_iff hne).mpr fun _ hc ↦
    one_le_of_isPROPBound (by decide) hpos hc
  have h2 := cPROP_le_two_mul_ceil_maxAsymDiscrepancy (by decide) sizes
  have h3 : (cPROP sizes : ℝ) ≤ 32202 * √(8 : ℝ) := by
    simpa [sizes] using cPROP_le_const_mul_sqrt (by decide) hpos hanti
  exact ⟨by decide, hpos, hanti, h1, h2, h3⟩

end Witnesses

end FairDivision
