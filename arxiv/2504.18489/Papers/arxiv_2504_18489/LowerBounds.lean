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
# Tight Lower Bounds for Group Fair Division via Discrepancy Reductions

Formalization of the Manurangsi–Suksompong $O(\sqrt{n})$ existence upper bounds, the classical
consensus-division/proportionality/envy-freeness discrepancy reductions, the strengthened
$\mathrm{PROP}c$ and $\mathrm{EF}c$ weighted-discrepancy reductions, and the resulting tight
$\Omega(\sqrt{n})$, $\Omega(\sqrt{n_1})$, and $\Omega(\max_{i^*} \frac{i^*}{k}\sqrt{n_{i^*}})$
fair division lower bounds from Section 4 of Pasin Manurangsi and Raghu Meka, *Tight Lower Bound
for Multicolor Discrepancy* (`arXiv:2504.18489`).

## Main declarations

- **MS22 consensus-division existence and $O(\sqrt{n})$ upper bounds**:
  `FairDivision.isCDBound_of_ge`, `FairDivision.isCDBound_zero_agents`,
  `FairDivision.isCDBound_four_mul_ceil_maxMulticolorDiscrepancy`,
  `FairDivision.nonempty_isCDBound_set`, `FairDivision.nonempty_isEFBound_set`,
  `FairDivision.nonempty_isPROPBound_set`, `FairDivision.cCD_le_const_mul_sqrt`,
  `FairDivision.cEF_le_const_mul_sqrt_sum`, `FairDivision.cPROP_le_const_mul_sqrt_sum`,
  `FairDivision.exists_pos_cCD_le_sqrt`, `FairDivision.exists_pos_cEF_le_sqrt_sum`,
  `FairDivision.exists_pos_cPROP_le_sqrt_sum`.
- **Known reductions (`thm:known-red`)**:
  `FairDivision.maxMulticolorDiscrepancy_le_cCD`,
  `FairDivision.maxWeightedDiscrepancy_div_le_cPROP`,
  `FairDivision.maxWeightedDiscrepancy_div_le_cEF`,
  `FairDivision.known_fair_division_reductions`.
- **Strengthened $\mathrm{PROP}c$ and $\mathrm{EF}c$ reductions (`thm:prop-reduction`,
  `thm:ef-reduction`)**:
  `FairDivision.cPROP_ge_div_mul_maxWeightedDiscrepancy`,
  `FairDivision.cPROP_ge_sup'_div_mul_maxWeightedDiscrepancy`,
  `FairDivision.maxWeightedDiscrepancy_div_two_le_cEF`.
- **Main fair division lower bounds (`cor:cd`, `cor:ef`, `cor:prop`)**:
  `FairDivision.sqrt_sub_one_div_sixteen_le_cCD`, `FairDivision.inv_thirtytwo_mul_sqrt_le_cCD`,
  `FairDivision.exists_pos_le_cCD`, `FairDivision.one_div_128_mul_sqrt_le_cEF`,
  `FairDivision.exists_pos_le_cEF`, `FairDivision.one_div_64_mul_div_mul_sqrt_le_cPROP`,
  `FairDivision.one_div_64_mul_sup'_div_mul_sqrt_le_cPROP`, `FairDivision.exists_pos_le_cPROP`.
- **Joint intended-domain non-vacuity witnesses**:
  `FairDivision.witness_cCD_lower_bound`, `FairDivision.witness_fair_division_lower_bounds`.

## Source correspondence

- `content.tex`, Section 4.1 (line 146, Manurangsi–Suksompong
  $O(\sqrt{n})$ existence upper bounds): `FairDivision.isCDBound_of_ge`,
  `FairDivision.isCDBound_four_mul_ceil_maxMulticolorDiscrepancy`,
  `FairDivision.nonempty_isCDBound_set`, `FairDivision.nonempty_isEFBound_set`,
  `FairDivision.nonempty_isPROPBound_set`, `FairDivision.cCD_le_const_mul_sqrt`,
  `FairDivision.cEF_le_const_mul_sqrt_sum`, `FairDivision.cPROP_le_const_mul_sqrt_sum`,
  `FairDivision.exists_pos_cCD_le_sqrt`, `FairDivision.exists_pos_cEF_le_sqrt_sum`,
  `FairDivision.exists_pos_cPROP_le_sqrt_sum`.
- `content.tex`, Section 4.1 (`\label{thm:known-red}`,
  lines 147–154): `FairDivision.maxMulticolorDiscrepancy_le_cCD`,
  `FairDivision.maxWeightedDiscrepancy_div_le_cPROP`,
  `FairDivision.maxWeightedDiscrepancy_div_le_cEF`,
  `FairDivision.known_fair_division_reductions`.
- `content.tex`, Section 4.2 (`\label{thm:prop-reduction}`,
  lines 164–168 and 210–223): `FairDivision.cPROP_ge_div_mul_maxWeightedDiscrepancy`,
  `FairDivision.cPROP_ge_sup'_div_mul_maxWeightedDiscrepancy`.
- `content.tex`, Section 4.2 (`\label{thm:ef-reduction}`,
  lines 170–172 and 229–243): `FairDivision.maxWeightedDiscrepancy_div_two_le_cEF`.
- `content.tex`, Section 4 (`\label{cor:cd}`, lines 113–115 and
  156): `FairDivision.sqrt_sub_one_div_sixteen_le_cCD`,
  `FairDivision.inv_thirtytwo_mul_sqrt_le_cCD`, `FairDivision.exists_pos_le_cCD`.
- `content.tex`, Section 4 (`\label{cor:ef}`, lines 117–119 and
  174): `FairDivision.one_div_128_mul_sqrt_le_cEF`, `FairDivision.exists_pos_le_cEF`.
- `content.tex`, Section 4 (`\label{cor:prop}`, lines 121–124 and
  174): `FairDivision.one_div_64_mul_div_mul_sqrt_le_cPROP`,
  `FairDivision.one_div_64_mul_sup'_div_mul_sqrt_le_cPROP`, `FairDivision.exists_pos_le_cPROP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace FairDivision

open scoped Matrix

/-! ### Shared private padding, sorting, and indicator-discrepancy helpers -/

section Helpers

private lemma isBundlePartition_filter_castLE {k m m' : ℕ} (hle : m ≤ m')
    {A' : Fin k → Finset (Fin m')} (hA' : IsBundlePartition A') :
    IsBundlePartition (fun i ↦ Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ A' i) := by
  rw [isBundlePartition_iff]
  refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, fun g ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    exact Finset.disjoint_left.mp (hA'.disjoint hne) hg₁ hg₂
  · obtain ⟨i, hi⟩ := hA'.exists_mem (Fin.castLE hle g)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩⟩

private lemma bundleUtility_padZero_eq {m m' : ℕ} (hle : m ≤ m') (v : Fin m → ℝ)
    (S : Finset (Fin m')) :
    bundleUtility (fun g : Fin m' ↦ if hg : g.1 < m then v ⟨g.1, hg⟩ else 0) S =
      bundleUtility v (Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ S) := by
  let f : Fin m ↪ Fin m' := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let R : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ Fin.castLE hle g ∈ S
  have hsub : R.map f ⊆ S := by
    intro g' hg'
    obtain ⟨g, hgR, rfl⟩ := Finset.mem_map.mp hg'
    exact (Finset.mem_filter.mp hgR).2
  have hzero : ∀ g' ∈ S, g' ∉ R.map f → (if hg : g'.1 < m then v ⟨g'.1, hg⟩ else 0) = 0 := by
    intro g' hg'S hg'not
    by_cases hg : g'.1 < m
    · exfalso; apply hg'not
      exact Finset.mem_map.mpr ⟨⟨g'.1, hg⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castLE] using hg'S⟩, Fin.ext rfl⟩
    · simp [hg]
  rw [bundleUtility_apply, bundleUtility_apply, ← Finset.sum_subset hsub hzero, Finset.sum_map]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [f]

private lemma card_filter_lt_eq {m' L : ℕ} (hL : L ≤ m') :
    (Finset.univ.filter (fun r : Fin m' ↦ r.1 < L)).card = L := by
  have himg : (Finset.univ : Finset (Fin L)).map ⟨Fin.castLE hL, Fin.castLE_injective hL⟩ =
      Finset.univ.filter (fun r : Fin m' ↦ r.1 < L) := by
    ext r; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩; exact x.isLt
    · intro hr; exact ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
  rw [← himg, Finset.card_map, Finset.card_fin]

private lemma exists_large_subset_threshold {m' L : ℕ} (hL_pos : 1 ≤ L) (hL_le : L ≤ m')
    {v : Fin m' → ℝ} (hv : ∀ g, 0 ≤ v g) :
    ∃ S_large : Finset (Fin m'), ∃ p : ℝ,
      0 ≤ p ∧ S_large.card = L ∧ (∀ g ∈ S_large, p ≤ v g) ∧ (∀ g ∉ S_large, v g ≤ p) := by
  let π : Equiv.Perm (Fin m') := Tuple.sortDesc v
  have hanti : Antitone (v ∘ π) := Tuple.antitone_sortDesc v
  let S_large : Finset (Fin m') :=
    (Finset.univ.filter fun r : Fin m' ↦ r.1 < L).map π.toEmbedding
  let idx₀ : Fin m' := ⟨L - 1, by omega⟩
  refine ⟨S_large, v (π idx₀), hv (π idx₀), ?_, ?_, ?_⟩
  · rw [Finset.card_map, card_filter_lt_eq hL_le]
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hg
    have hr_lt : r.1 < L := (Finset.mem_filter.mp hr).2
    exact hanti (Fin.le_def.mpr (Nat.le_pred_of_lt hr_lt))
  · intro g hg
    have hr_not : ¬ (π.symm g).1 < L := fun hr_lt ↦ hg (Finset.mem_map.mpr
      ⟨π.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, π.apply_symm_apply g⟩)
    have hr_ge : idx₀.1 ≤ (π.symm g).1 := (Nat.sub_le L 1).trans (Nat.le_of_not_lt hr_not)
    simpa using hanti (Fin.le_def.mpr hr_ge)

private lemma exists_complement_row_excess {n' m k : ℕ}
    {M : Matrix (Fin n') (Fin m) ℝ} (hM : ∀ r g, M r g ∈ Set.Icc (0 : ℝ) 1)
    {sizes : Fin k → ℕ} {u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ}
    {A : Fin k → Finset (Fin m)} {c : ℕ} (hPROP : IsPROPAllocation sizes u A c)
    {i : Fin k} (hj_bound : 2 * n' ≤ sizes i)
    (hu_eq : ∀ (r : Fin n') (hr : r.1 < sizes i) (g : Fin m), u i ⟨r.1, hr⟩ g = M r g)
    (hu_comp : ∀ (r : Fin n') (hr : r.1 + n' < sizes i) (g : Fin m),
      u i ⟨r.1 + n', hr⟩ g = 1 - M r g)
    {B : ℝ} (hB_nn : 0 ≤ B) (hM_disc : B < Discrepancy.weightedMatrixDiscrepancy (1 / (k : ℝ)) M) :
    B < (c : ℝ) + max 0 (((A i).card : ℝ) - (m : ℝ) / (k : ℝ)) := by
  classical
  let x : Fin m → Fin 2 := fun g ↦ if g ∈ A i then 1 else 0
  have hx_norm : B < ‖M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.bitToReal (x g)‖ :=
    hM_disc.trans_le (Discrepancy.weightedMatrixDiscrepancy_le (1 / (k : ℝ)) M x)
  have hex_row : ∃ r : Fin n',
      B < |(M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.bitToReal (x g)) r| := by
    by_contra! hle
    exact (not_lt_of_ge ((pi_norm_le_iff_of_nonneg hB_nn).mpr fun r ↦
      by simpa [Real.norm_eq_abs] using hle r)) hx_norm
  obtain ⟨r, hr⟩ := hex_row
  let j₁ : Fin (sizes i) := ⟨r.1, by omega⟩
  let j₂ : Fin (sizes i) := ⟨r.1 + n', by omega⟩
  have hcomp_prop := abs_sub_bundleUtility_div_le_of_isPROPAllocation_complement hPROP
    (i := i) (j := j₁) (j' := j₂) (fun g ↦ by rw [hu_eq r _ g]; exact (hM r g).1)
    (fun g ↦ by rw [hu_eq r _ g]; exact (hM r g).2)
    (fun g ↦ by rw [hu_eq r _ g, hu_comp r _ g])
  have hsum_eq : (M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.bitToReal (x g)) r =
      ∑ g : Fin m, u i j₁ g * (1 / (k : ℝ) - if g ∈ A i then 1 else 0) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hu_eq r _ g]
    by_cases hg : g ∈ A i <;> simp [x, hg, Discrepancy.bitToReal_one, Discrepancy.bitToReal_zero]
  rw [hsum_eq, ← abs_bundleUtility_sub_univ_div_eq_abs_sum] at hr
  simpa only [Fintype.card_fin] using hr.trans_le hcomp_prop

end Helpers

/-! ### Manurangsi–Suksompong $O(\sqrt{n})$ Consensus-Division Existence & Upper Bounds -/

section MS22UpperBounds

/-- To prove `IsCDBound k n c`, it suffices to prove consensus $1/k$-division up to $c$ goods for
all item counts $m' \ge M$ above a chosen threshold $M$. -/
theorem isCDBound_of_ge {k n c : ℕ} (M : ℕ)
    (h : ∀ m' : ℕ, M ≤ m' → ∀ u' : Fin n → Fin m' → ℝ, (∀ a g, 0 ≤ u' a g) →
      ∃ A' : Fin k → Finset (Fin m'), IsBundlePartition A' ∧ IsConsensusDivAllocation k n u' A' c) :
    IsCDBound k n c := by
  classical
  rw [isCDBound_iff]
  intro m u hu
  let m' : ℕ := max m M
  have hm : m ≤ m' := le_max_left m M
  have hM : M ≤ m' := le_max_right m M
  let u' : Fin n → Fin m' → ℝ := fun a g ↦ if hg : g.1 < m then u a ⟨g.1, hg⟩ else 0
  have hu' : ∀ a g, 0 ≤ u' a g := fun a g ↦ by
    dsimp [u']; split_ifs with hg
    · exact hu a ⟨g.1, hg⟩
    · exact le_rfl
  obtain ⟨A', hA', hCD'⟩ := h m' hM u' hu'
  let A : Fin k → Finset (Fin m) :=
    fun i ↦ Finset.univ.filter fun g : Fin m ↦ Fin.castLE hm g ∈ A' i
  refine ⟨A, isBundlePartition_filter_castLE hm hA', ?_⟩
  rw [isConsensusDivAllocation_iff] at hCD' ⊢
  intro i i' a
  obtain ⟨B', hB'card, hB'ineq⟩ := hCD' i i' a
  let f : Fin m ↪ Fin m' := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let R : Finset (Fin m) := Finset.univ.filter fun g : Fin m ↦ Fin.castLE hm g ∈ B'
  have hR_card : R.card ≤ c := by
    have hRf : R.map f ⊆ B' := fun g' hg' ↦ by
      obtain ⟨g, hgR, rfl⟩ := Finset.mem_map.mp hg'
      exact (Finset.mem_filter.mp hgR).2
    exact ((Finset.card_map f).symm.le.trans (Finset.card_le_card hRf)).trans hB'card
  have hfilter_sdiff : (Finset.univ.filter fun g : Fin m ↦ Fin.castLE hm g ∈ A' i' \ B') =
      A i' \ R := by
    ext g; simp [A, R, Finset.mem_sdiff]
  refine ⟨R, hR_card, ?_⟩
  rw [← bundleUtility_padZero_eq hm (u a) (A' i), ← hfilter_sdiff,
    ← bundleUtility_padZero_eq hm (u a) (A' i' \ B')]
  exact hB'ineq

/-- For $1 \le k$ groups and $n = 0$ agents, `IsCDBound k 0 0` holds trivially. -/
theorem isCDBound_zero_agents {k : ℕ} (hk : 1 ≤ k) : IsCDBound k 0 0 := by
  rw [isCDBound_iff]; intro m _u _hu
  let i₀ : Fin k := ⟨0, hk⟩
  let A : Fin k → Finset (Fin m) := fun i ↦ if i = i₀ then Finset.univ else ∅
  refine ⟨A, ⟨fun i₁ i₂ hne ↦ ?_, fun g ↦ ⟨i₀, by simp [A]⟩⟩, ?_⟩
  · by_cases h₁ : i₁ = i₀
    · have h₂ : i₂ ≠ i₀ := fun h ↦ hne (h₁.trans h.symm)
      simp [A, h₁, h₂]
    · simp [A, h₁]
  · rw [isConsensusDivAllocation_iff]; intro _i _i' a; exact a.elim0

private lemma isConsensusDiv_from_ms22_matrix {k n m' H : ℕ} (hk : 2 ≤ k) (u' : Fin n → Fin m' → ℝ)
    (hu' : ∀ a g, 0 ≤ u' a g) (S_large : Fin n → Finset (Fin m')) (p : Fin n → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hcard : ∀ a, (S_large a).card = 3 * k * H)
    (hge : ∀ a, ∀ g ∈ S_large a, p a ≤ u' a g) (hle : ∀ a, ∀ g ∉ S_large a, u' a g ≤ p a)
    (χ : Fin m' → Fin k)
    (M : Matrix (Fin (2 * n)) (Fin m') ℝ)
    (hM_def : M = Matrix.of fun r g ↦
      if hr : r.1 < n then (if g ∈ S_large ⟨r.1, hr⟩ then 1 else 0)
      else (let a : Fin n := ⟨r.1 - n, by omega⟩
            if g ∉ S_large a ∧ 0 < p a then u' a g / p a else 0))
    (hχ_le : ‖fun s : Fin k ↦ M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g‖ ≤
      (H : ℝ)) :
    IsConsensusDivAllocation k n u' (fun i ↦ Finset.univ.filter fun g : Fin m' ↦ χ g = i)
      (4 * H) := by
  classical
  let A' : Fin k → Finset (Fin m') := fun i ↦ Finset.univ.filter fun g : Fin m' ↦ χ g = i
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hdisc_coord : ∀ (r : Fin (2 * n)) (s : Fin k),
      |(M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.bitToReal (if χ g = s then 1 else 0)) r| ≤
        (H : ℝ) := by
    intro r s
    have hmul_eq :
        (M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.bitToReal (if χ g = s then 1 else 0)) r =
        (M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g) r := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Discrepancy.bitToReal_ite_eq_colorIndicator]
    rw [hmul_eq, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ r).trans ((norm_le_pi_norm (fun t : Fin k ↦ M *ᵥ fun g ↦
      (1 / (k : ℝ)) - Discrepancy.colorIndicator χ t g) s).trans hχ_le)
  rw [isConsensusDivAllocation_iff]; intro i i' a
  have hlarge_disc : ∀ s : Fin k, |3 * (H : ℝ) - ((A' s ∩ S_large a).card : ℝ)| ≤ (H : ℝ) := by
    intro s
    let r₁ : Fin (2 * n) := ⟨a.1, by omega⟩
    have ha_lt : r₁.1 < n := a.isLt
    have hr₁ : (M *ᵥ fun g ↦ (1 / (k : ℝ)) -
        Discrepancy.bitToReal (if χ g = s then 1 else 0)) r₁ =
        3 * (H : ℝ) - ((A' s ∩ S_large a).card : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, hM_def, Matrix.of_apply]
      have hterm : ∀ g : Fin m',
          (if hr : r₁.1 < n then (if g ∈ S_large ⟨r₁.1, hr⟩ then (1 : ℝ) else 0)
           else (let a' : Fin n := ⟨r₁.1 - n, by omega⟩
                 if g ∉ S_large a' ∧ 0 < p a' then u' a' g / p a' else 0)) *
            ((1 / (k : ℝ)) - Discrepancy.bitToReal (if χ g = s then 1 else 0)) =
          (if g ∈ S_large a then (1 / (k : ℝ)) else 0) -
            (if g ∈ A' s ∩ S_large a then (1 : ℝ) else 0) := fun g ↦ by
        rw [dite_eq_left_of_eq_true (eq_true ha_lt),
          show (⟨r₁.1, ha_lt⟩ : Fin n) = a from Fin.ext rfl]
        have hg_mem : (g ∈ A' s) ↔ χ g = s := by simp [A']
        by_cases hgS : g ∈ S_large a <;> by_cases hχg : χ g = s <;>
          simp [hgS, hχg, hg_mem, Discrepancy.bitToReal_zero, Discrepancy.bitToReal_one]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard a, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hk_pos.ne']
    exact hr₁ ▸ hdisc_coord r₁ s
  have hcard_i' : (A' i' ∩ S_large a).card ≤ 4 * H := by
    have hle4 := (abs_le.mp (hlarge_disc i')).1
    exact_mod_cast (by push_cast; linarith :
      ((A' i' ∩ S_large a).card : ℝ) ≤ ((4 * H : ℕ) : ℝ))
  have hcard_i : (2 * (H : ℝ)) ≤ ((A' i ∩ S_large a).card : ℝ) := by
    linarith [(abs_le.mp (hlarge_disc i)).2]
  let B : Finset (Fin m') := A' i' ∩ S_large a
  have hdiff_eq : A' i' \ B = A' i' \ S_large a := by ext g; simp [B]
  refine ⟨B, hcard_i', ?_⟩
  rw [hdiff_eq]
  by_cases hp_pos : 0 < p a
  · have hsmall_disc : ∀ s : Fin k,
        |bundleUtility (u' a) (Finset.univ \ S_large a) / (k : ℝ) -
          bundleUtility (u' a) (A' s \ S_large a)| ≤ (H : ℝ) * p a := by
      intro s
      let r₂ : Fin (2 * n) := ⟨n + a.1, by omega⟩
      have hn_not : ¬ r₂.1 < n := by dsimp [r₂]; omega
      have ha_eq : (⟨r₂.1 - n, by dsimp [r₂]; omega⟩ : Fin n) = a := Fin.ext (by dsimp [r₂]; omega)
      have hr₂ : p a * (M *ᵥ fun g ↦ (1 / (k : ℝ)) -
          Discrepancy.bitToReal (if χ g = s then 1 else 0)) r₂ =
          bundleUtility (u' a) (Finset.univ \ S_large a) / (k : ℝ) -
            bundleUtility (u' a) (A' s \ S_large a) := by
        simp only [Matrix.mulVec, dotProduct, hM_def, Matrix.of_apply]
        rw [Finset.mul_sum]
        have hterm : ∀ g : Fin m', p a *
            ((if hr : r₂.1 < n then (if g ∈ S_large ⟨r₂.1, hr⟩ then (1 : ℝ) else 0)
              else (let a' : Fin n := ⟨r₂.1 - n, by omega⟩
                    if g ∉ S_large a' ∧ 0 < p a' then u' a' g / p a' else 0)) *
              ((1 / (k : ℝ)) - Discrepancy.bitToReal (if χ g = s then 1 else 0))) =
            (if g ∈ Finset.univ \ S_large a then u' a g else 0) * (1 / (k : ℝ)) -
              (if g ∈ A' s \ S_large a then u' a g else 0) := fun g ↦ by
          rw [dite_eq_right_of_eq_false (eq_false hn_not)]
          dsimp only; rw [ha_eq]
          have hg_mem : (g ∈ A' s) ↔ χ g = s := by simp [A']
          by_cases hgS : g ∈ S_large a <;> by_cases hχg : χ g = s <;>
            simp [hgS, hχg, hp_pos, hg_mem, Discrepancy.bitToReal_zero, Discrepancy.bitToReal_one,
              Finset.mem_sdiff] <;>
            field_simp [hp_pos.ne']
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_mem,
          Finset.univ_inter]
        rw [bundleUtility_apply, bundleUtility_apply]; ring
      have hcoord := mul_le_mul_of_nonneg_left (hdisc_coord r₂ s) hp_pos.le
      calc |bundleUtility (u' a) (Finset.univ \ S_large a) / (k : ℝ) -
              bundleUtility (u' a) (A' s \ S_large a)|
          = |p a * (M *ᵥ fun g ↦ (1 / (k : ℝ)) -
              Discrepancy.bitToReal (if χ g = s then 1 else 0)) r₂| := by rw [hr₂]
        _ = p a * |(M *ᵥ fun g ↦ (1 / (k : ℝ)) -
              Discrepancy.bitToReal (if χ g = s then 1 else 0)) r₂| := by
            rw [abs_mul, abs_of_pos hp_pos]
        _ ≤ p a * (H : ℝ) := hcoord
        _ = (H : ℝ) * p a := mul_comm _ _
    have hi'_ub : bundleUtility (u' a) (A' i' \ S_large a) ≤
        bundleUtility (u' a) (Finset.univ \ S_large a) / (k : ℝ) + (H : ℝ) * p a := by
      linarith [(abs_le.mp (hsmall_disc i')).1]
    have hi_lb : bundleUtility (u' a) (Finset.univ \ S_large a) / (k : ℝ) - (H : ℝ) * p a ≤
        bundleUtility (u' a) (A' i \ S_large a) := by
      linarith [(abs_le.mp (hsmall_disc i)).2]
    have hlarge_lb : 2 * (H : ℝ) * p a ≤ bundleUtility (u' a) (A' i ∩ S_large a) := by
      have hsum_lb : ((A' i ∩ S_large a).card : ℝ) * p a ≤
          bundleUtility (u' a) (A' i ∩ S_large a) := by
        rw [bundleUtility_apply, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun g hg ↦ hge a g (Finset.mem_inter.mp hg).2
      exact (mul_le_mul_of_nonneg_right hcard_i (hp_nn a)).trans hsum_lb
    have hsplit : bundleUtility (u' a) (A' i) =
        bundleUtility (u' a) (A' i \ S_large a) + bundleUtility (u' a) (A' i ∩ S_large a) := by
      rw [← bundleUtility_union_disjoint (u' a) (Finset.disjoint_sdiff_inter (A' i) (S_large a)),
        Finset.sdiff_union_inter]
    linarith
  · have hu_zero : ∀ g ∉ S_large a, u' a g = 0 := fun g hg ↦
      le_antisymm ((hle a g hg).trans (not_lt.mp hp_pos)) (hu' a g)
    have hLHS : bundleUtility (u' a) (A' i' \ S_large a) = 0 := by
      rw [bundleUtility_apply]
      exact Finset.sum_eq_zero fun g hg ↦ hu_zero g (Finset.mem_sdiff.mp hg).2
    rw [hLHS]; exact bundleUtility_nonneg (hu' a) (A' i)

/-- Manurangsi–Suksompong (2022) multicolor-discrepancy upper bound for consensus division:
for $k \ge 2$ and $n \ge 1$, `IsCDBound k n (4 * ⌈maxMulticolorDiscrepancy (2 * n) k⌉₊)` holds. -/
theorem isCDBound_four_mul_ceil_maxMulticolorDiscrepancy {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    IsCDBound k n (4 * ⌈Discrepancy.maxMulticolorDiscrepancy (2 * n) k⌉₊) := by
  let H : ℕ := ⌈Discrepancy.maxMulticolorDiscrepancy (2 * n) k⌉₊
  have hH_pos : 0 < Discrepancy.maxMulticolorDiscrepancy (2 * n) k := by
    have hlb := Discrepancy.sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy
      (n := 2 * n) (k := k) (by omega) hk
    have hpos : (0 : ℝ) < √(((2 * n : ℕ) : ℝ) - 1) / 16 := by
      have h1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) - 1 := by
        push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      positivity
    exact hpos.trans_le hlb
  have hH : 1 ≤ H := Nat.ceil_pos.mpr hH_pos
  have hkH : 1 ≤ 3 * k * H := by nlinarith
  refine isCDBound_of_ge (3 * k * H) fun m' hm' u' hu' ↦ ?_
  choose S_large p hp_nn hcard hge hle using
    fun a : Fin n ↦ exists_large_subset_threshold hkH hm' (hu' a)
  let M : Matrix (Fin (2 * n)) (Fin m') ℝ := Matrix.of fun r g ↦
    if hr : r.1 < n then (if g ∈ S_large ⟨r.1, hr⟩ then 1 else 0)
    else (let a : Fin n := ⟨r.1 - n, by omega⟩
          if g ∉ S_large a ∧ 0 < p a then u' a g / p a else 0)
  have hM : ∀ r g, M r g ∈ Set.Icc (0 : ℝ) 1 := fun r g ↦ by
    dsimp [M]; split_ifs with hr hmem hsmall
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (hu' _ g) hsmall.2.le, (div_le_one hsmall.2).mpr (hle _ g hsmall.1)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨χ, hχ⟩ := Discrepancy.exists_multicolorDiscrepancy_eq (by omega : 1 ≤ k) M
  have hχ_le : ‖fun s : Fin k ↦ M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g‖ ≤
      (H : ℝ) :=
    hχ.le.trans ((Discrepancy.multicolorDiscrepancy_le_maxMulticolorDiscrepancy
      (by omega : 1 ≤ k) hM).trans (Nat.le_ceil _))
  let A' : Fin k → Finset (Fin m') := fun i ↦ Finset.univ.filter fun g : Fin m' ↦ χ g = i
  have hA' : IsBundlePartition A' := by
    rw [isBundlePartition_iff]
    refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ ?_, fun g ↦ ⟨χ g, ?_⟩⟩
    · simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      exact hne (hg₁.symm.trans hg₂)
    · simp [A']
  exact ⟨A', hA', isConsensusDiv_from_ms22_matrix hk u' hu' S_large p hp_nn hcard hge hle χ M
    rfl hχ_le⟩

/-- For every $k \ge 1$ and $n \in \mathbb{N}$, the set of valid consensus-division thresholds is
nonempty. -/
theorem nonempty_isCDBound_set {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    {c : ℕ | IsCDBound k n c}.Nonempty := by
  by_cases hk1 : k = 1
  · subst hk1; exact ⟨0, isCDBound_one_zero n⟩
  · by_cases hn : n = 0
    · subst hn; exact ⟨0, isCDBound_zero_agents hk⟩
    · exact ⟨_, isCDBound_four_mul_ceil_maxMulticolorDiscrepancy (by omega) (by omega)⟩

/-- For every $k \ge 1$ and group size tuple `sizes : Fin k → ℕ`, the set of valid $\mathrm{EF}c$
thresholds is nonempty. -/
theorem nonempty_isEFBound_set {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    {c : ℕ | IsEFBound sizes c}.Nonempty := by
  obtain ⟨c, hc⟩ := nonempty_isCDBound_set hk (∑ i : Fin k, sizes i)
  exact ⟨c, hc.isEFBound rfl⟩

/-- For every $k \ge 1$ and group size tuple `sizes : Fin k → ℕ`, the set of valid $\mathrm{PROP}c$
thresholds is nonempty. -/
theorem nonempty_isPROPBound_set {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    {c : ℕ | IsPROPBound sizes c}.Nonempty :=
  let ⟨c, hc⟩ := nonempty_isEFBound_set hk sizes; ⟨c, hc.isPROPBound⟩

/-- Explicit Manurangsi–Suksompong (2022) upper bound $c^{\mathrm{CD}}_k(n) \le 96604 \sqrt{n}$
for all $k \ge 1$ and $n \in \mathbb{N}$. -/
theorem cCD_le_const_mul_sqrt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (cCD k n : ℝ) ≤ 96604 * √(n : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1; rw [cCD_one_eq_zero, Nat.cast_zero]; positivity
  · by_cases hn : n = 0
    · subst hn
      have h0 : cCD k 0 = 0 :=
        Nat.eq_zero_of_le_zero (cCD_le_of_isCDBound (isCDBound_zero_agents hk))
      rw [h0]; simp
    · have hk2 : 2 ≤ k := by omega
      have hn1 : 1 ≤ n := by omega
      have hc : (cCD k n : ℝ) ≤
          4 * (⌈Discrepancy.maxMulticolorDiscrepancy (2 * n) k⌉₊ : ℝ) := by
        exact_mod_cast
          cCD_le_of_isCDBound (isCDBound_four_mul_ceil_maxMulticolorDiscrepancy hk2 hn1)
      have hceil : (⌈Discrepancy.maxMulticolorDiscrepancy (2 * n) k⌉₊ : ℝ) ≤
          Discrepancy.maxMulticolorDiscrepancy (2 * n) k + 1 :=
        (Nat.ceil_lt_add_one (Discrepancy.maxMulticolorDiscrepancy_nonneg (2 * n) k)).le
      have hdisc : Discrepancy.maxMulticolorDiscrepancy (2 * n) k ≤ 16100 * √((2 * n : ℕ) : ℝ) :=
        Discrepancy.maxMulticolorDiscrepancy_le_const_mul_sqrt (2 * n) hk
      have hsqrt2 : √(2 : ℝ) ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      have hsqrt2n : √((2 * n : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * √(n : ℝ) := by
        push_cast; rw [Real.sqrt_mul (by norm_num) (n : ℝ)]
        exact mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (n : ℝ))
      have h1 : (1 : ℝ) ≤ √(n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        simpa using Real.sqrt_le_sqrt this
      linarith

/-- Explicit Manurangsi–Suksompong (2022) upper bound
$c^{\mathrm{EF}}(n_1, \dots, n_k) \le 96604 \sqrt{n}$ where $n = \sum_i n_i$. -/
theorem cEF_le_const_mul_sqrt_sum {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    (cEF sizes : ℝ) ≤ 96604 * √((∑ i : Fin k, sizes i : ℕ) : ℝ) :=
  (show (cEF sizes : ℝ) ≤ (cCD k (∑ i : Fin k, sizes i) : ℝ) from
    Nat.cast_le.mpr (cEF_le_cCD (nonempty_isCDBound_set hk _) rfl)).trans
    (cCD_le_const_mul_sqrt hk _)

/-- Explicit Manurangsi–Suksompong (2022) upper bound
$c^{\mathrm{PROP}}(n_1, \dots, n_k) \le 96604 \sqrt{n}$ where $n = \sum_i n_i$. -/
theorem cPROP_le_const_mul_sqrt_sum {k : ℕ} (hk : 1 ≤ k) (sizes : Fin k → ℕ) :
    (cPROP sizes : ℝ) ≤ 96604 * √((∑ i : Fin k, sizes i : ℕ) : ℝ) :=
  (show (cPROP sizes : ℝ) ≤ (cEF sizes : ℝ) from
    Nat.cast_le.mpr (cPROP_le_cEF (nonempty_isEFBound_set hk sizes))).trans
    (cEF_le_const_mul_sqrt_sum hk sizes)

/-- Asymptotic $O(\sqrt{n})$ upper bound for consensus $1/k$-division (Manurangsi–Suksompong 2022):
there exists $C > 0$ with $c^{\mathrm{CD}}_k(n) \le C \sqrt{n}$ for all $k \ge 1$ and
$n \in \mathbb{N}$. -/
theorem exists_pos_cCD_le_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ n : ℕ, (cCD k n : ℝ) ≤ C * √(n : ℝ) :=
  ⟨96604, by norm_num, fun _ hk n ↦ cCD_le_const_mul_sqrt hk n⟩

/-- Asymptotic $O(\sqrt{n})$ upper bound for envy-freeness (Manurangsi–Suksompong 2022): there
exists $C > 0$ with $c^{\mathrm{EF}}(n_1, \dots, n_k) \le C \sqrt{\sum_i n_i}$ for all $k \ge 1$.
-/
theorem exists_pos_cEF_le_sqrt_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ sizes : Fin k → ℕ,
      (cEF sizes : ℝ) ≤ C * √((∑ i : Fin k, sizes i : ℕ) : ℝ) :=
  ⟨96604, by norm_num, fun _ hk sizes ↦ cEF_le_const_mul_sqrt_sum hk sizes⟩

/-- Asymptotic $O(\sqrt{n})$ upper bound for proportionality (Manurangsi–Suksompong 2022): there
exists $C > 0$ with $c^{\mathrm{PROP}}(n_1, \dots, n_k) \le C \sqrt{\sum_i n_i}$ for all
$k \ge 1$. -/
theorem exists_pos_cPROP_le_sqrt_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ sizes : Fin k → ℕ,
      (cPROP sizes : ℝ) ≤ C * √((∑ i : Fin k, sizes i : ℕ) : ℝ) :=
  ⟨96604, by norm_num, fun _ hk sizes ↦ cPROP_le_const_mul_sqrt_sum hk sizes⟩

end MS22UpperBounds

/-! ### Strengthened PROP$c$ and EF$c$ Reductions (`thm:prop-reduction`, `thm:ef-reduction`) -/

section WeightedReductions

/-- Strengthened proportionality reduction: for $k \ge 2$, nonempty nonincreasing groups
(`∀ i, 1 ≤ sizes i`, `Antitone sizes`), and any index $i^* \in \mathrm{Fin}\,k$,
$\frac{i^* + 1}{k} \cdot \mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(i^*) / 2 \rfloor) \le
c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem cPROP_ge_div_mul_maxWeightedDiscrepancy {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) (hanti : Antitone sizes) (iStar : Fin k) :
    ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) *
      Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes iStar / 2) ≤ (cPROP sizes : ℝ) := by
  classical
  by_contra! hlt
  let n' : ℕ := sizes iStar / 2
  let c : ℕ := cPROP sizes
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hi_pos : (0 : ℝ) < ((iStar.1 + 1 : ℕ) : ℝ) := by positivity
  have hi_le_k : ((iStar.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast iStar.isLt
  have hlt_disc : (k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) * (c : ℝ) <
      Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) n' := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hi_pos]
    calc
      (k : ℝ) * (c : ℝ)
        < (k : ℝ) * (((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) *
            Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) n') :=
          mul_lt_mul_of_pos_left hlt hk_pos
      _ = Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) n' * ((iStar.1 + 1 : ℕ) : ℝ) := by
          field_simp [hk_pos.ne']
  rw [Discrepancy.maxWeightedDiscrepancy_def] at hlt_disc
  obtain ⟨d, ⟨m, M, hM, rfl⟩, hd⟩ := (lt_csSup_iff
    (Discrepancy.bddAbove_weightedMatrixDiscrepancy_set ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)⟩ n')
    (Discrepancy.nonempty_weightedMatrixDiscrepancy_set (1 / (k : ℝ)) n')).mp hlt_disc
  let u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ := fun i j g ↦
    if hi : i.1 ≤ iStar.1 then
      (if hj : j.1 < n' then M ⟨j.1, hj⟩ g
       else if hj2 : j.1 < 2 * n' then 1 - M ⟨j.1 - n', by omega⟩ g else 0)
    else 1
  have hu : ∀ i j g, 0 ≤ u i j g := fun i j g ↦ by
    dsimp [u]; split_ifs with hi hj hj2
    · exact (hM ⟨j.1, hj⟩ g).1
    · linarith [(hM ⟨j.1 - n', by omega⟩ g).2]
    · exact le_rfl
    · exact zero_le_one
  obtain ⟨A, hA, hPROP⟩ := isPROPBound_cPROP (nonempty_isPROPBound_set (by omega) sizes) m u hu
  have hsmall_excess : ∀ i : Fin k, i.1 ≤ iStar.1 →
      (k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) * (c : ℝ) <
        (c : ℝ) + max 0 (((A i).card : ℝ) - (m : ℝ) / (k : ℝ)) := fun i hi ↦ by
    have hsizes_i : 2 * n' ≤ sizes i := by
      have hle_sz : sizes iStar ≤ sizes i := hanti (Fin.le_def.mpr hi)
      dsimp [n']; omega
    refine exists_complement_row_excess hM hPROP hsizes_i ?_ ?_ (by positivity) hd
    · intro r hr g
      dsimp only [u]
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true r.isLt)]
    · intro r hr g
      have hrlt : r.1 < n' := r.isLt
      have hnot : ¬ r.1 + n' < n' := by omega
      have hlt2 : r.1 + n' < 2 * n' := by omega
      dsimp only [u]
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_right_of_eq_false (eq_false hnot),
        dite_eq_left_of_eq_true (eq_true hlt2)]
      have hsub : (⟨r.1 + n' - n', by omega⟩ : Fin n') = r := Fin.ext (Nat.add_sub_cancel r.1 n')
      rw [hsub]
  have hAi_lb : ∀ i : Fin k, i.1 ≤ iStar.1 →
      (m : ℝ) / (k : ℝ) + ((k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) - 1) * (c : ℝ) <
        ((A i).card : ℝ) := fun i hi ↦ by
    have hex := hsmall_excess i hi
    have hge1 : 1 ≤ (k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) := (one_le_div hi_pos).mpr hi_le_k
    have hpos_max : 0 < max 0 (((A i).card : ℝ) - (m : ℝ) / (k : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
    have hnonneg : 0 ≤ ((A i).card : ℝ) - (m : ℝ) / (k : ℝ) := by
      by_contra! hneg
      rw [max_eq_left hneg.le] at hpos_max
      exact lt_irrefl 0 hpos_max
    rw [max_eq_right hnonneg] at hex; linarith
  have hsum_all : ∑ i : Fin k, ((A i).card : ℝ) = (m : ℝ) := by
    exact_mod_cast (hA.sum_card_eq.trans (Fintype.card_fin m))
  let S_le : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 ≤ iStar.1
  have hS_le_card : S_le.card = iStar.1 + 1 := card_filter_lt_eq (Nat.succ_le_of_lt iStar.isLt)
  have hsum_le : ((iStar.1 + 1 : ℕ) : ℝ) *
      ((m : ℝ) / (k : ℝ) + ((k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) - 1) * (c : ℝ)) <
      ∑ i ∈ S_le, ((A i).card : ℝ) := by
    have hne : S_le.Nonempty := ⟨iStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hs := Finset.sum_lt_sum_of_nonempty hne fun i hi ↦
      hAi_lb i (Finset.mem_filter.mp hi).2
    rw [Finset.sum_const, hS_le_card, nsmul_eq_mul] at hs
    exact hs
  by_cases hk_eq : iStar.1 + 1 = k
  · have hS_eq : S_le = Finset.univ := by
      ext i; simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := i.isLt; omega
    have hrhs : ((iStar.1 + 1 : ℕ) : ℝ) *
        ((m : ℝ) / (k : ℝ) + ((k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) - 1) * (c : ℝ)) = (m : ℝ) := by
      have hcast : ((iStar.1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      rw [hcast]; field_simp [hk_pos.ne']; ring
    rw [hS_eq, hsum_all, hrhs] at hsum_le
    exact lt_irrefl (m : ℝ) hsum_le
  · have hlt_k : iStar.1 + 1 < k := by omega
    let S_gt : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ iStar.1 < i.1
    have hS_gt_ne : S_gt.Nonempty :=
      ⟨⟨iStar.1 + 1, hlt_k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩⟩
    have hdisj : Disjoint S_le S_gt := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [S_le, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
    have hunion : S_le ∪ S_gt = Finset.univ := by
      ext i; simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hS_gt_card : S_gt.card = k - (iStar.1 + 1) := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hS_le_card] at hc; omega
    have hsum_split : ∑ i ∈ S_le, ((A i).card : ℝ) + ∑ i ∈ S_gt, ((A i).card : ℝ) = (m : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion, hsum_all]
    have hsum_gt_lt : ∑ i ∈ S_gt, ((A i).card : ℝ) <
        ((S_gt.card : ℝ)) * ((m : ℝ) / (k : ℝ) - (c : ℝ)) := by
      have hcast_sub : (S_gt.card : ℝ) = (k : ℝ) - ((iStar.1 + 1 : ℕ) : ℝ) := by
        rw [hS_gt_card, Nat.cast_sub hlt_k.le]
      have hid : (m : ℝ) - ((iStar.1 + 1 : ℕ) : ℝ) *
          ((m : ℝ) / (k : ℝ) + ((k : ℝ) / ((iStar.1 + 1 : ℕ) : ℝ) - 1) * (c : ℝ)) =
          ((k : ℝ) - ((iStar.1 + 1 : ℕ) : ℝ)) * ((m : ℝ) / (k : ℝ) - (c : ℝ)) := by
        field_simp [hi_pos.ne', hk_pos.ne']; ring
      rw [hcast_sub]; linarith
    have hex_i₀ : ∃ i₀ ∈ S_gt, ((A i₀).card : ℝ) < (m : ℝ) / (k : ℝ) - (c : ℝ) := by
      by_contra! hge
      have hsum_lb := Finset.sum_le_sum fun i hi ↦ hge i hi
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lb
      linarith
    obtain ⟨i₀, hi₀_mem, hi₀_lt⟩ := hex_i₀
    have hi₀_gt : iStar.1 < i₀.1 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_not : ¬ i₀.1 ≤ iStar.1 := Nat.not_le.mpr hi₀_gt
    rw [isPROPAllocation_iff] at hPROP
    obtain ⟨B, _, hB_card, hB_ineq⟩ := hPROP i₀ ⟨0, hpos i₀⟩
    have hu_i₀ : u i₀ ⟨0, hpos i₀⟩ = fun _ ↦ 1 := funext fun g ↦ by
      dsimp only [u]; rw [dite_eq_right_of_eq_false (eq_false hi₀_not)]
    rw [hu_i₀, bundleUtility_one, bundleUtility_one, bundleUtility_one, Finset.card_univ,
      Fintype.card_fin] at hB_ineq
    have hB_real : (B.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hB_card
    linarith

/-- Supremum form of the strengthened proportionality reduction: for $k \ge 2$ and nonempty
nonincreasing groups (`∀ i, 1 ≤ sizes i`, `Antitone sizes`),
$\max_{i^* \in \mathrm{Fin}\,k} \frac{i^* + 1}{k} \cdot
\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(i^*) / 2 \rfloor) \le
c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem cPROP_ge_sup'_div_mul_maxWeightedDiscrepancy {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) (hanti : Antitone sizes) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun iStar : Fin k ↦ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) *
        Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes iStar / 2)) ≤
      (cPROP sizes : ℝ) :=
  Finset.sup'_le _ _ fun iStar _ ↦ cPROP_ge_div_mul_maxWeightedDiscrepancy hk hpos hanti iStar

/-- Strengthened envy-freeness reduction: for $k \ge 2$ and nonempty groups
(`∀ i, 1 ≤ sizes i`),
$\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(0) / 2 \rfloor) / 2 \le
c^{\mathrm{EF}}(\mathrm{sizes})$. -/
theorem maxWeightedDiscrepancy_div_two_le_cEF {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) :
    Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / 2 ≤
      (cEF sizes : ℝ) := by
  classical
  by_contra! hlt
  let i0 : Fin k := ⟨0, by omega⟩
  let n' : ℕ := sizes i0 / 2
  let c : ℕ := cEF sizes
  have hlt_disc : 2 * (c : ℝ) < Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) n' := by linarith
  rw [Discrepancy.maxWeightedDiscrepancy_def] at hlt_disc
  obtain ⟨d, ⟨m, M, hM, rfl⟩, hd⟩ := (lt_csSup_iff
    (Discrepancy.bddAbove_weightedMatrixDiscrepancy_set ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)⟩ n')
    (Discrepancy.nonempty_weightedMatrixDiscrepancy_set (1 / (k : ℝ)) n')).mp hlt_disc
  let u : ∀ i : Fin k, Fin (sizes i) → Fin m → ℝ := fun i j g ↦
    if i = i0 then
      (if hj : j.1 < n' then M ⟨j.1, hj⟩ g
       else if hj2 : j.1 < 2 * n' then 1 - M ⟨j.1 - n', by omega⟩ g else 0)
    else 1
  have hu : ∀ i j g, 0 ≤ u i j g := fun i j g ↦ by
    dsimp [u]; split_ifs with hi hj hj2
    · exact (hM ⟨j.1, hj⟩ g).1
    · linarith [(hM ⟨j.1 - n', by omega⟩ g).2]
    · exact le_rfl
    · exact zero_le_one
  obtain ⟨A, hA, hEF⟩ := isEFBound_cEF (nonempty_isEFBound_set (by omega) sizes) m u hu
  have hPROP := hEF.isPROPAllocation hA hu
  have hsizes0 : 2 * n' ≤ sizes i0 := by dsimp [n']; omega
  have hexcess := exists_complement_row_excess hM hPROP hsizes0
    (fun r hr g ↦ by
      dsimp only [u]
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · omega
      · exact absurd rfl h1)
    (fun r hr g ↦ by
      dsimp only [u]
      split_ifs with h1 h2 h3
      · omega
      · have hsub : (⟨r.1 + n' - n', by omega⟩ : Fin n') = r := Fin.ext (Nat.add_sub_cancel r.1 n')
        rw [hsub]
      · omega
      · exact absurd rfl h1) (by positivity) hd
  have hpos_max : 0 < max 0 (((A i0).card : ℝ) - (m : ℝ) / (k : ℝ)) := by
    linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
  have hnonneg : 0 ≤ ((A i0).card : ℝ) - (m : ℝ) / (k : ℝ) := by
    by_contra! hneg
    rw [max_eq_left hneg.le] at hpos_max
    exact lt_irrefl 0 hpos_max
  have hmax_eq : max 0 (((A i0).card : ℝ) - (m : ℝ) / (k : ℝ)) =
      ((A i0).card : ℝ) - (m : ℝ) / (k : ℝ) := max_eq_right hnonneg
  have hA0_gt : (m : ℝ) / (k : ℝ) + (c : ℝ) < ((A i0).card : ℝ) := by
    rw [hmax_eq] at hexcess; linarith
  have hex_lt : ∃ i₁ : Fin k, i₁ ≠ i0 ∧ ((A i₁).card : ℝ) < (m : ℝ) / (k : ℝ) := by
    by_contra! hge
    let S_ne := Finset.univ.erase i0
    have hS_ne_card : S_ne.card = k - 1 := by simp [S_ne]
    have hsum_ne : (k - 1 : ℝ) * ((m : ℝ) / (k : ℝ)) ≤ ∑ i ∈ S_ne, ((A i).card : ℝ) := by
      have hcast : ((S_ne.card : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [hS_ne_card, Nat.cast_sub (by omega)]; norm_num
      have hs : ∑ _i ∈ S_ne, ((m : ℝ) / (k : ℝ)) ≤ ∑ i ∈ S_ne, ((A i).card : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ hge i (Finset.mem_erase.mp hi).1
      rw [Finset.sum_const, nsmul_eq_mul, hcast] at hs
      exact hs
    have hsum_all : ((A i0).card : ℝ) + ∑ i ∈ S_ne, ((A i).card : ℝ) = (m : ℝ) := by
      have hnat := hA.sum_card_eq.trans (Fintype.card_fin m)
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (A i).card) (Finset.mem_univ i0)] at hnat
      exact_mod_cast hnat
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hmk : (m : ℝ) / (k : ℝ) + ((k : ℝ) - 1) * ((m : ℝ) / (k : ℝ)) = (m : ℝ) := by
      field_simp [hk_pos.ne']; ring
    linarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
  obtain ⟨i₁, hi₁_ne, hi₁_lt⟩ := hex_lt
  rw [isEFAllocation_iff] at hEF
  obtain ⟨B, hB_card, hB_ineq⟩ := hEF i₁ i0 ⟨0, hpos i₁⟩
  have hu_i₁ : u i₁ ⟨0, hpos i₁⟩ = fun _ ↦ 1 := funext fun g ↦ by simp [u, hi₁_ne]
  rw [hu_i₁, bundleUtility_one, bundleUtility_one] at hB_ineq
  have hdiff_lb : ((A i0).card : ℝ) - (B.card : ℝ) ≤ ((A i0 \ B).card : ℝ) := by
    have h := bundleUtility_sub_le_sdiff (fun _ ↦ zero_le_one) (A i0) B
    simpa only [bundleUtility_one] using h
  have hB_real : (B.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hB_card
  linarith

end WeightedReductions

/-! ### Known Manurangsi–Suksompong (2022) Discrepancy Reductions (`thm:known-red`) -/

section KnownReductions

/-- Consensus-division discrepancy reduction: for all $k \ge 1$ and $n \in \mathbb{N}$,
$\mathrm{exdisc}(n, k) \le c^{\mathrm{CD}}_k(n)$. -/
theorem maxMulticolorDiscrepancy_le_cCD {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Discrepancy.maxMulticolorDiscrepancy n k ≤ (cCD k n : ℝ) := by
  classical
  rw [Discrepancy.maxMulticolorDiscrepancy_le_iff hk]
  intro m M hM
  let c : ℕ := cCD k n
  have hCD := isCDBound_cCD (nonempty_isCDBound_set hk n) m (fun a g ↦ M a g)
    fun a g ↦ (hM a g).1
  obtain ⟨A, hA, halloc⟩ := hCD
  let χ : Fin m → Fin k := fun g ↦ Classical.choose (hA.exists_mem g)
  have hχ_iff : ∀ g (s : Fin k), χ g = s ↔ g ∈ A s := fun g s ↦
    ⟨fun h ↦ h ▸ Classical.choose_spec (hA.exists_mem g),
     fun hg ↦ hA.eq_of_mem (Classical.choose_spec (hA.exists_mem g)) hg⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [Discrepancy.multicolorDiscrepancy_le_iff hk]
  refine ⟨χ, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a ↦ ?_⟩
  have hrow : (M *ᵥ fun g ↦ (1 / (k : ℝ)) - Discrepancy.colorIndicator χ s g) a =
      bundleUtility (M a) Finset.univ / (k : ℝ) - bundleUtility (M a) (A s) := by
    rw [bundleUtility_univ_div_sub_eq_sum]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [Discrepancy.colorIndicator_apply, hχ_iff g s]
  rw [Real.norm_eq_abs, hrow, abs_le]
  rw [isConsensusDivAllocation_iff] at halloc
  have hpair : ∀ s₁ s₂ : Fin k,
      bundleUtility (M a) (A s₁) - (c : ℝ) ≤ bundleUtility (M a) (A s₂) := fun s₁ s₂ ↦ by
    obtain ⟨B, hB_card, hB_ineq⟩ := halloc s₂ s₁ a
    have hB_le : bundleUtility (M a) B ≤ (c : ℝ) :=
      (bundleUtility_le_card (fun g ↦ (hM a g).2) B).trans (by exact_mod_cast hB_card)
    have hsdiff := bundleUtility_sub_le_sdiff (fun g ↦ (hM a g).1) (A s₁) B
    linarith
  have hsum_A : ∑ s' : Fin k, bundleUtility (M a) (A s') = bundleUtility (M a) Finset.univ :=
    hA.sum_bundleUtility_eq (M a)
  constructor
  · have hle_sum : (k : ℝ) * (bundleUtility (M a) (A s) - (c : ℝ)) ≤
        bundleUtility (M a) Finset.univ := by
      have h := Finset.sum_le_sum fun s' (_ : s' ∈ Finset.univ) ↦ hpair s s'
      rw [hsum_A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact h
    have hdiv : bundleUtility (M a) (A s) - (c : ℝ) ≤
        bundleUtility (M a) Finset.univ / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    linarith
  · have hge_sum : bundleUtility (M a) Finset.univ - (k : ℝ) * (c : ℝ) ≤
        (k : ℝ) * bundleUtility (M a) (A s) := by
      have h := Finset.sum_le_sum fun s' (_ : s' ∈ Finset.univ) ↦ hpair s' s
      simp only [Finset.sum_sub_distrib, hsum_A, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
      exact h
    have hdiv : bundleUtility (M a) Finset.univ / (k : ℝ) - (c : ℝ) ≤
        bundleUtility (M a) (A s) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith
    linarith

/-- Classical proportionality discrepancy reduction: for $k \ge 2$ and nonempty groups
(`∀ i, 1 ≤ sizes i`),
$\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(0) / 2 \rfloor) / k \le
c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem maxWeightedDiscrepancy_div_le_cPROP {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) :
    Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / (k : ℝ) ≤
      (cPROP sizes : ℝ) := by
  have h1div : (1 / (k : ℝ)) *
      Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) =
      Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / (k : ℝ) := by
    ring
  rw [← h1div]
  let σ : Equiv.Perm (Fin k) := Tuple.sortDesc sizes
  have hanti_perm : Antitone (sizes ∘ σ) := Tuple.antitone_sortDesc sizes
  have hpos_perm : ∀ i : Fin k, 1 ≤ (sizes ∘ σ) i := fun i ↦ hpos (σ i)
  obtain ⟨j₀, hj₀⟩ := σ.surjective ⟨0, by omega⟩
  have hstep := cPROP_ge_div_mul_maxWeightedDiscrepancy hk hpos_perm hanti_perm j₀
  rw [cPROP_comp_perm, Function.comp_apply, hj₀] at hstep
  have h1_le : (1 : ℝ) / (k : ℝ) ≤ ((j₀.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by
    gcongr; exact_mod_cast Nat.succ_le_succ (Nat.zero_le j₀.1)
  exact (mul_le_mul_of_nonneg_right h1_le
    (Discrepancy.maxWeightedDiscrepancy_nonneg _ _)).trans hstep

/-- Classical envy-freeness discrepancy reduction: for $k \ge 2$ and nonempty groups
(`∀ i, 1 ≤ sizes i`),
$\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(0) / 2 \rfloor) / k \le
c^{\mathrm{EF}}(\mathrm{sizes})$. -/
theorem maxWeightedDiscrepancy_div_le_cEF {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) :
    Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / (k : ℝ) ≤
      (cEF sizes : ℝ) :=
  (maxWeightedDiscrepancy_div_le_cPROP hk hpos).trans
    (Nat.cast_le.mpr (cPROP_le_cEF (nonempty_isEFBound_set (by omega) sizes)))

/-- Combined Manurangsi–Suksompong (2022) discrepancy reductions: for $k \ge 2$ and nonempty
groups (`∀ i, 1 ≤ sizes i`) with total agent count $n = \sum_{i \in \mathrm{Fin}\,k}
\mathrm{sizes}(i)$,
$\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(0) / 2 \rfloor) / k \le
c^{\mathrm{EF}}(\mathrm{sizes})$,
$\mathrm{exwdisc}_{1/k}(\lfloor \mathrm{sizes}(0) / 2 \rfloor) / k \le
c^{\mathrm{PROP}}(\mathrm{sizes})$, and
$\mathrm{exdisc}(n, k) \le c^{\mathrm{CD}}_k(n)$. -/
theorem known_fair_division_reductions {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) :
    Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / (k : ℝ) ≤
      (cEF sizes : ℝ) ∧
    Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (sizes ⟨0, by omega⟩ / 2) / (k : ℝ) ≤
      (cPROP sizes : ℝ) ∧
    Discrepancy.maxMulticolorDiscrepancy (∑ i : Fin k, sizes i) k ≤
      (cCD k (∑ i : Fin k, sizes i) : ℝ) :=
  ⟨maxWeightedDiscrepancy_div_le_cEF hk hpos, maxWeightedDiscrepancy_div_le_cPROP hk hpos,
   maxMulticolorDiscrepancy_le_cCD (by omega) _⟩

end KnownReductions

/-! ### Main Fair Division Lower Bounds (`cor:cd`, `cor:ef`, `cor:prop`) -/

section MainLowerBounds

private lemma sqrt_div_four_le_sqrt_div_two_sub_one {s : ℕ} (hs : 4 ≤ s) :
    √(s : ℝ) / 4 ≤ √(((s / 2 : ℕ) : ℝ) - 1) := by
  have hnat : s + 16 ≤ 16 * (s / 2) := by omega
  have hreal : (s : ℝ) / 16 ≤ ((s / 2 : ℕ) : ℝ) - 1 := by
    have hr : (s : ℝ) + 16 ≤ 16 * ((s / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrt := Real.sqrt_le_sqrt hreal
  rw [Real.sqrt_div (Nat.cast_nonneg s) 16,
    show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hsqrt
  exact hsqrt

/-- Explicit consensus $1/k$-division lower bound: for all $k \ge 2$ and $n \ge 1$,
$\sqrt{n - 1} / 16 \le c^{\mathrm{CD}}_k(n)$. -/
theorem sqrt_sub_one_div_sixteen_le_cCD {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    √((n : ℝ) - 1) / 16 ≤ (cCD k n : ℝ) :=
  (Discrepancy.sqrt_sub_one_div_sixteen_le_maxMulticolorDiscrepancy hn hk).trans
    (maxMulticolorDiscrepancy_le_cCD (by omega) n)

/-- Explicit linear-factor consensus-division lower bound: for all $k \ge 2$ and $n \ge 1$,
$\frac{1}{32}\sqrt{n} \le c^{\mathrm{CD}}_k(n)$. -/
theorem inv_thirtytwo_mul_sqrt_le_cCD {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (1 / 32 : ℝ) * √(n : ℝ) ≤ (cCD k n : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1nat : 1 ≤ cCD k 1 := (le_cCD_iff (nonempty_isCDBound_set (by omega) 1)).mpr
      fun _ hc ↦ one_le_of_isCDBound hk le_rfl hc
    have h1 : (1 : ℝ) ≤ (cCD k 1 : ℝ) := by exact_mod_cast h1nat
    have hsqrt1 : √((1 : ℕ) : ℝ) = 1 := by simp
    rw [hsqrt1]; linarith
  · have hn2 : 2 ≤ n := by omega
    have hsub : (n : ℝ) / 4 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hsqrt : √(n : ℝ) / 2 ≤ √((n : ℝ) - 1) := by
      have hs := Real.sqrt_le_sqrt hsub
      rwa [Real.sqrt_div (Nat.cast_nonneg n) 4,
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        at hs
    linarith [sqrt_sub_one_div_sixteen_le_cCD hk hn]

/-- **Main consensus $1/k$-division lower bound**: there exists an absolute constant $C > 0$ such
that for all integers $k \ge 2$ and $n \ge 1$ (in particular all $n \ge k$),
$C \sqrt{n} \le c^{\mathrm{CD}}_k(n)$. -/
theorem exists_pos_le_cCD :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ), 2 ≤ k → 1 ≤ n → C * √(n : ℝ) ≤ (cCD k n : ℝ) :=
  ⟨1 / 32, by norm_num, fun _ _ hk hn ↦ inv_thirtytwo_mul_sqrt_le_cCD hk hn⟩

/-- Explicit envy-freeness lower bound: for all $k \ge 2$ and nonempty groups
(`∀ i, 1 ≤ sizes i`),
$\frac{1}{128}\sqrt{\mathrm{sizes}(0)} \le c^{\mathrm{EF}}(\mathrm{sizes})$. -/
theorem one_div_128_mul_sqrt_le_cEF {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) :
    (1 / 128 : ℝ) * √(sizes ⟨0, by omega⟩ : ℝ) ≤ (cEF sizes : ℝ) := by
  let s : ℕ := sizes ⟨0, by omega⟩
  by_cases hs : s ≤ 3
  · have h1nat : 1 ≤ cEF sizes := (le_cEF_iff (nonempty_isEFBound_set (by omega) sizes)).mpr
      fun _ hc ↦ one_le_of_isEFBound hk hpos hc
    have h1 : (1 : ℝ) ≤ (cEF sizes : ℝ) := by exact_mod_cast h1nat
    have hs4 : (s : ℝ) ≤ 4 := by exact_mod_cast (by omega : s ≤ 4)
    have hsqrt_le : √(s : ℝ) ≤ 2 :=
      (Real.sqrt_le_sqrt hs4).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    linarith
  · have hs4 : 4 ≤ s := by omega
    have hn'2 : 2 ≤ s / 2 := by omega
    have hp : (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity : (0 : ℝ) < (k : ℝ))).mpr (by exact_mod_cast hk)⟩
    have hdisc := (Discrepancy.sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy (n := s / 2)
      (by omega) hp).trans (le_refl _)
    have hred := maxWeightedDiscrepancy_div_two_le_cEF hk hpos
    have hsqrt := sqrt_div_four_le_sqrt_div_two_sub_one hs4
    change _ ≤ (cEF sizes : ℝ) at hred
    linarith

/-- **Main envy-freeness lower bound**: there exists an absolute constant $C > 0$ such that for
all $k \ge 2$ and nonempty groups (`∀ i, 1 ≤ sizes i`),
$C \sqrt{\mathrm{sizes}(0)} \le c^{\mathrm{EF}}(\mathrm{sizes})$. -/
theorem exists_pos_le_cEF :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (hk : 2 ≤ k) (sizes : Fin k → ℕ),
      (∀ i : Fin k, 1 ≤ sizes i) → C * √(sizes ⟨0, by omega⟩ : ℝ) ≤ (cEF sizes : ℝ) :=
  ⟨1 / 128, by norm_num, fun _ hk _ hpos ↦ one_div_128_mul_sqrt_le_cEF hk hpos⟩

/-- Pointwise explicit proportionality lower bound: for $k \ge 2$, nonempty nonincreasing groups
(`∀ i, 1 ≤ sizes i`, `Antitone sizes`), and any group index $i^* \in \mathrm{Fin}\,k$,
$\frac{1}{64} \cdot \frac{i^* + 1}{k} \sqrt{\mathrm{sizes}(i^*)} \le
c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem one_div_64_mul_div_mul_sqrt_le_cPROP {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) (hanti : Antitone sizes) (iStar : Fin k) :
    (1 / 64 : ℝ) * (((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(sizes iStar : ℝ)) ≤
      (cPROP sizes : ℝ) := by
  let s : ℕ := sizes iStar
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hi_le_one : ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast iStar.isLt)
  have hi_nn : 0 ≤ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
  by_cases hs : s ≤ 3
  · have h1nat : 1 ≤ cPROP sizes := (le_cPROP_iff (nonempty_isPROPBound_set (by omega) sizes)).mpr
      fun _ hc ↦ one_le_of_isPROPBound hk hpos hc
    have h1 : (1 : ℝ) ≤ (cPROP sizes : ℝ) := by exact_mod_cast h1nat
    have hs4 : (s : ℝ) ≤ 4 := by exact_mod_cast (by omega : s ≤ 4)
    have hsqrt_le : √(s : ℝ) ≤ 2 :=
      (Real.sqrt_le_sqrt hs4).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    have hprod : ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(s : ℝ) ≤ 2 := by
      calc ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(s : ℝ)
          ≤ 1 * 2 := mul_le_mul hi_le_one hsqrt_le (Real.sqrt_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    linarith
  · have hs4 : 4 ≤ s := by omega
    have hp : (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hk_pos).mpr (by exact_mod_cast hk)⟩
    have hdisc := Discrepancy.sqrt_sub_one_div_sixteen_le_maxWeightedDiscrepancy (n := s / 2)
      (by omega) hp
    have hsqrt := sqrt_div_four_le_sqrt_div_two_sub_one hs4
    have hstep : √(s : ℝ) / 64 ≤ Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (s / 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hi_nn
    have hred := cPROP_ge_div_mul_maxWeightedDiscrepancy hk hpos hanti iStar
    calc (1 / 64 : ℝ) * (((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(sizes iStar : ℝ))
        = ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * (√(s : ℝ) / 64) := by ring
      _ ≤ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) *
            Discrepancy.maxWeightedDiscrepancy (1 / (k : ℝ)) (s / 2) := hmul
      _ ≤ (cPROP sizes : ℝ) := hred

/-- Supremum explicit proportionality lower bound: for $k \ge 2$ and nonempty nonincreasing groups
(`∀ i, 1 ≤ sizes i`, `Antitone sizes`),
$\frac{1}{64} \max_{i^* \in \mathrm{Fin}\,k} \frac{i^* + 1}{k}
\sqrt{\mathrm{sizes}(i^*)} \le c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem one_div_64_mul_sup'_div_mul_sqrt_le_cPROP {k : ℕ} (hk : 2 ≤ k) {sizes : Fin k → ℕ}
    (hpos : ∀ i : Fin k, 1 ≤ sizes i) (hanti : Antitone sizes) :
    (1 / 64 : ℝ) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun iStar : Fin k ↦ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(sizes iStar : ℝ)) ≤
      (cPROP sizes : ℝ) := by
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun iStar : Fin k ↦ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(sizes iStar : ℝ)) ≤
      64 * (cPROP sizes : ℝ) := by
    refine Finset.sup'_le _ _ fun iStar _ ↦ ?_
    linarith [one_div_64_mul_div_mul_sqrt_le_cPROP hk hpos hanti iStar]
  linarith

/-- **Main proportionality lower bound**: there exists an absolute constant $C > 0$ such that for
all integers $k \ge 2$ and nonempty nonincreasing groups (`∀ i, 1 ≤ sizes i`, `Antitone sizes`),
$C \max_{i^* \in \mathrm{Fin}\,k} \frac{i^* + 1}{k} \sqrt{\mathrm{sizes}(i^*)} \le
c^{\mathrm{PROP}}(\mathrm{sizes})$. -/
theorem exists_pos_le_cPROP :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (hk : 2 ≤ k) (sizes : Fin k → ℕ),
        (∀ i : Fin k, 1 ≤ sizes i) → Antitone sizes →
          C * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun iStar : Fin k ↦ ((iStar.1 + 1 : ℕ) : ℝ) / (k : ℝ) * √(sizes iStar : ℝ)) ≤
            (cPROP sizes : ℝ) :=
  ⟨1 / 64, by norm_num, fun _ hk _ hpos hanti ↦
    one_div_64_mul_sup'_div_mul_sqrt_le_cPROP hk hpos hanti⟩

end MainLowerBounds

/-! ### Joint Intended-Domain Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Joint intended-domain witness for consensus $1/k$-division at $k = 3$ and $n = 120$: verifies
nonemptiness, discrepancy lower bound, explicit $\sqrt{119} / 16$ and $\frac{1}{32}\sqrt{120}$
lower bounds, and the $96604\sqrt{120}$ MS22 upper bound simultaneously. -/
theorem witness_cCD_lower_bound :
    (2 ≤ 3) ∧ (3 ≤ 120) ∧ {c : ℕ | IsCDBound 3 120 c}.Nonempty ∧
      Discrepancy.maxMulticolorDiscrepancy 120 3 ≤ (cCD 3 120 : ℝ) ∧
      √(119 : ℝ) / 16 ≤ (cCD 3 120 : ℝ) ∧
      (1 / 32 : ℝ) * √(120 : ℝ) ≤ (cCD 3 120 : ℝ) ∧
      (cCD 3 120 : ℝ) ≤ 96604 * √(120 : ℝ) := by
  refine ⟨by decide, by decide, nonempty_isCDBound_set (by decide) 120,
    maxMulticolorDiscrepancy_le_cCD (by decide) 120, ?_,
    inv_thirtytwo_mul_sqrt_le_cCD (by decide) (by decide),
    cCD_le_const_mul_sqrt (by decide) 120⟩
  have h := sqrt_sub_one_div_sixteen_le_cCD (k := 3) (n := 120) (by decide) (by decide)
  norm_num at h
  exact h

/-- Joint intended-domain non-vacuity and separation witness for $k = 4$ nonincreasing groups
`sizes = ![100, 100, 16, 4]` ($n = 220$ total agents): verifies strict positivity and
antitonicity, the fairness hierarchy $1 \le c^{\mathrm{PROP}} \le c^{\mathrm{EF}} \le
c^{\mathrm{CD}}_4$, both explicit lower bounds and MS22 upper bounds, and genuine superiority of
the $i^* = 1$ tradeoff term $(2/4)\sqrt{100} = 5$ over the baseline $i^* = 0$ term $5/2$. -/
theorem witness_fair_division_lower_bounds :
    let sizes : Fin 4 → ℕ := ![100, 100, 16, 4]
    let supTerm : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun iStar : Fin 4 ↦ ((iStar.1 + 1 : ℕ) : ℝ) / 4 * √(sizes iStar : ℝ))
    (2 ≤ 4) ∧ (∀ i : Fin 4, 1 ≤ sizes i) ∧ Antitone sizes ∧
      1 ≤ cPROP sizes ∧ cPROP sizes ≤ cEF sizes ∧ cEF sizes ≤ cCD 4 220 ∧
      (5 : ℝ) / 2 < ((1 + 1 : ℕ) : ℝ) / 4 * √(sizes 1 : ℝ) ∧
      (5 : ℝ) ≤ supTerm ∧
      (1 / 64 : ℝ) * supTerm ≤ (cPROP sizes : ℝ) ∧
      (1 / 128 : ℝ) * √(100 : ℝ) ≤ (cEF sizes : ℝ) ∧
      (cPROP sizes : ℝ) ≤ 96604 * √(220 : ℝ) ∧
      (cEF sizes : ℝ) ≤ 96604 * √(220 : ℝ) := by
  intro sizes supTerm
  have hpos : ∀ i : Fin 4, 1 ≤ sizes i := fun i ↦ by fin_cases i <;> decide
  have hanti : Antitone sizes := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [sizes]
  have h1 : 1 ≤ cPROP sizes := (le_cPROP_iff (nonempty_isPROPBound_set (by decide) sizes)).mpr
    fun _ hc ↦ one_le_of_isPROPBound (by decide) hpos hc
  have hsum : ∑ i : Fin 4, sizes i = 220 := by decide
  have hpr_ef : cPROP sizes ≤ cEF sizes := cPROP_le_cEF (nonempty_isEFBound_set (by decide) sizes)
  have hef_cd : cEF sizes ≤ cCD 4 220 := cEF_le_cCD (nonempty_isCDBound_set (by decide) 220) hsum
  have hsep : (5 : ℝ) / 2 < ((1 + 1 : ℕ) : ℝ) / 4 * √(sizes 1 : ℝ) := by
    have hs10 : √(100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [sizes, hs10]; norm_num
  have hsup5 : (5 : ℝ) ≤ supTerm := by
    have hmem : ((1 + 1 : ℕ) : ℝ) / 4 * √(sizes 1 : ℝ) ≤ supTerm :=
      Finset.le_sup' (fun iStar : Fin 4 ↦ ((iStar.1 + 1 : ℕ) : ℝ) / 4 * √(sizes iStar : ℝ))
        (Finset.mem_univ (1 : Fin 4))
    have hs10 : √(100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval : ((1 + 1 : ℕ) : ℝ) / 4 * √(sizes 1 : ℝ) = 5 := by simp [sizes, hs10]; norm_num
    linarith
  have hprop_lb := one_div_64_mul_sup'_div_mul_sqrt_le_cPROP (k := 4) (by decide) hpos hanti
  have hef_lb : (1 / 128 : ℝ) * √(100 : ℝ) ≤ (cEF sizes : ℝ) := by
    simpa [sizes] using one_div_128_mul_sqrt_le_cEF (k := 4) (by decide) hpos
  have hprop_ub : (cPROP sizes : ℝ) ≤ 96604 * √(220 : ℝ) := by
    simpa [hsum] using cPROP_le_const_mul_sqrt_sum (by decide) sizes
  have hef_ub : (cEF sizes : ℝ) ≤ 96604 * √(220 : ℝ) := by
    simpa [hsum] using cEF_le_const_mul_sqrt_sum (by decide) sizes
  exact ⟨by decide, hpos, hanti, h1, hpr_ef, hef_cd, hsep, hsup5, by simpa [supTerm] using hprop_lb,
    hef_lb, hprop_ub, hef_ub⟩

end Witnesses

end FairDivision
