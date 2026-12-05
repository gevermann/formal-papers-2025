module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.DistanceTraces

/-!
# Weighted Point Vectors and Section 3.1 Orthogonality Lemmas

Formalization of Section 3.1 (`main.tex`, lines 661–804) of `arXiv:2511.07697v1`, proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Core
definitions (`weightedPointVec`, `altGeomSum`, `lineIndicator`, `polygonCode`, `IsCoveredBy`) and
the non-vanishing support characterization (`support_weightedPointVec_eq`) are imported from
`Defs.lean` and `LeviEquivalences.lean`.

## Main declarations

- `Papers.arxiv_2511_07697.mem_pointBall_sub_two_of_mem_line`
- `Papers.arxiv_2511_07697.isCoveredBy_weightedPointVec_of_mem_pointBall`
- `Papers.arxiv_2511_07697.weightedPointVec_dotProduct_lineIndicator`
- `Papers.arxiv_2511_07697.weightedPointVec_sub_mem_euclideanDual`
- `Papers.arxiv_2511_07697.dotProduct_weightedPointVec_eq`
- `Papers.arxiv_2511_07697.exists_point_dotProduct_weightedPointVec_eq_zero`
- `Papers.arxiv_2511_07697.add_one_lt_ncard_support_of_covered` (`\label{smallcx}`, repaired)
- `Papers.arxiv_2511_07697.not_smallcx_zero_symplecticTwo` (`W(2)` `c = 0` counterexample)
- `Papers.arxiv_2511_07697.exists_point_mul_weightedPointVec_eq_mul_lineIndicator`
- `Papers.arxiv_2511_07697.exists_point_dotProduct_mul_lineIndicator_eq`
- `Papers.arxiv_2511_07697.dotProduct_weightedPointVec_ne_zero`
- `Papers.arxiv_2511_07697.isXBlockingSet_support_of_minWeight`
- `Papers.arxiv_2511_07697.nonvacuity_weightedVectors_symplecticTwo` (`W(2)` non-vacuity check)

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, lines 661–804):
  - Section 3.1 preamble (lines 662–669): dot-product and indicator identities (`Defs.lean` and
    internal helpers).
  - Definition `\label{cxDef}` (lines 673–685) and covering definition (lines 747–750):
    `Defs.lean` and `LeviEquivalences.lean`.
  - Lemma `\label{cx1}` (lines 687–715): `weightedPointVec_dotProduct_lineIndicator`.
  - Lemma `\label{cxcy}` (lines 717–726): `weightedPointVec_sub_mem_euclideanDual`.
  - Corollary `\label{AllEq}` (lines 728–732): `dotProduct_weightedPointVec_eq`.
  - Lemma `\label{existsEmpty}` (lines 736–745):
    `exists_point_dotProduct_weightedPointVec_eq_zero`.
  - Lemma `\label{smallcx}` (lines 752–760): `add_one_lt_ncard_support_of_covered` and
    `not_smallcx_zero_symplecticTwo`.
  - Lemma `\label{smallc}` (lines 762–773):
    `exists_point_mul_weightedPointVec_eq_mul_lineIndicator`.
  - Lemma `\label{alsoLines}` (lines 775–786): `exists_point_dotProduct_mul_lineIndicator_eq`.
  - Lemma `\label{neverEmpty}` (lines 790–803) and blocking consequence (lines 787–788, 837):
    `dotProduct_weightedPointVec_ne_zero`, `isXBlockingSet_support_of_minWeight`.

## Formalization Notes

- In Lemma `\label{smallcx}` (`main.tex`, lines 752–760), the statement omits `c ≠ 0`
  (equivalently `c.support.Nonempty`), whereas the proof (line 758) chooses a point `w` in the
  support of `c` (and line 759 prints `\cx(w)` as a minor typo for `\cv(w)`). When `c = 0`,
  `c.support` is empty so `t + 1 < c.support.ncard` fails, while the covering and orthogonality
  hypotheses hold whenever every line is covered by some `𝔠_v` (for example in `W(2)` over
  `ZMod 2`, proved in `not_smallcx_zero_symplecticTwo`). Adding `(hc_ne : c ≠ 0)` in
  `add_one_lt_ncard_support_of_covered` repairs the statement.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Algebraic Dot-Product, Indicator, and Ball-Containment Helpers -/

section WeightedVectorHelpers

private lemma dotProduct_eq_mul_dotProduct_one {F P : Type*} [CommSemiring F] [Fintype P]
    (f g : P → F) :
    f ⬝ᵥ g = (f * g) ⬝ᵥ 1 := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.mul_apply, Pi.one_apply, mul_one]

private lemma dotProduct_lineIndicator_eq_sum_filter {F P L : Type*} [CommSemiring F]
    [Membership P L] [Fintype P] (f : P → F) (l : L) [DecidablePred (fun p : P ↦ p ∈ l)] :
    f ⬝ᵥ lineIndicator F P l = ∑ z ∈ Finset.univ.filter (fun z : P ↦ z ∈ l), f z := by
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : P ↦ z ∈ l)]
  have hmem : ∑ z ∈ Finset.univ.filter (fun z : P ↦ z ∈ l), f z * lineIndicator F P l z =
      ∑ z ∈ Finset.univ.filter (fun z : P ↦ z ∈ l), f z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [lineIndicator_apply_of_mem (Finset.mem_filter.mp hz).2, mul_one]
  have hnot :
      ∑ z ∈ Finset.univ.filter (fun z : P ↦ ¬ z ∈ l), f z * lineIndicator F P l z = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rw [lineIndicator_apply_of_notMem (Finset.mem_filter.mp hz).2, mul_zero]
  rw [hmem, hnot, add_zero]

private lemma dotProduct_mul_lineIndicator_eq_of_inter_subset {F P L : Type*} [CommRing F]
    [Membership P L] [Fintype P] (c f : P → F) {l : L} {w : P} (hwl : w ∈ l)
    (huniq : ∀ u : P, u ∈ c.support → u ∈ l → u = w) :
    c ⬝ᵥ (f * lineIndicator F P l) = c w * f w := by
  classical
  rw [dotProduct, Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · rw [Pi.mul_apply, lineIndicator_apply_of_mem hwl, mul_one]
  · intro u _ huw
    by_cases huc : c u = 0
    · rw [huc, zero_mul]
    · have hul : u ∉ l := fun hul ↦ huw (huniq u (Function.mem_support.mpr huc) hul)
      rw [Pi.mul_apply, lineIndicator_apply_of_notMem hul, mul_zero, mul_zero]

private lemma weightedPointVec_mul_setIndicator_pointBall {F P L : Type*} [CommRing F]
    [Membership P L] (m s : ℕ) (v : P) :
    weightedPointVec F P L m s v *
        setIndicator F (pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) =
      weightedPointVec F P L m s v := by
  ext p
  rw [Pi.mul_apply]
  by_cases hp : p ∈ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)
  · rw [setIndicator_apply_of_mem hp, mul_one]
  · rw [weightedPointVec_apply_of_notMem_pointBall hp, zero_mul]

private lemma mul_weightedPointVec_eq_mul_lineIndicator_of_inter_eq {F P L : Type*} [CommRing F]
    [Membership P L] (m s : ℕ) (c : P → F) (v : P) (l : L)
    (heq : c.support ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) =
      c.support ∩ pointSphere P L 1 (Sum.inr l)) :
    c * weightedPointVec F P L m s v =
      c * weightedPointVec F P L m s v * lineIndicator F P l := by
  calc c * weightedPointVec F P L m s v
      = (c * setIndicator F c.support) *
          (weightedPointVec F P L m s v *
            setIndicator F (pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v))) := by
        rw [mul_setIndicator_support, weightedPointVec_mul_setIndicator_pointBall]
    _ = c * weightedPointVec F P L m s v *
          (setIndicator F c.support *
            setIndicator F (pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v))) := by
        ring
    _ = c * weightedPointVec F P L m s v *
          setIndicator F (c.support ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) := by
        rw [setIndicator_mul_setIndicator]
    _ = c * weightedPointVec F P L m s v *
          setIndicator F (c.support ∩ pointSphere P L 1 (Sum.inr l)) := by
        rw [heq]
    _ = (c * setIndicator F c.support) * weightedPointVec F P L m s v *
          setIndicator F (pointSphere P L 1 (Sum.inr l)) := by
        rw [← setIndicator_mul_setIndicator]
        ring
    _ = c * weightedPointVec F P L m s v * lineIndicator F P l := by
        rw [mul_setIndicator_support, lineIndicator_eq_setIndicator_pointSphere]

private lemma exists_line_inter_eq_singleton {P L : Type*} [Membership P L] {m s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {C : Set P} {w : P} (hwC : w ∈ C) (hC : C.ncard ≤ t + 1) :
    ∃ M : L, w ∈ M ∧ ∀ u : P, u ∈ C → u ∈ M → u = w := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  by_contra hnone
  push Not at hnone
  have hex : ∀ l : ↥{l : L | w ∈ l}, ∃ u : P, u ∈ C \ {w} ∧ u ∈ l.1 := fun l ↦ by
    obtain ⟨u, huC, hul, hne⟩ := hnone l.1 l.2
    exact ⟨u, ⟨huC, hne⟩, hul⟩
  let f : ↥{l : L | w ∈ l} → ↥(C \ {w}) := fun l ↦
    ⟨Classical.choose (hex l), (Classical.choose_spec (hex l)).1⟩
  have hPL := hW.partialLinear
  have hf_inj : Function.Injective f := fun l₁ l₂ heq ↦ by
    let u := Classical.choose (hex l₁)
    have hu₁ := Classical.choose_spec (hex l₁)
    have hu₂ := Classical.choose_spec (hex l₂)
    have hu_eq : u = Classical.choose (hex l₂) := congrArg Subtype.val heq
    have hu₂' : u ∈ l₂.1 := by rw [hu_eq]; exact hu₂.2
    exact Subtype.ext (hPL.eq_of_ne_point hu₁.1.2 hu₁.2 l₁.2 hu₂' l₂.2)
  have hle : ({l : L | w ∈ l}).ncard ≤ (C \ {w}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f hf_inj
  have hsdiff : (C \ {w}).ncard = C.ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hwC), Set.ncard_singleton]
  rw [HasPolygonOrder.ncard_linesThrough (s := s) (t := t) w, hsdiff] at hle
  omega

/-- If `w ∈ 𝒫_{≤ 2m - 3}(l)` and `u ∈ l`, then `u ∈ 𝒫_{≤ 2m - 2}(w)` when `2 ≤ m`. -/
lemma mem_pointBall_sub_two_of_mem_line {P L : Type*} [Membership P L] {m : ℕ} (hm : 2 ≤ m)
    {l : L} {u w : P} (hu : u ∈ l) (hw : w ∈ pointBall P L (2 * (m : ℤ) - 3) (Sum.inr l)) :
    u ∈ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl w) := by
  rw [mem_pointBall_iff] at hw ⊢
  have hto3 : (2 * (m : ℤ) - 3).toNat = 2 * m - 3 := by omega
  have hto2 : (2 * (m : ℤ) - 2).toNat = 2 * m - 2 := by omega
  rw [hto3] at hw
  rw [hto2]
  refine ⟨by omega, ?_⟩
  have hlu : (leviGraph P L).edist (Sum.inr l) (Sum.inl u) = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr hu)
  calc (leviGraph P L).edist (Sum.inl w) (Sum.inl u)
      ≤ (leviGraph P L).edist (Sum.inl w) (Sum.inr l) +
          (leviGraph P L).edist (Sum.inr l) (Sum.inl u) :=
        (leviGraph P L).edist_triangle
    _ ≤ ((2 * m - 3 : ℕ) : ℕ∞) + 1 :=
        add_le_add ((leviGraph P L).edist_comm.trans_le hw.2) hlu.le
    _ = ((2 * m - 2 : ℕ) : ℕ∞) := by norm_cast; omega

/-- If `supp(𝔠_v) = 𝒫_{≤ 2m - 2}(v)` and `v ∈ 𝒫_{≤ 2m - 3}(l)` in a weak generalised
`(2 * m)`-gon, then `l` is covered by `𝔠_v`. -/
lemma isCoveredBy_weightedPointVec_of_mem_pointBall {F P L : Type*} [CommRing F]
    [Membership P L] {m s : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] {l : L} {v : P}
    (hsupp : Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v))
    (hv : v ∈ pointBall P L (2 * (m : ℤ) - 3) (Sum.inr l)) :
    IsCoveredBy l (weightedPointVec F P L m s v) := isCoveredBy_iff.mpr fun u hu ↦ by
  have hm : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  rw [← Function.mem_support, hsupp]
  exact mem_pointBall_sub_two_of_mem_line hm hu hv

end WeightedVectorHelpers

/-! ### Section 2: Constant Line Sum, Dual Difference, and Zero-Pairing Lemmas -/

section ConstantIntersection

/-- Lemma `\label{cx1}` (`main.tex`, lines 687–715): in a weak generalised `(2 * m)`-gon of
order `(s, t)`, every weighted point vector `𝔠_v` satisfies `⟨𝔠_v, 𝔦_l⟩ = 1` for every `l`. -/
theorem weightedPointVec_dotProduct_lineIndicator {F P L : Type*} [CommRing F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (v : P) (l : L) :
    weightedPointVec F P L m s v ⬝ᵥ lineIndicator F P l = 1 := by
  classical
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := m) v l
  obtain ⟨w, ⟨hwl, hwd, hw_other⟩, -⟩ := existsUnique_point_edist_even_of_line hd1 hdm hed
  let Lf : Finset P := Finset.univ.filter (fun z : P ↦ z ∈ l)
  have hwf : w ∈ Lf := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwl⟩
  rw [dotProduct_lineIndicator_eq_sum_filter, ← Finset.add_sum_erase Lf _ hwf]
  have hw_val : weightedPointVec F P L m s v w = altGeomSum F s (m - 1 - (d - 1)) := by
    refine weightedPointVec_apply_of_edist_eq_two_mul (k := d - 1) (by omega) ?_
    rwa [show 2 * (d - 1) = 2 * d - 2 by omega]
  have hLf_card : Lf.card = s + 1 := by
    have hset : ({p : P | p ∈ l} : Set P) = ↑Lf := by
      ext p
      simp [Lf]
    have hnc := HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l
    rwa [hset, Set.ncard_coe_finset] at hnc
  rcases eq_or_lt_of_le hdm with hd_eq | hd_lt
  · have hsum_zero : ∑ z ∈ Lf.erase w, weightedPointVec F P L m s v z = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
      have hzl : z ∈ l := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
      refine weightedPointVec_apply_of_notMem_pointBall ?_
      rw [mem_pointBall_iff, show (2 * (m : ℤ) - 2).toNat = 2 * m - 2 by omega,
        hw_other z hzl hzw, hd_eq]
      rintro ⟨_, hle⟩
      have := Nat.cast_le.mp hle
      omega
    rw [hw_val, hd_eq, show m - 1 - (m - 1) = 0 by omega, altGeomSum_zero, hsum_zero, add_zero]
  · have hconst : ∀ z ∈ Lf.erase w,
        weightedPointVec F P L m s v z = altGeomSum F s (m - 1 - d) := fun z hz ↦ by
      have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
      have hzl : z ∈ l := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
      exact weightedPointVec_apply_of_edist_eq_two_mul (k := d) hd_lt (hw_other z hzl hzw)
    have herase_card : (Lf.erase w).card = s := by
      rw [Finset.card_erase_of_mem hwf, hLf_card, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, herase_card, nsmul_eq_mul, hw_val,
      show m - 1 - (d - 1) = (m - 1 - d) + 1 by omega, altGeomSum_add_mul_eq_one]

/-- Lemma `\label{cxcy}` (`main.tex`, lines 717–726): in a weak generalised `(2 * m)`-gon of
order `(s, t)`, the difference `𝔠_v - 𝔠_w` of any two weighted point vectors belongs to the
Euclidean dual `(ℭ_F(Γ))^D`. -/
theorem weightedPointVec_sub_mem_euclideanDual {F P L : Type*} [CommRing F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (v w : P) :
    weightedPointVec F P L m s v - weightedPointVec F P L m s w ∈
      Submodule.euclideanDual (polygonCode F P L) := by
  rw [mem_euclideanDual_polygonCode_iff]
  intro l
  rw [dotProduct_comm, sub_dotProduct,
    weightedPointVec_dotProduct_lineIndicator (t := t) v l,
    weightedPointVec_dotProduct_lineIndicator (t := t) w l, sub_self]

/-- Corollary `\label{AllEq}` (`main.tex`, lines 728–732): every codeword `c ∈ ℭ_F(Γ)` has
constant dot product `⟨c, 𝔠_v⟩ = ⟨c, 𝔠_w⟩` across all points `v, w : P`. -/
theorem dotProduct_weightedPointVec_eq {F P L : Type*} [CommRing F] [Membership P L] [Fintype P]
    {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {c : P → F} (hc : c ∈ polygonCode F P L) (v w : P) :
    c ⬝ᵥ weightedPointVec F P L m s v = c ⬝ᵥ weightedPointVec F P L m s w := by
  have hmem := weightedPointVec_sub_mem_euclideanDual (F := F) (P := P) (L := L)
    (m := m) (s := s) (t := t) v w
  have hzero := (Submodule.mem_euclideanDual.mp hmem) c hc
  rwa [dotProduct_sub, sub_eq_zero] at hzero

/-- Lemma `\label{existsEmpty}` (`main.tex`, lines 736–745): in a weak generalised `(2 * m)`-gon
of order `(s, t)`, any vector `c : P → F` with support size `< s + 1` satisfies `⟨c, 𝔠_v⟩ = 0`
for some point `v : P`. -/
theorem exists_point_dotProduct_weightedPointVec_eq_zero {F P L : Type*} [CommRing F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {c : P → F} (hc : c.support.ncard < s + 1) :
    ∃ v : P, c ⬝ᵥ weightedPointVec F P L m s v = 0 := by
  have hnot : ¬ IsXBlockingSet P L m c.support := fun hX ↦ by
    have hle := add_one_le_ncard_of_isXBlockingSet (P := P) (L := L) (m := m) (s := s) (t := t) hX
    omega
  rw [isXBlockingSet_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv_empty⟩ := hnot
  refine ⟨v, Finset.sum_eq_zero fun p _ ↦ ?_⟩
  by_cases hp : c p = 0
  · rw [hp, zero_mul]
  · have hp_not : p ∉ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) := fun hpB ↦
      Set.eq_empty_iff_forall_notMem.mp hv_empty p ⟨Function.mem_support.mpr hp, hpB⟩
    rw [weightedPointVec_apply_of_notMem_pointBall hp_not, mul_zero]

end ConstantIntersection

/-! ### Section 3: Covered-Line Weight Bound and `c = 0` Counterexample -/

section CoveredLineLowerBound

/-- Repaired Lemma `\label{smallcx}` (`main.tex`, lines 752–760): over an integral domain `F`,
for any **nonzero** vector `c : P → F`, if every line `l` admits a point `v` such that `l` is
covered by `𝔠_v` and `⟨c, 𝔠_v · 𝔦_l⟩ = 0`, then `t + 1 < c.support.ncard`. Adding `c ≠ 0`
(equivalently `c.support.Nonempty`) repairs the omission witnessed by
`not_smallcx_zero_symplecticTwo`. -/
theorem add_one_lt_ncard_support_of_covered {F P L : Type*} [CommRing F] [IsDomain F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {c : P → F} (hc_ne : c ≠ 0)
    (hcov : ∀ l : L, ∃ v : P,
      IsCoveredBy l (weightedPointVec F P L m s v) ∧
      c ⬝ᵥ (weightedPointVec F P L m s v * lineIndicator F P l) = 0) :
    t + 1 < c.support.ncard := by
  obtain ⟨w, hw⟩ := Function.support_nonempty_iff.mpr hc_ne
  by_contra hle
  push Not at hle
  obtain ⟨M, hwM, hM_uniq⟩ := exists_line_inter_eq_singleton (P := P) (L := L)
    (m := m) (s := s) (t := t) hw hle
  obtain ⟨v, hv_cov, hv_dot⟩ := hcov M
  rw [dotProduct_mul_lineIndicator_eq_of_inter_subset c (weightedPointVec F P L m s v)
    hwM hM_uniq] at hv_dot
  exact mul_ne_zero (Function.mem_support.mp hw) (isCoveredBy_iff.mp hv_cov w hwM) hv_dot

private lemma isWeakGeneralizedPolygon_symplecticTwo :
    IsWeakGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) :=
  (IsThickGeneralizedPolygon.of_isGeneralizedPolygon (n := 4)
    (hG := IsGeneralizedQuadrangle.isGeneralizedPolygon_four)).toIsWeakGeneralizedPolygon

private lemma hasPolygonOrder_symplecticTwo :
    HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 := by
  apply HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
  · intro ⟨i⟩
    change Nat.card { p : Fin 15 // symplecticTwoInc p i = true } = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ j : Fin 15,
      (Finset.univ.filter fun p : Fin 15 ↦ symplecticTwoInc p j = true).card = 3) i
  · intro p
    let e : { l : SymplecticTwoLine // p ∈ l } ≃ { i : Fin 15 // symplecticTwoInc p i = true } :=
      ⟨fun l ↦ ⟨l.1.idx, l.2⟩, fun i ↦ ⟨⟨i.1⟩, i.2⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    change Nat.card { l : SymplecticTwoLine // p ∈ l } = 3
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (by decide : ∀ q : Fin 15,
      (Finset.univ.filter fun i : Fin 15 ↦ symplecticTwoInc q i = true).card = 3) p

/-- Counterexample showing Lemma `\label{smallcx}` fails when `c ≠ 0` is omitted: in `W(2)`
(`s = t = 2`, `m = 2`) over `ZMod 2`, `c := 0` satisfies the covering and orthogonality hypotheses
for every line `l` (taking any `v ∈ l`, since `1 - 2 = 1 ≠ 0` and `1 ≠ 0` in `ZMod 2`), yet
`c.support.ncard = 0 ≤ 2 + 1`. -/
theorem not_smallcx_zero_symplecticTwo :
    IsWeakGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) ∧
      HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      (∀ l : SymplecticTwoLine, ∃ v : SymplecticTwoPoint,
        IsCoveredBy l (weightedPointVec (ZMod 2) SymplecticTwoPoint SymplecticTwoLine 2 2 v) ∧
        (0 : SymplecticTwoPoint → ZMod 2) ⬝ᵥ
          (weightedPointVec (ZMod 2) SymplecticTwoPoint SymplecticTwoLine 2 2 v *
            lineIndicator (ZMod 2) SymplecticTwoPoint l) = 0) ∧
      (0 : SymplecticTwoPoint → ZMod 2).support.ncard ≤ 2 + 1 := by
  have hW := isWeakGeneralizedPolygon_symplecticTwo
  have hO := hasPolygonOrder_symplecticTwo
  refine ⟨hW, hO, fun l ↦ ?_, by simp⟩
  obtain ⟨v, _, hvl, -⟩ := hW.two_le_pointsOn l
  refine ⟨v, isCoveredBy_iff.mpr fun x hxl ↦ ?_, zero_dotProduct _⟩
  by_cases hxv : x = v
  · subst hxv
    have hed : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
        (Sum.inl x) (Sum.inl x) = (2 * 0 : ℕ) := by simp
    rw [weightedPointVec_apply_of_edist_eq_two_mul (k := 0) (by omega) hed,
      show 2 - 1 - 0 = 1 by rfl, altGeomSum_succ, altGeomSum_zero]
    decide
  · have hed : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
        (Sum.inl v) (Sum.inl x) = (2 * 1 : ℕ) := by
      have hconn := hW.connected_leviGraph
      let q : (leviGraph SymplecticTwoPoint SymplecticTwoLine).Walk (Sum.inl v) (Sum.inl x) :=
        .cons (leviGraph_adj_inl_inr.mpr hvl) (.cons (leviGraph_adj_inr_inl.mpr hxl) .nil)
      have hle2 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).dist
          (Sum.inl v) (Sum.inl x) ≤ 2 := by
        simpa [q] using SimpleGraph.dist_le q
      have hed_top : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
          (Sum.inl v) (Sum.inl x) < ⊤ :=
        lt_of_le_of_lt q.edist_le (by simp)
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl hed_top
      have hne0 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).dist
          (Sum.inl v) (Sum.inl x) ≠ 0 := fun h0 ↦
        hxv (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp h0)).symm
      have hdist2 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).dist
          (Sum.inl v) (Sum.inl x) = 2 * 1 := by omega
      rw [← (hconn _ _).coe_dist_eq_edist, hdist2]
    rw [weightedPointVec_apply_of_edist_eq_two_mul (k := 1) (by omega) hed,
      show 2 - 1 - 1 = 0 by rfl, altGeomSum_zero]
    decide

end CoveredLineLowerBound

/-! ### Section 4: Small-Support Localization and Non-Vanishing -/

section SmallSupportAndNeverEmpty

/-- Lemma `\label{smallc}` (`main.tex`, lines 762–773): if `c : P → F` has support size
`< s + 1`, then for every line `l` there exists `v ∈ 𝒫_{≤ 2m - 3}(l)` satisfying
`c * 𝔠_v = c * 𝔠_v * 𝔦_l`. -/
theorem exists_point_mul_weightedPointVec_eq_mul_lineIndicator {F P L : Type*} [CommRing F]
    [Membership P L] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {c : P → F} (hc : c.support.ncard < s + 1) (l : L) :
    ∃ v ∈ pointBall P L (2 * (m : ℤ) - 3) (Sum.inr l),
      c * weightedPointVec F P L m s v =
        c * weightedPointVec F P L m s v * lineIndicator F P l := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨v, hv_ball, hv_eq⟩ := exists_point_inter_pointBall_eq_inter_line (P := P) (L := L)
    (m := m) (s := s) (t := t) hc (d := m - 1) (by omega) le_rfl l
  have h1 : 2 * ((m - 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) - 3 := by omega
  have h2 : 2 * ((m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 := by omega
  rw [h1] at hv_ball
  rw [h2] at hv_eq
  exact ⟨v, hv_ball, mul_weightedPointVec_eq_mul_lineIndicator_of_inter_eq m s c v l hv_eq⟩

/-- Lemma `\label{alsoLines}` (`main.tex`, lines 775–786): if `c : P → F` has support size
`s + 1` and `l` is a line containing a point `v ∈ c.support`, then there exists
`w ∈ 𝒫_{≤ 2m - 3}(l)` satisfying `⟨𝔠_w · 𝔦_l, c⟩ = ⟨𝔠_w, c⟩`. -/
theorem exists_point_dotProduct_mul_lineIndicator_eq {F P L : Type*} [CommRing F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {c : P → F} (hc : c.support.ncard = s + 1) {v : P} (hv : v ∈ c.support) {l : L}
    (hvl : v ∈ l) :
    ∃ w ∈ pointBall P L (2 * (m : ℤ) - 3) (Sum.inr l),
      (weightedPointVec F P L m s w * lineIndicator F P l) ⬝ᵥ c =
        weightedPointVec F P L m s w ⬝ᵥ c := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hsdiff : (c.support \ {v}).ncard < s + 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv), Set.ncard_singleton, hc]
    omega
  obtain ⟨w, hw_ball, hw_eq⟩ := exists_point_inter_pointBall_eq_inter_line (P := P) (L := L)
    (m := m) (s := s) (t := t) hsdiff (d := m - 1) (by omega) le_rfl l
  have h1 : 2 * ((m - 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) - 3 := by omega
  have h2 : 2 * ((m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 := by omega
  rw [h1] at hw_ball
  rw [h2] at hw_eq
  have hv_ball : v ∈ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl w) :=
    mem_pointBall_sub_two_of_mem_line hm2 hvl hw_ball
  have hinter : c.support ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl w) =
      c.support ∩ pointSphere P L 1 (Sum.inr l) := by
    ext p
    by_cases hpv : p = v
    · subst hpv
      simp [hv, hv_ball, hvl]
    · have hmem := Set.ext_iff.mp hw_eq p
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        hpv, not_false_eq_true, and_true] at hmem ⊢
      exact hmem
  have hmul := mul_weightedPointVec_eq_mul_lineIndicator_of_inter_eq m s c w l hinter
  refine ⟨w, hw_ball, ?_⟩
  calc (weightedPointVec F P L m s w * lineIndicator F P l) ⬝ᵥ c
      = c ⬝ᵥ (weightedPointVec F P L m s w * lineIndicator F P l) := dotProduct_comm _ _
    _ = (c * weightedPointVec F P L m s w * lineIndicator F P l) ⬝ᵥ 1 := by
        rw [dotProduct_eq_mul_dotProduct_one, mul_assoc]
    _ = (c * weightedPointVec F P L m s w) ⬝ᵥ 1 := by rw [← hmul]
    _ = c ⬝ᵥ weightedPointVec F P L m s w := (dotProduct_eq_mul_dotProduct_one _ _).symm
    _ = weightedPointVec F P L m s w ⬝ᵥ c := dotProduct_comm _ _

/-- Lemma `\label{neverEmpty}` (`main.tex`, lines 790–803): under `s ≤ t`, if `c ∈ ℭ_F(Γ)` has
weight `s + 1` and `supp(𝔠_v) = 𝒫_{≤ 2m - 2}(v)` for every `v : P`, then `⟨𝔠_v, c⟩ ≠ 0` for
every `v : P`. -/
theorem dotProduct_weightedPointVec_ne_zero {F P L : Type*} [Field F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) {c : P → F} (hc : c ∈ polygonCode F P L) (hc_card : c.support.ncard = s + 1)
    (hsupp : ∀ v : P, Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) (v : P) :
    weightedPointVec F P L m s v ⬝ᵥ c ≠ 0 := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  intro hv_zero
  have hall : ∀ w : P, weightedPointVec F P L m s w ⬝ᵥ c = 0 := fun w ↦ by
    rw [dotProduct_comm, dotProduct_weightedPointVec_eq (t := t) hc w v, dotProduct_comm, hv_zero]
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : c.support.ncard ≠ 0)
  obtain ⟨l, hul, hl_uniq⟩ := exists_line_inter_eq_singleton (P := P) (L := L)
    (m := m) (s := s) (t := t) hu (by omega : c.support.ncard ≤ t + 1)
  obtain ⟨w, hw_ball, hw_dot⟩ := exists_point_dotProduct_mul_lineIndicator_eq (F := F) (P := P)
    (L := L) (m := m) (s := s) (t := t) hc_card hu hul
  rw [hall w] at hw_dot
  have hprod_zero : c u * weightedPointVec F P L m s w u = 0 := by
    rw [← dotProduct_mul_lineIndicator_eq_of_inter_subset c (weightedPointVec F P L m s w)
      hul hl_uniq, dotProduct_comm, hw_dot]
  have hu_ball : u ∈ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl w) :=
    mem_pointBall_sub_two_of_mem_line hm2 hul hw_ball
  have hwu_ne : weightedPointVec F P L m s w u ≠ 0 := by
    rw [← Function.mem_support, hsupp w]
    exact hu_ball
  exact mul_ne_zero (Function.mem_support.mp hu) hwu_ne hprod_zero

/-- Blocking-set consequence of Lemma `\label{neverEmpty}` (`main.tex`, lines 787–788 and 837):
under `s ≤ t`, if `c ∈ ℭ_F(Γ)` has weight `s + 1` and `supp(𝔠_v) = 𝒫_{≤ 2m - 2}(v)` for every
`v : P`, then `c.support` is an `𝒳`-blocking set. -/
theorem isXBlockingSet_support_of_minWeight {F P L : Type*} [Field F] [Membership P L]
    {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) {c : P → F} (hc : c ∈ polygonCode F P L) (hc_card : c.support.ncard = s + 1)
    (hsupp : ∀ v : P, Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)) :
    IsXBlockingSet P L m c.support := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  rw [isXBlockingSet_iff]
  intro v
  have hne := dotProduct_weightedPointVec_ne_zero (F := F) (P := P) (L := L)
    (m := m) (s := s) (t := t) hst hc hc_card hsupp v
  by_contra hnone
  apply hne
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hcp : c p = 0
  · rw [hcp, mul_zero]
  · have hp_not : p ∉ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) := fun hpB ↦
      hnone ⟨p, Function.mem_support.mpr hcp, hpB⟩
    rw [weightedPointVec_apply_of_notMem_pointBall hp_not, zero_mul]

/-- Joint non-vacuity check on `W(2)` (`s = t = 2`, `m = 2`) over `ZMod 2`: a line incidence
vector `c = 𝔦_l` satisfies all hypotheses of `weightedPointVec_dotProduct_lineIndicator`,
`dotProduct_weightedPointVec_ne_zero`, and `isXBlockingSet_support_of_minWeight`. -/
theorem nonvacuity_weightedVectors_symplecticTwo :
    let l₀ : SymplecticTwoLine := ⟨0⟩
    let c : SymplecticTwoPoint → ZMod 2 := lineIndicator (ZMod 2) SymplecticTwoPoint l₀
    IsWeakGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine (2 * 2) ∧
      HasPolygonOrder SymplecticTwoPoint SymplecticTwoLine 2 2 ∧
      c ∈ polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine ∧
      c.support.ncard = 2 + 1 ∧
      (∀ v : SymplecticTwoPoint,
        Function.support (weightedPointVec (ZMod 2) SymplecticTwoPoint SymplecticTwoLine 2 2 v) =
          pointBall SymplecticTwoPoint SymplecticTwoLine (2 * (2 : ℤ) - 2) (Sum.inl v)) ∧
      (∀ v : SymplecticTwoPoint,
        weightedPointVec (ZMod 2) SymplecticTwoPoint SymplecticTwoLine 2 2 v ⬝ᵥ c ≠ 0) ∧
      IsXBlockingSet SymplecticTwoPoint SymplecticTwoLine 2 c.support := by
  have hW := isWeakGeneralizedPolygon_symplecticTwo
  have hO := hasPolygonOrder_symplecticTwo
  let l₀ : SymplecticTwoLine := ⟨0⟩
  let c : SymplecticTwoPoint → ZMod 2 := lineIndicator (ZMod 2) SymplecticTwoPoint l₀
  have hc_mem : c ∈ polygonCode (ZMod 2) SymplecticTwoPoint SymplecticTwoLine :=
    lineIndicator_mem_polygonCode l₀
  have hc_card : c.support.ncard = 2 + 1 := by
    dsimp [c]
    rw [support_lineIndicator, HasPolygonOrder.ncard_pointsOn (s := 2) (t := 2) l₀]
  have hnonvanish : ∀ j : ℕ, j < 2 → altGeomSum (ZMod 2) 2 j ≠ 0 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [altGeomSum_zero]; decide
    · rw [altGeomSum_succ, altGeomSum_zero]; decide
  have hsupp : ∀ v : SymplecticTwoPoint,
      Function.support (weightedPointVec (ZMod 2) SymplecticTwoPoint SymplecticTwoLine 2 2 v) =
        pointBall SymplecticTwoPoint SymplecticTwoLine (2 * (2 : ℤ) - 2) (Sum.inl v) :=
    support_weightedPointVec_eq hnonvanish
  refine ⟨hW, hO, hc_mem, hc_card, hsupp, ?_, ?_⟩
  · exact dotProduct_weightedPointVec_ne_zero (m := 2) (s := 2) (t := 2) le_rfl
      hc_mem hc_card hsupp
  · exact isXBlockingSet_support_of_minWeight (m := 2) (s := 2) (t := 2) le_rfl
      hc_mem hc_card hsupp

end SmallSupportAndNeverEmpty

end Papers.arxiv_2511_07697
