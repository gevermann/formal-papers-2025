module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, "Coloring
   outside the lines: Spectral bounds for generalized hypergraph colorings", arXiv:2506.17659,
   https://arxiv.org/abs/2506.17659, DOI: https://doi.org/10.1016/j.laa.2026.02.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.OrientedColoring
public import PaperLib.Combinatorics.Hypergraph.OrientedSpectrum
public import Papers.arxiv_2506_17659.Defs

/-!
# Spectral Bounds and Sharpness for Strong Vertex Colorings (Section 3.1)

Formalization of Section 3.1 (`\label{sec:strong}`, lines 413–583) of Lies Beers and Raffaella
Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`), built on
`PaperLib.Combinatorics.Hypergraph` and `Papers.arxiv_2506_17659.Defs`.

## Main declarations

- **Rayleigh-quotient active-color bounds (`eq:inequality1.1`, `eq:inequality2.2`, L441–549)**:
  `Papers.arxiv_2506_17659.strongColoring_activeColors_largestLapEig_bound`,
  `Papers.arxiv_2506_17659.strongColoring_activeColors_smallestLapEig_bound`,
  `Papers.arxiv_2506_17659.strongChromNum_eigenvalue_rewrites`.
- **Convention 1 and Abiad–Mulas–Zhang strong coloring bound (`conv:1`, `thm:cor5.4AMZ`,
  L417–432)**: `Papers.arxiv_2506_17659.thm_cor5_4_amz`,
  `Papers.arxiv_2506_17659.adjMatrix_apply_eq_zero_of_isStrongColoring`.
- **Sharpness eigenspace and multiplicity characterizations (`prop:1-lambda1`, `prop:lambdaN-1`,
  L551–575)**:
  `Papers.arxiv_2506_17659.prop_one_sub_smallestLapEig_sharp`,
  `Papers.arxiv_2506_17659.prop_largestLapEig_sub_one_sharp`.
- **Intended-domain joint non-vacuity witnesses**:
  `Papers.arxiv_2506_17659.prop_one_sub_smallestLapEig_sharp_witness_disconnected`,
  `Papers.arxiv_2506_17659.prop_largestLapEig_sub_one_sharp_witness_completeGraph3`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 3.1 (lines 413–583):
- `\label{conv:1}` and `\label{thm:cor5.4AMZ}` (L417–540): `thm_cor5_4_amz`,
  `adjMatrix_apply_eq_zero_of_isStrongColoring`,
  `strongColoring_activeColors_largestLapEig_bound`,
  `strongColoring_activeColors_smallestLapEig_bound`,
  `strongChromNum_eigenvalue_rewrites` (L542–549).
- `\label{prop:1-lambda1}` (L551–562): `prop_one_sub_smallestLapEig_sharp`.
- `\label{prop:lambdaN-1}` (L564–575): `prop_largestLapEig_sub_one_sharp`.

## Formalization Notes

- Positive vertex degrees (`∀ v, 0 < Γ.degree v`) on nonempty `V` are required so that the
  normalized Laplacian `L = I - D⁻¹ A`, the positive-definite inner product `degInner`, and the
  `A = 0 ↔ λ₁ = 1 ↔ λ_N = 1` equivalence apply without isolated-vertex zero
  eigenvalues.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

section RayleighColoringHelpers

/-- Under any strong vertex coloring `c`, vertices in the same color class (`c v = c w`) have
zero entry in `Γ.adjMatrix`. -/
theorem adjMatrix_apply_eq_zero_of_isStrongColoring {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {c : V → α} (hc : Γ.IsStrongColoring c) {v w : V}
    (hcvw : c v = c w) : Γ.adjMatrix v w = 0 := by
  by_cases hvw : v = w
  · subst hvw
    exact Γ.adjMatrix_apply_self v
  · rw [adjMatrix_apply, pairAdjCoeff_eq_neg_sum_orient hvw, Int.cast_neg, neg_eq_zero,
      Int.cast_eq_zero]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    by_cases hv : v ∈ (e : Set V)
    · by_cases hw : w ∈ (e : Set V)
      · exact absurd hcvw (hc (e : Set V) (mem_edgeFinset.mp he) hv hw hvw)
      · rw [Γ.orient_eq_zero_of_notMem hw]
        simp
    · rw [Γ.orient_eq_zero_of_notMem hv]
      simp

private noncomputable def classDegSq {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i : α) : ℝ :=
  ∑ v : V, by classical exact if c v = i then (Γ.degree v : ℝ) * g v * g v else 0

private lemma classDegSq_eq {V α : Type*} [Fintype V] [DecidableEq α] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i : α) :
    classDegSq Γ c g i = ∑ v : V, if c v = i then (Γ.degree v : ℝ) * g v * g v else 0 := by
  unfold classDegSq
  congr!

private lemma colorPairRestrict_ne_zero_of_exists_left {V α : Type*} {c : V → α} {g : V → ℝ}
    {i : α} (j : α) (hi : ∃ v : V, c v = i ∧ g v ≠ 0) :
    colorPairRestrict c g i j ≠ 0 := by
  obtain ⟨v, hcv, hgv⟩ := hi
  intro h0
  have hv := congrFun h0 v
  rw [colorPairRestrict_of_eq_left j hcv, Pi.zero_apply] at hv
  exact hgv hv

private lemma degInner_colorPairRestrict_self {V α : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) (c : V → α) (g : V → ℝ) {i j : α} (hij : i ≠ j) :
    Γ.degInner (colorPairRestrict c g i j) (colorPairRestrict c g i j) =
      classDegSq Γ c g i + classDegSq Γ c g j := by
  classical
  rw [degInner_def, classDegSq_eq, classDegSq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvi : c v = i
  · rw [colorPairRestrict_of_eq_left j hvi]
    simp only [hvi, hij, ↓reduceIte, add_zero]
  · by_cases hvj : c v = j
    · rw [colorPairRestrict_of_eq_right hij hvj]
      simp only [hvj, hij.symm, ↓reduceIte]
      ring
    · rw [colorPairRestrict_of_ne hvi hvj]
      simp only [hvi, hvj, ↓reduceIte]
      ring

private lemma sum_adjMatrix_colorPairRestrict {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {c : V → α} (hc : Γ.IsStrongColoring c) (g : V → ℝ)
    {i j : α} (hij : i ≠ j) :
    (∑ v : V, ∑ w : V,
        Γ.adjMatrix v w * colorPairRestrict c g i j v * colorPairRestrict c g i j w) =
      -2 * crossAdjSum Γ c g i j := by
  classical
  have htwo : -2 * crossAdjSum Γ c g i j = -crossAdjSum Γ c g i j - crossAdjSum Γ c g j i := by
    rw [crossAdjSum_comm Γ c g j i]
    ring
  rw [htwo, crossAdjSum_eq, crossAdjSum_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hvi : c v = i
  · have hvj : c v ≠ j := hvi ▸ hij
    by_cases hwi : c w = i
    · rw [adjMatrix_apply_eq_zero_of_isStrongColoring hc (hvi.trans hwi.symm)]
      simp [hvj]
    · by_cases hwj : c w = j
      · rw [colorPairRestrict_of_eq_left j hvi, colorPairRestrict_of_eq_right hij hwj]
        simp [hvi, hwj, hij]
      · rw [colorPairRestrict_of_ne hwi hwj]
        simp [hwj, hwi]
  · by_cases hvj : c v = j
    · by_cases hwi : c w = i
      · rw [colorPairRestrict_of_eq_right hij hvj, colorPairRestrict_of_eq_left j hwi]
        simp [hvj, hwi, hij.symm]
      · by_cases hwj : c w = j
        · rw [adjMatrix_apply_eq_zero_of_isStrongColoring hc (hvj.trans hwj.symm)]
          simp [hvi, hwi]
        · rw [colorPairRestrict_of_ne hwi hwj]
          simp [hvi, hwi]
    · rw [colorPairRestrict_of_ne hvi hvj]
      simp [hvi, hvj]

private lemma rayleighQuotient_colorPairRestrict {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {c : V → α}
    (hc : Γ.IsStrongColoring c) (g : V → ℝ) {i j : α} (hij : i ≠ j)
    (hi : ∃ v : V, c v = i ∧ g v ≠ 0) :
    Γ.rayleighQuotient (colorPairRestrict c g i j) =
        1 + (2 * crossAdjSum Γ c g i j) /
          Γ.degInner (colorPairRestrict c g i j) (colorPairRestrict c g i j) ∧
      -2 * crossAdjSum Γ c g i j =
        (1 - Γ.rayleighQuotient (colorPairRestrict c g i j)) *
          Γ.degInner (colorPairRestrict c g i j) (colorPairRestrict c g i j) := by
  set f := colorPairRestrict c g i j
  have hf_ne : f ≠ 0 := colorPairRestrict_ne_zero_of_exists_left j hi
  have hpos : 0 < Γ.degInner f f := (degInner_self_pos_iff hdeg f).mpr hf_ne
  have hrq : Γ.rayleighQuotient f = 1 + (2 * crossAdjSum Γ c g i j) / Γ.degInner f f := by
    rw [rayleighQuotient_eq_one_sub_adj_div hpos, sum_adjMatrix_colorPairRestrict hc g hij]
    ring
  refine ⟨hrq, ?_⟩
  rw [hrq]
  field_simp [hpos.ne']
  ring

private lemma sum_offDiag_crossAdjSum {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {c : V → α} (hc : Γ.IsStrongColoring c) {g : V → ℝ}
    {I : Finset α} (hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I) :
    ∑ p ∈ I.offDiag, crossAdjSum Γ c g p.1 p.2 =
      ∑ v : V, ∑ w : V, Γ.adjMatrix v w * g v * g w := by
  classical
  simp_rw [crossAdjSum_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hgv : g v = 0
  · simp [hgv]
  · by_cases hgw : g w = 0
    · simp [hgw]
    · by_cases hcvw : c v = c w
      · rw [adjMatrix_apply_eq_zero_of_isStrongColoring hc hcvw]
        simp
      · have hmem : (c v, c w) ∈ I.offDiag :=
          Finset.mem_offDiag.mpr ⟨hsupp v hgv, hsupp w hgw, hcvw⟩
        rw [Finset.sum_eq_single (c v, c w)]
        · simp
        · intro p _ hpne
          have hnot : ¬ (c v = p.1 ∧ c w = p.2) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1.symm h2.symm)
          simp [hnot]
        · exact fun hnot ↦ absurd hmem hnot

private lemma sum_offDiag_add {α : Type*} (I : Finset α) (f : α → ℝ) :
    ∑ p ∈ I.offDiag, (f p.1 + f p.2) = 2 * ((#I : ℝ) - 1) * ∑ i ∈ I, f i := by
  classical
  have hprod : ∑ p ∈ I ×ˢ I, (f p.1 + f p.2) = 2 * (#I : ℝ) * ∑ i ∈ I, f i := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (I ×ˢ I) (fun p : α × α ↦ p.1 = p.2)
    (fun p ↦ f p.1 + f p.2)
  have hdiag_set : (I ×ˢ I).filter (fun p : α × α ↦ p.1 = p.2) = I.image (fun i ↦ (i, i)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨fun ⟨⟨ha, _⟩, hab⟩ ↦ ⟨a, ha, Prod.ext rfl hab⟩,
      fun ⟨i, hi, h⟩ ↦ by cases h; exact ⟨⟨hi, hi⟩, rfl⟩⟩
  have hoff_set : (I ×ˢ I).filter (fun p : α × α ↦ ¬ p.1 = p.2) = I.offDiag := by
    ext ⟨a, b⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [hdiag_set, hoff_set, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)] at hsplit
  have hdiag_sum : ∑ i ∈ I, (f i + f i) = 2 * ∑ i ∈ I, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma sum_classDegSq_eq_degInner {V α : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) (c : V → α) {g : V → ℝ} {I : Finset α}
    (hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I) :
    ∑ i ∈ I, classDegSq Γ c g i = Γ.degInner g g := by
  classical
  simp_rw [classDegSq_eq]
  rw [Finset.sum_comm, degInner_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hgv : g v = 0
  · simp [hgv]
  · have hmem : c v ∈ I := hsupp v hgv
    rw [Finset.sum_eq_single (c v)]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · exact fun hnot ↦ absurd hmem hnot

private lemma sum_offDiag_degInner_colorPairRestrict {V α : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) (c : V → α) {g : V → ℝ} {I : Finset α}
    (hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I) :
    ∑ p ∈ I.offDiag,
        Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2) =
      2 * ((#I : ℝ) - 1) * Γ.degInner g g := by
  have hcongr : ∑ p ∈ I.offDiag,
        Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2) =
      ∑ p ∈ I.offDiag, (classDegSq Γ c g p.1 + classDegSq Γ c g p.2) :=
    Finset.sum_congr rfl fun p hp ↦
      degInner_colorPairRestrict_self Γ c g (Finset.mem_offDiag.mp hp).2.2
  rw [hcongr, sum_offDiag_add, sum_classDegSq_eq_degInner Γ c hsupp]

/-- Master weighted-average Rayleigh identity over active color pairs `I.offDiag`. -/
private lemma two_mul_rayleighQuotient_sub_one_mul_degInner {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {c : V → α}
    (hc : Γ.IsStrongColoring c) {g : V → ℝ} (hg : g ≠ 0) {I : Finset α}
    (hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I) (hact : ∀ i ∈ I, ∃ v : V, c v = i ∧ g v ≠ 0) :
    2 * (Γ.rayleighQuotient g - 1) * Γ.degInner g g =
      ∑ p ∈ I.offDiag,
        (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) *
          Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2) := by
  have hg_pos : 0 < Γ.degInner g g := (degInner_self_pos_iff hdeg g).mpr hg
  have hrq := rayleighQuotient_eq_one_sub_adj_div (Γ := Γ) hg_pos
  have hadj : 2 * (Γ.rayleighQuotient g - 1) * Γ.degInner g g =
      ∑ p ∈ I.offDiag, (-2 * crossAdjSum Γ c g p.1 p.2) := by
    rw [← Finset.mul_sum, sum_offDiag_crossAdjSum hc hsupp, hrq]
    field_simp [hg_pos.ne']
    ring
  rw [hadj]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hp1, -, hpne⟩ := Finset.mem_offDiag.mp hp
  exact (rayleighQuotient_colorPairRestrict hdeg hc g hpne (hact p.1 hp1)).2

private lemma two_le_card_activeColors_of_rayleighQuotient_ne_one {V α : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {c : V → α}
    (hc : Γ.IsStrongColoring c) {g : V → ℝ} (hg : g ≠ 0) (hrq : Γ.rayleighQuotient g ≠ 1)
    {I : Finset α} (hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I)
    (hact : ∀ i ∈ I, ∃ v : V, c v = i ∧ g v ≠ 0) :
    2 ≤ #I := by
  classical
  by_contra hlt
  have hoff : I.offDiag = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
    have h2 : 2 ≤ #I := by
      have hsub : ({p.1, p.2} : Finset α) ⊆ I := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp1
        · exact Finset.mem_singleton.mp hx' ▸ hp2
      exact (Finset.card_pair hpne).symm.trans_le (Finset.card_le_card hsub)
    omega
  have hid := two_mul_rayleighQuotient_sub_one_mul_degInner hdeg hc hg hsupp hact
  rw [hoff, Finset.sum_empty] at hid
  have hg_pos : 0 < Γ.degInner g g := (degInner_self_pos_iff hdeg g).mpr hg
  have hsub : Γ.rayleighQuotient g - 1 = 0 := by nlinarith
  exact hrq (sub_eq_zero.mp hsub)

end RayleighColoringHelpers

section StrongColoringBounds

/-- Active-color-class bound for `λ_N`-eigenfunctions: on any nonempty finite oriented hypergraph
with `Γ.adjMatrix ≠ 0` and positive vertex degrees, for any strong coloring `c : V → α` and any
nonzero `λ_N`-eigenfunction `g`, the active color set `I = {i | ∃ v, c v = i ∧ g v ≠ 0}` satisfies
`2 ≤ #I`, admits an ordered active pair `p ∈ I.offDiag` minimizing `RQ(g_{p.1,p.2})` with
`crossAdjSum Γ c g p.1 p.2 < 0` and `λ_N ≤ 1 + (#I - 1)(1 - RQ(g_{p.1,p.2}))`, and satisfies
`(λ_N - λ₁) / (1 - λ₁) ≤ #I ≤ Fintype.card α`. -/
theorem strongColoring_activeColors_largestLapEig_bound {V α : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype α] [DecidableEq α] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0) {c : V → α} (hc : Γ.IsStrongColoring c)
    {g : V → ℝ} (hg : g ≠ 0) (heig : Γ.normLapMatrix *ᵥ g = Γ.largestLapEig • g) :
    let I := Finset.univ.filter fun i : α ↦ ∃ v : V, c v = i ∧ g v ≠ 0
    2 ≤ #I ∧
      (∃ p ∈ I.offDiag,
        crossAdjSum Γ c g p.1 p.2 < 0 ∧
        (∀ q ∈ I.offDiag,
          Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2) ≤
            Γ.rayleighQuotient (colorPairRestrict c g q.1 q.2)) ∧
        Γ.largestLapEig ≤
          1 + ((#I : ℝ) - 1) * (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2))) ∧
      (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤ (#I : ℝ) ∧
      (#I : ℝ) ≤ (Fintype.card α : ℝ) := by
  intro I
  obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  have hrq_g : Γ.rayleighQuotient g = Γ.largestLapEig :=
    rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hg heig
  have hsupp : ∀ v : V, g v ≠ 0 → c v ∈ I := fun v hgv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hgv⟩
  have hact : ∀ i ∈ I, ∃ v : V, c v = i ∧ g v ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hI2 : 2 ≤ #I := two_le_card_activeColors_of_rayleighQuotient_ne_one hdeg hc hg
    (hrq_g ▸ hlamN.ne') hsupp hact
  have hoff_ne : I.offDiag.Nonempty := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #I)
    exact ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨hi₁, hi₂, hne⟩⟩
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image I.offDiag
    (fun q ↦ Γ.rayleighQuotient (colorPairRestrict c g q.1 q.2)) hoff_ne
  have hid := two_mul_rayleighQuotient_sub_one_mul_degInner hdeg hc hg hsupp hact
  rw [hrq_g] at hid
  have hsum_le : ∑ q ∈ I.offDiag,
        (1 - Γ.rayleighQuotient (colorPairRestrict c g q.1 q.2)) *
          Γ.degInner (colorPairRestrict c g q.1 q.2) (colorPairRestrict c g q.1 q.2) ≤
      (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) *
        (2 * ((#I : ℝ) - 1) * Γ.degInner g g) := by
    rw [← sum_offDiag_degInner_colorPairRestrict Γ c hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hpmin q hq]) (Γ.degInner_self_nonneg _)
  have hg_pos : 0 < Γ.degInner g g := (degInner_self_pos_iff hdeg g).mpr hg
  have hstep_i : Γ.largestLapEig ≤
      1 + ((#I : ℝ) - 1) * (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) := by
    have hmul : 2 * (Γ.largestLapEig - 1) * Γ.degInner g g ≤
        (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) *
          (2 * ((#I : ℝ) - 1) * Γ.degInner g g) := hid.trans_le hsum_le
    nlinarith
  obtain ⟨hp1, -, hpne⟩ := Finset.mem_offDiag.mp hp
  have hp_ne_zero : colorPairRestrict c g p.1 p.2 ≠ 0 :=
    colorPairRestrict_ne_zero_of_exists_left p.2 (hact p.1 hp1)
  have hp_deg_pos : 0 < Γ.degInner (colorPairRestrict c g p.1 p.2)
      (colorPairRestrict c g p.1 p.2) :=
    (degInner_self_pos_iff hdeg _).mpr hp_ne_zero
  have hI_gt_one : (1 : ℝ) < (#I : ℝ) := by exact_mod_cast (by omega : 1 < #I)
  have hone_sub_pos : 0 < 1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2) := by
    by_contra hle
    have hprod : ((#I : ℝ) - 1) * (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hS_neg : crossAdjSum Γ c g p.1 p.2 < 0 := by
    have hrel := (rayleighQuotient_colorPairRestrict hdeg hc g hpne (hact p.1 hp1)).2
    have hpos_prod : 0 < -2 * crossAdjSum Γ c g p.1 p.2 := by
      rw [hrel]
      exact mul_pos hone_sub_pos hp_deg_pos
    linarith
  have hrq_ge_lam1 : Γ.smallestLapEig ≤ Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2) :=
    smallestLapEig_le_rayleighQuotient hdeg hp_ne_zero
  have hlamN_le : Γ.largestLapEig ≤ 1 + ((#I : ℝ) - 1) * (1 - Γ.smallestLapEig) := by
    have h1 : ((#I : ℝ) - 1) * (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) ≤
        ((#I : ℝ) - 1) * (1 - Γ.smallestLapEig) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hdiv_le : (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤ (#I : ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - Γ.smallestLapEig)]
    linarith
  have hcard_le : (#I : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast (Finset.card_le_univ I)
  exact ⟨hI2, ⟨p, hp, hS_neg, hpmin, hstep_i⟩, hdiv_le, hcard_le⟩

/-- Active-color-class bound for `λ₁`-eigenfunctions: on any nonempty finite oriented hypergraph
with `Γ.adjMatrix ≠ 0` and positive vertex degrees, for any strong coloring `c : V → α` and any
nonzero `λ₁`-eigenfunction `h`, the active color set `J = {i | ∃ v, c v = i ∧ h v ≠ 0}` satisfies
`2 ≤ #J`, admits an ordered active pair `p ∈ J.offDiag` maximizing `RQ(h_{p.1,p.2})` with
`0 < crossAdjSum Γ c h p.1 p.2` and `1 - (#J - 1)(RQ(h_{p.1,p.2}) - 1) ≤ λ₁`, and satisfies
`(λ_N - λ₁) / (λ_N - 1) ≤ #J ≤ Fintype.card α`. -/
theorem strongColoring_activeColors_smallestLapEig_bound {V α : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype α] [DecidableEq α] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0) {c : V → α} (hc : Γ.IsStrongColoring c)
    {h : V → ℝ} (hh : h ≠ 0) (heig : Γ.normLapMatrix *ᵥ h = Γ.smallestLapEig • h) :
    let J := Finset.univ.filter fun i : α ↦ ∃ v : V, c v = i ∧ h v ≠ 0
    2 ≤ #J ∧
      (∃ p ∈ J.offDiag,
        0 < crossAdjSum Γ c h p.1 p.2 ∧
        (∀ q ∈ J.offDiag,
          Γ.rayleighQuotient (colorPairRestrict c h q.1 q.2) ≤
            Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2)) ∧
        1 - ((#J : ℝ) - 1) * (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) ≤
          Γ.smallestLapEig) ∧
      (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) ≤ (#J : ℝ) ∧
      (#J : ℝ) ≤ (Fintype.card α : ℝ) := by
  intro J
  obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  have hrq_h : Γ.rayleighQuotient h = Γ.smallestLapEig :=
    rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hh heig
  have hsupp : ∀ v : V, h v ≠ 0 → c v ∈ J := fun v hhv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl, hhv⟩
  have hact : ∀ i ∈ J, ∃ v : V, c v = i ∧ h v ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hJ2 : 2 ≤ #J := two_le_card_activeColors_of_rayleighQuotient_ne_one hdeg hc hh
    (hrq_h ▸ hlam1.ne) hsupp hact
  have hoff_ne : J.offDiag.Nonempty := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #J)
    exact ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨hi₁, hi₂, hne⟩⟩
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image J.offDiag
    (fun q ↦ Γ.rayleighQuotient (colorPairRestrict c h q.1 q.2)) hoff_ne
  have hid := two_mul_rayleighQuotient_sub_one_mul_degInner hdeg hc hh hsupp hact
  rw [hrq_h] at hid
  have hid_neg : 2 * (1 - Γ.smallestLapEig) * Γ.degInner h h =
      ∑ q ∈ J.offDiag,
        (Γ.rayleighQuotient (colorPairRestrict c h q.1 q.2) - 1) *
          Γ.degInner (colorPairRestrict c h q.1 q.2) (colorPairRestrict c h q.1 q.2) := by
    have hneg := congrArg Neg.neg hid
    rw [← Finset.sum_neg_distrib] at hneg
    refine (by ring : 2 * (1 - Γ.smallestLapEig) * Γ.degInner h h =
      -(2 * (Γ.smallestLapEig - 1) * Γ.degInner h h)).trans (hneg.trans ?_)
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_le : ∑ q ∈ J.offDiag,
        (Γ.rayleighQuotient (colorPairRestrict c h q.1 q.2) - 1) *
          Γ.degInner (colorPairRestrict c h q.1 q.2) (colorPairRestrict c h q.1 q.2) ≤
      (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) *
        (2 * ((#J : ℝ) - 1) * Γ.degInner h h) := by
    rw [← sum_offDiag_degInner_colorPairRestrict Γ c hsupp, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hpmax q hq]) (Γ.degInner_self_nonneg _)
  have hh_pos : 0 < Γ.degInner h h := (degInner_self_pos_iff hdeg h).mpr hh
  have hstep_ii : 1 - ((#J : ℝ) - 1) *
      (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) ≤ Γ.smallestLapEig := by
    have hmul : 2 * (1 - Γ.smallestLapEig) * Γ.degInner h h ≤
        (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) *
          (2 * ((#J : ℝ) - 1) * Γ.degInner h h) := hid_neg.trans_le hsum_le
    nlinarith
  obtain ⟨hp1, -, hpne⟩ := Finset.mem_offDiag.mp hp
  have hp_ne_zero : colorPairRestrict c h p.1 p.2 ≠ 0 :=
    colorPairRestrict_ne_zero_of_exists_left p.2 (hact p.1 hp1)
  have hp_deg_pos : 0 < Γ.degInner (colorPairRestrict c h p.1 p.2)
      (colorPairRestrict c h p.1 p.2) :=
    (degInner_self_pos_iff hdeg _).mpr hp_ne_zero
  have hJ_gt_one : (1 : ℝ) < (#J : ℝ) := by exact_mod_cast (by omega : 1 < #J)
  have hrq_sub_pos : 0 < Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1 := by
    by_contra hle
    have hprod : ((#J : ℝ) - 1) * (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hS_pos : 0 < crossAdjSum Γ c h p.1 p.2 := by
    have hrel := (rayleighQuotient_colorPairRestrict hdeg hc h hpne (hact p.1 hp1)).2
    have hpos_prod : 0 < 2 * crossAdjSum Γ c h p.1 p.2 := by
      have : 2 * crossAdjSum Γ c h p.1 p.2 =
          (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) *
            Γ.degInner (colorPairRestrict c h p.1 p.2) (colorPairRestrict c h p.1 p.2) := by
        linarith
      rw [this]
      exact mul_pos hrq_sub_pos hp_deg_pos
    linarith
  have hrq_le_lamN : Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) ≤ Γ.largestLapEig :=
    rayleighQuotient_le_largestLapEig hdeg hp_ne_zero
  have hlam1_ge : 1 - ((#J : ℝ) - 1) * (Γ.largestLapEig - 1) ≤ Γ.smallestLapEig := by
    have h1 : ((#J : ℝ) - 1) * (Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2) - 1) ≤
        ((#J : ℝ) - 1) * (Γ.largestLapEig - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hdiv_le : (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) ≤ (#J : ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < Γ.largestLapEig - 1)]
    linarith
  have hcard_le : (#J : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast (Finset.card_le_univ J)
  exact ⟨hJ2, ⟨p, hp, hS_pos, hpmax, hstep_ii⟩, hdiv_le, hcard_le⟩

private lemma exists_eigenvectors_extremal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    (∃ h : V → ℝ, h ≠ 0 ∧ Γ.normLapMatrix *ᵥ h = Γ.smallestLapEig • h) ∧
      (∃ g : V → ℝ, g ≠ 0 ∧ Γ.normLapMatrix *ᵥ g = Γ.largestLapEig • g) := by
  have hS := Γ.isHermitian_symNormLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let mkEig (k : Fin (Fintype.card V)) : V → ℝ :=
    Γ.invSqrtDegMatrix *ᵥ ⇑(hS.eigenvectorBasis (e k.rev))
  have hmk : ∀ k : Fin (Fintype.card V),
      mkEig k ≠ 0 ∧ Γ.normLapMatrix *ᵥ mkEig k = Γ.lapEigenvaluesInc k • mkEig k := fun k ↦ by
    set g₀ : V → ℝ := ⇑(hS.eigenvectorBasis (e k.rev))
    have hg₀ : g₀ ≠ 0 := fun h0 ↦ hS.eigenvectorBasis.orthonormal.ne_zero (e k.rev)
      (WithLp.ofLp_injective 2 (by simpa [g₀] using h0))
    have hsqrt : Γ.sqrtDegMatrix *ᵥ mkEig k = g₀ := by
      dsimp [mkEig]
      rw [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
    have hne : mkEig k ≠ 0 := fun h0 ↦ hg₀ (by rw [← hsqrt, h0, Matrix.mulVec_zero])
    have hval : hS.eigenvalues (e k.rev) = Γ.lapEigenvaluesInc k := by
      rw [lapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
      simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
    have hg_eig : Γ.symNormLapMatrix *ᵥ g₀ = Γ.lapEigenvaluesInc k • g₀ := by
      simpa only [hval] using hS.mulVec_eigenvectorBasis (e k.rev)
    exact ⟨hne, (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg (mkEig k) (Γ.lapEigenvaluesInc k)).mp
      (hsqrt ▸ hg_eig)⟩
  obtain ⟨hh, hheig⟩ := hmk ⟨0, Fintype.card_pos⟩
  obtain ⟨hg, hgeig⟩ := hmk ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← smallestLapEig_def] at hheig
  rw [← largestLapEig_def] at hgeig
  exact ⟨⟨_, hh, hheig⟩, ⟨_, hg, hgeig⟩⟩

/-- Abiad–Mulas–Zhang spectral lower bound on the strong chromatic number of any nonempty finite
oriented hypergraph `Γ` with positive vertex degrees:
1. When `Γ.adjMatrix = 0`, `λ₁ = λ_N = 1` and `1 ≤ (Γ.strongChromNum.toNat : ℝ)` (matching the
   `0 / 0 = 1` convention).
2. When `Γ.adjMatrix ≠ 0`, `0 < min (λ_N - 1) (1 - λ₁)` and
   `(λ_N - λ₁) / min (λ_N - 1) (1 - λ₁) ≤ (Γ.strongChromNum.toNat : ℝ)`.
3. Unconditionally, `λ_N - λ₁ ≤ (Γ.strongChromNum.toNat : ℝ) * min (λ_N - 1) (1 - λ₁)` and
   `1 ≤ (Γ.strongChromNum.toNat : ℝ)`. -/
theorem thm_cor5_4_amz {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) :
    (Γ.adjMatrix = 0 →
        Γ.smallestLapEig = 1 ∧ Γ.largestLapEig = 1 ∧ (1 : ℝ) ≤ (Γ.strongChromNum.toNat : ℝ)) ∧
      (Γ.adjMatrix ≠ 0 →
        0 < min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ∧
        (Γ.largestLapEig - Γ.smallestLapEig) /
          min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ≤ (Γ.strongChromNum.toNat : ℝ)) ∧
      Γ.largestLapEig - Γ.smallestLapEig ≤
        (Γ.strongChromNum.toNat : ℝ) * min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ∧
      (1 : ℝ) ≤ (Γ.strongChromNum.toNat : ℝ) := by
  have hfin : Γ.strongChromNum ≠ ⊤ := Γ.strongChromNum_ne_top_of_finite
  have hpos_enat : 0 < Γ.strongChromNum := Γ.strongChromNum_pos_of_nonempty
  have hchi_pos : 1 ≤ Γ.strongChromNum.toNat := by
    by_contra h0
    have hz : Γ.strongChromNum.toNat = 0 := by omega
    have hcast := ENat.natCast_toNat hfin
    rw [hz, Nat.cast_zero] at hcast
    exact hpos_enat.ne' hcast.symm
  have hchi_one : (1 : ℝ) ≤ (Γ.strongChromNum.toNat : ℝ) := by exact_mod_cast hchi_pos
  have hA0 : Γ.adjMatrix = 0 →
      Γ.smallestLapEig = 1 ∧ Γ.largestLapEig = 1 ∧ (1 : ℝ) ≤ (Γ.strongChromNum.toNat : ℝ) := by
    intro h0
    have htfae := adjMatrix_eq_zero_tfae hdeg
    exact ⟨(htfae.out 1 4).mp h0, (htfae.out 1 5).mp h0, hchi_one⟩
  have hAne : Γ.adjMatrix ≠ 0 →
      0 < min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ∧
      (Γ.largestLapEig - Γ.smallestLapEig) /
        min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ≤ (Γ.strongChromNum.toNat : ℝ) := by
    intro hA
    obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
      hdeg hA
    have hmin_pos : 0 < min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) :=
      lt_min (by linarith) (by linarith)
    obtain ⟨c, hc, -⟩ := exists_isStrongColoring_fin_strongChromNum hfin
    obtain ⟨⟨h, hh, hheig⟩, ⟨g, hg, hgeig⟩⟩ := exists_eigenvectors_extremal hdeg
    have hb1 := strongColoring_activeColors_largestLapEig_bound hdeg hA hc hg hgeig
    have hb2 := strongColoring_activeColors_smallestLapEig_bound hdeg hA hc hh hheig
    have hle1 : (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤
        (Γ.strongChromNum.toNat : ℝ) := by
      simpa [Fintype.card_fin] using hb1.2.2.1.trans hb1.2.2.2
    have hle2 : (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) ≤
        (Γ.strongChromNum.toNat : ℝ) := by
      simpa [Fintype.card_fin] using hb2.2.2.1.trans hb2.2.2.2
    refine ⟨hmin_pos, ?_⟩
    rcases min_cases (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [hm] <;> assumption
  refine ⟨hA0, hAne, ?_, hchi_one⟩
  by_cases hA : Γ.adjMatrix = 0
  · obtain ⟨hs1, hl1, -⟩ := hA0 hA
    simp [hs1, hl1]
  · obtain ⟨hmin_pos, hdiv⟩ := hAne hA
    exact (div_le_iff₀ hmin_pos).mp hdiv

/-- Equivalent extremal-eigenvalue forms of the strong coloring bounds: when `Γ.adjMatrix ≠ 0` and
vertex degrees are positive, `2 ≤ Γ.strongChromNum.toNat`, `λ₁ ≤ (χ - λ_N) / (χ - 1)`, and
`(χ - λ₁) / (χ - 1) ≤ λ_N`. -/
theorem strongChromNum_eigenvalue_rewrites {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0) :
    2 ≤ Γ.strongChromNum.toNat ∧
      Γ.smallestLapEig ≤
        ((Γ.strongChromNum.toNat : ℝ) - Γ.largestLapEig) /
          ((Γ.strongChromNum.toNat : ℝ) - 1) ∧
      ((Γ.strongChromNum.toNat : ℝ) - Γ.smallestLapEig) /
          ((Γ.strongChromNum.toNat : ℝ) - 1) ≤ Γ.largestLapEig := by
  obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  obtain ⟨c, hc, -⟩ := exists_isStrongColoring_fin_strongChromNum Γ.strongChromNum_ne_top_of_finite
  obtain ⟨⟨h, hh, hheig⟩, ⟨g, hg, hgeig⟩⟩ := exists_eigenvectors_extremal hdeg
  have hb1 := strongColoring_activeColors_largestLapEig_bound hdeg hA hc hg hgeig
  have hb2 := strongColoring_activeColors_smallestLapEig_bound hdeg hA hc hh hheig
  have hchi2 : 2 ≤ Γ.strongChromNum.toNat := by
    have hcard : (#(Finset.univ.filter fun i ↦ ∃ v, c v = i ∧ g v ≠ 0) : ℕ) ≤
        Γ.strongChromNum.toNat := by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun i ↦ ∃ v, c v = i ∧ g v ≠ 0)
    exact hb1.1.trans hcard
  have hchi_gt : (0 : ℝ) < (Γ.strongChromNum.toNat : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Γ.strongChromNum.toNat : ℝ) := by exact_mod_cast hchi2
    linarith
  have hle1 : (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤
      (Γ.strongChromNum.toNat : ℝ) := by
    simpa [Fintype.card_fin] using hb1.2.2.1.trans hb1.2.2.2
  have hle2 : (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) ≤
      (Γ.strongChromNum.toNat : ℝ) := by
    simpa [Fintype.card_fin] using hb2.2.2.1.trans hb2.2.2.2
  have hm1 := (div_le_iff₀ (by linarith : 0 < 1 - Γ.smallestLapEig)).mp hle1
  have hm2 := (div_le_iff₀ (by linarith : 0 < Γ.largestLapEig - 1)).mp hle2
  refine ⟨hchi2, ?_, ?_⟩
  · rw [le_div_iff₀ hchi_gt]
    nlinarith
  · rw [div_le_iff₀ hchi_gt]
    nlinarith

end StrongColoringBounds

section SharpnessPropositions

private lemma lapMultiplicity_bounds_of_colorPairRestrict {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {χ : ℕ} (hχ2 : 2 ≤ χ)
    {c : V → Fin χ} {μSrc μDst : ℝ}
    (hexSrc : ∃ g : V → ℝ, g ≠ 0 ∧ Γ.normLapMatrix *ᵥ g = μSrc • g)
    (hsupp : ∀ g : V → ℝ, g ≠ 0 → Γ.normLapMatrix *ᵥ g = μSrc • g →
      ∀ i : Fin χ, ∃ v : V, c v = i ∧ g v ≠ 0)
    (heigDst : ∀ g : V → ℝ, g ≠ 0 → Γ.normLapMatrix *ᵥ g = μSrc • g →
      ∀ ⦃i j : Fin χ⦄, i ≠ j →
        Γ.normLapMatrix *ᵥ colorPairRestrict c g i j = μDst • colorPairRestrict c g i j) :
    χ - 1 ≤ Γ.lapMultiplicity μDst ∧
      (1 < Γ.lapMultiplicity μSrc → χ ≤ Γ.lapMultiplicity μDst) := by
  classical
  let i₀ : Fin χ := ⟨0, by omega⟩
  let i₁ : Fin χ := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  obtain ⟨g, hg_ne, hg_eig⟩ := hexSrc
  have hli_base : LinearIndependent ℝ
      (fun j : {j : Fin χ // j ≠ i₀} ↦ colorPairRestrict c g i₀ j.1) :=
    linearIndependent_colorPairRestrict c g i₀ fun j ↦ hsupp g hg_ne hg_eig j.1
  have hcard_sub : Fintype.card {j : Fin χ // j ≠ i₀} = χ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqvBase : Fin (χ - 1) ≃ {j : Fin χ // j ≠ i₀} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sub]))
  have hbase_le : χ - 1 ≤ Γ.lapMultiplicity μDst := by
    refine finrank_le_lapMultiplicity_of_linearIndependent hdeg
      (f := fun k : Fin (χ - 1) ↦ colorPairRestrict c g i₀ (eqvBase k).1)
      (hli_base.comp eqvBase eqvBase.injective) fun k ↦ ?_
    exact heigDst g hg_ne hg_eig (eqvBase k).2.symm
  refine ⟨hbase_le, fun hmult_gt ↦ ?_⟩
  let ESrc := LinearMap.ker (Γ.normLapMatrix.mulVecLin - μSrc • LinearMap.id)
  have hmem_iff : ∀ φ : V → ℝ, φ ∈ ESrc ↔ Γ.normLapMatrix *ᵥ φ = μSrc • φ := fun φ ↦ by
    simp [ESrc, LinearMap.mem_ker, sub_eq_zero]
  have hfin_gt : 1 < Module.finrank ℝ ESrc := by
    rwa [← lapMultiplicity_eq_finrank_ker_normLapMatrix hdeg μSrc]
  have hnot_le : ¬ (ESrc ≤ Submodule.span ℝ ({g} : Set (V → ℝ))) := by
    intro hle
    have h1 : Module.finrank ℝ ESrc ≤
        Module.finrank ℝ (Submodule.span ℝ ({g} : Set (V → ℝ))) := Submodule.finrank_mono hle
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({g} : Set (V → ℝ))) ≤ 1 := by
      simpa using finrank_span_le_card ({g} : Set (V → ℝ))
    omega
  obtain ⟨g', hg'_mem, hg'_not_span⟩ :
      ∃ g' ∈ ESrc, g' ∉ Submodule.span ℝ ({g} : Set (V → ℝ)) := by
    by_contra hall
    push Not at hall
    exact hnot_le hall
  have hg'_eig : Γ.normLapMatrix *ᵥ g' = μSrc • g' := (hmem_iff g').mp hg'_mem
  have hg'_ne : g' ≠ 0 := fun h0 ↦ hg'_not_span (h0 ▸ Submodule.zero_mem _)
  let fam : Option {j : Fin χ // j ≠ i₀} → V → ℝ
    | none => colorPairRestrict c g' i₀ i₁
    | some j => colorPairRestrict c g i₀ j.1
  have hli_ext : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum
    rw [Fintype.sum_option] at hsum
    have hanone : a none = 0 := by
      by_contra hane
      set R : ℝ := -(a none)⁻¹ * ∑ j : {j : Fin χ // j ≠ i₀}, a (some j)
      have hval_i₀ : ∀ v : V, c v = i₀ → g' v = R * g v := fun v hcv ↦ by
        have heval := congrFun hsum v
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at heval
        have h0 : fam none v = g' v := colorPairRestrict_of_eq_left i₁ hcv
        have hrest : (∑ j : {j : Fin χ // j ≠ i₀}, a (some j) * fam (some j) v) =
            (∑ j : {j : Fin χ // j ≠ i₀}, a (some j)) * g v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change a (some j) * colorPairRestrict c g i₀ j.1 v = a (some j) * g v
          rw [colorPairRestrict_of_eq_left j.1 hcv]
        rw [h0, hrest] at heval
        have hmul : a none * g' v = -((∑ j : {j : Fin χ // j ≠ i₀}, a (some j)) * g v) := by
          linarith
        calc g' v = (a none)⁻¹ * (a none * g' v) := by field_simp [hane]
          _ = (a none)⁻¹ * -((∑ j : {j : Fin χ // j ≠ i₀}, a (some j)) * g v) := by rw [hmul]
          _ = R * g v := by dsimp [R]; ring
      let z : V → ℝ := g' - R • g
      have hz_mem : z ∈ ESrc :=
        ESrc.sub_mem hg'_mem (ESrc.smul_mem R ((hmem_iff g).mpr hg_eig))
      have hz_ne : z ≠ 0 := fun hz0 ↦ hg'_not_span
        (Submodule.mem_span_singleton.mpr ⟨R, (sub_eq_zero.mp hz0).symm⟩)
      obtain ⟨v₀, hcv₀, hzv₀⟩ := hsupp z hz_ne ((hmem_iff z).mp hz_mem) i₀
      exact hzv₀ (by simp [z, hval_i₀ v₀ hcv₀])
    rw [hanone, zero_smul, zero_add] at hsum
    have hrest_zero := Fintype.linearIndependent_iff.mp hli_base (fun j ↦ a (some j)) hsum
    rintro (_ | j)
    · exact hanone
    · exact hrest_zero j
  have hcard_opt : Fintype.card (Option {j : Fin χ // j ≠ i₀}) = χ := by
    rw [Fintype.card_option, hcard_sub]
    omega
  let eqvOpt : Fin χ ≃ Option {j : Fin χ // j ≠ i₀} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_opt])
  refine finrank_le_lapMultiplicity_of_linearIndependent hdeg (f := fam ∘ eqvOpt)
    (hli_ext.comp eqvOpt eqvOpt.injective) fun k ↦ ?_
  cases h : eqvOpt k with
  | none =>
    simp only [Function.comp_apply, h, fam]
    exact heigDst g' hg'_ne hg'_eig hi₀₁
  | some j =>
    simp only [Function.comp_apply, h, fam]
    exact heigDst g hg_ne hg_eig j.2.symm

/-- Sharpness characterization for `(λ_N - λ₁) / (1 - λ₁)`: if `Γ.adjMatrix ≠ 0`, vertex degrees
are positive, and `(Γ.strongChromNum.toNat : ℝ) = (λ_N - λ₁) / (1 - λ₁)`, then
`λ₁ = (χ - λ_N) / (χ - 1)`, and for every nonzero `λ_N`-eigenfunction `g` and every strong
`χ`-coloring `c : V → Fin χ`:
1. Every color class meets `Function.support g` (`∀ i, ∃ v, c v = i ∧ g v ≠ 0`);
2. For all `i ≠ j`, `crossAdjSum Γ c g i j < 0`;
3. For all `i ≠ j`, `colorPairRestrict c g i j` is nonzero, satisfies
   `Γ.rayleighQuotient (colorPairRestrict c g i j) = λ₁`, and is a `λ₁`-eigenfunction;
4. `χ - 1 ≤ Γ.lapMultiplicity λ₁`, and `χ ≤ Γ.lapMultiplicity λ₁` whenever
   `1 < Γ.lapMultiplicity λ_N`. -/
theorem prop_one_sub_smallestLapEig_sharp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0)
    (hsharp : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig)) :
    let χ := Γ.strongChromNum.toNat
    2 ≤ χ ∧
      Γ.smallestLapEig = ((χ : ℝ) - Γ.largestLapEig) / ((χ : ℝ) - 1) ∧
      (∀ (g : V → ℝ), g ≠ 0 → Γ.normLapMatrix *ᵥ g = Γ.largestLapEig • g →
        ∀ (c : V → Fin χ), Γ.IsStrongColoring c →
          (∀ i : Fin χ, ∃ v : V, c v = i ∧ g v ≠ 0) ∧
          (∀ ⦃i j : Fin χ⦄, i ≠ j → crossAdjSum Γ c g i j < 0) ∧
          (∀ ⦃i j : Fin χ⦄, i ≠ j →
            colorPairRestrict c g i j ≠ 0 ∧
            Γ.rayleighQuotient (colorPairRestrict c g i j) = Γ.smallestLapEig ∧
            Γ.normLapMatrix *ᵥ colorPairRestrict c g i j =
              Γ.smallestLapEig • colorPairRestrict c g i j)) ∧
      χ - 1 ≤ Γ.lapMultiplicity Γ.smallestLapEig ∧
      (1 < Γ.lapMultiplicity Γ.largestLapEig → χ ≤ Γ.lapMultiplicity Γ.smallestLapEig) := by
  intro χ
  obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  have hχ2 : 2 ≤ χ := (strongChromNum_eigenvalue_rewrites hdeg hA).1
  have hχ_sub_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ2
    linarith
  have hrel_eig : (χ : ℝ) * (1 - Γ.smallestLapEig) = Γ.largestLapEig - Γ.smallestLapEig := by
    have h1 : 1 - Γ.smallestLapEig ≠ 0 := by linarith
    exact (eq_div_iff h1).mp hsharp
  have hlam1_eq : Γ.smallestLapEig = ((χ : ℝ) - Γ.largestLapEig) / ((χ : ℝ) - 1) := by
    rw [eq_div_iff hχ_sub_pos.ne']
    linarith
  have hmain : ∀ (g : V → ℝ), g ≠ 0 → Γ.normLapMatrix *ᵥ g = Γ.largestLapEig • g →
      ∀ (c : V → Fin χ), Γ.IsStrongColoring c →
        (∀ i : Fin χ, ∃ v : V, c v = i ∧ g v ≠ 0) ∧
        (∀ ⦃i j : Fin χ⦄, i ≠ j → crossAdjSum Γ c g i j < 0) ∧
        (∀ ⦃i j : Fin χ⦄, i ≠ j →
          colorPairRestrict c g i j ≠ 0 ∧
          Γ.rayleighQuotient (colorPairRestrict c g i j) = Γ.smallestLapEig ∧
          Γ.normLapMatrix *ᵥ colorPairRestrict c g i j =
            Γ.smallestLapEig • colorPairRestrict c g i j) := by
    intro g hg heig c hc
    let I := Finset.univ.filter fun i : Fin χ ↦ ∃ v : V, c v = i ∧ g v ≠ 0
    have hb := strongColoring_activeColors_largestLapEig_bound hdeg hA hc hg heig
    have hcard_eq : #I = χ := by
      have hge : (χ : ℝ) ≤ (#I : ℝ) := hsharp.trans_le hb.2.2.1
      have hle : #I ≤ χ := by simpa [Fintype.card_fin] using Finset.card_le_univ I
      have hge_nat : χ ≤ #I := by exact_mod_cast hge
      omega
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard_eq)
    have hsupp_all : ∀ i : Fin χ, ∃ v : V, c v = i ∧ g v ≠ 0 := fun i ↦ by
      have hi : i ∈ I := hI_univ ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hsupp_mem : ∀ v : V, g v ≠ 0 → c v ∈ (Finset.univ : Finset (Fin χ)) :=
      fun _ _ ↦ Finset.mem_univ _
    have hrq_g : Γ.rayleighQuotient g = Γ.largestLapEig :=
      rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hg heig
    have hid := two_mul_rayleighQuotient_sub_one_mul_degInner hdeg hc hg hsupp_mem
      (fun i _ ↦ hsupp_all i)
    have hsum_tot := sum_offDiag_degInner_colorPairRestrict Γ c hsupp_mem
    simp only [Finset.card_univ, Fintype.card_fin] at hsum_tot
    have hzero_sum : ∑ p ∈ (Finset.univ : Finset (Fin χ)).offDiag,
        (Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2) - Γ.smallestLapEig) *
          Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2) = 0 := by
      have h1 : ∑ p ∈ (Finset.univ : Finset (Fin χ)).offDiag,
          ((1 - Γ.smallestLapEig) *
              Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2) -
            (1 - Γ.rayleighQuotient (colorPairRestrict c g p.1 p.2)) *
              Γ.degInner (colorPairRestrict c g p.1 p.2) (colorPairRestrict c g p.1 p.2)) = 0 := by
        have hfac : (1 - Γ.smallestLapEig) * ((χ : ℝ) - 1) = Γ.largestLapEig - 1 := by
          linarith [hrel_eig]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_tot, ← hid, hrq_g,
          show (1 - Γ.smallestLapEig) * (2 * ((χ : ℝ) - 1) * Γ.degInner g g) =
            2 * ((1 - Γ.smallestLapEig) * ((χ : ℝ) - 1)) * Γ.degInner g g by ring,
          hfac, sub_self]
      refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans h1
      ring
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ by
      have hp_ne : colorPairRestrict c g p.1 p.2 ≠ 0 :=
        colorPairRestrict_ne_zero_of_exists_left p.2 (hsupp_all p.1)
      exact mul_nonneg (sub_nonneg.mpr (smallestLapEig_le_rayleighQuotient hdeg hp_ne))
        (Γ.degInner_self_nonneg _)).mp hzero_sum
    have hpair : ∀ ⦃i j : Fin χ⦄, i ≠ j →
        colorPairRestrict c g i j ≠ 0 ∧
        Γ.rayleighQuotient (colorPairRestrict c g i j) = Γ.smallestLapEig ∧
        crossAdjSum Γ c g i j < 0 ∧
        Γ.normLapMatrix *ᵥ colorPairRestrict c g i j =
          Γ.smallestLapEig • colorPairRestrict c g i j := by
      intro i j hij
      have hne : colorPairRestrict c g i j ≠ 0 :=
        colorPairRestrict_ne_zero_of_exists_left j (hsupp_all i)
      have hdeg_pos : 0 < Γ.degInner (colorPairRestrict c g i j) (colorPairRestrict c g i j) :=
        (degInner_self_pos_iff hdeg _).mpr hne
      have hp_off : (i, j) ∈ (Finset.univ : Finset (Fin χ)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      have hmul0 := hterm_zero (i, j) hp_off
      have hrq_eq : Γ.rayleighQuotient (colorPairRestrict c g i j) = Γ.smallestLapEig :=
        sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hdeg_pos.ne')
      have hS_rel := (rayleighQuotient_colorPairRestrict hdeg hc g hij (hsupp_all i)).2
      have hS_neg : crossAdjSum Γ c g i j < 0 := by
        have hpos : 0 < -2 * crossAdjSum Γ c g i j := by
          rw [hS_rel, hrq_eq]
          exact mul_pos (by linarith) hdeg_pos
        linarith
      exact ⟨hne, hrq_eq, hS_neg,
        normLapMatrix_mulVec_eq_smallestLapEig_of_rayleighQuotient hdeg hne hrq_eq⟩
    exact ⟨hsupp_all, fun _ _ hij ↦ (hpair hij).2.2.1,
      fun _ _ hij ↦ ⟨(hpair hij).1, (hpair hij).2.1, (hpair hij).2.2.2⟩⟩
  obtain ⟨c₀, hc₀, -⟩ :=
    exists_isStrongColoring_fin_strongChromNum Γ.strongChromNum_ne_top_of_finite
  have hmult := lapMultiplicity_bounds_of_colorPairRestrict hdeg hχ2 (c := c₀)
    (exists_eigenvectors_extremal hdeg).2
    (fun g hg heig ↦ (hmain g hg heig c₀ hc₀).1)
    (fun g hg heig _ _ hij ↦ ((hmain g hg heig c₀ hc₀).2.2 hij).2.2)
  exact ⟨hχ2, hlam1_eq, hmain, hmult.1, hmult.2⟩

/-- Sharpness characterization for `(λ_N - λ₁) / (λ_N - 1)`: if `Γ.adjMatrix ≠ 0`, vertex degrees
are positive, and `(Γ.strongChromNum.toNat : ℝ) = (λ_N - λ₁) / (λ_N - 1)`, then
`λ_N = (χ - λ₁) / (χ - 1)`, and for every nonzero `λ₁`-eigenfunction `h` and every strong
`χ`-coloring `c : V → Fin χ`:
1. Every color class meets `Function.support h` (`∀ i, ∃ v, c v = i ∧ h v ≠ 0`);
2. For all `i ≠ j`, `0 < crossAdjSum Γ c h i j` (hence `0 ≤ crossAdjSum Γ c h i j`);
3. For all `i ≠ j`, `colorPairRestrict c h i j` is nonzero, satisfies
   `Γ.rayleighQuotient (colorPairRestrict c h i j) = λ_N`, and is a `λ_N`-eigenfunction;
4. `χ - 1 ≤ Γ.lapMultiplicity λ_N`, and `χ ≤ Γ.lapMultiplicity λ_N` whenever
   `1 < Γ.lapMultiplicity λ₁`. -/
theorem prop_largestLapEig_sub_one_sharp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0)
    (hsharp : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1)) :
    let χ := Γ.strongChromNum.toNat
    2 ≤ χ ∧
      Γ.largestLapEig = ((χ : ℝ) - Γ.smallestLapEig) / ((χ : ℝ) - 1) ∧
      (∀ (h : V → ℝ), h ≠ 0 → Γ.normLapMatrix *ᵥ h = Γ.smallestLapEig • h →
        ∀ (c : V → Fin χ), Γ.IsStrongColoring c →
          (∀ i : Fin χ, ∃ v : V, c v = i ∧ h v ≠ 0) ∧
          (∀ ⦃i j : Fin χ⦄, i ≠ j → 0 < crossAdjSum Γ c h i j) ∧
          (∀ ⦃i j : Fin χ⦄, i ≠ j →
            colorPairRestrict c h i j ≠ 0 ∧
            Γ.rayleighQuotient (colorPairRestrict c h i j) = Γ.largestLapEig ∧
            Γ.normLapMatrix *ᵥ colorPairRestrict c h i j =
              Γ.largestLapEig • colorPairRestrict c h i j)) ∧
      χ - 1 ≤ Γ.lapMultiplicity Γ.largestLapEig ∧
      (1 < Γ.lapMultiplicity Γ.smallestLapEig → χ ≤ Γ.lapMultiplicity Γ.largestLapEig) := by
  intro χ
  obtain ⟨hlam1, hlamN⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  have hχ2 : 2 ≤ χ := (strongChromNum_eigenvalue_rewrites hdeg hA).1
  have hχ_sub_pos : (0 : ℝ) < (χ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ2
    linarith
  have hrel_eig : (χ : ℝ) * (Γ.largestLapEig - 1) = Γ.largestLapEig - Γ.smallestLapEig := by
    have h1 : Γ.largestLapEig - 1 ≠ 0 := by linarith
    exact (eq_div_iff h1).mp hsharp
  have hlamN_eq : Γ.largestLapEig = ((χ : ℝ) - Γ.smallestLapEig) / ((χ : ℝ) - 1) := by
    rw [eq_div_iff hχ_sub_pos.ne']
    linarith
  have hmain : ∀ (h : V → ℝ), h ≠ 0 → Γ.normLapMatrix *ᵥ h = Γ.smallestLapEig • h →
      ∀ (c : V → Fin χ), Γ.IsStrongColoring c →
        (∀ i : Fin χ, ∃ v : V, c v = i ∧ h v ≠ 0) ∧
        (∀ ⦃i j : Fin χ⦄, i ≠ j → 0 < crossAdjSum Γ c h i j) ∧
        (∀ ⦃i j : Fin χ⦄, i ≠ j →
          colorPairRestrict c h i j ≠ 0 ∧
          Γ.rayleighQuotient (colorPairRestrict c h i j) = Γ.largestLapEig ∧
          Γ.normLapMatrix *ᵥ colorPairRestrict c h i j =
            Γ.largestLapEig • colorPairRestrict c h i j) := by
    intro h hh heig c hc
    let J := Finset.univ.filter fun i : Fin χ ↦ ∃ v : V, c v = i ∧ h v ≠ 0
    have hb := strongColoring_activeColors_smallestLapEig_bound hdeg hA hc hh heig
    have hcard_eq : #J = χ := by
      have hge : (χ : ℝ) ≤ (#J : ℝ) := hsharp.trans_le hb.2.2.1
      have hle : #J ≤ χ := by simpa [Fintype.card_fin] using Finset.card_le_univ J
      have hge_nat : χ ≤ #J := by exact_mod_cast hge
      omega
    have hJ_univ : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hcard_eq)
    have hsupp_all : ∀ i : Fin χ, ∃ v : V, c v = i ∧ h v ≠ 0 := fun i ↦ by
      have hi : i ∈ J := hJ_univ ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hsupp_mem : ∀ v : V, h v ≠ 0 → c v ∈ (Finset.univ : Finset (Fin χ)) :=
      fun _ _ ↦ Finset.mem_univ _
    have hrq_h : Γ.rayleighQuotient h = Γ.smallestLapEig :=
      rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hh heig
    have hid := two_mul_rayleighQuotient_sub_one_mul_degInner hdeg hc hh hsupp_mem
      (fun i _ ↦ hsupp_all i)
    have hsum_tot := sum_offDiag_degInner_colorPairRestrict Γ c hsupp_mem
    simp only [Finset.card_univ, Fintype.card_fin] at hsum_tot
    have hzero_sum : ∑ p ∈ (Finset.univ : Finset (Fin χ)).offDiag,
        (Γ.largestLapEig - Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2)) *
          Γ.degInner (colorPairRestrict c h p.1 p.2) (colorPairRestrict c h p.1 p.2) = 0 := by
      have h1 : ∑ p ∈ (Finset.univ : Finset (Fin χ)).offDiag,
          ((Γ.largestLapEig - 1) *
              Γ.degInner (colorPairRestrict c h p.1 p.2) (colorPairRestrict c h p.1 p.2) +
            (1 - Γ.rayleighQuotient (colorPairRestrict c h p.1 p.2)) *
              Γ.degInner (colorPairRestrict c h p.1 p.2) (colorPairRestrict c h p.1 p.2)) = 0 := by
        have hfac : (Γ.largestLapEig - 1) * ((χ : ℝ) - 1) = 1 - Γ.smallestLapEig := by
          linarith [hrel_eig]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_tot, ← hid, hrq_h,
          show (Γ.largestLapEig - 1) * (2 * ((χ : ℝ) - 1) * Γ.degInner h h) =
            2 * ((Γ.largestLapEig - 1) * ((χ : ℝ) - 1)) * Γ.degInner h h by ring,
          hfac]
        ring
      refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans h1
      ring
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ by
      have hp_ne : colorPairRestrict c h p.1 p.2 ≠ 0 :=
        colorPairRestrict_ne_zero_of_exists_left p.2 (hsupp_all p.1)
      exact mul_nonneg (sub_nonneg.mpr (rayleighQuotient_le_largestLapEig hdeg hp_ne))
        (Γ.degInner_self_nonneg _)).mp hzero_sum
    have hpair : ∀ ⦃i j : Fin χ⦄, i ≠ j →
        colorPairRestrict c h i j ≠ 0 ∧
        Γ.rayleighQuotient (colorPairRestrict c h i j) = Γ.largestLapEig ∧
        0 < crossAdjSum Γ c h i j ∧
        Γ.normLapMatrix *ᵥ colorPairRestrict c h i j =
          Γ.largestLapEig • colorPairRestrict c h i j := by
      intro i j hij
      have hne : colorPairRestrict c h i j ≠ 0 :=
        colorPairRestrict_ne_zero_of_exists_left j (hsupp_all i)
      have hdeg_pos : 0 < Γ.degInner (colorPairRestrict c h i j) (colorPairRestrict c h i j) :=
        (degInner_self_pos_iff hdeg _).mpr hne
      have hp_off : (i, j) ∈ (Finset.univ : Finset (Fin χ)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
      have hmul0 := hterm_zero (i, j) hp_off
      have hrq_eq : Γ.rayleighQuotient (colorPairRestrict c h i j) = Γ.largestLapEig :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hdeg_pos.ne')).symm
      have hS_rel := (rayleighQuotient_colorPairRestrict hdeg hc h hij (hsupp_all i)).2
      have hS_pos : 0 < crossAdjSum Γ c h i j := by
        have hpos : 0 < 2 * crossAdjSum Γ c h i j := by
          have : 2 * crossAdjSum Γ c h i j =
              (Γ.rayleighQuotient (colorPairRestrict c h i j) - 1) *
                Γ.degInner (colorPairRestrict c h i j) (colorPairRestrict c h i j) := by
            linarith
          rw [this, hrq_eq]
          exact mul_pos (by linarith) hdeg_pos
        linarith
      exact ⟨hne, hrq_eq, hS_pos,
        normLapMatrix_mulVec_eq_largestLapEig_of_rayleighQuotient hdeg hne hrq_eq⟩
    exact ⟨hsupp_all, fun _ _ hij ↦ (hpair hij).2.2.1,
      fun _ _ hij ↦ ⟨(hpair hij).1, (hpair hij).2.1, (hpair hij).2.2.2⟩⟩
  obtain ⟨c₀, hc₀, -⟩ :=
    exists_isStrongColoring_fin_strongChromNum Γ.strongChromNum_ne_top_of_finite
  have hmult := lapMultiplicity_bounds_of_colorPairRestrict hdeg hχ2 (c := c₀)
    (exists_eigenvectors_extremal hdeg).1
    (fun h hh heig ↦ (hmain h hh heig c₀ hc₀).1)
    (fun h hh heig _ _ hij ↦ ((hmain h hh heig c₀ hc₀).2.2 hij).2.2)
  exact ⟨hχ2, hlamN_eq, hmain, hmult.1, hmult.2⟩

end SharpnessPropositions

section NonVacuityWitnesses

/-- Joint non-vacuity witness for `prop_one_sub_smallestLapEig_sharp` including the strict
multiplicity branch `1 < Γ.lapMultiplicity Γ.largestLapEig`: `hyperflower 3 2 0` (two disjoint
edges of size `3`) has positive degrees, `adjMatrix ≠ 0`, `λ₁ = 0`, `λ_N = 3`, `χ = 3`,
`1 < m(3) = 2`, and `3 ≤ m(0) = 4`. -/
theorem prop_one_sub_smallestLapEig_sharp_witness_disconnected :
    let Γ := hyperflower 3 2 0
    (∀ v, 0 < Γ.degree v) ∧ Γ.adjMatrix ≠ 0 ∧
      (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ∧
      1 < Γ.lapMultiplicity Γ.largestLapEig ∧
      Γ.strongChromNum.toNat ≤ Γ.lapMultiplicity Γ.smallestLapEig := by
  intro Γ
  have hdeg : ∀ v : Fin 0 ⊕ (Fin 2 × Fin (3 - 0)), 0 < Γ.degree v := by
    rintro (i | ⟨j, m⟩)
    · exact i.elim0
    · rw [degree_hyperflower_inr]
      exact Nat.one_pos
  have hu : Γ.IsUnoriented := (hyperflower_isAllInput 3 2 0).isUnoriented
  have hunif : Γ.IsUniform 3 := hyperflower_isUniform 2 (Nat.zero_le 3)
  have hlamN : Γ.largestLapEig = 3 := by
    simpa using IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hunif
  have hA : Γ.adjMatrix ≠ 0 := fun h0 ↦ by
    have hl1 := ((adjMatrix_eq_zero_tfae hdeg).out 1 5).mp h0
    linarith
  have hchi : Γ.strongChromNum = 3 := hyperflower_strongChromNum (Nat.zero_le 3) (by decide)
  have hchi_nat : Γ.strongChromNum.toNat = 3 := by rw [hchi]; rfl
  have hcardV : Fintype.card (Fin 0 ⊕ (Fin 2 × Fin (3 - 0))) = 6 := by decide
  have hcardE : Fintype.card Γ.Edge = 2 := by
    rw [card_edge, card_edgeFinset_hyperflower 2 (by decide : 0 < 3)]
  have hm0_ge : 4 ≤ Γ.lapMultiplicity 0 := by
    have hid := Γ.lapMultiplicity_zero_add_card_edge
    rw [hcardE, hcardV] at hid
    omega
  have hlam1 : Γ.smallestLapEig = 0 := by
    classical
    refine le_antisymm ?_ Γ.smallestLapEig_nonneg
    rw [lapMultiplicity_def] at hm0_ge
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) hm0_ge)
    have hi_eq : Γ.lapEigenvaluesInc i = 0 := (Finset.mem_filter.mp hi).2
    exact hi_eq ▸ Γ.smallestLapEig_le_lapEigenvaluesInc i
  have hsharp : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) := by
    rw [hchi_nat, hlamN, hlam1]
    norm_num
  have hm3 : 1 < Γ.lapMultiplicity Γ.largestLapEig := by
    let f : Fin 2 → Fin 0 ⊕ (Fin 2 × Fin 3) → ℝ := fun k ↦ fun
      | Sum.inl i => i.elim0
      | Sum.inr (j, _) => if j = k then 1 else 0
    have hf_li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro a hsum k
      have heval := congrFun hsum (Sum.inr (k, 0))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at heval
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm]) (by simp)] at heval
      simpa using heval
    have hf_eig : ∀ k : Fin 2, Γ.normLapMatrix *ᵥ f k = ((3 : ℕ) : ℝ) • f k := fun k ↦ by
      rw [IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff hdeg hu hunif]
      intro u v huv
      obtain ⟨-, -, hrel⟩ := (vertReachable_def Γ u v).mp huv
      clear huv
      induction hrel with
      | refl => rfl
      | @tail x y _ hadj ih =>
        obtain ⟨e, ⟨j, rfl⟩, hx, hy⟩ := hadj
        rcases x with i | ⟨jx, mx⟩
        · exact i.elim0
        · rcases y with i | ⟨jy, my⟩
          · exact i.elim0
          · have hjx := (mem_hyperflowerEdgeFinset_inr 3 2 0 j jx mx).mp (Finset.mem_coe.mp hx)
            have hjy := (mem_hyperflowerEdgeFinset_inr 3 2 0 j jy my).mp (Finset.mem_coe.mp hy)
            exact ih.trans (by simp [f, hjx, hjy])
    have hm_ge : 2 ≤ Γ.lapMultiplicity ((3 : ℕ) : ℝ) :=
      finrank_le_lapMultiplicity_of_linearIndependent hdeg hf_li hf_eig
    rw [hlamN, show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num]
    omega
  have hprop := prop_one_sub_smallestLapEig_sharp hdeg hA hsharp
  exact ⟨hdeg, hA, hsharp, hm3, hprop.2.2.2.2 hm3⟩

/-- Joint non-vacuity witness for `prop_largestLapEig_sub_one_sharp`: the oriented triangle
`(⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph` satisfies `∀ v, 0 < Γ.degree v`, `Γ.adjMatrix ≠ 0`,
`λ₁ = 0`, `λ_N = 3 / 2`, `χ = 3 = (λ_N - λ₁) / (λ_N - 1)`, and `2 ≤ m(3 / 2)`. -/
theorem prop_largestLapEig_sub_one_sharp_witness_completeGraph3 :
    let Γ := (⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph
    (∀ v, 0 < Γ.degree v) ∧ Γ.adjMatrix ≠ 0 ∧
      Γ.smallestLapEig = 0 ∧ Γ.largestLapEig = 3 / 2 ∧
      (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) ∧
      Γ.strongChromNum.toNat - 1 ≤ Γ.lapMultiplicity Γ.largestLapEig := by
  intro Γ
  have hdeg_eq : ∀ v : Fin 3, Γ.degree v = 2 := fun v ↦ by
    dsimp only [Γ]
    rw [(⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph_degree_eq v]
    fin_cases v <;> decide
  have hdeg : ∀ v : Fin 3, 0 < Γ.degree v := fun v ↦ by rw [hdeg_eq v]; decide
  have hadj_eq : ∀ v w : Fin 3, Γ.adjMatrix v w = if v ≠ w then 1 else 0 := fun v w ↦ by
    dsimp only [Γ]
    rw [(⊤ : SimpleGraph (Fin 3)).toOrientedHypergraph_adjMatrix_apply v w]
    fin_cases v <;> fin_cases w <;> simp
  have hA : Γ.adjMatrix ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    rw [hadj_eq 0 1] at h01
    norm_num at h01
  have h1_ne : (1 : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hL_one : Γ.normLapMatrix *ᵥ (1 : Fin 3 → ℝ) = (0 : ℝ) • (1 : Fin 3 → ℝ) := by
    ext v
    rw [normLapMatrix_mulVec_apply _ (hdeg v), hdeg_eq v]
    simp_rw [hadj_eq]
    fin_cases v <;> norm_num [Fin.sum_univ_three]
  have hlam1 : Γ.smallestLapEig = 0 := by
    refine le_antisymm ?_ Γ.smallestLapEig_nonneg
    have hrq0 := rayleighQuotient_eq_of_normLapMatrix_mulVec (μ := 0) hdeg h1_ne hL_one
    exact hrq0 ▸ smallestLapEig_le_rayleighQuotient hdeg h1_ne
  let u : Fin 3 → ℝ := ![1, -1, 0]
  have hu_ne : u ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hu_eig : Γ.normLapMatrix *ᵥ u = ((3 / 2 : ℝ)) • u := by
    ext v
    rw [normLapMatrix_mulVec_apply _ (hdeg v), hdeg_eq v]
    simp_rw [hadj_eq]
    fin_cases v <;> norm_num [u, Fin.sum_univ_three]
  have hlamN : Γ.largestLapEig = 3 / 2 := by
    have hge : (3 / 2 : ℝ) ≤ Γ.largestLapEig := by
      have hrq := rayleighQuotient_eq_of_normLapMatrix_mulVec (μ := 3 / 2) hdeg hu_ne hu_eig
      exact hrq ▸ rayleighQuotient_le_largestLapEig hdeg hu_ne
    obtain ⟨g, hg_ne, hg_eig⟩ := (exists_eigenvectors_extremal hdeg).2
    have hg_pos : 0 < Γ.degInner g g := (degInner_self_pos_iff hdeg g).mpr hg_ne
    have hrq_g := rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hg_ne hg_eig
    have hle : Γ.rayleighQuotient g ≤ 3 / 2 := by
      rw [rayleighQuotient_eq_one_sub_adj_div hg_pos]
      have hden : Γ.degInner g g = 2 * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) := by
        rw [degInner_def, Fin.sum_univ_three, hdeg_eq 0, hdeg_eq 1, hdeg_eq 2]
        norm_num
        ring
      have hnum : (∑ v : Fin 3, ∑ w : Fin 3, Γ.adjMatrix v w * g v * g w) =
          2 * (g 0 * g 1 + g 0 * g 2 + g 1 * g 2) := by
        simp_rw [hadj_eq]
        simp only [Fin.sum_univ_three]
        norm_num
        ring
      have hdiv_ge : -(1 / 2 : ℝ) * Γ.degInner g g ≤
          ∑ v : Fin 3, ∑ w : Fin 3, Γ.adjMatrix v w * g v * g w := by
        rw [hden, hnum]
        nlinarith [sq_nonneg (g 0 + g 1 + g 2)]
      have hdiv_le : -((∑ v : Fin 3, ∑ w : Fin 3, Γ.adjMatrix v w * g v * g w) /
          Γ.degInner g g) ≤ 1 / 2 := by
        rw [← neg_div, div_le_iff₀ hg_pos]
        linarith
      linarith
    exact le_antisymm (hrq_g ▸ hle) hge
  have hchi_le : Γ.strongChromNum ≤ 3 := by
    simpa [Fintype.card_fin] using Γ.strongChromNum_le_card
  have hchi_ge : 3 ≤ Γ.strongChromNum.toNat := by
    by_contra hlt
    have h2 : Γ.strongChromNum ≤ (2 : ℕ) := by
      rw [← ENat.natCast_toNat Γ.strongChromNum_ne_top_of_finite, Nat.cast_le]
      omega
    obtain ⟨col, hcol⟩ := (Γ.strongChromNum_le_iff_strongColorable 2).mp h2
    have hne01 : col 0 ≠ col 1 := hcol {0, 1}
      ((⊤ : SimpleGraph (Fin 3)).pair_mem_toOrientedHypergraph_edges_iff.mpr (by decide))
      (by simp) (by simp) (by decide)
    have hne02 : col 0 ≠ col 2 := hcol {0, 2}
      ((⊤ : SimpleGraph (Fin 3)).pair_mem_toOrientedHypergraph_edges_iff.mpr (by decide))
      (by simp) (by simp) (by decide)
    have hne12 : col 1 ≠ col 2 := hcol {1, 2}
      ((⊤ : SimpleGraph (Fin 3)).pair_mem_toOrientedHypergraph_edges_iff.mpr (by decide))
      (by simp) (by simp) (by decide)
    have hc0 := (col 0).2
    have hc1 := (col 1).2
    have hc2 := (col 2).2
    omega
  have hchi_nat : Γ.strongChromNum.toNat = 3 := by
    have hle_nat : Γ.strongChromNum.toNat ≤ 3 := by
      have := ENat.toNat_le_toNat hchi_le (by simp)
      simpa using this
    omega
  have hsharp : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) / (Γ.largestLapEig - 1) := by
    rw [hchi_nat, hlamN, hlam1]
    norm_num
  have hprop := prop_largestLapEig_sub_one_sharp hdeg hA hsharp
  exact ⟨hdeg, hA, hlam1, hlamN, hsharp, hprop.2.2.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_17659
