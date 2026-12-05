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

public import Papers.arxiv_2506_17659.StrongColoring

/-!
# Strong Vertex Colorings and Spectra of Unoriented Uniform Hypergraphs (Section 3.2)

Formalization of Section 3.2 (`\label{sec:uniformhypergraphs}`, lines 584–694) of Lies Beers and
Raffaella Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph
colorings"* (`arXiv:2506.17659`, `hypergraphs.tex`), built on
`Papers.arxiv_2506_17659.StrongColoring`.

## Main declarations

- **Unoriented `c`-uniform strong coloring specialization (`eq:boundc-un`, `def:gij`, L589–612)**:
  `Papers.arxiv_2506_17659.unoriented_adjMatrix_and_normLapMatrix_apply`,
  `Papers.arxiv_2506_17659.unoriented_uniform_strongChromNum_bound`,
  `Papers.arxiv_2506_17659.colorPairRestrict_const_eq_smul_colorDiffIndicator`,
  `Papers.arxiv_2506_17659.unoriented_uniform_sharp_colorDiffIndicator`.
- **`χ = c` and `λ₁ = 0` corollary (`cor:chi=c`, L615–632)**:
  `Papers.arxiv_2506_17659.cor_strongChromNum_eq_uniform`.
- **Hyperflower spectrum and sharpness (`ex:hyperflowers`, `eq:spectrumhyperflower`, L634–647)**:
  `Papers.arxiv_2506_17659.ex_hyperflower_spectrum`,
  `Papers.arxiv_2506_17659.ex_hyperflower_strongChromNum_sharp`.
- **Complete multipartite edge characterization, equipartite spectrum, and sharpness
  (`def:k-partite`, `prop:spectrumcompmult`, Corollary, L650–685)**:
  `Papers.arxiv_2506_17659.mem_completePartiteUniform_edges_iff_ncard_inter_le_one`,
  `Papers.arxiv_2506_17659.prop_spectrum_completeEquipartiteUniform`,
  `Papers.arxiv_2506_17659.cor_completeEquipartiteUniform_sharp`.
- **Intended-domain joint non-vacuity witnesses**:
  `Papers.arxiv_2506_17659.hyperflower_figure3_witnesses`,
  `Papers.arxiv_2506_17659.completeEquipartiteUniform_pos_smallestLapEig_witness`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 3.2 (lines 584–694):
- Off-diagonal `A`/`L` entries and `\eqref{eq:boundc-un}` (L589–601):
  `unoriented_adjMatrix_and_normLapMatrix_apply`, `unoriented_uniform_strongChromNum_bound`.
- `\label{def:gij}` (L603–612): `colorDiffIndicator` (in `Defs.lean`),
  `colorPairRestrict_const_eq_smul_colorDiffIndicator`,
  `unoriented_uniform_sharp_colorDiffIndicator`.
- `\label{cor:chi=c}` (L615–632): `cor_strongChromNum_eq_uniform`.
- `\label{ex:hyperflowers}`, `\label{eq:spectrumhyperflower}` (L634–647):
  `ex_hyperflower_spectrum`, `ex_hyperflower_strongChromNum_sharp`,
  `hyperflower_figure3_witnesses`.
- `\label{def:k-partite}` (L650–656): `OrientedHypergraph.completePartiteUniform`,
  `OrientedHypergraph.completeEquipartiteUniform`,
  `mem_completePartiteUniform_edges_iff_ncard_inter_le_one`.
- `\label{prop:spectrumcompmult}` and Corollary (L661–685):
  `prop_spectrum_completeEquipartiteUniform`, `cor_completeEquipartiteUniform_sharp`,
  `completeEquipartiteUniform_pos_smallestLapEig_witness`.

## Formalization Notes

- Positive vertex degrees (`∀ v, 0 < Γ.degree v`) on nonempty `V` are required in general
  unoriented `c`-uniform statements (`\eqref{eq:boundc-un}` and `\label{cor:chi=c}`), matching
  Section 2.1; on `hyperflower c p k` (`1 ≤ k < c`, `1 ≤ p`) and `completeEquipartiteUniform c s k`
  (`2 ≤ c ≤ k`, `1 ≤ s`), positive vertex degrees hold unconditionally.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

section MultisetSpectrumHelpers

private lemma multiset_eq_of_two_counts {M : Multiset ℝ} {a b : ℝ} (ma mb : ℕ)
    (hab : a ≠ b) (ha : ma ≤ M.count a) (hb : mb ≤ M.count b)
    (hcard : ma + mb = Multiset.card M) :
    M = Multiset.replicate ma a + Multiset.replicate mb b ∧
      M.count a = ma ∧ M.count b = mb := by
  let R : Multiset ℝ := Multiset.replicate ma a + Multiset.replicate mb b
  have hle : R ≤ M := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [R, Multiset.count_add, Multiset.count_replicate]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, hab.symm, add_zero, ha]
    · by_cases hbx : b = x
      · subst hbx
        simp only [hax, ↓reduceIte, zero_add, hb]
      · simp only [hax, hbx, ↓reduceIte, add_zero, zero_le]
  have hRcard : Multiset.card R = Multiset.card M := by
    simp [R, hcard]
  have hEq : M = R := (Multiset.eq_of_le_of_card_le hle hRcard.symm.le).symm
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    simp only [R, Multiset.count_add, Multiset.count_replicate, ↓reduceIte, hab.symm, add_zero]
  · rw [hEq]
    simp only [R, Multiset.count_add, Multiset.count_replicate, hab, ↓reduceIte, zero_add]

private lemma multiset_eq_of_three_counts {M : Multiset ℝ} {a b d : ℝ} (ma mb md : ℕ)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : ma ≤ M.count a) (hb : mb ≤ M.count b) (hd : md ≤ M.count d)
    (hcard : ma + mb + md = Multiset.card M) :
    M = Multiset.replicate ma a + Multiset.replicate mb b + Multiset.replicate md d ∧
      M.count a = ma ∧ M.count b = mb ∧ M.count d = md := by
  let R : Multiset ℝ :=
    Multiset.replicate ma a + Multiset.replicate mb b + Multiset.replicate md d
  have hle : R ≤ M := by
    rw [Multiset.le_iff_count]
    intro x
    simp only [R, Multiset.count_add, Multiset.count_replicate]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, hab.symm, had.symm, add_zero, ha]
    · by_cases hbx : b = x
      · subst hbx
        simp only [hax, ↓reduceIte, hbd.symm, zero_add, add_zero, hb]
      · by_cases hdx : d = x
        · subst hdx
          simp only [hax, hbx, ↓reduceIte, add_zero, zero_add, hd]
        · simp only [hax, hbx, hdx, ↓reduceIte, add_zero, zero_le]
  have hRcard : Multiset.card R = Multiset.card M := by
    simp [R, hcard]
  have hEq : M = R := (Multiset.eq_of_le_of_card_le hle hRcard.symm.le).symm
  refine ⟨hEq, ?_, ?_, ?_⟩
  · rw [hEq]
    simp only [R, Multiset.count_add, Multiset.count_replicate, ↓reduceIte, hab.symm, had.symm,
      add_zero]
  · rw [hEq]
    simp only [R, Multiset.count_add, Multiset.count_replicate, hab, ↓reduceIte, hbd.symm,
      zero_add, add_zero]
  · rw [hEq]
    simp only [R, Multiset.count_add, Multiset.count_replicate, had, hbd, ↓reduceIte, add_zero,
      zero_add]

private lemma smallestLapEig_eq_of_multiset_three {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} {a b d : ℝ} {ma mb md : ℕ}
    (hspec : Multiset.map Γ.lapEigenvaluesInc Finset.univ.val =
      Multiset.replicate ma a + Multiset.replicate mb b + Multiset.replicate md d)
    (hmd : 1 ≤ md) (hda : d ≤ a) (hdb : d ≤ b) :
    Γ.smallestLapEig = d := by
  have hd_mem : d ∈ Multiset.map Γ.lapEigenvaluesInc Finset.univ.val := by
    rw [hspec]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
  obtain ⟨i, -, hi_eq⟩ := Multiset.mem_map.mp hd_mem
  have hle : Γ.smallestLapEig ≤ d := hi_eq ▸ Γ.smallestLapEig_le_lapEigenvaluesInc i
  have hs_mem : Γ.smallestLapEig ∈ Multiset.map Γ.lapEigenvaluesInc Finset.univ.val := by
    rw [smallestLapEig_def]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))
  rw [hspec] at hs_mem
  rcases Multiset.mem_add.mp hs_mem with h12 | h3
  · rcases Multiset.mem_add.mp h12 with h1 | h2
    · have hEq := (Multiset.mem_replicate.mp h1).2
      linarith
    · have hEq := (Multiset.mem_replicate.mp h2).2
      linarith
  · exact (Multiset.mem_replicate.mp h3).2

end MultisetSpectrumHelpers

section UnorientedUniformStrong

/-- Off-diagonal adjacency and normalized Laplacian entries on an unoriented hypergraph:
for `v ≠ w` with `0 < Γ.degree v`, `A_{v,w} = -#{e ∈ E | v, w ∈ e}` and
`L_{v,w} = #{e ∈ E | v, w ∈ e} / deg(v)`. -/
theorem unoriented_adjMatrix_and_normLapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) {v w : V} (hvw : v ≠ w)
    (hv : 0 < Γ.degree v) :
    Γ.adjMatrix v w = -(#(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) : ℝ) ∧
      Γ.normLapMatrix v w =
        (#(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) : ℝ) / (Γ.degree v : ℝ) := by
  have hadj := hu.adjMatrix_apply_of_ne hvw
  refine ⟨hadj, ?_⟩
  have hdeg_ne : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [normLapMatrix_apply_of_ne hvw, hadj]
  field_simp [hdeg_ne]

/-- Unoriented `c`-uniform strong coloring spectral bound: for any nonempty finite unoriented
`c`-uniform hypergraph with `2 ≤ c` and positive vertex degrees, `Γ.adjMatrix ≠ 0`, `λ_N = c`,
`min (λ_N - 1) (1 - λ₁) = 1 - λ₁`, and `(c - λ₁) / (1 - λ₁) ≤ (Γ.strongChromNum.toNat : ℝ)`. -/
theorem unoriented_uniform_strongChromNum_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) :
    Γ.adjMatrix ≠ 0 ∧
      Γ.largestLapEig = (c : ℝ) ∧
      min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) = 1 - Γ.smallestLapEig ∧
      ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤ (Γ.strongChromNum.toNat : ℝ) := by
  have hlamN : Γ.largestLapEig = (c : ℝ) := IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hc
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hA : Γ.adjMatrix ≠ 0 := fun h0 ↦ by
    have hl1 := ((adjMatrix_eq_zero_tfae hdeg).out 1 5).mp h0
    linarith
  have hlam1_nonneg : 0 ≤ Γ.smallestLapEig := Γ.smallestLapEig_nonneg
  have hmin : min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) = 1 - Γ.smallestLapEig :=
    min_eq_right (by linarith)
  have hbound := (thm_cor5_4_amz Γ hdeg).2.1 hA
  rw [hmin, hlamN] at hbound
  exact ⟨hA, hlamN, hmin, hbound.2⟩

/-- For a constant function `Function.const V a`, `colorPairRestrict` equals `a` times
`colorDiffIndicator`. -/
theorem colorPairRestrict_const_eq_smul_colorDiffIndicator {V α : Type*} (col : V → α)
    (a : ℝ) (i j : α) :
    colorPairRestrict col (Function.const V a) i j = a • colorDiffIndicator col i j := by
  classical
  ext w
  simp only [colorPairRestrict_apply, colorDiffIndicator_apply, Function.const_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- On an unoriented `c`-uniform hypergraph (`2 ≤ c`, positive vertex degrees) attaining
`(Γ.strongChromNum.toNat : ℝ) = (c - λ₁) / (1 - λ₁)`, every distinct pair of color classes of a
strong `χ`-coloring yields a `λ₁`-eigenfunction `colorDiffIndicator col i j` with
`λ₁ = (χ - c) / (χ - 1)`. -/
theorem unoriented_uniform_sharp_colorDiffIndicator {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c)
    (hsharp : (Γ.strongChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig)) :
    let χ := Γ.strongChromNum.toNat
    Γ.smallestLapEig = ((χ : ℝ) - (c : ℝ)) / ((χ : ℝ) - 1) ∧
      ∀ (col : V → Fin χ), Γ.IsStrongColoring col →
        (∀ i : Fin χ, ∃ v : V, col v = i) ∧
        ∀ ⦃i j : Fin χ⦄, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
          Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            Γ.smallestLapEig • colorDiffIndicator col i j := by
  intro χ
  obtain ⟨hA, hlamN, -, -⟩ := unoriented_uniform_strongChromNum_bound hdeg hu hc hc2
  have hsharp' : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) := by
    rwa [hlamN]
  have hprop := prop_one_sub_smallestLapEig_sharp hdeg hA hsharp'
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have h1_eig : Γ.normLapMatrix *ᵥ (1 : V → ℝ) = Γ.largestLapEig • (1 : V → ℝ) := by
    rw [hlamN]
    exact Γ.normLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc
  have h1_restrict : ∀ (col : V → Fin χ) (i j : Fin χ),
      colorPairRestrict col (1 : V → ℝ) i j = colorDiffIndicator col i j := fun col i j ↦ by
    simpa using colorPairRestrict_const_eq_smul_colorDiffIndicator col 1 i j
  refine ⟨hlamN ▸ hprop.2.1, fun col hcol ↦ ?_⟩
  have hg1 := hprop.2.2.1 (1 : V → ℝ) h1_ne h1_eig col hcol
  refine ⟨fun i ↦ let ⟨v, hv, _⟩ := hg1.1 i; ⟨v, hv⟩, fun i j hij ↦ ?_⟩
  have hp := hg1.2.2 hij
  rwa [h1_restrict col i j] at hp

/-- Characterization of `strongChromNum.toNat = c` and `smallestLapEig = 0` on any nonempty finite
unoriented `c`-uniform hypergraph with `2 ≤ c` and positive vertex degrees:
1. If `Γ.strongChromNum.toNat = c`, then `Γ.smallestLapEig = 0` and `c - 1 ≤ Γ.lapMultiplicity 0`.
2. If `Γ.smallestLapEig = 0`, then `(Γ.strongChromNum.toNat : ℝ)` equals
   `(λ_N - λ₁) / min (λ_N - 1) (1 - λ₁)` (and `(c - λ₁) / (1 - λ₁)`) if and only if
   `Γ.strongChromNum.toNat = c`. -/
theorem cor_strongChromNum_eq_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) :
    (Γ.strongChromNum.toNat = c → Γ.smallestLapEig = 0 ∧ c - 1 ≤ Γ.lapMultiplicity 0) ∧
      (Γ.smallestLapEig = 0 →
        ((Γ.strongChromNum.toNat : ℝ) =
            (Γ.largestLapEig - Γ.smallestLapEig) /
              min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ↔
          Γ.strongChromNum.toNat = c) ∧
        ((Γ.strongChromNum.toNat : ℝ) =
            ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ↔
          Γ.strongChromNum.toNat = c)) := by
  obtain ⟨hA, hlamN, hmin, hbound⟩ := unoriented_uniform_strongChromNum_bound hdeg hu hc hc2
  obtain ⟨hlam1_lt1, -⟩ := smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero
    hdeg hA
  have hlam1_nonneg : 0 ≤ Γ.smallestLapEig := Γ.smallestLapEig_nonneg
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  refine ⟨fun hchi ↦ ?_, fun hlam0 ↦ ?_⟩
  · have hmul : (c : ℝ) - Γ.smallestLapEig ≤ (c : ℝ) * (1 - Γ.smallestLapEig) := by
      have hb : ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ≤ (c : ℝ) := by
        simpa [hchi] using hbound
      exact (div_le_iff₀ (by linarith : 0 < 1 - Γ.smallestLapEig)).mp hb
    have hlam1_le0 : Γ.smallestLapEig ≤ 0 := by nlinarith
    have hlam1_eq0 : Γ.smallestLapEig = 0 := le_antisymm hlam1_le0 hlam1_nonneg
    have hsharp : (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) := by
      rw [hchi, hlamN, hlam1_eq0]
      ring
    have hprop := prop_one_sub_smallestLapEig_sharp hdeg hA hsharp
    refine ⟨hlam1_eq0, ?_⟩
    simpa [hchi, hlam1_eq0] using hprop.2.2.2.1
  · have hrhs1 : (Γ.largestLapEig - Γ.smallestLapEig) /
        min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) = (c : ℝ) := by
      rw [hmin, hlamN, hlam0]
      ring
    have hrhs2 : ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) = (c : ℝ) := by
      rw [hlam0]
      ring
    rw [hrhs1, hrhs2]
    exact ⟨Nat.cast_inj, Nat.cast_inj⟩

end UnorientedUniformStrong

section Hyperflowers

private noncomputable def hyperflowerEdgeEquiv {c p k : ℕ} (hkc : k < c) :
    Fin p ≃ (hyperflower c p k).Edge :=
  Equiv.ofBijective
    (fun j : Fin p ↦ ⟨hyperflowerEdgeFinset c p k j, mem_edgeFinset.mpr ⟨j, rfl⟩⟩)
    ⟨fun j₁ j₂ h ↦ hyperflowerEdgeFinset_injective p hkc <| by
        simpa using congrArg
          (fun s : Finset (Fin k ⊕ (Fin p × Fin (c - k))) ↦
            (s : Set (Fin k ⊕ (Fin p × Fin (c - k)))))
          (congrArg Subtype.val h),
      fun ⟨e, he⟩ ↦ by
        obtain ⟨j, hj⟩ := mem_edgeFinset.mp he
        exact ⟨j, Subtype.ext (Finset.coe_injective hj)⟩⟩

private lemma hyperflowerEdgeEquiv_val {c p k : ℕ} (hkc : k < c) (j : Fin p) :
    (hyperflowerEdgeEquiv hkc j).1 = hyperflowerEdgeFinset c p k j :=
  rfl

private lemma hyperflower_degree_pos {c p k : ℕ} (hkc : k < c) (hp : 1 ≤ p)
    (v : Fin k ⊕ (Fin p × Fin (c - k))) : 0 < (hyperflower c p k).degree v := by
  rcases v with i | ⟨j, m⟩
  · rw [degree_hyperflower_inl p hkc i]
    omega
  · rw [degree_hyperflower_inr]
    exact Nat.one_pos

private lemma hyperflower_edgeLapMatrix_apply {c p k : ℕ} (hkc : k < c) (hp : 1 ≤ p)
    (j₁ j₂ : Fin p) :
    (hyperflower c p k).edgeLapMatrix (hyperflowerEdgeEquiv hkc j₁)
        (hyperflowerEdgeEquiv hkc j₂) =
      (if j₁ = j₂ then ((c - k : ℕ) : ℝ) else 0) + (k : ℝ) / (p : ℝ) := by
  let W := Fin k ⊕ (Fin p × Fin (c - k))
  let Γ := hyperflower c p k
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hin : Γ.IsAllInput := hyperflower_isAllInput c p k
  have horient_mem : ∀ (v : W) (j : Fin p),
      v ∈ hyperflowerEdgeFinset c p k j →
        ((Γ.orient v (hyperflowerEdgeFinset c p k j : Set W) : ℤ) : ℝ) = -1 := by
    intro v j hv
    have he : (hyperflowerEdgeFinset c p k j : Set W) ∈ Γ.edges := ⟨j, rfl⟩
    have hvi := isAllInput_iff_forall_mem.mp hin _ he v (Finset.mem_coe.mpr hv)
    simp [isInput_iff.mp hvi]
  rw [edgeLapMatrix_apply, Fintype.sum_sum_type]
  have hcentral : (∑ i : Fin k,
      (Γ.degree (Sum.inl i) : ℝ)⁻¹ *
        ((Γ.orient (Sum.inl i) ((hyperflowerEdgeEquiv hkc j₁).1 : Set W) : ℤ) : ℝ) *
        ((Γ.orient (Sum.inl i) ((hyperflowerEdgeEquiv hkc j₂).1 : Set W) : ℤ) : ℝ)) =
      (k : ℝ) / (p : ℝ) := by
    have hterm : ∀ i : Fin k,
        (Γ.degree (Sum.inl i) : ℝ)⁻¹ *
          ((Γ.orient (Sum.inl i) (hyperflowerEdgeFinset c p k j₁ : Set W) : ℤ) : ℝ) *
          ((Γ.orient (Sum.inl i) (hyperflowerEdgeFinset c p k j₂ : Set W) : ℤ) : ℝ) =
        (p : ℝ)⁻¹ := fun i ↦ by
      rw [horient_mem (Sum.inl i) j₁ (mem_hyperflowerEdgeFinset_inl c p k j₁ i),
        horient_mem (Sum.inl i) j₂ (mem_hyperflowerEdgeFinset_inl c p k j₂ i),
        degree_hyperflower_inl p hkc i]
      ring
    simp_rw [hyperflowerEdgeEquiv_val]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  have hpetal : (∑ x : Fin p × Fin (c - k),
      (Γ.degree (Sum.inr x) : ℝ)⁻¹ *
        ((Γ.orient (Sum.inr x) ((hyperflowerEdgeEquiv hkc j₁).1 : Set W) : ℤ) : ℝ) *
        ((Γ.orient (Sum.inr x) ((hyperflowerEdgeEquiv hkc j₂).1 : Set W) : ℤ) : ℝ)) =
      if j₁ = j₂ then ((c - k : ℕ) : ℝ) else 0 := by
    simp_rw [hyperflowerEdgeEquiv_val]
    rw [Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      have hrow : ∀ j : Fin p,
          (∑ m : Fin (c - k),
            (Γ.degree (Sum.inr (j, m)) : ℝ)⁻¹ *
              ((Γ.orient (Sum.inr (j, m)) (hyperflowerEdgeFinset c p k j₁ : Set W) : ℤ) : ℝ) *
              ((Γ.orient (Sum.inr (j, m)) (hyperflowerEdgeFinset c p k j₁ : Set W) : ℤ) : ℝ)) =
          if j = j₁ then ((c - k : ℕ) : ℝ) else 0 := fun j ↦ by
        by_cases hjj₁ : j = j₁
        · subst hjj₁
          simp only [↓reduceIte]
          have hm_eq : ∀ m : Fin (c - k),
              (Γ.degree (Sum.inr (j, m)) : ℝ)⁻¹ *
                ((Γ.orient (Sum.inr (j, m)) (hyperflowerEdgeFinset c p k j : Set W) : ℤ) : ℝ) *
                ((Γ.orient (Sum.inr (j, m)) (hyperflowerEdgeFinset c p k j : Set W) : ℤ) : ℝ) =
              1 := fun m ↦ by
            have hmem := (mem_hyperflowerEdgeFinset_inr c p k j j m).mpr rfl
            rw [horient_mem _ j hmem, degree_hyperflower_inr]
            norm_num
          rw [Finset.sum_congr rfl fun m _ ↦ hm_eq m, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        · simp only [hjj₁, ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hnot : Sum.inr (j, m) ∉ (hyperflowerEdgeFinset c p k j₁ : Set W) := by
            rw [Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]
            exact hjj₁
          rw [Γ.orient_eq_zero_of_notMem hnot]
          simp
      simp_rw [hrow]
      simp
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hjj₁ : j = j₁
      · have hnot₂ : Sum.inr (j, m) ∉ (hyperflowerEdgeFinset c p k j₂ : Set W) := by
          rw [Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]
          exact hjj₁ ▸ hj
        rw [Γ.orient_eq_zero_of_notMem hnot₂]
        simp
      · have hnot₁ : Sum.inr (j, m) ∉ (hyperflowerEdgeFinset c p k j₁ : Set W) := by
          rw [Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]
          exact hjj₁
        rw [Γ.orient_eq_zero_of_notMem hnot₁]
        simp
  rw [hcentral, hpetal, add_comm]

/-- Normalized Laplacian spectrum of the `c`-uniform hyperflower: for `1 ≤ k < c` and `1 ≤ p`
(with vertex count `N = k + p * (c - k)`), the eigenvalue multiset of `hyperflower c p k` is
`{c^{(1)}, (c - k)^{(p - 1)}, 0^{(N - p)}}`, with exact multiplicities `m(c) = 1`,
`m(c - k) = p - 1`, and `m(0) = N - p`. -/
theorem ex_hyperflower_spectrum {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c) (hp : 1 ≤ p) :
    let Γ := hyperflower c p k
    let N := k + p * (c - k)
    Multiset.map Γ.lapEigenvaluesInc Finset.univ.val =
        Multiset.replicate 1 (c : ℝ) + Multiset.replicate (p - 1) ((c - k : ℕ) : ℝ) +
          Multiset.replicate (N - p) 0 ∧
      Γ.lapMultiplicity (c : ℝ) = 1 ∧
      Γ.lapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 ∧
      Γ.lapMultiplicity 0 = N - p := by
  intro Γ N
  have : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hdeg : ∀ v, 0 < Γ.degree v := hyperflower_degree_pos hkc hp
  have hu : Γ.IsUnoriented := (hyperflower_isAllInput c p k).isUnoriented
  have hunif : Γ.IsUniform c := hyperflower_isUniform p hkc.le
  have hconn : Γ.IsConnected := isConnected_hyperflower c hk hp
  have hcardV : Fintype.card (Fin k ⊕ (Fin p × Fin (c - k))) = N := by
    simp [N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcardE : Fintype.card Γ.Edge = p := by
    rw [card_edge, card_edgeFinset_hyperflower p hkc]
  have hmc : Γ.lapMultiplicity (c : ℝ) = 1 := by
    have h1 := hconn.lapMultiplicity_largestLapEig_eq_one hdeg hu hunif
    rwa [IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hunif] at h1
  have hc_ne0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck_ne0 : ((c - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne_ck : (c : ℝ) ≠ ((c - k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : c ≠ c - k)
  have hmE_c : Γ.edgeLapMultiplicity (c : ℝ) = 1 :=
    (Γ.lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hc_ne0).symm.trans hmc
  let eEqv := hyperflowerEdgeEquiv (c := c) (p := p) (k := k) hkc
  let j₀ : Fin p := ⟨0, hp⟩
  let γ : Fin (p - 1) → Γ.Edge → ℝ := fun r e ↦
    if eEqv.symm e = j₀ then 1 else if eEqv.symm e = ⟨r.1 + 1, by omega⟩ then -1 else 0
  have hγ_li : LinearIndependent ℝ γ := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum r
    let jr : Fin p := ⟨r.1 + 1, by omega⟩
    have heval := congrFun hsum (eEqv jr)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsingle : (∑ s : Fin (p - 1), a s * γ s (eEqv jr)) = a r * (-1) := by
      rw [Finset.sum_eq_single r]
      · have hjr0 : jr ≠ j₀ := by
          intro h; have := congrArg Fin.val h; dsimp [jr, j₀] at this; omega
        simp [γ, jr, eEqv.symm_apply_apply, hjr0]
      · intro s _ hsr
        have hjr0 : jr ≠ j₀ := by
          intro h; have := congrArg Fin.val h; dsimp [jr, j₀] at this; omega
        have hjrs : jr ≠ ⟨s.1 + 1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [jr] at hv
          exact hsr (Fin.ext (by omega)).symm
        simp [γ, eEqv.symm_apply_apply, hjr0, hjrs]
      · simp
    rw [hsingle] at heval
    linarith
  have hγ_eig : ∀ r : Fin (p - 1),
      Γ.edgeLapMatrix *ᵥ γ r = ((c - k : ℕ) : ℝ) • γ r := fun r ↦ by
    ext e
    obtain ⟨j₁, rfl⟩ := eEqv.surjective e
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← eEqv.sum_comp]
    dsimp only [Γ, eEqv]
    simp_rw [hyperflower_edgeLapMatrix_apply hkc hp j₁]
    let jr : Fin p := ⟨r.1 + 1, by omega⟩
    have hjr0 : jr ≠ j₀ := by
      intro h; have := congrArg Fin.val h; dsimp [jr, j₀] at this; omega
    have hγ_eval : ∀ j : Fin p, γ r (hyperflowerEdgeEquiv hkc j) =
        if j = j₀ then 1 else if j = jr then -1 else 0 := fun j ↦ by
      simp [γ, jr, eEqv]
    simp_rw [hγ_eval, add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_zero : (∑ j : Fin p,
        (if j = j₀ then (1 : ℝ) else if j = jr then -1 else 0)) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjr0, Finset.mem_univ jr⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase jr,
          (if j = j₀ then (1 : ℝ) else if j = jr then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ jr := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj1, hj2]
      simp [hjr0, hrest]
    have hdiag : ∑ j : Fin p,
        (if j₁ = j then ((c - k : ℕ) : ℝ) else 0) *
          (if j = j₀ then 1 else if j = jr then -1 else 0) =
        ((c - k : ℕ) : ℝ) * (if j₁ = j₀ then 1 else if j₁ = jr then -1 else 0) := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hne
        simp [hne.symm]
      · simp
    rw [hsum_zero, mul_zero, add_zero, hdiag]
  have hmE_ck_ge : p - 1 ≤ Γ.edgeLapMultiplicity ((c - k : ℕ) : ℝ) :=
    finrank_le_edgeLapMultiplicity_of_linearIndependent hγ_li hγ_eig
  let ME := Multiset.map Γ.edgeLapEigenvaluesInc Finset.univ.val
  have hME_count : ∀ μ : ℝ, Γ.edgeLapMultiplicity μ = ME.count μ := fun μ ↦ by
    rw [edgeLapMultiplicity_eq_roots_count, roots_charpoly_edgeLapMatrix]
  have hME_card : Multiset.card ME = p := by
    simp [ME, hcardE]
  have hME_spec := multiset_eq_of_two_counts 1 (p - 1) hc_ne_ck
    (by rw [← hME_count, hmE_c]) (by rw [← hME_count]; exact hmE_ck_ge)
    (by rw [hME_card]; omega)
  have hmE_ck : Γ.edgeLapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 := by
    rw [hME_count, hME_spec.2.2]
  have hmE_0 : Γ.edgeLapMultiplicity 0 = 0 := by
    rw [hME_count, hME_spec.1]
    simp only [Multiset.count_add, Multiset.count_replicate, hc_ne0, hck_ne0, ↓reduceIte, add_zero]
  have hm_ck : Γ.lapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 :=
    (Γ.lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hck_ne0).trans hmE_ck
  have hm_0 : Γ.lapMultiplicity 0 = N - p := by
    have hid := Γ.lapMultiplicity_zero_add_card_edge
    rw [hcardE, hcardV, hmE_0, add_zero] at hid
    omega
  let MV := Multiset.map Γ.lapEigenvaluesInc Finset.univ.val
  have hMV_count : ∀ μ : ℝ, Γ.lapMultiplicity μ = MV.count μ := fun μ ↦ by
    rw [lapMultiplicity_eq_roots_count, roots_charpoly_symNormLapMatrix]
  have hMV_card : Multiset.card MV = N := by
    simp [MV, hcardV]
  have hNp_pos : p ≤ N := by
    have : 1 ≤ c - k := by omega
    have : p * 1 ≤ p * (c - k) := Nat.mul_le_mul_left p this
    omega
  have hMV_spec := multiset_eq_of_three_counts 1 (p - 1) (N - p) hc_ne_ck hc_ne0 hck_ne0
    (by rw [← hMV_count, hmc]) (by rw [← hMV_count, hm_ck]) (by rw [← hMV_count, hm_0])
    (by rw [hMV_card]; omega)
  exact ⟨hMV_spec.1, hmc, hm_ck, hm_0⟩

/-- Extremal eigenvalues, strong chromatic number, and spectral-bound sharpness on hyperflowers:
for `1 ≤ k < c` and `1 ≤ p`, `hyperflower c p k` has `λ₁ = 0`, `λ_N = c`, `strongChromNum = c`,
and `(strongChromNum.toNat : ℝ) = (λ_N - λ₁) / min (λ_N - 1) (1 - λ₁)`. -/
theorem ex_hyperflower_strongChromNum_sharp {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c) (hp : 1 ≤ p) :
    let Γ := hyperflower c p k
    have : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk⟩⟩
    Γ.smallestLapEig = 0 ∧
      Γ.largestLapEig = (c : ℝ) ∧
      Γ.strongChromNum = c ∧
      (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) /
          min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) := by
  intro Γ
  have : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hdeg : ∀ v, 0 < Γ.degree v := hyperflower_degree_pos hkc hp
  have hu : Γ.IsUnoriented := (hyperflower_isAllInput c p k).isUnoriented
  have hunif : Γ.IsUniform c := hyperflower_isUniform p hkc.le
  have hc2 : 2 ≤ c := by omega
  have hchi : Γ.strongChromNum = c := hyperflower_strongChromNum hkc.le hp
  have hchi_nat : Γ.strongChromNum.toNat = c := by rw [hchi]; rfl
  have hcor := cor_strongChromNum_eq_uniform hdeg hu hunif hc2
  have hlam1 : Γ.smallestLapEig = 0 := (hcor.1 hchi_nat).1
  have hlamN : Γ.largestLapEig = (c : ℝ) := IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hunif
  exact ⟨hlam1, hlamN, hchi, ((hcor.2 hlam1).1).mpr hchi_nat⟩

end Hyperflowers

section CompleteEquipartite

/-- Set-cardinality characterization of edges of the complete `k`-partite `c`-uniform hypergraph:
a subset `e` is an edge of `completePartiteUniform c s` if and only if `e.ncard = c` and `e` meets
every partition class `Sigma.fst ⁻¹' {i}` in at most `1` vertex. -/
theorem mem_completePartiteUniform_edges_iff_ncard_inter_le_one {c k : ℕ} (s : Fin k → ℕ)
    (e : Set (Σ i : Fin k, Fin (s i))) :
    e ∈ (completePartiteUniform c s).edges ↔
      e.ncard = c ∧ ∀ i : Fin k, (e ∩ Sigma.fst ⁻¹' {i}).ncard ≤ 1 := by
  rw [mem_completePartiteUniform_edges_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinj i ↦ ?_, fun hle x hx y hy hfst ↦ ?_⟩
  · rw [Set.ncard_le_one_iff]
    rintro a b ⟨ha, hia⟩ ⟨hb, hib⟩
    exact hinj ha hb (hia.trans hib.symm)
  · have hcard := hle x.1
    rw [Set.ncard_le_one_iff] at hcard
    exact hcard ⟨hx, rfl⟩ ⟨hy, hfst.symm⟩

private lemma completeEquipartiteUniform_degree_pos {c s k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    (hs : 1 ≤ s) (v : Σ _ : Fin k, Fin s) :
    0 < (completeEquipartiteUniform c s k).degree v := by
  rw [degree_completeEquipartiteUniform (by omega : 1 ≤ c) s k v]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by omega))

private lemma completeEquipartiteUniform_isStrongColoring_fst (c s k : ℕ) :
    (completeEquipartiteUniform c s k).IsStrongColoring Sigma.fst := by
  rw [isStrongColoring_iff_injOn]
  intro e he
  exact (mem_completePartiteUniform_edges_iff.mp he).2

private lemma completeEquipartiteUniform_adjMatrix_eq_of_ne_fst {c s k : ℕ}
    (u w₁ w₂ : Σ _ : Fin k, Fin s) (hw₁ : w₁.1 ≠ u.1) (hw₂ : w₂.1 ≠ u.1) :
    (completeEquipartiteUniform c s k).adjMatrix u w₁ =
      (completeEquipartiteUniform c s k).adjMatrix u w₂ := by
  classical
  let Γ := completeEquipartiteUniform c s k
  have hu : Γ.IsUnoriented := (completeEquipartiteUniform_isAllInput c s k).isUnoriented
  have hne₁ : u ≠ w₁ := fun h ↦ hw₁ (congrArg Sigma.fst h).symm
  have hne₂ : u ≠ w₂ := fun h ↦ hw₂ (congrArg Sigma.fst h).symm
  rw [hu.adjMatrix_apply_of_ne hne₁, hu.adjMatrix_apply_of_ne hne₂]
  congr 2
  let π : Equiv.Perm (Fin k) := Equiv.swap w₁.1 w₂.1
  let τ : Fin k → Equiv.Perm (Fin s) := fun i ↦
    if i = w₂.1 then Equiv.swap w₁.2 w₂.2 else Equiv.refl (Fin s)
  let φ : (Σ _ : Fin k, Fin s) ≃ (Σ _ : Fin k, Fin s) :=
    { toFun := fun x ↦ ⟨π x.1, τ (π x.1) x.2⟩
      invFun := fun y ↦ ⟨π.symm y.1, (τ y.1).symm y.2⟩
      left_inv := fun ⟨i, b⟩ ↦ by simp
      right_inv := fun ⟨i, b⟩ ↦ by simp }
  have hφ_fst : ∀ x : Σ _ : Fin k, Fin s, (φ x).1 = π x.1 := fun _ ↦ rfl
  have hφ_u : φ u = u := by
    rcases u with ⟨iu, bu⟩
    have hπu : π iu = iu := Equiv.swap_apply_of_ne_of_ne hw₁.symm hw₂.symm
    have hne_w2 : iu ≠ w₂.1 := hw₂.symm
    simp [φ, hπu, τ, hne_w2]
  have hφ_w₁ : φ w₁ = w₂ := by
    rcases w₁ with ⟨i₁, b₁⟩
    rcases w₂ with ⟨i₂, b₂⟩
    simp [φ, π, τ]
  have hedge_map : ∀ (ψ : (Σ _ : Fin k, Fin s) ≃ (Σ _ : Fin k, Fin s)),
      (∀ x y, (ψ x).1 = (ψ y).1 → x.1 = y.1) →
      ∀ e : Finset (Σ _ : Fin k, Fin s),
        e ∈ Γ.edgeFinset → e.map ψ.toEmbedding ∈ Γ.edgeFinset := by
    intro ψ hψ e he
    dsimp only [Γ] at he ⊢
    rw [mem_edgeFinset, completeEquipartiteUniform_def, mem_completePartiteUniform_edges_iff]
      at he ⊢
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_map, ← Set.ncard_coe_finset]
      exact he.1
    · intro x hx y hy hfst
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact congrArg ψ (he.2 (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') (hψ x' y' hfst))
  have hφ_fst_inj : ∀ x y, (φ x).1 = (φ y).1 → x.1 = y.1 := fun x y h ↦ π.injective h
  have hφ_symm_fst_inj : ∀ x y, (φ.symm x).1 = (φ.symm y).1 → x.1 = y.1 := fun x y h ↦ by
    have h1 := congrArg π h
    have hx : π (φ.symm x).1 = x.1 := by
      rw [← hφ_fst (φ.symm x), φ.apply_symm_apply]
    have hy : π (φ.symm y).1 = y.1 := by
      rw [← hφ_fst (φ.symm y), φ.apply_symm_apply]
    exact hx.symm.trans (h1.trans hy)
  refine Finset.card_bij (fun e _ ↦ e.map φ.toEmbedding) ?_ ?_ ?_
  · intro e he
    obtain ⟨heE, hu_mem, hw₁_mem⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hedge_map φ hφ_fst_inj e heE, ?_, ?_⟩
    · rw [← hφ_u]
      exact Finset.mem_map_of_mem φ.toEmbedding hu_mem
    · rw [← hφ_w₁]
      exact Finset.mem_map_of_mem φ.toEmbedding hw₁_mem
  · intro e₁ _ e₂ _ hEq
    ext x
    have hm := Finset.ext_iff.mp hEq (φ x)
    simpa [Finset.mem_map_equiv] using hm
  · intro e' he'
    obtain ⟨he'E, hu_mem, hw₂_mem⟩ := Finset.mem_filter.mp he'
    refine ⟨e'.map φ.symm.toEmbedding, Finset.mem_filter.mpr
      ⟨hedge_map φ.symm hφ_symm_fst_inj e' he'E, ?_, ?_⟩, ?_⟩
    · have : φ.symm u = u := φ.symm_apply_eq.mpr hφ_u.symm
      rw [← this]
      exact Finset.mem_map_of_mem φ.symm.toEmbedding hu_mem
    · have : φ.symm w₂ = w₁ := φ.symm_apply_eq.mpr hφ_w₁.symm
      rw [← this]
      exact Finset.mem_map_of_mem φ.symm.toEmbedding hw₂_mem
    · ext x
      simp

private lemma completeEquipartiteUniform_neg_inv_deg_mul_adj {c s k : ℕ} (hc : 2 ≤ c)
    (hck : c ≤ k) (hs : 1 ≤ s) {u w : Σ _ : Fin k, Fin s} (huw : w.1 ≠ u.1) :
    -((completeEquipartiteUniform c s k).degree u : ℝ)⁻¹ *
        (completeEquipartiteUniform c s k).adjMatrix u w =
      ((c : ℝ) - 1) / (((k : ℝ) - 1) * (s : ℝ)) := by
  let Γ := completeEquipartiteUniform c s k
  have hdeg : ∀ v, 0 < Γ.degree v := completeEquipartiteUniform_degree_pos hc hck hs
  have hu : Γ.IsUnoriented := (completeEquipartiteUniform_isAllInput c s k).isUnoriented
  have hunif : Γ.IsUniform c := completeEquipartiteUniform_isUniform c s k
  have hcol : Γ.IsStrongColoring Sigma.fst := completeEquipartiteUniform_isStrongColoring_fst c s k
  have hL1 := congrFun (Γ.normLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hunif) u
  rw [normLapMatrix_mulVec_apply _ (hdeg u)] at hL1
  simp only [Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul] at hL1
  have hsum_adj : (∑ v : Σ _ : Fin k, Fin s, Γ.adjMatrix u v) =
      (((k : ℝ) - 1) * (s : ℝ)) * Γ.adjMatrix u w := by
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ u.1)]
    have hsame : ∑ b : Fin s, Γ.adjMatrix u ⟨u.1, b⟩ = 0 :=
      Finset.sum_eq_zero fun b _ ↦ adjMatrix_apply_eq_zero_of_isStrongColoring hcol rfl
    have hdiff : ∀ i ∈ Finset.univ.erase u.1,
        (∑ b : Fin s, Γ.adjMatrix u ⟨i, b⟩) = (s : ℝ) * Γ.adjMatrix u w := fun i hi ↦ by
      have hiu : i ≠ u.1 := (Finset.mem_erase.mp hi).1
      have hterm : ∀ b : Fin s, Γ.adjMatrix u ⟨i, b⟩ = Γ.adjMatrix u w := fun b ↦
        completeEquipartiteUniform_adjMatrix_eq_of_ne_fst u ⟨i, b⟩ w hiu huw
      rw [Finset.sum_congr rfl fun b _ ↦ hterm b, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsame, zero_add, Finset.sum_congr rfl hdiff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u.1), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk1, mul_assoc]
  rw [hsum_adj] at hL1
  have hks_pos : 0 < ((k : ℝ) - 1) * (s : ℝ) := by
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    exact mul_pos (by linarith) (by linarith)
  rw [eq_div_iff hks_pos.ne']
  linarith

/-- Normalized Laplacian spectrum of the complete equipartite `c`-uniform hypergraph: for
`2 ≤ c ≤ k` and `1 ≤ s`, the eigenvalue multiset of `completeEquipartiteUniform c s k` is
`{c^{(1)}, 1^{(k(s - 1))}, ((k - c)/(k - 1))^{(k - 1)}}`, with exact multiplicities `m(c) = 1`,
`m(1) = k * (s - 1)`, and `m((k - c) / (k - 1)) = k - 1`. -/
theorem prop_spectrum_completeEquipartiteUniform {c s k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k)
    (hs : 1 ≤ s) :
    let Γ := completeEquipartiteUniform c s k
    let lamMin := ((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)
    Multiset.map Γ.lapEigenvaluesInc Finset.univ.val =
        Multiset.replicate 1 (c : ℝ) + Multiset.replicate (k * (s - 1)) 1 +
          Multiset.replicate (k - 1) lamMin ∧
      Γ.lapMultiplicity (c : ℝ) = 1 ∧
      Γ.lapMultiplicity 1 = k * (s - 1) ∧
      Γ.lapMultiplicity lamMin = k - 1 := by
  intro Γ lamMin
  let V := Σ _ : Fin k, Fin s
  have : Nonempty V := ⟨⟨⟨0, by omega⟩, ⟨0, hs⟩⟩⟩
  have hdeg : ∀ v : V, 0 < Γ.degree v := completeEquipartiteUniform_degree_pos hc hck hs
  have hu : Γ.IsUnoriented := (completeEquipartiteUniform_isAllInput c s k).isUnoriented
  have hunif : Γ.IsUniform c := completeEquipartiteUniform_isUniform c s k
  have hconn : Γ.IsConnected := completeEquipartiteUniform_isConnected hc hck hs
  have hcol : Γ.IsStrongColoring Sigma.fst := completeEquipartiteUniform_isStrongColoring_fst c s k
  have hmc : Γ.lapMultiplicity (c : ℝ) = 1 := by
    have h1 := hconn.lapMultiplicity_largestLapEig_eq_one hdeg hu hunif
    rwa [IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hunif] at h1
  -- Intra-part difference eigenfunctions for eigenvalue `1`
  let b₀ : Fin s := ⟨0, hs⟩
  let f : (Fin k × {b : Fin s // b ≠ b₀}) → V → ℝ := fun p v ↦
    if v = ⟨p.1, b₀⟩ then 1 else if v = ⟨p.1, p.2.1⟩ then -1 else 0
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum p
    have heval := congrFun hsum ⟨p.1, p.2.1⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hsingle : (∑ q : Fin k × {b : Fin s // b ≠ b₀}, a q * f q ⟨p.1, p.2.1⟩) =
        a p * (-1) := by
      rw [Finset.sum_eq_single p]
      · have hne0 : (⟨p.1, p.2.1⟩ : V) ≠ ⟨p.1, b₀⟩ := fun h ↦
          p.2.2 (eq_of_heq (Sigma.ext_iff.mp h).2)
        simp [f, hne0]
      · intro q _ hqp
        have hne0 : (⟨p.1, p.2.1⟩ : V) ≠ ⟨q.1, b₀⟩ := fun h ↦
          p.2.2 (eq_of_heq (Sigma.ext_iff.mp h).2)
        have hneq : (⟨p.1, p.2.1⟩ : V) ≠ ⟨q.1, q.2.1⟩ := fun h ↦ by
          obtain ⟨h1, h2⟩ := Sigma.ext_iff.mp h
          exact hqp (Prod.ext h1.symm (Subtype.ext (eq_of_heq h2).symm))
        simp [f, hne0, hneq]
      · simp
    rw [hsingle] at heval
    linarith
  have hf_eig : ∀ p : Fin k × {b : Fin s // b ≠ b₀},
      Γ.normLapMatrix *ᵥ f p = (1 : ℝ) • f p := fun p ↦ by
    ext u
    rw [normLapMatrix_mulVec_apply _ (hdeg u), Pi.smul_apply, one_smul]
    have hne0b : (⟨p.1, p.2.1⟩ : V) ≠ ⟨p.1, b₀⟩ := fun h ↦
      p.2.2 (eq_of_heq (Sigma.ext_iff.mp h).2)
    have hsum_f : (∑ w : V, Γ.adjMatrix u w * f p w) =
        Γ.adjMatrix u ⟨p.1, b₀⟩ - Γ.adjMatrix u ⟨p.1, p.2.1⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p.1, b₀⟩ : V)),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hne0b, Finset.mem_univ (⟨p.1, p.2.1⟩ : V)⟩)]
      have hrest : ∑ w ∈ (Finset.univ.erase ⟨p.1, b₀⟩).erase ⟨p.1, p.2.1⟩,
          Γ.adjMatrix u w * f p w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          have hw1 : w ≠ ⟨p.1, p.2.1⟩ := (Finset.mem_erase.mp hw).1
          have hw2 : w ≠ ⟨p.1, b₀⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [f, hw1, hw2]
      simp only [f, ↓reduceIte, hne0b, mul_one, mul_neg, hrest, add_zero]
      ring
    rw [hsum_f]
    by_cases hup : u.1 = p.1
    · rw [adjMatrix_apply_eq_zero_of_isStrongColoring hcol hup,
        adjMatrix_apply_eq_zero_of_isStrongColoring hcol hup]
      ring
    · rw [completeEquipartiteUniform_adjMatrix_eq_of_ne_fst u ⟨p.1, b₀⟩ ⟨p.1, p.2.1⟩
        (Ne.symm hup) (Ne.symm hup)]
      ring
  have hcard_f : Fintype.card (Fin k × {b : Fin s // b ≠ b₀}) = k * (s - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  let eqvF : Fin (k * (s - 1)) ≃ (Fin k × {b : Fin s // b ≠ b₀}) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_f])
  have hm1_ge : k * (s - 1) ≤ Γ.lapMultiplicity 1 :=
    finrank_le_lapMultiplicity_of_linearIndependent hdeg (f := f ∘ eqvF)
      (hf_li.comp eqvF eqvF.injective) (fun r ↦ hf_eig (eqvF r))
  -- Inter-part difference indicator eigenfunctions for `(k - c) / (k - 1)`
  let i₀ : Fin k := ⟨0, by omega⟩
  let g : {j : Fin k // j ≠ i₀} → V → ℝ := fun j ↦ colorDiffIndicator Sigma.fst i₀ j.1
  have hsurj_fst : Function.Surjective (Sigma.fst : V → Fin k) := fun i ↦ ⟨⟨i, b₀⟩, rfl⟩
  have hg_li : LinearIndependent ℝ g := linearIndependent_colorDiffIndicator hsurj_fst i₀
  have hg_eig : ∀ j : {j : Fin k // j ≠ i₀}, Γ.normLapMatrix *ᵥ g j = lamMin • g j := fun j ↦ by
    ext u
    rw [normLapMatrix_mulVec_apply _ (hdeg u), Pi.smul_apply, smul_eq_mul]
    have hsum_g : -(Γ.degree u : ℝ)⁻¹ * (∑ w : V, Γ.adjMatrix u w * g j w) =
        (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨i₀, b⟩) -
          (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨j.1, b⟩) := by
      rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase j.1,
          ∑ b : Fin s, Γ.adjMatrix u ⟨i, b⟩ * g j ⟨i, b⟩ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun b _ ↦ by
          have hij : i ≠ j.1 := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [show g j ⟨i, b⟩ = 0 from colorDiffIndicator_of_ne hi0 hij, mul_zero]
      have hi₀_sum : ∑ b : Fin s, Γ.adjMatrix u ⟨i₀, b⟩ * g j ⟨i₀, b⟩ =
          ∑ b : Fin s, Γ.adjMatrix u ⟨i₀, b⟩ :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [show g j ⟨i₀, b⟩ = 1 from colorDiffIndicator_of_eq_left j.1 rfl, mul_one]
      have hj_sum : ∑ b : Fin s, Γ.adjMatrix u ⟨j.1, b⟩ * g j ⟨j.1, b⟩ =
          -∑ b : Fin s, Γ.adjMatrix u ⟨j.1, b⟩ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [show g j ⟨j.1, b⟩ = -1 from colorDiffIndicator_of_eq_right j.2.symm rfl, mul_neg_one]
      rw [hrest, add_zero, hi₀_sum, hj_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hrew : g j u - (Γ.degree u : ℝ)⁻¹ * ∑ w : V, Γ.adjMatrix u w * g j w =
        g j u + (-(Γ.degree u : ℝ)⁻¹ * ∑ w : V, Γ.adjMatrix u w * g j w) := by ring
    rw [hrew, hsum_g]
    have hk_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hui₀ : u.1 = i₀
    · have huj : j.1 ≠ u.1 := by rw [hui₀]; exact j.2
      have h1 : (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨i₀, b⟩) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          rw [adjMatrix_apply_eq_zero_of_isStrongColoring hcol hui₀, mul_zero]
      have h2 : (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨j.1, b⟩) =
          ((c : ℝ) - 1) / ((k : ℝ) - 1) := by
        have ht : ∀ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨j.1, b⟩ =
            ((c : ℝ) - 1) / (((k : ℝ) - 1) * (s : ℝ)) := fun b ↦
          completeEquipartiteUniform_neg_inv_deg_mul_adj hc hck hs huj
        rw [Finset.sum_congr rfl fun b _ ↦ ht b, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_ne, hs_ne]
      rw [show g j u = 1 from colorDiffIndicator_of_eq_left j.1 hui₀, h1, h2]
      dsimp [lamMin]
      field_simp [hk_ne]
      ring
    · by_cases huj : u.1 = j.1
      · have hi₀u : i₀ ≠ u.1 := Ne.symm hui₀
        have h1 : (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨i₀, b⟩) =
            ((c : ℝ) - 1) / ((k : ℝ) - 1) := by
          have ht : ∀ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨i₀, b⟩ =
              ((c : ℝ) - 1) / (((k : ℝ) - 1) * (s : ℝ)) := fun b ↦
            completeEquipartiteUniform_neg_inv_deg_mul_adj hc hck hs hi₀u
          rw [Finset.sum_congr rfl fun b _ ↦ ht b, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk_ne, hs_ne]
        have h2 : (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨j.1, b⟩) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            rw [adjMatrix_apply_eq_zero_of_isStrongColoring hcol huj, mul_zero]
        rw [show g j u = -1 from colorDiffIndicator_of_eq_right j.2.symm huj, h1, h2]
        dsimp [lamMin]
        field_simp [hk_ne]
        ring
      · have h1 : (∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨i₀, b⟩) =
            ∑ b : Fin s, -(Γ.degree u : ℝ)⁻¹ * Γ.adjMatrix u ⟨j.1, b⟩ :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [completeEquipartiteUniform_adjMatrix_eq_of_ne_fst u ⟨i₀, b⟩ ⟨j.1, b⟩
              (Ne.symm hui₀) (Ne.symm huj)]
        rw [show g j u = 0 from colorDiffIndicator_of_ne hui₀ huj, h1]
        ring
  have hcard_g : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqvG : Fin (k - 1) ≃ {j : Fin k // j ≠ i₀} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_g])
  have hmlam_ge : k - 1 ≤ Γ.lapMultiplicity lamMin :=
    finrank_le_lapMultiplicity_of_linearIndependent hdeg (f := g ∘ eqvG)
      (hg_li.comp eqvG eqvG.injective) (fun r ↦ hg_eig (eqvG r))
  -- Assemble complete multiset spectrum via `1 + k * (s - 1) + (k - 1) = k * s`
  have hc_gt1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlam_lt1 : lamMin < 1 := by
    dsimp [lamMin]
    rw [div_lt_one (by linarith)]
    linarith
  let MV := Multiset.map Γ.lapEigenvaluesInc Finset.univ.val
  have hMV_count : ∀ μ : ℝ, Γ.lapMultiplicity μ = MV.count μ := fun μ ↦ by
    rw [lapMultiplicity_eq_roots_count, roots_charpoly_symNormLapMatrix]
  have hMV_card : Multiset.card MV = k * s := by
    simp [MV, V, Fintype.card_sigma, Fintype.card_fin]
  have hsum_dims : 1 + k * (s - 1) + (k - 1) = k * s := by
    cases s with
    | zero => omega
    | succ s' =>
      simp only [Nat.add_sub_cancel]
      have : 1 ≤ k := by omega
      calc 1 + k * s' + (k - 1) = k * s' + (1 + (k - 1)) := by ring
        _ = k * s' + k := by omega
        _ = k * (s' + 1) := by ring
  have hMV_spec := multiset_eq_of_three_counts 1 (k * (s - 1)) (k - 1)
    (hc_gt1.ne') ((hlam_lt1.trans hc_gt1).ne') (hlam_lt1.ne')
    (by rw [← hMV_count, hmc]) (by rw [← hMV_count]; exact hm1_ge)
    (by rw [← hMV_count]; exact hmlam_ge)
    (by rw [hMV_card]; exact hsum_dims)
  exact ⟨hMV_spec.1, hmc, by rw [hMV_count, hMV_spec.2.2.1], by rw [hMV_count, hMV_spec.2.2.2]⟩

/-- Extremal eigenvalues, strong chromatic number, and spectral-bound sharpness on
`completeEquipartiteUniform c s k`: for `2 ≤ c ≤ k` and `1 ≤ s`, `λ₁ = (k - c) / (k - 1)`,
`λ_N = c`, `strongChromNum = k`, `(strongChromNum.toNat : ℝ) = (λ_N - λ₁) / min (λ_N - 1) (1 - λ₁)`,
and `0 < λ₁` whenever `c < k`. -/
theorem cor_completeEquipartiteUniform_sharp {c s k : ℕ} (hc : 2 ≤ c) (hck : c ≤ k) (hs : 1 ≤ s) :
    let Γ := completeEquipartiteUniform c s k
    have : Nonempty (Σ _ : Fin k, Fin s) := ⟨⟨⟨0, by omega⟩, ⟨0, hs⟩⟩⟩
    Γ.smallestLapEig = ((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1) ∧
      Γ.largestLapEig = (c : ℝ) ∧
      Γ.strongChromNum = k ∧
      (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) /
          min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) ∧
      (c < k → 0 < Γ.smallestLapEig) := by
  intro Γ
  have : Nonempty (Σ _ : Fin k, Fin s) := ⟨⟨⟨0, by omega⟩, ⟨0, hs⟩⟩⟩
  have hdeg : ∀ v, 0 < Γ.degree v := completeEquipartiteUniform_degree_pos hc hck hs
  have hu : Γ.IsUnoriented := (completeEquipartiteUniform_isAllInput c s k).isUnoriented
  have hunif : Γ.IsUniform c := completeEquipartiteUniform_isUniform c s k
  have hspec := prop_spectrum_completeEquipartiteUniform hc hck hs
  have hc_gt1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlam_lt1 : ((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hlam1 : Γ.smallestLapEig = ((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1) :=
    smallestLapEig_eq_of_multiset_three hspec.1 (by omega : 1 ≤ k - 1)
      (hlam_lt1.trans hc_gt1).le hlam_lt1.le
  obtain ⟨-, hlamN, hmin, -⟩ := unoriented_uniform_strongChromNum_bound hdeg hu hunif hc
  have hchi : Γ.strongChromNum = k := completeEquipartiteUniform_strongChromNum hc hck hs
  have hchi_nat : Γ.strongChromNum.toNat = k := by rw [hchi]; rfl
  have hsharp : (Γ.strongChromNum.toNat : ℝ) =
      (Γ.largestLapEig - Γ.smallestLapEig) /
        min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) := by
    rw [hchi_nat, hmin, hlamN, hlam1]
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
    have hc1_ne : (c : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hk1_ne, hc1_ne]
    ring
  refine ⟨hlam1, hlamN, hchi, hsharp, fun hlt ↦ ?_⟩
  rw [hlam1]
  have hck_lt : (c : ℝ) < (k : ℝ) := by exact_mod_cast hlt
  exact div_pos (by linarith) (by linarith)

end CompleteEquipartite

section Section32Witnesses

/-- Concrete `3`-uniform hyperflower witnesses `hyperflower 3 3 1` (spectrum
`{3^{(1)}, 2^{(2)}, 0^{(4)}}`) and `hyperflower 3 3 2` (spectrum `{3^{(1)}, 1^{(2)}, 0^{(2)}}`),
both with `strongChromNum = 3`. -/
theorem hyperflower_figure3_witnesses :
    (hyperflower 3 3 1).lapMultiplicity 3 = 1 ∧
      (hyperflower 3 3 1).lapMultiplicity 2 = 2 ∧
      (hyperflower 3 3 1).lapMultiplicity 0 = 4 ∧
      (hyperflower 3 3 1).strongChromNum = 3 ∧
      (hyperflower 3 3 2).lapMultiplicity 3 = 1 ∧
      (hyperflower 3 3 2).lapMultiplicity 1 = 2 ∧
      (hyperflower 3 3 2).lapMultiplicity 0 = 2 ∧
      (hyperflower 3 3 2).strongChromNum = 3 := by
  have h1 := ex_hyperflower_spectrum (c := 3) (p := 3) (k := 1) (by decide) (by decide) (by decide)
  have h2 := ex_hyperflower_spectrum (c := 3) (p := 3) (k := 2) (by decide) (by decide) (by decide)
  have hs1 := ex_hyperflower_strongChromNum_sharp (c := 3) (p := 3) (k := 1)
    (by decide) (by decide) (by decide)
  have hs2 := ex_hyperflower_strongChromNum_sharp (c := 3) (p := 3) (k := 2)
    (by decide) (by decide) (by decide)
  norm_num at h1 h2
  exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2, hs1.2.2.1, h2.2.1, h2.2.2.1, h2.2.2.2, hs2.2.2.1⟩

/-- Concrete `λ₁ > 0` sharpness witness on `completeEquipartiteUniform 3 2 4`: `λ₁ = 1 / 3 > 0`,
`λ_N = 3`, `m(3) = 1`, `m(1) = 4`, `m(1 / 3) = 3`, `strongChromNum = 4`, and
`(strongChromNum.toNat : ℝ) = (λ_N - λ₁) / min (λ_N - 1) (1 - λ₁)`. -/
theorem completeEquipartiteUniform_pos_smallestLapEig_witness :
    let Γ := completeEquipartiteUniform 3 2 4
    0 < Γ.smallestLapEig ∧
      Γ.smallestLapEig = 1 / 3 ∧
      Γ.largestLapEig = 3 ∧
      Γ.lapMultiplicity 3 = 1 ∧
      Γ.lapMultiplicity 1 = 4 ∧
      Γ.lapMultiplicity (1 / 3) = 3 ∧
      Γ.strongChromNum = 4 ∧
      (Γ.strongChromNum.toNat : ℝ) =
        (Γ.largestLapEig - Γ.smallestLapEig) /
          min (Γ.largestLapEig - 1) (1 - Γ.smallestLapEig) := by
  intro Γ
  have hspec := prop_spectrum_completeEquipartiteUniform (c := 3) (s := 2) (k := 4)
    (by decide) (by decide) (by decide)
  have hsharp := cor_completeEquipartiteUniform_sharp (c := 3) (s := 2) (k := 4)
    (by decide) (by decide) (by decide)
  have hpos : 0 < Γ.smallestLapEig := hsharp.2.2.2.2 (by decide)
  norm_num at hspec hsharp
  exact ⟨hpos, hsharp.1, hsharp.2.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2,
    hsharp.2.2.1, hsharp.2.2.2.1⟩

end Section32Witnesses

end Papers.arxiv_2506_17659
