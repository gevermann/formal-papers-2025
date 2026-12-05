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
public import Papers.arxiv_2506_17659.Background
public import Papers.arxiv_2506_17659.Defs

/-!
# Spectral Bounds and Equality Characterization for `q`-Tailored Colorings (Section 4.2)

Formalization of Section 4.2 (`\label{subsec:q-tailored}`, lines 993–1065) of Lies Beers and
Raffaella Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph
colorings"* (`arXiv:2506.17659`, `hypergraphs.tex`), built on
`PaperLib.Combinatorics.Hypergraph` and `Papers.arxiv_2506_17659.{Defs,Background}`.

## Main declarations

- **Rayleigh-quotient identities on `1` and `colorDiffIndicator`**:
  `Papers.arxiv_2506_17659.rayleighQuotient_one_eq_uniform`,
  `Papers.arxiv_2506_17659.rayleighQuotient_colorDiffIndicator`.
- **`q`-tailored spectral lower bound and sharpness**:
  `Papers.arxiv_2506_17659.thm_q_tailored_linear`,
  `Papers.arxiv_2506_17659.thm_q_tailored`,
  `Papers.arxiv_2506_17659.thm_q_tailored_sharp_top`,
  `Papers.arxiv_2506_17659.hyperflower_smallestLapEig_eq_zero`,
  `Papers.arxiv_2506_17659.thm_q_tailored_sharp_div`.
- **Equality-case characterization and non-vacuity witness**:
  `Papers.arxiv_2506_17659.cor_q_tailored_sum_eq`,
  `Papers.arxiv_2506_17659.cor_q_tailored`,
  `Papers.arxiv_2506_17659.cor_q_tailored_witness`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 4.2 (lines 993–1065):
- Recall of `def:q-tailored1` and `d`-proper reduction (L999–1008):
  `Papers.arxiv_2506_17659.IsQTailoredColoring`,
  `Papers.arxiv_2506_17659.qTailoredChromNum`,
  `Papers.arxiv_2506_17659.isDProperColoring_isQTailoredColoring`,
  `Papers.arxiv_2506_17659.qTailoredChromNum_sub_one_le_dProper`.
- `\label{thm:q-tailored}` and proof (L1025–1052):
  `rayleighQuotient_one_eq_uniform`, `rayleighQuotient_colorDiffIndicator`,
  `thm_q_tailored_linear`, `thm_q_tailored`, `thm_q_tailored_sharp_top`,
  `hyperflower_smallestLapEig_eq_zero`, `thm_q_tailored_sharp_div`.
- `\label{cor:q-tailored}` (L1054–1063) and intended-domain witness:
  `cor_q_tailored_sum_eq`, `cor_q_tailored`, `cor_q_tailored_witness`.

## Formalization Notes

- Positive vertex degrees (`∀ v, 0 < Γ.degree v`), `[Nonempty V]`, and `2 ≤ c` are required so
  `Γ.normLapMatrix` and `Γ.smallestLapEig` are well-defined with `Γ.smallestLapEig < 1`, ensuring
  `0 < q + 1 - Γ.smallestLapEig` across `q ∈ [0, c - 1]`; all unoriented (`Γ.IsUnoriented`,
  covering both all-input and all-output) `c`-uniform hypergraphs are supported.
- In `\label{thm:q-tailored}` (L1030, L1051), sharpness holds at `q = c - 1` on every such
  hypergraph (`thm_q_tailored_sharp_top`) and at `q = d - 1` whenever `1 ≤ d ≤ c - 1` and `d ∣ c`
  on `hyperflower c 2 1` (`thm_q_tailored_sharp_div`), whereas for `q ∈ [(c - 1) / 2, c - 1)`
  (in particular `c = 3, q = 1`), `(c - λ₁) / (q + 1 - λ₁) < 2 ≤ χ^{q-t}` on every unoriented
  `c`-uniform hypergraph with positive degrees (proved in `Errata.lean`).
- In `\label{cor:q-tailored}` (L1054–1063), Part 1 (`∑_{w ∈ V_i} |A_{v,w}| = q deg v`) holds for
  all `q ∈ [0, c - 1]` (`cor_q_tailored_sum_eq`), whereas Part 2 (`g_{ij}` eigenfunctions and
  `λ₁ = ((q + 1) χ^{q-t} - c) / (χ^{q-t} - 1)`) requires `q < c - 1` so that `χ^{q-t} ≥ 2` and
  `χ^{q-t} - 1 > 0` (`cor_q_tailored`; boundary counterexample at `q = c - 1` in `Errata.lean`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

section RayleighIdentities

private lemma adjMatrix_apply_eq_neg_abs_of_isUnoriented {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (v w : V) :
    Γ.adjMatrix v w = -(|Γ.pairAdjCoeff v w| : ℝ) := by
  classical
  by_cases hvw : v = w
  · subst hvw
    rw [adjMatrix_apply_self, pairAdjCoeff_self]
    norm_num
  · have hneg := hu.adjMatrix_apply_of_ne hvw
    have habs : (|Γ.pairAdjCoeff v w| : ℝ) = |Γ.adjMatrix v w| := by
      rw [adjMatrix_apply]
    rw [habs, hneg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma smallestLapEig_lt_one_of_isUnoriented_isUniform {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) :
    Γ.smallestLapEig < 1 := by
  have hmax : Γ.largestLapEig = (c : ℝ) :=
    IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hc
  have hA : Γ.adjMatrix ≠ 0 := fun h0 ↦ by
    have h1 : Γ.largestLapEig = 1 := ((adjMatrix_eq_zero_tfae hdeg).out 1 5).mp h0
    have hc_ge : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc2
    linarith
  exact (smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero hdeg hA).1

private lemma sum_degree_pos {V : Type*} [Fintype V] [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) :
    0 < ∑ v : V, (Γ.degree v : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Finset.sum_pos' (fun v _ ↦ Nat.cast_nonneg _)
    ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (hdeg v₀)⟩

/-- On a nonempty unoriented `c`-uniform hypergraph with positive vertex degrees, the all-ones
test function satisfies `Γ.rayleighQuotient 1 = c` and
`∑_{v, w} |A_{v,w}| = (c - 1) * ∑_v deg(v)` (`\label{eq:fractions}`, L756–757). -/
theorem rayleighQuotient_one_eq_uniform {V : Type*} [Fintype V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) :
    Γ.rayleighQuotient 1 = (c : ℝ) ∧
      (∑ v : V, ∑ w : V, (|Γ.pairAdjCoeff v w| : ℝ)) =
        ((c : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
  classical
  have hone_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact fun h0 ↦ one_ne_zero (congrFun h0 v₀)
  have heig : Γ.normLapMatrix *ᵥ (1 : V → ℝ) = (c : ℝ) • (1 : V → ℝ) :=
    (IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff hdeg hu hc 1).mpr fun _ _ _ ↦ rfl
  have hrq : Γ.rayleighQuotient 1 = (c : ℝ) :=
    rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hone_ne heig
  have hD_eq : Γ.degInner 1 1 = ∑ v : V, (Γ.degree v : ℝ) := by
    rw [degInner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hD_pos : 0 < Γ.degInner 1 1 := hD_eq ▸ sum_degree_pos hdeg
  have hexp := rayleighQuotient_eq_one_sub_adj_div hD_pos
  have hadj : (∑ v : V, ∑ w : V, Γ.adjMatrix v w * (1 : V → ℝ) v * (1 : V → ℝ) w) =
      -(∑ v : V, ∑ w : V, (|Γ.pairAdjCoeff v w| : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [adjMatrix_apply_eq_neg_abs_of_isUnoriented hu v w]
    simp
  rw [hrq, hadj, hD_eq, neg_div, sub_neg_eq_add] at hexp
  refine ⟨hrq, ?_⟩
  have hD_ne : (∑ v : V, (Γ.degree v : ℝ)) ≠ 0 := (sum_degree_pos hdeg).ne'
  have hsub : ((c : ℝ) - 1) =
      (∑ v : V, ∑ w : V, (|Γ.pairAdjCoeff v w| : ℝ)) / ∑ v : V, (Γ.degree v : ℝ) := by
    linarith
  exact ((eq_div_iff hD_ne).mp hsub).symm

private noncomputable def classDegSum {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (col : V → α) (i : α) : ℝ :=
  ∑ v : V, if col v = i then (Γ.degree v : ℝ) else 0

private noncomputable def classPairWeight {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (col : V → α) (i j : α) : ℝ :=
  ∑ v : V, ∑ w : V, if col v = i ∧ col w = j then (|Γ.pairAdjCoeff v w| : ℝ) else 0

private lemma classPairWeight_comm {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (col : V → α) (i j : α) :
    classPairWeight Γ col i j = classPairWeight Γ col j i := by
  dsimp only [classPairWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : col v = i ∧ col w = j
  · rcases h with ⟨hvi, hwj⟩
    simp only [hvi, hwj, and_self, ↓reduceIte, Γ.pairAdjCoeff_comm v w]
  · have h' : ¬ (col w = j ∧ col v = i) := fun ⟨hwj, hvi⟩ ↦ h ⟨hvi, hwj⟩
    simp [h, h']

private lemma degInner_colorDiffIndicator {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (col : V → α) {i j : α} (hij : i ≠ j) :
    Γ.degInner (colorDiffIndicator col i j) (colorDiffIndicator col i j) =
      classDegSum Γ col i + classDegSum Γ col j := by
  rw [degInner_def, classDegSum, classDegSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvi : col v = i
  · simp [colorDiffIndicator_apply, hvi, hij]
  · by_cases hvj : col v = j
    · simp [colorDiffIndicator_apply, hvj, hij.symm]
    · simp [colorDiffIndicator_apply, hvi, hvj]

private lemma adj_quad_term_colorDiffIndicator {V α : Type*} [Fintype V] [DecidableEq α]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (col : V → α) {i j : α} (hij : i ≠ j)
    (v w : V) :
    -(Γ.adjMatrix v w * colorDiffIndicator col i j v * colorDiffIndicator col i j w) =
      (if col v = i ∧ col w = i then (|Γ.pairAdjCoeff v w| : ℝ) else 0) +
        (if col v = j ∧ col w = j then (|Γ.pairAdjCoeff v w| : ℝ) else 0) -
        (if col v = i ∧ col w = j then (|Γ.pairAdjCoeff v w| : ℝ) else 0) -
        (if col v = j ∧ col w = i then (|Γ.pairAdjCoeff v w| : ℝ) else 0) := by
  rw [adjMatrix_apply_eq_neg_abs_of_isUnoriented hu v w]
  by_cases hvi : col v = i
  · by_cases hwi : col w = i
    · simp [colorDiffIndicator_apply, hvi, hwi, hij]
    · by_cases hwj : col w = j
      · simp [colorDiffIndicator_apply, hvi, hwj, hij, hij.symm]
      · simp [colorDiffIndicator_apply, hvi, hwi, hwj, hij]
  · by_cases hvj : col v = j
    · by_cases hwi : col w = i
      · simp [colorDiffIndicator_apply, hvj, hwi, hij, hij.symm]
      · by_cases hwj : col w = j
        · simp [colorDiffIndicator_apply, hvj, hwj, hij.symm]
        · simp [colorDiffIndicator_apply, hvj, hwi, hwj, hij.symm]
    · simp [colorDiffIndicator_apply, hvi, hvj]

private lemma adj_quad_colorDiffIndicator {V α : Type*} [Fintype V] [DecidableEq α]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (col : V → α) {i j : α} (hij : i ≠ j) :
    -(∑ v : V, ∑ w : V,
        Γ.adjMatrix v w * colorDiffIndicator col i j v * colorDiffIndicator col i j w) =
      classPairWeight Γ col i i + classPairWeight Γ col j j -
        classPairWeight Γ col i j - classPairWeight Γ col j i := by
  rw [← Finset.sum_neg_distrib]
  simp only [classPairWeight]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ adj_quad_term_colorDiffIndicator hu col hij v w

/-- Explicit Rayleigh-quotient formula for `colorDiffIndicator col i j` (`i ≠ j`) on an unoriented
hypergraph (`L796–799`). -/
theorem rayleighQuotient_colorDiffIndicator {V α : Type*} [Fintype V] [DecidableEq α]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    (col : V → α) {i j : α} (hij : i ≠ j) (hwit : ∃ v : V, col v = i ∨ col v = j) :
    Γ.rayleighQuotient (colorDiffIndicator col i j) =
      1 + ((∑ v : V, ∑ w : V, if col v = i ∧ col w = i then (|Γ.pairAdjCoeff v w| : ℝ) else 0) +
          (∑ v : V, ∑ w : V, if col v = j ∧ col w = j then (|Γ.pairAdjCoeff v w| : ℝ) else 0) -
          2 * ∑ v : V, ∑ w : V, if col v = i ∧ col w = j then (|Γ.pairAdjCoeff v w| : ℝ) else 0) /
        ∑ v : V, if col v = i ∨ col v = j then (Γ.degree v : ℝ) else 0 := by
  have hg_ne : colorDiffIndicator col i j ≠ 0 := by
    obtain ⟨v₀, hv₀ | hv₀⟩ := hwit
    · exact fun h0 ↦ one_ne_zero ((colorDiffIndicator_of_eq_left j hv₀).symm.trans (congrFun h0 v₀))
    · exact fun h0 ↦ neg_ne_zero.mpr one_ne_zero
        ((colorDiffIndicator_of_eq_right hij hv₀).symm.trans (congrFun h0 v₀))
  have hpos : 0 < Γ.degInner (colorDiffIndicator col i j) (colorDiffIndicator col i j) := by
    classical exact (degInner_self_pos_iff hdeg _).mpr hg_ne
  rw [rayleighQuotient_eq_one_sub_adj_div hpos, sub_eq_add_neg, ← neg_div,
    adj_quad_colorDiffIndicator hu col hij, degInner_colorDiffIndicator Γ col hij,
    ← classPairWeight_comm Γ col i j]
  congr 2
  · dsimp only [classPairWeight]
    ring
  · rw [classDegSum, classDegSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvi : col v = i
    · simp [hvi, hij]
    · by_cases hvj : col v = j <;> simp [hvi, hvj, hij.symm]

end RayleighIdentities

section SpectralBound

private lemma sum_pairs_classDegSum {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (hk : 1 ≤ k) (col : V → Fin k) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (classDegSum Γ col i + classDegSum Γ col j)) =
      2 * ((k : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
  have hcard : ∀ i : Fin k, ((#(Finset.univ.erase i) : ℕ) : ℝ) = (k : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk, Nat.cast_one]
  have hsum_all : (∑ i : Fin k, classDegSum Γ col i) = ∑ v : V, (Γ.degree v : ℝ) := by
    dsimp only [classDegSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (col v) (fun _ ↦ (Γ.degree v : ℝ))]
    simp
  have h1 : (∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, classDegSum Γ col i) =
      ((k : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
    rw [← hsum_all, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
  have h2 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, classDegSum Γ col j) =
      ((k : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
    have hrow : ∀ i : Fin k, (∑ j ∈ Finset.univ.erase i, classDegSum Γ col j) =
        (∑ v : V, (Γ.degree v : ℝ)) - classDegSum Γ col i := fun i ↦ by
      have := Finset.add_sum_erase Finset.univ (classDegSum Γ col) (Finset.mem_univ i)
      linarith
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_all]
    ring
  simp_rw [Finset.sum_add_distrib]
  linarith

private lemma sum_sameClass_eq_sum_diag {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) :
    (∑ i : Fin k, classPairWeight Γ col i i) =
      ∑ v : V, ∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0 := by
  dsimp only [classPairWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hcw : col w = col v
  · rw [hcw]
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_ite_eq Finset.univ (col v) (fun _ ↦ (|Γ.pairAdjCoeff v w| : ℝ))]
    simp
  · have hfalse : ∀ i : Fin k, ¬ (col v = i ∧ col w = i) :=
      fun _ ⟨hvi, hwi⟩ ↦ hcw (hwi.trans hvi.symm)
    simp [hcw, hfalse]

private lemma sum_all_classPairWeight {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) :
    (∑ i : Fin k, ∑ j : Fin k, classPairWeight Γ col i j) =
      ∑ v : V, ∑ w : V, (|Γ.pairAdjCoeff v w| : ℝ) := by
  dsimp only [classPairWeight]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin k)) (t := Finset.univ (α := V))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single (col v)]
  · rw [Finset.sum_eq_single (col w)]
    · simp only [and_self, ↓reduceIte]
    · intro j _ hj
      exact ite_eq_right fun h ↦ hj h.2.symm
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi h.1.symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_pairs_colorDiffIndicator_diff {V : Type*} [Fintype V]
    [Nonempty V] {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) {k : ℕ} (hk : 1 ≤ k) (col : V → Fin k)
    (hsurj : Function.Surjective col) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (classDegSum Γ col i + classDegSum Γ col j) *
          (1 - Γ.rayleighQuotient (colorDiffIndicator col i j))) =
      2 * (((c : ℝ) - 1) * (∑ v : V, (Γ.degree v : ℝ)) -
        (k : ℝ) * ∑ v : V, ∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) := by
  classical
  have hcard : ∀ i : Fin k, ((#(Finset.univ.erase i) : ℕ) : ℝ) = (k : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk, Nat.cast_one]
  have hterm : ∀ (i : Fin k) {j : Fin k}, j ∈ Finset.univ.erase i →
      (classDegSum Γ col i + classDegSum Γ col j) *
          (1 - Γ.rayleighQuotient (colorDiffIndicator col i j)) =
        classPairWeight Γ col i j + classPairWeight Γ col j i -
          classPairWeight Γ col i i - classPairWeight Γ col j j := fun i {j} hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    obtain ⟨vi, hvi⟩ := hsurj i
    have hg_ne : colorDiffIndicator col i j ≠ 0 :=
      fun h0 ↦ one_ne_zero ((colorDiffIndicator_of_eq_left j hvi).symm.trans (congrFun h0 vi))
    have hpos : 0 < Γ.degInner (colorDiffIndicator col i j) (colorDiffIndicator col i j) :=
      (degInner_self_pos_iff hdeg _).mpr hg_ne
    have hden := degInner_colorDiffIndicator Γ col hij
    have hden_ne : classDegSum Γ col i + classDegSum Γ col j ≠ 0 := (hden ▸ hpos).ne'
    have hquad := adj_quad_colorDiffIndicator hu col hij
    rw [rayleighQuotient_eq_one_sub_adj_div hpos, sub_sub_cancel, hden,
      mul_div_cancel₀ _ hden_ne]
    linarith
  have hcongr : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (classDegSum Γ col i + classDegSum Γ col j) *
          (1 - Γ.rayleighQuotient (colorDiffIndicator col i j))) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (classPairWeight Γ col i j + classPairWeight Γ col j i -
          classPairWeight Γ col i i - classPairWeight Γ col j j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hj
  rw [hcongr]
  have hoff1 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, classPairWeight Γ col i j) =
      (∑ v : V, ∑ w : V, (|Γ.pairAdjCoeff v w| : ℝ)) -
        ∑ i : Fin k, classPairWeight Γ col i i := by
    have hrow : ∀ i : Fin k, (∑ j ∈ Finset.univ.erase i, classPairWeight Γ col i j) =
        (∑ j : Fin k, classPairWeight Γ col i j) - classPairWeight Γ col i i := fun i ↦ by
      have := Finset.add_sum_erase Finset.univ (classPairWeight Γ col i) (Finset.mem_univ i)
      linarith
    simp_rw [hrow, Finset.sum_sub_distrib, sum_all_classPairWeight]
  have hoff2 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, classPairWeight Γ col j i) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, classPairWeight Γ col i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ classPairWeight_comm Γ col j i
  have hdiag1 : (∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, classPairWeight Γ col i i) =
      ((k : ℝ) - 1) * ∑ i : Fin k, classPairWeight Γ col i i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
  have hdiag2 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, classPairWeight Γ col j j) =
      ((k : ℝ) - 1) * ∑ i : Fin k, classPairWeight Γ col i i := by
    have hrow : ∀ i : Fin k, (∑ j ∈ Finset.univ.erase i, classPairWeight Γ col j j) =
        (∑ j : Fin k, classPairWeight Γ col j j) - classPairWeight Γ col i i := fun i ↦ by
      have := Finset.add_sum_erase Finset.univ (fun j ↦ classPairWeight Γ col j j)
        (Finset.mem_univ i)
      linarith
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hoff2, hoff1, hdiag1, hdiag2, (rayleighQuotient_one_eq_uniform Γ hdeg hu hc).2,
    sum_sameClass_eq_sum_diag]
  ring

private lemma pair_rayleigh_gap_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {k : ℕ} (col : V → Fin k)
    (hsurj : Function.Surjective col) (i : Fin k) {j : Fin k} (hj : j ∈ Finset.univ.erase i) :
    0 ≤ (classDegSum Γ col i + classDegSum Γ col j) *
      (Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig) := by
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  obtain ⟨vi, hvi⟩ := hsurj i
  have hg_ne : colorDiffIndicator col i j ≠ 0 :=
    fun h0 ↦ one_ne_zero ((colorDiffIndicator_of_eq_left j hvi).symm.trans (congrFun h0 vi))
  have hpos : 0 < classDegSum Γ col i + classDegSum Γ col j := by
    rw [← degInner_colorDiffIndicator Γ col hij]
    exact (degInner_self_pos_iff hdeg _).mpr hg_ne
  exact mul_nonneg hpos.le (sub_nonneg.mpr (Γ.smallestLapEig_le_rayleighQuotient hdeg hg_ne))

private lemma one_le_qTailoredChromNum_toNat {V : Type*} [Fintype V] [Nonempty V]
    (Γ : OrientedHypergraph V) {q : ℝ} (hq0 : 0 ≤ q) :
    1 ≤ (qTailoredChromNum Γ q).toNat := by
  have hfin : qTailoredChromNum Γ q ≠ ⊤ := qTailoredChromNum_ne_top_of_fintype Γ hq0
  have hpos : 0 < qTailoredChromNum Γ q := qTailoredChromNum_pos_of_nonempty Γ q
  rw [← ENat.natCast_toNat hfin] at hpos
  exact Nat.cast_pos.mp hpos

/-- Linear spectral inequality (`L1044–1046` in the proof of `\label{thm:q-tailored}`):
for an unoriented `c`-uniform hypergraph on nonempty `V` with positive vertex degrees and `0 ≤ q`,
`c ≤ 1 + (χ^{q-t} - 1) (1 - λ₁) + q * χ^{q-t}`. -/
theorem thm_q_tailored_linear {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) {q : ℝ} (hq0 : 0 ≤ q) :
    (c : ℝ) ≤ 1 + (((qTailoredChromNum Γ q).toNat : ℝ) - 1) * (1 - Γ.smallestLapEig) +
      q * ((qTailoredChromNum Γ q).toNat : ℝ) := by
  let k : ℕ := (qTailoredChromNum Γ q).toNat
  have hk : 1 ≤ k := one_le_qTailoredChromNum_toNat Γ hq0
  obtain ⟨col, hcol, hsurj⟩ := exists_isQTailoredColoring_fin_qTailoredChromNum Γ hq0
  have hgap : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (classDegSum Γ col i + classDegSum Γ col j) *
        (Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      pair_rayleigh_gap_nonneg hdeg col hsurj i hj
  have hdiff_eq :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (classDegSum Γ col i + classDegSum Γ col j) *
            (Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig)) =
        (1 - Γ.smallestLapEig) *
          (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (classDegSum Γ col i + classDegSum Γ col j)) -
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (classDegSum Γ col i + classDegSum Γ col j) *
            (1 - Γ.rayleighQuotient (colorDiffIndicator col i j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff_eq, sum_pairs_classDegSum Γ hk col,
    sum_pairs_colorDiffIndicator_diff hdeg hu hc hk col hsurj] at hgap
  have hsame_le :
      (∑ v : V, ∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) ≤
        q * ∑ v : V, (Γ.degree v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦ (isQTailoredColoring_iff.mp hcol) v
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul : (((c : ℝ) - 1) - (((k : ℝ) - 1) * (1 - Γ.smallestLapEig) + q * (k : ℝ))) *
      ∑ v : V, (Γ.degree v : ℝ) ≤ 0 := by
    have hkx := mul_le_mul_of_nonneg_left hsame_le hk_nonneg
    nlinarith
  have hD_pos : 0 < ∑ v : V, (Γ.degree v : ℝ) := sum_degree_pos hdeg
  have hle0 : ((c : ℝ) - 1) - (((k : ℝ) - 1) * (1 - Γ.smallestLapEig) + q * (k : ℝ)) ≤ 0 :=
    nonpos_of_mul_nonpos_left hmul hD_pos
  linarith

/-- **Spectral lower bound for `q`-tailored colorings (`\label{thm:q-tailored}`, L1025–1031)**:
for an unoriented `c`-uniform hypergraph on nonempty `V` with `2 ≤ c`, positive vertex degrees,
and `q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1)`,
`(c - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig) ≤ (qTailoredChromNum Γ q).toNat`. -/
theorem thm_q_tailored {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1)) :
    ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig) ≤
      ((qTailoredChromNum Γ q).toNat : ℝ) := by
  have hlt1 : Γ.smallestLapEig < 1 :=
    smallestLapEig_lt_one_of_isUnoriented_isUniform hdeg hu hc hc2
  have hden : 0 < q + 1 - Γ.smallestLapEig := by linarith [hq.1]
  have hlin := thm_q_tailored_linear Γ hdeg hu hc hq.1
  rw [div_le_iff₀ hden]
  linarith

/-- **Top-endpoint sharpness of `\label{thm:q-tailored}`**: at `q = (c : ℝ) - 1`, equality holds on
every nonempty unoriented `c`-uniform hypergraph with `2 ≤ c` and positive vertex degrees
(`χ^{(c-1)-t}(Γ) = 1`). -/
theorem thm_q_tailored_sharp_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) :
    qTailoredChromNum Γ ((c : ℝ) - 1) = 1 ∧
      ((qTailoredChromNum Γ ((c : ℝ) - 1)).toNat : ℝ) =
        ((c : ℝ) - Γ.smallestLapEig) / (((c : ℝ) - 1) + 1 - Γ.smallestLapEig) := by
  have h1 : qTailoredChromNum Γ ((c : ℝ) - 1) = 1 :=
    qTailoredChromNum_sub_one_eq_one hu hc (by omega)
  have hlt1 : Γ.smallestLapEig < 1 :=
    smallestLapEig_lt_one_of_isUnoriented_isUniform hdeg hu hc hc2
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc2
  have hne : (c : ℝ) - Γ.smallestLapEig ≠ 0 := by linarith
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [ENat.toNat_one, Nat.cast_one, sub_add_cancel]
  exact (div_self hne).symm

/-- For every `2 ≤ c`, the `2`-petal `c`-uniform hyperflower `hyperflower c 2 1` has smallest
normalized Laplacian eigenvalue `0`. -/
theorem hyperflower_smallestLapEig_eq_zero {c : ℕ} (hc2 : 2 ≤ c) :
    (hyperflower c 2 1).smallestLapEig = 0 := by
  set Γ := hyperflower c 2 1
  have hkc : 1 < c := by omega
  have hdeg : ∀ v : Fin 1 ⊕ (Fin 2 × Fin (c - 1)), 0 < Γ.degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl 2 hkc i]; decide
    · rw [degree_hyperflower_inr c 2 1 j m]; decide
  let m₀ : Fin (c - 1) := ⟨0, by omega⟩
  let f : Fin 1 ⊕ (Fin 2 × Fin (c - 1)) → ℝ := fun
    | Sum.inl _ => 1
    | Sum.inr (_, m) => if m = m₀ then -1 else 0
  have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl 0))
  have hall_in := isAllInput_iff_forall_mem.mp (hyperflower_isAllInput c 2 1)
  have hedge_zero : ∀ e : Γ.Edge,
      (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set _) : ℤ) : ℝ) * f v) = 0 := fun e ↦ by
    have he_mem : (e.1 : Set _) ∈ Γ.edges := mem_edgeFinset.mp e.2
    obtain ⟨j, hj⟩ := he_mem
    have he_eq : e.1 = hyperflowerEdgeFinset c 2 1 j := Finset.coe_injective hj.symm
    have hdisj : Disjoint
        (Finset.univ.image (Sum.inl : Fin 1 → Fin 1 ⊕ (Fin 2 × Fin (c - 1))))
        (Finset.univ.image fun m : Fin (c - 1) ↦ Sum.inr (j, m)) := by
      rw [Finset.disjoint_left]; simp
    have hpetal : hyperflowerEdgeFinset c 2 1 j =
        (Finset.univ.image Sum.inl) ∪
          (Finset.univ.image fun m : Fin (c - 1) ↦ Sum.inr (j, m)) := by
      ext (i | ⟨j', m⟩)
      · simp [Fin.eq_zero i]
      · simp [eq_comm]
    have horient : ∀ v ∈ e.1, ((Γ.orient v (e.1 : Set _) : ℤ) : ℝ) = -1 := fun v hv ↦ by
      rw [isInput_iff.mp (hall_in _ (mem_edgeFinset.mp e.2) v (Finset.mem_coe.mpr hv))]
      norm_num
    calc (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set _) : ℤ) : ℝ) * f v)
        = ∑ v ∈ e.1, (-1 : ℝ) * f v := Finset.sum_congr rfl fun v hv ↦ by rw [horient v hv]
      _ = ∑ v ∈ hyperflowerEdgeFinset c 2 1 j, (-1 : ℝ) * f v := by rw [he_eq]
      _ = (∑ i : Fin 1, (-1 : ℝ) * f (Sum.inl i)) +
            ∑ m : Fin (c - 1), (-1 : ℝ) * f (Sum.inr (j, m)) := by
          rw [hpetal, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
            Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2)]
      _ = -1 + 1 := by
          congr 1
          · simp [f]
          · rw [Finset.sum_eq_single m₀]
            · simp [f]
            · intro m _ hm; simp [f, hm]
            · exact fun h ↦ absurd (Finset.mem_univ m₀) h
      _ = 0 := by ring
  have hrq0 : Γ.rayleighQuotient f = 0 := by
    rw [rayleighQuotient_def,
      Finset.sum_eq_zero (fun e _ ↦ by rw [hedge_zero e, zero_pow two_ne_zero]), zero_div]
  exact le_antisymm
    ((Γ.smallestLapEig_le_rayleighQuotient hdeg hf_ne).trans_eq hrq0)
    Γ.smallestLapEig_nonneg

/-- **Divisibility sharpness of `\label{thm:q-tailored}` (`L1051`)**: for every `2 ≤ c` and every
integer divisor `d ∣ c` with `1 ≤ d ≤ c - 1`, setting `q = (d : ℝ) - 1`, the `c`-uniform
hyperflower `hyperflower c 2 1` satisfies `λ₁ = 0`, `χ^{(d-1)-t} = c / d`, and attains exact
equality in `\label{thm:q-tailored}`. -/
theorem thm_q_tailored_sharp_div {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc_le : d ≤ c - 1)
    (hdc : d ∣ c) :
    let Γ := hyperflower c 2 1
    Γ.IsAllInput ∧ Γ.IsUniform c ∧ (∀ v, 0 < Γ.degree v) ∧
      ((d : ℝ) - 1) ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1) ∧
      Γ.smallestLapEig = 0 ∧
      qTailoredChromNum Γ ((d : ℝ) - 1) = ((c / d : ℕ) : ℕ∞) ∧
      ((qTailoredChromNum Γ ((d : ℝ) - 1)).toNat : ℝ) =
        ((c : ℝ) - Γ.smallestLapEig) / (((d : ℝ) - 1) + 1 - Γ.smallestLapEig) := by
  intro Γ
  have hkc : 1 < c := by omega
  have hdeg : ∀ v : Fin 1 ⊕ (Fin 2 × Fin (c - 1)), 0 < Γ.degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl 2 hkc i]; decide
    · rw [degree_hyperflower_inr c 2 1 j m]; decide
  have hu : Γ.IsUnoriented := (hyperflower_isAllInput c 2 1).isUnoriented
  have hc : Γ.IsUniform c := hyperflower_isUniform 2 (by omega)
  have hq_mem : ((d : ℝ) - 1) ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1) := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd_le : (d : ℝ) ≤ (c : ℝ) - 1 := by
      have := Nat.cast_le (α := ℝ).mpr hdc_le
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this
      exact this
    exact ⟨by linarith, by linarith⟩
  have hlam0 : Γ.smallestLapEig = 0 := hyperflower_smallestLapEig_eq_zero hc2
  have hfin : qTailoredChromNum Γ ((d : ℝ) - 1) ≠ ⊤ :=
    qTailoredChromNum_ne_top_of_fintype Γ hq_mem.1
  have hle_enat : qTailoredChromNum Γ ((d : ℝ) - 1) ≤ ((c / d : ℕ) : ℕ∞) :=
    (qTailoredChromNum_le_dProperChromNum Γ hu hd1).trans_eq
      (hyperflower_dProperChromNum hd1 hdc (by omega) (by decide))
  have hle_nat : (qTailoredChromNum Γ ((d : ℝ) - 1)).toNat ≤ c / d := by
    rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle_enat
    exact hle_enat
  have hge_real := thm_q_tailored Γ hdeg hu hc hc2 hq_mem
  have hdiv_cast : ((c : ℝ) - Γ.smallestLapEig) / (((d : ℝ) - 1) + 1 - Γ.smallestLapEig) =
      ((c / d : ℕ) : ℝ) := by
    rw [hlam0, sub_zero, sub_add_cancel, sub_zero,
      Nat.cast_div hdc (Nat.cast_ne_zero.mpr (by omega))]
  have heq_real : ((qTailoredChromNum Γ ((d : ℝ) - 1)).toNat : ℝ) = ((c / d : ℕ) : ℝ) :=
    le_antisymm (Nat.cast_le.mpr hle_nat) (hdiv_cast ▸ hge_real)
  have heq_nat : (qTailoredChromNum Γ ((d : ℝ) - 1)).toNat = c / d :=
    Nat.cast_injective heq_real
  have heq_enat : qTailoredChromNum Γ ((d : ℝ) - 1) = ((c / d : ℕ) : ℕ∞) := by
    rw [← heq_nat, ENat.natCast_toNat hfin]
  exact ⟨hyperflower_isAllInput c 2 1, hc, hdeg, hq_mem, hlam0, heq_enat,
    heq_real.trans hdiv_cast.symm⟩

end SpectralBound

section EqualityCharacterization

private lemma surjective_of_isQTailoredColoring_qTailoredChromNum {V : Type*} [Fintype V]
    [Nonempty V] {Γ : OrientedHypergraph V} {q : ℝ} (hq0 : 0 ≤ q)
    {col : V → Fin (qTailoredChromNum Γ q).toNat} (hcol : IsQTailoredColoring Γ q col) :
    Function.Surjective col := by
  classical
  let k : ℕ := (qTailoredChromNum Γ q).toNat
  have hk : 1 ≤ k := one_le_qTailoredChromNum_toNat Γ hq0
  have hfin : qTailoredChromNum Γ q ≠ ⊤ := qTailoredChromNum_ne_top_of_fintype Γ hq0
  by_contra hnot
  rw [Function.Surjective] at hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hcard : Fintype.card {x : Fin k // x ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqv : {x : Fin k // x ≠ i₀} ≃ Fin (k - 1) :=
    Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin (k - 1)).symm)
  let col' : V → Fin (k - 1) := fun v ↦ eqv ⟨col v, hi₀ v⟩
  have hcol' : IsQTailoredColoring Γ q col' := by
    rw [isQTailoredColoring_iff]
    intro v
    have hsame : ∀ w : V, (col' w = col' v) ↔ (col w = col v) := fun w ↦
      ⟨fun h ↦ congrArg Subtype.val (eqv.injective h),
        fun h ↦ congrArg eqv (Subtype.ext h)⟩
    simpa only [hsame] using (isQTailoredColoring_iff.mp hcol) v
  have hle : qTailoredChromNum Γ q ≤ ((k - 1 : ℕ) : ℕ∞) :=
    QTailoredColorable.qTailoredChromNum_le
      ((qTailoredColorable_iff Γ q (k - 1)).mpr ⟨col', hcol'⟩)
  rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle
  omega

private lemma eq_case_squeezed_sums {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1))
    (heq : ((qTailoredChromNum Γ q).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig))
    {col : V → Fin (qTailoredChromNum Γ q).toNat} (hcol : IsQTailoredColoring Γ q col) :
    (∑ v : V, ∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
        q * (∑ v : V, (Γ.degree v : ℝ)) ∧
      (∑ i : Fin (qTailoredChromNum Γ q).toNat, ∑ j ∈ Finset.univ.erase i,
          (classDegSum Γ col i + classDegSum Γ col j) *
            (Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig)) = 0 := by
  let k : ℕ := (qTailoredChromNum Γ q).toNat
  have hk : 1 ≤ k := one_le_qTailoredChromNum_toNat Γ hq.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsurj : Function.Surjective col :=
    surjective_of_isQTailoredColoring_qTailoredChromNum hq.1 hcol
  have hlt1 : Γ.smallestLapEig < 1 :=
    smallestLapEig_lt_one_of_isUnoriented_isUniform hdeg hu hc hc2
  have hden : 0 < q + 1 - Γ.smallestLapEig := by linarith [hq.1]
  have hlin_eq : ((c : ℝ) - 1) =
      ((k : ℝ) - 1) * (1 - Γ.smallestLapEig) + q * (k : ℝ) := by
    have hm := (eq_div_iff hden.ne').mp heq
    linarith
  set S_gap := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (classDegSum Γ col i + classDegSum Γ col j) *
        (Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig)
  set W_same := ∑ v : V, ∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0
  set D_tot := ∑ v : V, (Γ.degree v : ℝ)
  have hgap_nonneg : 0 ≤ S_gap :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      pair_rayleigh_gap_nonneg hdeg col hsurj i hj
  have hsame_le : W_same ≤ q * D_tot := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ ↦ (isQTailoredColoring_iff.mp hcol) v
  have hident : S_gap =
      2 * ((k : ℝ) - 1) * (1 - Γ.smallestLapEig) * D_tot -
        2 * (((c : ℝ) - 1) * D_tot - (k : ℝ) * W_same) := by
    have hdiff_eq : S_gap =
        (1 - Γ.smallestLapEig) *
          (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (classDegSum Γ col i + classDegSum Γ col j)) -
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (classDegSum Γ col i + classDegSum Γ col j) *
            (1 - Γ.rayleighQuotient (colorDiffIndicator col i j)) := by
      dsimp only [S_gap]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff_eq, sum_pairs_classDegSum Γ hk col,
      sum_pairs_colorDiffIndicator_diff hdeg hu hc hk col hsurj]
    ring
  rw [hlin_eq] at hident
  have hident' : S_gap + 2 * (k : ℝ) * (q * D_tot - W_same) = 0 := by linarith
  have hterm2_nonneg : 0 ≤ 2 * (k : ℝ) * (q * D_tot - W_same) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsame_le)
  have hgap_zero : S_gap = 0 := by linarith
  have hprod_zero : (k : ℝ) * (q * D_tot - W_same) = 0 := by linarith
  have hdiff_zero : q * D_tot - W_same = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left hk_pos.ne'
  exact ⟨by linarith, hgap_zero⟩

/-- **Part 1 of `\label{cor:q-tailored}` (`L1055–1058`)**: for all
`q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1)`, if equality holds in `\label{thm:q-tailored}`, then for every
optimal `q`-tailored coloring `col : V → Fin (qTailoredChromNum Γ q).toNat` and every vertex `v`,
`∑_{w : col w = col v} |A_{v,w}| = q * deg(v)`. -/
theorem cor_q_tailored_sum_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1))
    (heq : ((qTailoredChromNum Γ q).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig))
    {col : V → Fin (qTailoredChromNum Γ q).toNat} (hcol : IsQTailoredColoring Γ q col)
    (v : V) :
    (∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
      q * (Γ.degree v : ℝ) := by
  have htot := (eq_case_squeezed_sums hdeg hu hc hc2 hq heq hcol).1
  have hsum_zero : ∑ u : V,
      (q * (Γ.degree u : ℝ) -
        ∑ w : V, if col w = col u then (|Γ.pairAdjCoeff u w| : ℝ) else 0) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot, sub_self]
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    sub_nonneg.mpr ((isQTailoredColoring_iff.mp hcol) u)).mp hsum_zero v (Finset.mem_univ v)
  linarith

/-- **Equality characterization for `q`-tailored colorings (`\label{cor:q-tailored}`, L1054–1063)**:
for `q ∈ Set.Ico (0 : ℝ) ((c : ℝ) - 1)`, if equality holds in `\label{thm:q-tailored}`, then
`2 ≤ (qTailoredChromNum Γ q).toNat`,
`λ₁ = ((q + 1) * χ^{q-t} - c) / (χ^{q-t} - 1)`,
`χ^{q-t} - 1 ≤ Γ.lapMultiplicity λ₁`, and for every `q`-tailored coloring
`col : V → Fin (qTailoredChromNum Γ q).toNat`, every vertex `v` attains exact same-color weight
`q * deg(v)` and every distinct pair `i ≠ j` yields a nonzero `λ₁`-eigenfunction
`colorDiffIndicator col i j` of `Γ.normLapMatrix`. -/
theorem cor_q_tailored {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) ((c : ℝ) - 1))
    (heq : ((qTailoredChromNum Γ q).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig)) :
    2 ≤ (qTailoredChromNum Γ q).toNat ∧
      Γ.smallestLapEig =
        ((q + 1) * ((qTailoredChromNum Γ q).toNat : ℝ) - (c : ℝ)) /
          (((qTailoredChromNum Γ q).toNat : ℝ) - 1) ∧
      (qTailoredChromNum Γ q).toNat - 1 ≤ Γ.lapMultiplicity Γ.smallestLapEig ∧
      ∀ col : V → Fin (qTailoredChromNum Γ q).toNat, IsQTailoredColoring Γ q col →
        (∀ v : V,
          (∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
            q * (Γ.degree v : ℝ)) ∧
        ∀ i j : Fin (qTailoredChromNum Γ q).toNat, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
              Γ.smallestLapEig • colorDiffIndicator col i j := by
  let k : ℕ := (qTailoredChromNum Γ q).toNat
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hk2 : 2 ≤ k := two_le_qTailoredChromNum hu hc ⟨v₀, hdeg v₀⟩ hq.1 hq.2
  have hq_icc : q ∈ Set.Icc (0 : ℝ) ((c : ℝ) - 1) := ⟨hq.1, hq.2.le⟩
  have hlt1 : Γ.smallestLapEig < 1 :=
    smallestLapEig_lt_one_of_isUnoriented_isUniform hdeg hu hc hc2
  have hden : 0 < q + 1 - Γ.smallestLapEig := by linarith [hq.1]
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
    linarith
  have hlam_eq : Γ.smallestLapEig = ((q + 1) * (k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1) := by
    have hm := (eq_div_iff hden.ne').mp heq
    rw [eq_div_iff hk_sub_pos.ne']
    linarith
  have hfor_col : ∀ col : V → Fin k, IsQTailoredColoring Γ q col →
      (∀ v : V,
        (∑ w : V, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
          q * (Γ.degree v : ℝ)) ∧
      ∀ i j : Fin k, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            Γ.smallestLapEig • colorDiffIndicator col i j := fun col hcol ↦ by
    have hsurj := surjective_of_isQTailoredColoring_qTailoredChromNum hq.1 hcol
    have hgap0 := (eq_case_squeezed_sums hdeg hu hc hc2 hq_icc heq hcol).2
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j hj ↦ pair_rayleigh_gap_nonneg hdeg col hsurj i hj).mp hgap0
    refine ⟨cor_q_tailored_sum_eq Γ hdeg hu hc hc2 hq_icc heq hcol, fun i j hij ↦ ?_⟩
    obtain ⟨vi, hvi⟩ := hsurj i
    have hg_ne : colorDiffIndicator col i j ≠ 0 :=
      fun h0 ↦ one_ne_zero ((colorDiffIndicator_of_eq_left j hvi).symm.trans (congrFun h0 vi))
    have hpos : 0 < classDegSum Γ col i + classDegSum Γ col j := by
      rw [← degInner_colorDiffIndicator Γ col hij]
      exact (degInner_self_pos_iff hdeg _).mpr hg_ne
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦
      pair_rayleigh_gap_nonneg hdeg col hsurj i hj').mp (houter i (Finset.mem_univ i))
      j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hrq_sub : Γ.rayleighQuotient (colorDiffIndicator col i j) - Γ.smallestLapEig = 0 :=
      (mul_eq_zero.mp hinner).resolve_left hpos.ne'
    have hrq : Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig :=
      sub_eq_zero.mp hrq_sub
    exact ⟨hg_ne, Γ.normLapMatrix_mulVec_eq_smallestLapEig_of_rayleighQuotient hdeg hg_ne hrq⟩
  obtain ⟨col₀, hcol₀, hsurj₀⟩ := exists_isQTailoredColoring_fin_qTailoredChromNum Γ hq.1
  let i₀ : Fin k := ⟨0, by omega⟩
  have hli := linearIndependent_colorDiffIndicator hsurj₀ i₀
  have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqv := Fintype.equivOfCardEq (hcard_sub.trans (Fintype.card_fin (k - 1)).symm)
  have hmult : k - 1 ≤ Γ.lapMultiplicity Γ.smallestLapEig :=
    Γ.finrank_le_lapMultiplicity_of_linearIndependent hdeg
      (hli.comp eqv.symm eqv.symm.injective)
      (fun t ↦ ((hfor_col col₀ hcol₀).2 i₀ (eqv.symm t).1 (eqv.symm t).2.symm).2)
  exact ⟨hk2, hlam_eq, hmult, hfor_col⟩

/-- Concrete non-vacuity witness for `\label{thm:q-tailored}` and `\label{cor:q-tailored}` on
`hyperflower 4 2 1` (`c = 4`, `d = 2`, `q = 1`): all hypotheses hold jointly with `λ₁ = 0`,
`χ^{1-t} = 2`, `1 ≤ m_V(0)`, and an explicit `1`-tailored `2`-coloring yielding a nonzero
`0`-eigenfunction `colorDiffIndicator col 0 1`. -/
theorem cor_q_tailored_witness :
    let Γ := hyperflower 4 2 1
    Γ.IsAllInput ∧ Γ.IsUniform 4 ∧ (∀ v, 0 < Γ.degree v) ∧
      (1 : ℝ) ∈ Set.Ico (0 : ℝ) ((4 : ℝ) - 1) ∧
      Γ.smallestLapEig = 0 ∧
      (qTailoredChromNum Γ 1).toNat = 2 ∧
      ((qTailoredChromNum Γ 1).toNat : ℝ) =
        ((4 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) ∧
      1 ≤ Γ.lapMultiplicity 0 ∧
      ∃ col : Fin 1 ⊕ (Fin 2 × Fin 3) → Fin (qTailoredChromNum Γ 1).toNat,
        IsQTailoredColoring Γ 1 col ∧
        (∀ v, (∑ w, if col w = col v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
          1 * (Γ.degree v : ℝ)) ∧
        ∃ i j : Fin (qTailoredChromNum Γ 1).toNat, i ≠ j ∧
          colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = 0 := by
  intro Γ
  have hsharp := thm_q_tailored_sharp_div (c := 4) (d := 2) (by decide) (by decide) (by decide)
    (by decide)
  dsimp only at hsharp
  rcases hsharp with ⟨hall_in, hc, hdeg, -, hlam0, hq_enat, heq⟩
  have hq1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hq1] at hq_enat heq
  have htoNat : (qTailoredChromNum Γ 1).toNat = 2 := by
    rw [hq_enat]; decide
  have hq_ico : (1 : ℝ) ∈ Set.Ico (0 : ℝ) ((4 : ℝ) - 1) := ⟨by norm_num, by norm_num⟩
  have hcor := cor_q_tailored Γ hdeg hall_in.isUnoriented hc (by decide) hq_ico heq
  rcases hcor with ⟨-, -, hmult, hfor_col⟩
  obtain ⟨col, hcol, -⟩ :=
    exists_isQTailoredColoring_fin_qTailoredChromNum Γ (q := 1) (by norm_num)
  have hcol_props := hfor_col col hcol
  let i₀ : Fin (qTailoredChromNum Γ 1).toNat := ⟨0, by omega⟩
  let j₀ : Fin (qTailoredChromNum Γ 1).toNat := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  obtain ⟨hg_ne, hg_eig⟩ := hcol_props.2 i₀ j₀ hij
  rw [hlam0, zero_smul] at hg_eig
  rw [htoNat, hlam0] at hmult
  exact ⟨hall_in, hc, hdeg, hq_ico, hlam0, htoNat, heq, hmult,
    col, hcol, hcol_props.1, i₀, j₀, hij, hg_ne, hg_eig⟩

end EqualityCharacterization

end Papers.arxiv_2506_17659
