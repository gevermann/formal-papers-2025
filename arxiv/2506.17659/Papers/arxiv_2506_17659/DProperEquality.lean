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

public import Papers.arxiv_2506_17659.DProperColoring

/-!
# Equality Structure and Eigenfunctions for `d`-Proper Colorings (Section 4.1, Part 2)

Formalization of the second half of Section 4.1 (`sec:d-proper`) of Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`, lines 874–992), built on
`Papers.arxiv_2506_17659.DProperColoring`.

## Main declarations

- **Eigenfunction characterization for `{0, m}`-intersecting partitions (`thm:uniformd-proper`,
  L878–943)**:
  `Papers.arxiv_2506_17659.thm_uniform_dProper_eigenvalue_iff`,
  `Papers.arxiv_2506_17659.thm_uniform_dProper`.
- **Sharpness consequences for `d`-proper colorings (`cor:d-propersharp`, L947–969)**:
  `Papers.arxiv_2506_17659.cor_dProperSharp`,
  `Papers.arxiv_2506_17659.cor_dProperSharp_moreover_iff`,
  `Papers.arxiv_2506_17659.cor_dProperSharp_moreover_existential_iff`.
- **Strong vertex coloring specializations (`thm:uniformstrong`, `cor:equality`, L971–990)**:
  `Papers.arxiv_2506_17659.thm_uniform_strong_eigenvalue_iff`,
  `Papers.arxiv_2506_17659.thm_uniform_strong`,
  `Papers.arxiv_2506_17659.cor_equality`.
- **Intended-domain joint non-vacuity and strict-regime witnesses**:
  `Papers.arxiv_2506_17659.complete_three_uniform_four_equality_witness`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 4.1 (lines 874–992):
- `\label{thm:uniformd-proper}`, `\label{eq:assumption}` (L878–943):
  `thm_uniform_dProper_eigenvalue_iff`, `thm_uniform_dProper`.
- `\label{cor:d-propersharp}` (L947–969): `cor_dProperSharp`, `cor_dProperSharp_moreover_iff`,
  `cor_dProperSharp_moreover_existential_iff`.
- `\label{thm:uniformstrong}` (L971–980):
  `thm_uniform_strong_eigenvalue_iff`, `thm_uniform_strong`.
- `\label{cor:equality}` (L982–990): `cor_equality`,
  `complete_three_uniform_four_equality_witness`.

## Formalization Notes

None. (Standing hypergraph conventions `2 ≤ c` and `∀ v, 0 < Γ.degree v` on nonempty finite vertex
sets, together with partition nonemptiness `Function.Surjective col`, are made explicit.)
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

/-! ### 1. Eigenfunctions for `{0, m}`-Intersecting Partitions (`thm:uniformd-proper`) -/

section UniformDProperEigenfunctions

private lemma sum_abs_adjMatrix_class_eq_mul_incCount {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {m k : ℕ} (hu : Γ.IsUnoriented) (col : V → Fin k)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m)
    (v : V) (i : Fin k) :
    (∑ w : V, if col w = i then |Γ.adjMatrix v w| else 0) =
      if col v = i then ((m : ℝ) - 1) * (Γ.degree v : ℝ)
      else (m : ℝ) * (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) := by
  classical
  rw [sum_ite_abs_adjMatrix_eq hu (fun w ↦ col w = i) v]
  by_cases hvi : col v = i
  · simp only [hvi, ↓reduceIte]
    have hterm : ∀ e ∈ Γ.incEdgeFinset v,
        (#((e.erase v).filter fun w ↦ col w = i) : ℝ) = (m : ℝ) - 1 := fun e he ↦ by
      obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he
      have hvmem : v ∈ e.filter fun w ↦ col w = i := Finset.mem_filter.mpr ⟨hve, hvi⟩
      have hcard_m : #(e.filter fun w ↦ col w = i) = m :=
        (hpart e (mem_edgeFinset.mpr heE) i).resolve_left (Finset.card_pos.mpr ⟨v, hvmem⟩).ne'
      have hm1 : 1 ≤ m := hcard_m ▸ Finset.card_pos.mpr ⟨v, hvmem⟩
      have hfilt : (e.erase v).filter (fun w ↦ col w = i) =
          (e.filter fun w ↦ col w = i).erase v := by ext w; simp [and_comm, and_left_comm]
      rw [hfilt, Finset.card_erase_of_mem hvmem, hcard_m, Nat.cast_sub hm1, Nat.cast_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Γ.card_incEdgeFinset v,
      mul_comm]
  · simp only [hvi, ↓reduceIte]
    have hterm : ∀ e ∈ Γ.incEdgeFinset v,
        (#((e.erase v).filter fun w ↦ col w = i) : ℝ) =
          if ∃ w ∈ e, col w = i then (m : ℝ) else 0 := fun e he ↦ by
      obtain ⟨heE, -⟩ := mem_incEdgeFinset.mp he
      have hfilt : (e.erase v).filter (fun w ↦ col w = i) = e.filter (fun w ↦ col w = i) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hwe⟩, hwi⟩ ↦ ⟨hwe, hwi⟩,
          fun ⟨hwe, hwi⟩ ↦ ⟨⟨fun hwv ↦ hvi (hwv ▸ hwi), hwe⟩, hwi⟩⟩
      rw [hfilt]
      split_ifs with hex
      · obtain ⟨w, hwe, hwi⟩ := hex
        have hpos : 0 < #(e.filter fun u ↦ col u = i) :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwe, hwi⟩⟩
        exact_mod_cast (hpart e (mem_edgeFinset.mpr heE) i).resolve_left hpos.ne'
      · push Not at hex
        have hemp : (e.filter fun u ↦ col u = i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun u hu ↦ hex u hu
        simp [hemp]
    rw [Finset.sum_congr rfl hterm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

private lemma normLapMatrix_mulVec_colorDiffIndicator_apply {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} {m k : ℕ} (hu : Γ.IsUnoriented) (hdeg : ∀ v, 0 < Γ.degree v)
    (col : V → Fin k)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m)
    {i j : Fin k} (hij : i ≠ j) (v : V) :
    (Γ.normLapMatrix *ᵥ colorDiffIndicator col i j) v =
      if col v = i then
        (m : ℝ) -
          (m : ℝ) * (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) /
            (Γ.degree v : ℝ)
      else if col v = j then
        (m : ℝ) * (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) /
            (Γ.degree v : ℝ) - (m : ℝ)
      else
        (m : ℝ) *
          ((#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) -
            (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ)) /
          (Γ.degree v : ℝ) := by
  have hdv : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg v).ne'
  rw [normLapMatrix_mulVec_apply _ (hdeg v)]
  have hadj :
      (∑ w : V, Γ.adjMatrix v w * colorDiffIndicator col i j w) =
        -(∑ w : V, if col w = i then |Γ.adjMatrix v w| else 0) +
          ∑ w : V, if col w = j then |Γ.adjMatrix v w| else 0 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [adjMatrix_eq_neg_abs_of_isUnoriented hu v w]
    by_cases hwi : col w = i
    · rw [colorDiffIndicator_of_eq_left j hwi]
      simp [hwi, hij]
    · by_cases hwj : col w = j
      · rw [colorDiffIndicator_of_eq_right hij hwj]
        simp [hwj, hij.symm]
      · rw [colorDiffIndicator_of_ne hwi hwj]
        simp [hwi, hwj]
  rw [hadj, sum_abs_adjMatrix_class_eq_mul_incCount hu col hpart v i,
    sum_abs_adjMatrix_class_eq_mul_incCount hu col hpart v j]
  by_cases hvi : col v = i
  · rw [colorDiffIndicator_of_eq_left j hvi]
    simp only [hvi, hij, ↓reduceIte]
    field_simp [hdv]
    ring
  · by_cases hvj : col v = j
    · rw [colorDiffIndicator_of_eq_right hij hvj]
      simp only [hvj, hij.symm, ↓reduceIte]
      field_simp [hdv]
      ring
    · rw [colorDiffIndicator_of_ne hvi hvj]
      simp only [hvi, hvj, ↓reduceIte]
      field_simp [hdv]
      ring

private lemma dvd_of_isUniform_part {V : Type*} [Fintype V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c m k : ℕ} (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (col : V → Fin k)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m) : m ∣ c := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < #(Γ.incEdgeFinset v₀) := by rw [Γ.card_incEdgeFinset]; exact hdeg v₀
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heF : e ∈ Γ.edgeFinset := mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1
  have hcard : #e = c := hc.card_eq_of_mem_edgeFinset heF
  have hsum : c = ∑ i : Fin k, #(e.filter fun v ↦ col v = i) := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter e (Finset.univ : Finset (Fin k)) col
    have hfilt : (e.filter fun v ↦ col v ∈ (Finset.univ : Finset (Fin k))) = e := by simp
    rw [hfilt, hcard] at hfib
    exact hfib.symm
  rw [hsum]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rcases hpart e heF i with h0 | hm
  · rw [h0]; exact dvd_zero m
  · rw [hm]

private lemma sum_incCount_ne_eq {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {c m k : ℕ} (hc : Γ.IsUniform c) (col : V → Fin k)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m) (v : V) :
    (m : ℝ) * ∑ i ∈ Finset.univ.erase (col v),
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
      ((c : ℝ) - (m : ℝ)) * (Γ.degree v : ℝ) := by
  classical
  have hsum_e : ∀ e ∈ Γ.incEdgeFinset v,
      (m : ℝ) * (∑ i ∈ Finset.univ.erase (col v),
          if ∃ w ∈ e, col w = i then (1 : ℝ) else 0) = (c : ℝ) - (m : ℝ) := fun e he ↦ by
    obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he
    have heF : e ∈ Γ.edgeFinset := mem_edgeFinset.mpr heE
    have hcard_total :
        (c : ℝ) = ∑ i : Fin k, (#(e.filter fun w ↦ col w = i) : ℝ) := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter e (Finset.univ : Finset (Fin k)) col
      have hfilt : (e.filter fun w ↦ col w ∈ (Finset.univ : Finset (Fin k))) = e := by simp
      rw [hfilt, hc.card_eq_of_mem_edgeFinset heF] at hfib
      exact_mod_cast hfib.symm
    have hself : (#(e.filter fun w ↦ col w = col v) : ℝ) = (m : ℝ) := by
      have hpos : 0 < #(e.filter fun w ↦ col w = col v) :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hve, rfl⟩⟩
      exact_mod_cast (hpart e heF (col v)).resolve_left hpos.ne'
    have hother : ∀ i ∈ Finset.univ.erase (col v),
        (m : ℝ) * (if ∃ w ∈ e, col w = i then (1 : ℝ) else 0) =
          (#(e.filter fun w ↦ col w = i) : ℝ) := fun i _ ↦ by
      split_ifs with hex
      · obtain ⟨w, hwe, hwi⟩ := hex
        have hpos : 0 < #(e.filter fun u ↦ col u = i) :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwe, hwi⟩⟩
        rw [mul_one]
        exact_mod_cast ((hpart e heF i).resolve_left hpos.ne').symm
      · push Not at hex
        have hemp : (e.filter fun u ↦ col u = i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun u hu ↦ hex u hu
        simp [hemp]
    rw [Finset.mul_sum, Finset.sum_congr rfl hother]
    have hsplit :=
      Finset.add_sum_erase (Finset.univ : Finset (Fin k))
        (fun i ↦ (#(e.filter fun w ↦ col w = i) : ℝ)) (Finset.mem_univ (col v))
    linarith
  have hLHS :
      (m : ℝ) * ∑ i ∈ Finset.univ.erase (col v),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
        ∑ e ∈ Γ.incEdgeFinset v,
          (m : ℝ) * ∑ i ∈ Finset.univ.erase (col v),
            if ∃ w ∈ e, col w = i then (1 : ℝ) else 0 := by
    have hcast : ∀ i : Fin k,
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
          ∑ e ∈ Γ.incEdgeFinset v, if ∃ w ∈ e, col w = i then (1 : ℝ) else 0 := fun i ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun i _ ↦ hcast i, Finset.sum_comm, Finset.mul_sum]
  rw [hLHS, Finset.sum_congr rfl hsum_e, Finset.sum_const, nsmul_eq_mul, Γ.card_incEdgeFinset v,
    mul_comm]

private lemma card_incEdgeFinset_filter_same_color {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (col : V → α) (v : V) {i : α} (hvi : col v = i) :
    (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) = (Γ.degree v : ℝ) := by
  have hfilt : (Γ.incEdgeFinset v).filter (fun e ↦ ∃ w ∈ e, col w = i) = Γ.incEdgeFinset v :=
    Finset.filter_true_of_mem fun e he ↦ ⟨v, (mem_incEdgeFinset.mp he).2, hvi⟩
  rw [hfilt, Γ.card_incEdgeFinset v]

private lemma colorDiffIndicator_ne_zero_of_surjective {V α : Type*} {col : V → α}
    (hsurj : Function.Surjective col) (i j : α) :
    colorDiffIndicator col i j ≠ 0 := by
  obtain ⟨v, hv⟩ := hsurj i
  intro h0
  exact one_ne_zero ((colorDiffIndicator_of_eq_left j hv).symm.trans (congrFun h0 v))

private lemma thm_uniform_dProper_eigenvalue_iff_aux {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} {c m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    {col : V → Fin k}
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m) :
    (∀ i j : Fin k, i ≠ j →
        Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
          (((m : ℝ) * (k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)) • colorDiffIndicator col i j) ↔
      ∀ (i : Fin k) (v : V),
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
          if col v = i then (Γ.degree v : ℝ)
          else (((c / m : ℕ) : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1) := by
  have hdvd : m ∣ c := dvd_of_isUniform_part hc hdeg col hpart
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hdiv_cast : ((c / m : ℕ) : ℝ) = (c : ℝ) / (m : ℝ) := Nat.cast_div hdvd hm_ne
  constructor
  · intro heig i v
    by_cases hvi : col v = i
    · simp only [hvi, ↓reduceIte]
      exact card_incEdgeFinset_filter_same_color Γ col v hvi
    · simp only [hvi, ↓reduceIte]
      have heq_other : ∀ j ∈ Finset.univ.erase (col v),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) =
            (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) := fun j hj ↦ by
        have hvj : col v ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hji : j = i
        · subst hji; rfl
        · have hv := congrFun (heig j i hji) v
          rw [normLapMatrix_mulVec_colorDiffIndicator_apply hu hdeg col hpart hji v,
            Pi.smul_apply, smul_eq_mul, colorDiffIndicator_of_ne hvj hvi, mul_zero] at hv
          simp only [hvj, hvi, ↓reduceIte] at hv
          have hdv : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg v).ne'
          have hsub0 : (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) -
              (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) = 0 := by
            have := (div_eq_zero_iff.mp hv).resolve_right hdv
            exact (mul_eq_zero.mp this).resolve_left hm_ne
          linarith
      have hsum := sum_incCount_ne_eq hc col hpart v
      rw [Finset.sum_congr rfl heq_other, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ (col v)), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hsum
      rw [hdiv_cast]
      field_simp [hm_ne, hk_ne] at hsum ⊢
      linarith
  · intro hass i j hij
    ext v
    rw [normLapMatrix_mulVec_colorDiffIndicator_apply hu hdeg col hpart hij v,
      Pi.smul_apply, smul_eq_mul]
    have hdv : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg v).ne'
    by_cases hvi : col v = i
    · have hvj : col v ≠ j := hvi ▸ hij
      rw [colorDiffIndicator_of_eq_left j hvi]
      simp only [hvi, ↓reduceIte, mul_one]
      have hj := hass j v
      simp only [hvj, ↓reduceIte, hdiv_cast] at hj
      rw [hj]
      field_simp [hdv, hm_ne, hk_ne]
      ring
    · by_cases hvj : col v = j
      · rw [colorDiffIndicator_of_eq_right hij hvj]
        simp only [hvj, hij.symm, ↓reduceIte]
        have hi := hass i v
        simp only [hvi, ↓reduceIte, hdiv_cast] at hi
        rw [hi]
        field_simp [hdv, hm_ne, hk_ne]
        ring
      · rw [colorDiffIndicator_of_ne hvi hvj]
        simp only [hvi, hvj, ↓reduceIte, mul_zero]
        have hi := hass i v
        have hj := hass j v
        simp only [hvi, hvj, ↓reduceIte] at hi hj
        rw [hi, hj, sub_self, mul_zero, zero_div]

/-- **Theorem (`thm:uniformd-proper`, fixed-eigenvalue equivalence)**:
on an unoriented `c`-uniform hypergraph with positive vertex degrees and a surjective partition
`col : V → Fin k` (`2 ≤ k`) meeting every edge in `0` or `m` vertices (`1 ≤ m`), every
`colorDiffIndicator col i j` (`i ≠ j`) is a nonzero eigenfunction of `Γ.normLapMatrix` with
eigenvalue `((m : ℝ) * k - c) / ((k : ℝ) - 1)` if and only if `\label{eq:assumption}` holds for all
`i : Fin k` and `v : V`. -/
theorem thm_uniform_dProper_eigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    {col : V → Fin k} (hsurj : Function.Surjective col)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m) :
    (∀ i j : Fin k, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            (((m : ℝ) * (k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)) • colorDiffIndicator col i j) ↔
      ∀ (i : Fin k) (v : V),
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
          if col v = i then (Γ.degree v : ℝ)
          else (((c / m : ℕ) : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1) := by
  rw [← thm_uniform_dProper_eigenvalue_iff_aux hm hk hu hc hdeg hpart]
  exact ⟨fun h i j hij ↦ (h i j hij).2,
    fun h i j hij ↦ ⟨colorDiffIndicator_ne_zero_of_surjective hsurj i j, h i j hij⟩⟩

/-- **Theorem (`thm:uniformd-proper`)**: on an unoriented `c`-uniform hypergraph with positive
vertex degrees and a surjective partition `col : V → Fin k` (`2 ≤ k`) meeting every edge in `0` or
`m` vertices (`1 ≤ m`), the functions `colorDiffIndicator col i j` (`i ≠ j`) are nonzero
eigenfunctions of `Γ.normLapMatrix` if and only if `\label{eq:assumption}` holds; moreover,
whenever they are eigenfunctions, their common eigenvalue is necessarily
`((m : ℝ) * k - c) / ((k : ℝ) - 1)`. -/
theorem thm_uniform_dProper {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    {col : V → Fin k} (hsurj : Function.Surjective col)
    (hpart : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = m) :
    ((∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            ∃ μ : ℝ,
              Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) ↔
        ∀ (i : Fin k) (v : V),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
            if col v = i then (Γ.degree v : ℝ)
            else (((c / m : ℕ) : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1)) ∧
      ((∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            ∃ μ : ℝ,
              Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) →
        ∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
              (((m : ℝ) * (k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)) • colorDiffIndicator col i j) := by
  have hiff := thm_uniform_dProper_eigenvalue_iff hm hk hu hc hdeg hsurj hpart
  have hfwd :
      (∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            ∃ μ : ℝ,
              Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) →
        ∀ (i : Fin k) (v : V),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
            if col v = i then (Γ.degree v : ℝ)
            else (((c / m : ℕ) : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1) := by
    intro heig i v
    have hdvd : m ∣ c := dvd_of_isUniform_part hc hdeg col hpart
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : ((k : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hdiv_cast : ((c / m : ℕ) : ℝ) = (c : ℝ) / (m : ℝ) := Nat.cast_div hdvd hm_ne
    by_cases hvi : col v = i
    · simp only [hvi, ↓reduceIte]
      exact card_incEdgeFinset_filter_same_color Γ col v hvi
    · simp only [hvi, ↓reduceIte]
      have heq_other : ∀ j ∈ Finset.univ.erase (col v),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) =
            (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) := fun j hj ↦ by
        have hvj : col v ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hji : j = i
        · subst hji; rfl
        · obtain ⟨-, μ, hμ⟩ := heig j i hji
          have hv := congrFun hμ v
          rw [normLapMatrix_mulVec_colorDiffIndicator_apply hu hdeg col hpart hji v,
            Pi.smul_apply, smul_eq_mul, colorDiffIndicator_of_ne hvj hvi, mul_zero] at hv
          simp only [hvj, hvi, ↓reduceIte] at hv
          have hdv : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg v).ne'
          have hsub0 : (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) -
              (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) = 0 := by
            have := (div_eq_zero_iff.mp hv).resolve_right hdv
            exact (mul_eq_zero.mp this).resolve_left hm_ne
          linarith
      have hsum := sum_incCount_ne_eq hc col hpart v
      rw [Finset.sum_congr rfl heq_other, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ (col v)), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hsum
      rw [hdiv_cast]
      field_simp [hm_ne, hk_ne] at hsum ⊢
      linarith
  exact ⟨⟨hfwd, fun hass i j hij ↦
      ⟨colorDiffIndicator_ne_zero_of_surjective hsurj i j, _, (hiff.mpr hass i j hij).2⟩⟩,
    fun heig ↦ hiff.mpr (hfwd heig)⟩

end UniformDProperEigenfunctions

/-! ### 2. Sharpness Consequences and Strong-Coloring Specializations (`cor:d-propersharp`,
`thm:uniformstrong`, `cor:equality`) -/

section SharpnessCorollaries

/-- **Corollary (`cor:d-propersharp`, equality part)**:
when equality holds in `thm:d-proper` (`2 ≤ c`, `1 ≤ d ≤ c - 1`), every optimal `d`-proper
coloring `col : V → Fin (Γ.dProperChromNum d).toNat` satisfies:
1. every edge meets every color class in `0` or `d` vertices;
2. every `colorDiffIndicator col i j` (`i ≠ j`) is a nonzero `Γ.smallestLapEig`-eigenvector with
   `Γ.smallestLapEig = (d * χ_d - c) / (χ_d - 1)`;
3. for every `i ≠ j` and `v` with `col v = i`, the number of incident edges meeting color class `j`
   equals `(Γ.degree v) * ((c / d) - 1) / (χ_d - 1)`. -/
theorem cor_dProperSharp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (heq : ((Γ.dProperChromNum d).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig))
    (col : V → Fin (Γ.dProperChromNum d).toNat) (hcol : Γ.IsDProperColoring d col) :
    (∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
        #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) ∧
      ((∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
              Γ.smallestLapEig • colorDiffIndicator col i j) ∧
        Γ.smallestLapEig =
          ((d : ℝ) * ((Γ.dProperChromNum d).toNat : ℝ) - (c : ℝ)) /
            (((Γ.dProperChromNum d).toNat : ℝ) - 1)) ∧
      (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j → ∀ v : V, col v = i →
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) =
          (Γ.degree v : ℝ) * (((c / d : ℕ) : ℝ) - 1) /
            (((Γ.dProperChromNum d).toNat : ℝ) - 1)) := by
  have hk2 : 2 ≤ (Γ.dProperChromNum d).toNat :=
    two_le_dProperChromNum_toNat hd1 (by omega) hc hdeg
  have hsurj : Function.Surjective col := surjective_of_isDProperColoring_toNat hd1 hcol
  have hne : ∀ i j : Fin (Γ.dProperChromNum d).toNat, colorDiffIndicator col i j ≠ 0 :=
    colorDiffIndicator_ne_zero_of_surjective hsurj
  obtain ⟨h1, hrq⟩ :=
    dProper_equality_forces_partition_and_rayleigh hc2 hd1 hdc hu hc hdeg heq col hcol
  have hlt1 : Γ.smallestLapEig < 1 := smallestLapEig_lt_one_of_isUniform hc2 hu hc hdeg
  have hd_sub_pos : 0 < (d : ℝ) - Γ.smallestLapEig := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hk_sub_ne : (((Γ.dProperChromNum d).toNat : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (Γ.dProperChromNum d).toNat := by exact_mod_cast hk2
    linarith
  have hlam :
      Γ.smallestLapEig =
        ((d : ℝ) * ((Γ.dProperChromNum d).toNat : ℝ) - (c : ℝ)) /
          (((Γ.dProperChromNum d).toNat : ℝ) - 1) := by
    have hmul := (eq_div_iff hd_sub_pos.ne').mp heq
    rw [eq_div_iff hk_sub_ne]
    linarith
  have h2_eig : ∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
      colorDiffIndicator col i j ≠ 0 ∧
        Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
          Γ.smallestLapEig • colorDiffIndicator col i j := fun i j hij ↦
    ⟨hne i j,
      normLapMatrix_mulVec_eq_smallestLapEig_of_rayleighQuotient hdeg (hne i j) (hrq i j hij)⟩
  have h3_all :=
    (thm_uniform_dProper_eigenvalue_iff hd1 hk2 hu hc hdeg hsurj h1).mp
      (fun i j hij ↦ ⟨hne i j, by rw [← hlam]; exact (h2_eig i j hij).2⟩)
  refine ⟨h1, ⟨h2_eig, hlam⟩, fun i j hij v hvi ↦ ?_⟩
  have hvj : col v ≠ j := hvi ▸ hij
  have hj := h3_all j v
  simp only [hvj, ↓reduceIte] at hj
  rw [hj]
  ring

private lemma surjective_of_part_dProperChromNum {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {d : ℕ} (hd1 : 1 ≤ d)
    (col : V → Fin (Γ.dProperChromNum d).toNat)
    (h1 : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
      #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) :
    Function.Surjective col := by
  refine surjective_of_isDProperColoring_toNat hd1
    ((isDProperColoring_iff_card_filter Γ d col).mpr fun e he i ↦ ?_)
  rcases h1 e he i with h0 | hd <;> omega

/-- **Corollary (`cor:d-propersharp`, "Moreover" clause — explicit eigenvalue form)**:
even without assuming equality in `thm:d-proper`, if a `d`-proper `χ_d`-coloring satisfies
condition (1) (`#(e.filter (col · = i)) ∈ {0, d}`), then every `colorDiffIndicator col i j`
(`i ≠ j`) is a nonzero eigenfunction of eigenvalue `(d * χ_d - c) / (χ_d - 1)` if and only if the
balanced cross-class incidence condition (3) holds. -/
theorem cor_dProperSharp_moreover_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (col : V → Fin (Γ.dProperChromNum d).toNat)
    (h1 : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
      #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) :
    (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            (((d : ℝ) * ((Γ.dProperChromNum d).toNat : ℝ) - (c : ℝ)) /
              (((Γ.dProperChromNum d).toNat : ℝ) - 1)) • colorDiffIndicator col i j) ↔
      (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j → ∀ v : V, col v = i →
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) =
          (Γ.degree v : ℝ) * (((c / d : ℕ) : ℝ) - 1) /
            (((Γ.dProperChromNum d).toNat : ℝ) - 1)) := by
  have hk2 : 2 ≤ (Γ.dProperChromNum d).toNat :=
    two_le_dProperChromNum_toNat hd1 (by omega) hc hdeg
  have hsurj : Function.Surjective col := surjective_of_part_dProperChromNum hd1 col h1
  rw [thm_uniform_dProper_eigenvalue_iff hd1 hk2 hu hc hdeg hsurj h1]
  constructor
  · intro hass i j hij v hvi
    have hvj : col v ≠ j := hvi ▸ hij
    have hj := hass j v
    simp only [hvj, ↓reduceIte] at hj
    rw [hj]; ring
  · intro h3 j v
    by_cases hvj : col v = j
    · simp only [hvj, ↓reduceIte]
      exact card_incEdgeFinset_filter_same_color Γ col v hvj
    · simp only [hvj, ↓reduceIte]
      rw [h3 (col v) j hvj v rfl]
      ring

/-- **Corollary (`cor:d-propersharp`, "Moreover" clause — existential eigenfunction form)**:
under condition (1), all `colorDiffIndicator col i j` (`i ≠ j`) are nonzero eigenfunctions of
`Γ.normLapMatrix` (for some eigenvalues) if and only if condition (3) holds. -/
theorem cor_dProperSharp_moreover_existential_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} {c d : ℕ} (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (col : V → Fin (Γ.dProperChromNum d).toNat)
    (h1 : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
      #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) :
    (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          ∃ μ : ℝ,
            Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) ↔
      (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j → ∀ v : V, col v = i →
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = j) : ℝ) =
          (Γ.degree v : ℝ) * (((c / d : ℕ) : ℝ) - 1) /
            (((Γ.dProperChromNum d).toNat : ℝ) - 1)) := by
  have hk2 : 2 ≤ (Γ.dProperChromNum d).toNat :=
    two_le_dProperChromNum_toNat hd1 (by omega) hc hdeg
  have hsurj : Function.Surjective col := surjective_of_part_dProperChromNum hd1 col h1
  rw [(thm_uniform_dProper hd1 hk2 hu hc hdeg hsurj h1).1,
    ← thm_uniform_dProper_eigenvalue_iff hd1 hk2 hu hc hdeg hsurj h1,
    cor_dProperSharp_moreover_iff hd1 hdc hu hc hdeg col h1]

private lemma two_le_of_isStrongColoring {V : Type*} [Finite V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c k : ℕ} (hc2 : 2 ≤ c) (hc : Γ.IsUniform c)
    (hdeg : ∀ v, 0 < Γ.degree v) {col : V → Fin k} (hstrong : Γ.IsStrongColoring col) :
    2 ≤ k := by
  classical
  cases nonempty_fintype V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < #(Γ.incEdgeFinset v₀) := by rw [Γ.card_incEdgeFinset]; exact hdeg v₀
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  have heE : (e : Set V) ∈ Γ.edges := (mem_incEdgeFinset.mp he).1
  have hec : #e = c := hc.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
  have hinj : Set.InjOn col (e : Set V) := fun u hu v hv hEq ↦ by
    by_contra hne
    exact hstrong (e : Set V) heE hu hv hne hEq
  have hcard : #e ≤ k := by
    calc #e = #(e.image col) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  omega

/-- **Theorem (`thm:uniformstrong`, explicit eigenvalue form)**:
`m = 1` specialization of `thm:uniformd-proper`: for a surjective strong `k`-coloring of an
unoriented `c`-uniform hypergraph (`2 ≤ c`) with positive vertex degrees, the functions
`colorDiffIndicator col i j` (`i ≠ j`) are nonzero eigenfunctions satisfying
`L *ᵥ g_{i,j} = ((k - c) / (k - 1)) • g_{i,j}` if and only if every color `i` and vertex `v`
satisfy `|{e ∋ v : e ∩ V_i ≠ ∅}| = deg v` when `col v = i` and `((c - 1) * deg v) / (k - 1)`
otherwise. -/
theorem thm_uniform_strong_eigenvalue_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c k : ℕ} (hc2 : 2 ≤ c)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    {col : V → Fin k} (hsurj : Function.Surjective col) (hstrong : Γ.IsStrongColoring col) :
    (∀ i j : Fin k, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            (((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)) • colorDiffIndicator col i j) ↔
      ∀ (i : Fin k) (v : V),
        (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
          if col v = i then (Γ.degree v : ℝ)
          else ((c : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1) := by
  have hk : 2 ≤ k := two_le_of_isStrongColoring hc2 hc hdeg hstrong
  have h1 : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = 1 := by
    intro e he i
    have hle : #(e.filter fun w ↦ col w = i) ≤ 1 :=
      (isDProperColoring_iff_card_filter Γ 1 col).mp
        ((isDProperColoring_one_iff_isStrongColoring Γ col).mpr hstrong) e he i
    omega
  simpa only [Nat.cast_one, one_mul, Nat.div_one] using
    thm_uniform_dProper_eigenvalue_iff (m := 1) le_rfl hk hu hc hdeg hsurj h1

/-- **Theorem (`thm:uniformstrong`)**:
`m = 1` specialization of `thm:uniformd-proper` for a surjective strong `k`-coloring of an
unoriented `c`-uniform hypergraph (`2 ≤ c`) with positive vertex degrees. -/
theorem thm_uniform_strong {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c k : ℕ} (hc2 : 2 ≤ c)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    {col : V → Fin k} (hsurj : Function.Surjective col) (hstrong : Γ.IsStrongColoring col) :
    ((∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            ∃ μ : ℝ,
              Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) ↔
        ∀ (i : Fin k) (v : V),
          (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
            if col v = i then (Γ.degree v : ℝ)
            else ((c : ℝ) - 1) * (Γ.degree v : ℝ) / ((k : ℝ) - 1)) ∧
      ((∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            ∃ μ : ℝ,
              Γ.normLapMatrix *ᵥ colorDiffIndicator col i j = μ • colorDiffIndicator col i j) →
        ∀ i j : Fin k, i ≠ j →
          colorDiffIndicator col i j ≠ 0 ∧
            Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
              (((k : ℝ) - (c : ℝ)) / ((k : ℝ) - 1)) • colorDiffIndicator col i j) := by
  have hk : 2 ≤ k := two_le_of_isStrongColoring hc2 hc hdeg hstrong
  have h1 : ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
      #(e.filter fun w ↦ col w = i) = 0 ∨ #(e.filter fun w ↦ col w = i) = 1 := by
    intro e he i
    have hle : #(e.filter fun w ↦ col w = i) ≤ 1 :=
      (isDProperColoring_iff_card_filter Γ 1 col).mp
        ((isDProperColoring_one_iff_isStrongColoring Γ col).mpr hstrong) e he i
    omega
  have hmain := thm_uniform_dProper (m := 1) le_rfl hk hu hc hdeg hsurj h1
  simpa only [Nat.cast_one, one_mul, Nat.div_one] using hmain

/-- **Corollary (`cor:equality`)**:
`d = 1` specialization of `cor:d-propersharp`: if an unoriented `c`-uniform hypergraph (`2 ≤ c`)
with positive vertex degrees attains equality in the strong-coloring spectral bound
`χ = (c - λ₁) / (1 - λ₁)`, then for every optimal strong coloring `col : V → Fin χ`, every vertex
`v` and color `i` satisfy the uniform neighbor-distribution identity
`|{e ∋ v : e ∩ V_i ≠ ∅}| = deg v` if `col v = i` and `((c - 1) * deg v) / (χ - 1)` otherwise. -/
theorem cor_equality {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c : ℕ} (hc2 : 2 ≤ c)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (heq : (Γ.strongChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig))
    (col : V → Fin Γ.strongChromNum.toNat) (hstrong : Γ.IsStrongColoring col) :
    ∀ (i : Fin Γ.strongChromNum.toNat) (v : V),
      (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
        if col v = i then (Γ.degree v : ℝ)
        else ((c : ℝ) - 1) * (Γ.degree v : ℝ) / ((Γ.strongChromNum.toNat : ℝ) - 1) := by
  have hchi : (Γ.dProperChromNum 1).toNat = Γ.strongChromNum.toNat := by
    rw [dProperChromNum_one_eq_strongChromNum]
  let col' : V → Fin (Γ.dProperChromNum 1).toNat := fun v ↦ (col v).cast hchi.symm
  have hcol' : Γ.IsDProperColoring 1 col' := by
    rw [isDProperColoring_one_iff_isStrongColoring]
    exact hstrong.comp_of_injective (Fin.cast_injective hchi.symm)
  have heq' : ((Γ.dProperChromNum 1).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / (((1 : ℕ) : ℝ) - Γ.smallestLapEig) := by
    simpa only [hchi, Nat.cast_one] using heq
  have hcor := cor_dProperSharp hc2 le_rfl (by omega) hu hc hdeg heq' col' hcol'
  intro i v
  by_cases hvi : col v = i
  · simp only [hvi, ↓reduceIte]
    exact card_incEdgeFinset_filter_same_color Γ col v hvi
  · simp only [hvi, ↓reduceIte]
    have hne' : col' v ≠ i.cast hchi.symm := fun h ↦ hvi (Fin.cast_injective hchi.symm h)
    have h3 := hcor.2.2 (col' v) (i.cast hchi.symm) hne' v rfl
    have hfilt_eq :
        ((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col' w = i.cast hchi.symm) =
          (Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i := by
      ext e
      simp only [Finset.mem_filter, col', (Fin.cast_injective hchi.symm).eq_iff]
    rw [hfilt_eq, hchi, Nat.div_one] at h3
    rw [h3]
    ring

end SharpnessCorollaries

/-! ### 3. Joint Non-Vacuity Witness with `λ₁ > 0` -/

section Witnesses

/-- Joint non-vacuity witness for `thm_uniform_strong` and `cor_equality` with strictly positive
smallest eigenvalue `λ₁ = 1 / 3 > 0`: `completeEquipartiteUniform 3 1 4` (`K_4^{(3)}`) is
`3`-uniform, all-input, has positive vertex degrees, strong chromatic number `4`, and smallest
eigenvalue `1 / 3`, attaining equality in `cor_equality` and satisfying `\label{eq:assumption}` on
its canonical strong `4`-coloring. -/
theorem complete_three_uniform_four_equality_witness :
    let Γ := completeEquipartiteUniform 3 1 4
    let col : (Σ _ : Fin 4, Fin 1) → Fin 4 := Sigma.fst
    Γ.IsUnoriented ∧ Γ.IsUniform 3 ∧ (∀ v, 0 < Γ.degree v) ∧
      Γ.strongChromNum.toNat = 4 ∧
      Γ.smallestLapEig = (1 : ℝ) / 3 ∧
      (Γ.strongChromNum.toNat : ℝ) = ((3 : ℝ) - Γ.smallestLapEig) / (1 - Γ.smallestLapEig) ∧
      (∀ i j : Fin 4, i ≠ j →
        colorDiffIndicator col i j ≠ 0 ∧
          Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
            ((1 : ℝ) / 3) • colorDiffIndicator col i j) := by
  let Γ := completeEquipartiteUniform 3 1 4
  let col : (Σ _ : Fin 4, Fin 1) → Fin 4 := Sigma.fst
  have hu : Γ.IsUnoriented := (completeEquipartiteUniform_isAllInput 3 1 4).isUnoriented
  have hc : Γ.IsUniform 3 := completeEquipartiteUniform_isUniform 3 1 4
  have hdeg_eq : ∀ v : Σ _ : Fin 4, Fin 1, Γ.degree v = 3 := fun v ↦ by
    rw [degree_completeEquipartiteUniform (by decide) 1 4 v]; decide
  have hdeg : ∀ v, 0 < Γ.degree v := fun v ↦ by rw [hdeg_eq v]; decide
  have hchi : Γ.strongChromNum.toNat = 4 := by
    rw [completeEquipartiteUniform_strongChromNum (by decide) (by decide) (by decide),
      ENat.toNat_natCast]
  have hsurj : Function.Surjective col := fun i ↦ ⟨⟨i, 0⟩, rfl⟩
  have hstrong : Γ.IsStrongColoring col :=
    fun _ he _ hu' _ hv' hne hEq ↦ hne ((mem_completePartiteUniform_edges_iff.mp he).2 hu' hv' hEq)
  have hcol_inj : Function.Injective col := fun ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h ↦ by
    dsimp [col] at h; subst h; congr; exact Subsingleton.elim y₁ y₂
  have hass : ∀ (i : Fin 4) (v : Σ _ : Fin 4, Fin 1),
      (#((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) : ℝ) =
        if col v = i then (Γ.degree v : ℝ)
        else ((3 : ℝ) - 1) * (Γ.degree v : ℝ) / ((4 : ℝ) - 1) := by
    intro i v
    by_cases hvi : col v = i
    · simp only [hvi, ↓reduceIte]
      exact card_incEdgeFinset_filter_same_color Γ col v hvi
    · simp only [hvi, ↓reduceIte, hdeg_eq v]
      let u : Σ _ : Fin 4, Fin 1 := ⟨i, 0⟩
      have huv : v ≠ u := fun h ↦ hvi (congrArg Sigma.fst h)
      let rem : Finset (Σ _ : Fin 4, Fin 1) := (Finset.univ.erase v).erase u
      have hrem_card : #rem = 2 := by
        have hu_mem : u ∈ (Finset.univ : Finset (Σ _ : Fin 4, Fin 1)).erase v :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hu_mem, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
        have : Fintype.card (Σ _ : Fin 4, Fin 1) = 4 := by simp
        omega
      have hcard2 : #((Γ.incEdgeFinset v).filter fun e ↦ ∃ w ∈ e, col w = i) = 2 := by
        rw [← hrem_card]
        refine Eq.symm (Finset.card_bij (fun x _ ↦ ({v, u, x} : Finset _))
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun e he ↦ ?_))
        · have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hcard3 : #({v, u, x} : Finset _) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [huv, hxv.symm]),
              Finset.card_pair hxu.symm]
          have he_mem : (({v, u, x} : Finset _) : Set _) ∈ Γ.edges := by
            dsimp only [Γ]
            rw [completeEquipartiteUniform_def, mem_completePartiteUniform_edges_iff,
              Set.ncard_coe_finset, hcard3]
            exact ⟨rfl, fun _ _ _ _ h ↦ hcol_inj h⟩
          exact Finset.mem_filter.mpr ⟨mem_incEdgeFinset.mpr ⟨he_mem, by simp⟩,
            ⟨u, by simp, rfl⟩⟩
        · have hx₁u : x₁ ≠ u := (Finset.mem_erase.mp hx₁).1
          have hx₁v : x₁ ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₁).2).1
          have hmem : x₁ ∈ ({v, u, x₂} : Finset _) := hEq ▸ by simp
          rcases Finset.mem_insert.mp hmem with rfl | hmem'
          · exact absurd rfl hx₁v
          · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
            · exact absurd rfl hx₁u
            · exact Finset.mem_singleton.mp hmem''
        · obtain ⟨he_inc, w, hwe, hwi⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he_inc
          have hwu : w = u := hcol_inj (hwi.trans rfl)
          subst hwu
          have hec : #e = 3 := hc.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
          have hue : u ∈ e.erase v := Finset.mem_erase.mpr ⟨huv.symm, hwe⟩
          have hcard1 : #((e.erase v).erase u) = 1 := by
            rw [Finset.card_erase_of_mem hue, Finset.card_erase_of_mem hve, hec]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
          have hx_mem : x ∈ (e.erase v).erase u := hx_eq ▸ Finset.mem_singleton_self x
          have hxu : x ≠ u := (Finset.mem_erase.mp hx_mem).1
          have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
          have hxe : x ∈ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
          refine ⟨x, Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩⟩, ?_⟩
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
          · rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hve
            · rcases Finset.mem_insert.mp hz' with rfl | hz''
              · exact hwe
              · exact (Finset.mem_singleton.mp hz'') ▸ hxe
          · rw [hec, Finset.card_insert_of_notMem (by simp [huv, hxv.symm]),
              Finset.card_pair hxu.symm]
      rw [hcard2]; norm_num
  have heig_ind : ∀ i j : Fin 4, i ≠ j →
      colorDiffIndicator col i j ≠ 0 ∧
        Γ.normLapMatrix *ᵥ colorDiffIndicator col i j =
          ((1 : ℝ) / 3) • colorDiffIndicator col i j := by
    have hstrong_iff := thm_uniform_strong (by decide) hu hc hdeg hsurj hstrong
    have hex := hstrong_iff.1.mpr hass
    have hval := hstrong_iff.2 hex
    intro i j hij
    obtain ⟨hne, h2⟩ := hval i j hij
    norm_num at h2
    exact ⟨hne, h2⟩
  have hlam : Γ.smallestLapEig = (1 : ℝ) / 3 := by
    have hli3 := linearIndependent_colorDiffIndicator hsurj (0 : Fin 4)
    have hcard_sub : Fintype.card {j : Fin 4 // j ≠ 0} = 3 := by decide
    let eqv : Fin 3 ≃ {j : Fin 4 // j ≠ 0} := (Fintype.equivFinOfCardEq hcard_sub).symm
    have hli_fin3 :
        LinearIndependent ℝ (fun r : Fin 3 ↦ colorDiffIndicator col 0 (eqv r).1) :=
      hli3.comp eqv eqv.injective
    have hmult3 : 3 ≤ Γ.lapMultiplicity ((1 : ℝ) / 3) :=
      finrank_le_lapMultiplicity_of_linearIndependent hdeg hli_fin3
        (fun r ↦ (heig_ind 0 (eqv r).1 (eqv r).2.symm).2)
    have hlarge : Γ.largestLapEig = 3 :=
      IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hc
    have hcardV : Fintype.card (Σ _ : Fin 4, Fin 1) = 4 := by simp
    let S3 : Finset (Fin (Fintype.card (Σ _ : Fin 4, Fin 1))) :=
      Finset.univ.filter fun r ↦ Γ.lapEigenvaluesInc r = (1 : ℝ) / 3
    have hS3_card : 3 ≤ #S3 := by
      have hm := hmult3
      rw [lapMultiplicity_def] at hm
      exact hm
    let rMax : Fin (Fintype.card (Σ _ : Fin 4, Fin 1)) :=
      ⟨Fintype.card (Σ _ : Fin 4, Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hrMax_val : Γ.lapEigenvaluesInc rMax = 3 := by
      rw [← largestLapEig_def]; exact hlarge
    have hrMax_notMem : rMax ∉ S3 := by
      intro hm
      have := (Finset.mem_filter.mp hm).2
      rw [hrMax_val] at this; norm_num at this
    let rMin : Fin (Fintype.card (Σ _ : Fin 4, Fin 1)) := ⟨0, Fintype.card_pos⟩
    have hrMin_mem : rMin ∈ S3 := by
      by_contra hnot
      have hdisj : Disjoint S3 ({rMin, rMax} : Finset _) := by
        rw [Finset.disjoint_right]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hnot
        · rw [Finset.mem_singleton.mp hx']; exact hrMax_notMem
      have hpair : #({rMin, rMax} : Finset _) = 2 := by
        refine Finset.card_pair fun hEq ↦ ?_
        have hval := congrArg Fin.val hEq
        dsimp [rMin, rMax] at hval; omega
      have hle_univ : #S3 + 2 ≤ 4 := by
        calc #S3 + 2 = #S3 + #({rMin, rMax} : Finset _) := by rw [hpair]
          _ = #(S3 ∪ {rMin, rMax}) := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ Fintype.card (Σ _ : Fin 4, Fin 1) :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
          _ = 4 := hcardV
      omega
    rw [smallestLapEig_def]
    exact (Finset.mem_filter.mp hrMin_mem).2
  refine ⟨hu, hc, hdeg, hchi, hlam, ?_, heig_ind⟩
  rw [hchi, hlam]; norm_num

end Witnesses

end Papers.arxiv_2506_17659
