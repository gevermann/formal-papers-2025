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
# Spectral Bounds and Divisibility Sharpness for `d`-Proper Colorings (Section 4.1, Part 1)

Formalization of the first half of Section 4.1 (`sec:d-proper`) of Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`, lines 695–864), built on
`PaperLib.Combinatorics.Hypergraph`. The eigenfunction and equality-structure theorems
(`thm:uniformd-proper`, `cor:d-propersharp`, `thm:uniformstrong`, `cor:equality`) are formalized
in `Papers.arxiv_2506_17659.DProperEquality`.

## Main declarations

- **Finite-edge characterization and uniform trivial bound (`ex:d-proper`, Remark, L704–742)**:
  `Papers.arxiv_2506_17659.isDProperColoring_iff_card_filter`,
  `Papers.arxiv_2506_17659.rmk_div_le_dProperChromNum`.
- **Rayleigh-quotient spectral lower bound and equality extraction (`thm:d-proper`, L745–856)**:
  `Papers.arxiv_2506_17659.thm_dProper_bound`,
  `Papers.arxiv_2506_17659.dProper_equality_forces_partition_and_rayleigh`,
  `Papers.arxiv_2506_17659.thm_dProper_sharp_iff_dvd`,
  `Papers.arxiv_2506_17659.thm_dProper`.
- **Hyperflower sharpness and Figure 4 witness (`fig:hyperflowerbound`, L848–864)**:
  `Papers.arxiv_2506_17659.smallestLapEig_hyperflower_eq_zero`,
  `Papers.arxiv_2506_17659.hyperflower_dProper_sharp`,
  `Papers.arxiv_2506_17659.fig_hyperflower_nine_three_two_sharp`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 4.1 (lines 695–864):
- `\label{ex:d-proper}` (L704–706): `isDProperColoring_iff_card_filter`.
- Remark (L736–742): `rmk_div_le_dProperChromNum`.
- `\label{thm:d-proper}`, `\label{eq:fractions}` (L745–856): `thm_dProper_bound`,
  `dProper_equality_forces_partition_and_rayleigh`, `thm_dProper_sharp_iff_dvd`, `thm_dProper`.
- `\label{fig:hyperflowerbound}` (L859–864): `smallestLapEig_hyperflower_eq_zero`,
  `hyperflower_dProper_sharp`, `fig_hyperflower_nine_three_two_sharp`.

## Formalization Notes

None. (Standing hypergraph convention `∀ v, 0 < Γ.degree v` on nonempty finite vertex sets is
made explicit where `D⁻¹` is used.)
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

/-! ### 1. Finite-Edge Characterization and Trivial Uniform Lower Bound -/

section TrivialBound

/-- On a finite vertex set, a coloring `col : V → α` is `d`-proper if and only if every hyperedge
in `Γ.edgeFinset` contains at most `d` vertices of each color class. -/
theorem isDProperColoring_iff_card_filter {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (d : ℕ) (col : V → α) :
    Γ.IsDProperColoring d col ↔
      ∀ e ∈ Γ.edgeFinset, ∀ a : α, #(e.filter fun v ↦ col v = a) ≤ d := by
  rw [isDProperColoring_iff_ncard_le]
  refine ⟨fun h e he a ↦ ?_, fun h e he a ↦ ?_⟩
  · have hcoe : ((e.filter fun v ↦ col v = a : Finset V) : Set V) =
        (e : Set V) ∩ col ⁻¹' {a} := by ext v; simp
    rw [← Set.ncard_coe_finset, hcoe]
    exact h (e : Set V) (mem_edgeFinset.mp he) a
  · let s : Finset V := (Set.toFinite e).toFinset
    have hs : s ∈ Γ.edgeFinset := mem_edgeFinset.mpr (by simpa [s] using he)
    have hcoe : ((s.filter fun v ↦ col v = a : Finset V) : Set V) = e ∩ col ⁻¹' {a} := by
      ext v; simp [s]
    rw [← hcoe, Set.ncard_coe_finset]
    exact h s hs a

/-- Every `c`-uniform oriented hypergraph on a finite vertex set with at least one edge satisfies
`(c : ℝ) / (d : ℝ) ≤ (Γ.dProperChromNum d).toNat` for `1 ≤ d`. -/
theorem rmk_div_le_dProperChromNum {V : Type*} [Finite V] {Γ : OrientedHypergraph V}
    {c d : ℕ} (hd : 1 ≤ d) (hc : Γ.IsUniform c) (hne : Γ.edges.Nonempty) :
    (c : ℝ) / (d : ℝ) ≤ ((Γ.dProperChromNum d).toNat : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hmul : c ≤ d * (Γ.dProperChromNum d).toNat :=
    hc.le_dProperChromNum_mul hd hne (Γ.dProperChromNum_ne_top_of_finite hd)
  rw [div_le_iff₀ hd_pos, mul_comm]
  exact_mod_cast hmul

/-- Every optimal `d`-proper coloring `col : V → Fin (Γ.dProperChromNum d).toNat` (`1 ≤ d`) on a
finite vertex set is surjective. -/
theorem surjective_of_isDProperColoring_toNat {V : Type*} [Finite V]
    {Γ : OrientedHypergraph V} {d : ℕ} (hd : 1 ≤ d)
    {col : V → Fin (Γ.dProperChromNum d).toNat} (hcol : Γ.IsDProperColoring d col) :
    Function.Surjective col := by
  classical
  have hfin : Γ.dProperChromNum d ≠ ⊤ := Γ.dProperChromNum_ne_top_of_finite hd
  intro i₀
  by_contra hmiss
  push Not at hmiss
  generalize hk : (Γ.dProperChromNum d).toNat = k at i₀ col hcol hmiss
  cases k with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hcard : Fintype.card {i : Fin (m + 1) // i ≠ i₀} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    let f : {i : Fin (m + 1) // i ≠ i₀} ≃ Fin m := Fintype.equivFinOfCardEq hcard
    let col' : V → Fin m := fun v ↦ f ⟨col v, hmiss v⟩
    have hcol' : Γ.IsDProperColoring d col' := fun e he b ↦ by
      have hpre : col' ⁻¹' {b} = col ⁻¹' {(f.symm b).1} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, col', ← Equiv.eq_symm_apply,
          Subtype.ext_iff]
      rw [hpre]
      exact hcol e he (f.symm b).1
    have hle : Γ.dProperChromNum d ≤ (m : ℕ∞) := DProperColorable.dProperChromNum_le ⟨col', hcol'⟩
    rw [← ENat.natCast_toNat hfin, hk, Nat.cast_le] at hle
    omega

private lemma nonempty_edges_of_degree_pos {V : Type*} [Finite V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) : Γ.edges.Nonempty := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < #(Γ.incEdgeFinset v₀) := by rw [Γ.card_incEdgeFinset]; exact hdeg v₀
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨(e : Set V), (mem_incEdgeFinset.mp he).1⟩

/-- If `Γ` is `c`-uniform on a nonempty finite vertex set with positive vertex degrees and
`1 ≤ d < c`, then `2 ≤ (Γ.dProperChromNum d).toNat`. -/
theorem two_le_dProperChromNum_toNat {V : Type*} [Finite V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hd1 : 1 ≤ d) (hdc : d < c) (hc : Γ.IsUniform c)
    (hdeg : ∀ v, 0 < Γ.degree v) : 2 ≤ (Γ.dProperChromNum d).toNat := by
  have hmul : c ≤ d * (Γ.dProperChromNum d).toNat :=
    hc.le_dProperChromNum_mul hd1 (nonempty_edges_of_degree_pos hdeg)
      (Γ.dProperChromNum_ne_top_of_finite hd1)
  by_contra hlt
  have hle1 : (Γ.dProperChromNum d).toNat ≤ 1 := by omega
  have : c ≤ d := hmul.trans (by nlinarith)
  omega

end TrivialBound

/-! ### 2. Rayleigh-Quotient Decomposition, Spectral Bound, and Sharpness (`thm:d-proper`) -/

section DProperSpectralBound

/-- On an unoriented hypergraph, every adjacency matrix entry is nonpositive:
`Γ.adjMatrix v w = -|Γ.adjMatrix v w|`. -/
theorem adjMatrix_eq_neg_abs_of_isUnoriented {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (v w : V) :
    Γ.adjMatrix v w = -|Γ.adjMatrix v w| := by
  classical
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [hu.adjMatrix_apply_of_ne hvw, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma adjMatrix_ne_zero_of_isUniform {V : Type*} [Fintype V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c : ℕ} (hc2 : 2 ≤ c) (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c)
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.adjMatrix ≠ 0 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < #(Γ.incEdgeFinset v₀) := by rw [Γ.card_incEdgeFinset]; exact hdeg v₀
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨heE, hv₀e⟩ := mem_incEdgeFinset.mp he
  have heF : e ∈ Γ.edgeFinset := mem_edgeFinset.mpr heE
  have hcard : 0 < #(e.erase v₀) := by
    rw [Finset.card_erase_of_mem hv₀e, hc.card_eq_of_mem_edgeFinset heF]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
  obtain ⟨hwne, hwe⟩ := Finset.mem_erase.mp hw
  intro hzero
  have hentry : Γ.adjMatrix v₀ w = 0 := by rw [hzero]; rfl
  rw [hu.adjMatrix_apply_of_ne hwne.symm, neg_eq_zero, Nat.cast_eq_zero,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hentry
  exact hentry heF ⟨hv₀e, hwe⟩

/-- On a `c`-uniform (`2 ≤ c`) unoriented hypergraph on a nonempty finite vertex set with positive
vertex degrees, `Γ.smallestLapEig < 1`. -/
theorem smallestLapEig_lt_one_of_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} {c : ℕ} (hc2 : 2 ≤ c) (hu : Γ.IsUnoriented)
    (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v) : Γ.smallestLapEig < 1 :=
  (smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero hdeg
    (adjMatrix_ne_zero_of_isUniform hc2 hu hc hdeg)).1

/-- On an unoriented hypergraph, summing `|Γ.adjMatrix v w|` over vertices `w` satisfying `P w`
counts `∑_{e ∋ v} |{w ∈ e \ {v} : P w}|`. -/
theorem sum_ite_abs_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (P : V → Prop) [DecidablePred P] (v : V) :
    (∑ w : V, if P w then |Γ.adjMatrix v w| else 0) =
      ∑ e ∈ Γ.incEdgeFinset v, (#((e.erase v).filter P) : ℝ) := by
  have hterm : ∀ w : V,
      (if P w then |Γ.adjMatrix v w| else 0) =
        ∑ e ∈ Γ.incEdgeFinset v, if w ∈ e.erase v ∧ P w then (1 : ℝ) else 0 := fun w ↦ by
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [hu.adjMatrix_apply_of_ne (Ne.symm hwv), abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hcard : (#(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) : ℝ) =
          ∑ e ∈ Γ.incEdgeFinset v, if w ∈ e.erase v then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum, incEdgeFinset_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hv : v ∈ e <;> by_cases hw : w ∈ e <;> simp [hv, hw, hwv]
      by_cases hPw : P w <;> simp [hcard, hPw]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun w : V ↦ w ∈ e.erase v ∧ P w) =
      (e.erase v).filter P := by ext w; simp
  rw [hfilt]
  simp

private noncomputable def classDeg {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) (i : Fin k) : ℝ :=
  ∑ v : V, if col v = i then (Γ.degree v : ℝ) else 0

private noncomputable def pairAbsAdjSum {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) (i j : Fin k) : ℝ :=
  ∑ v : V, ∑ w : V, if col v = i ∧ col w = j then |Γ.adjMatrix v w| else 0

private lemma classDeg_pos {V : Type*} [Fintype V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {k : ℕ} {col : V → Fin k} (hsurj : Function.Surjective col)
    (i : Fin k) : 0 < classDeg Γ col i := by
  obtain ⟨v₀, hv₀⟩ := hsurj i
  refine Finset.sum_pos' (fun v _ ↦ by split_ifs <;> positivity) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  simp [hv₀, hdeg v₀]

private lemma sum_classDeg {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) :
    ∑ i : Fin k, classDeg Γ col i = ∑ v : V, (Γ.degree v : ℝ) := by
  simp only [classDeg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

private lemma sum_deg_pos {V : Type*} [Fintype V] [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : 0 < ∑ v : V, (Γ.degree v : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
    ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (hdeg v₀)⟩

private lemma sum_pairAbsAdjSum {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) +
        ∑ i : Fin k, pairAbsAdjSum Γ col i i =
      ∑ v : V, ∑ w : V, |Γ.adjMatrix v w| := by
  have hsplit : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) + pairAbsAdjSum Γ col i i =
        ∑ j : Fin k, pairAbsAdjSum Γ col i j := fun i ↦ by
    rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hsplit i]
  simp only [pairAbsAdjSum]
  have h1 : ∀ i : Fin k,
      (∑ j : Fin k, ∑ v : V, ∑ w : V,
          if col v = i ∧ col w = j then |Γ.adjMatrix v w| else 0) =
        ∑ v : V, ∑ w : V, ∑ j : Fin k,
          if col v = i ∧ col w = j then |Γ.adjMatrix v w| else 0 := fun i ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [ite_and]

private lemma eq_fractions {V : Type*} [Fintype V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c k : ℕ} (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c)
    (hdeg : ∀ v, 0 < Γ.degree v) (col : V → Fin k) :
    (c : ℝ) =
      1 +
        ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
            ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) /
          (∑ v : V, (Γ.degree v : ℝ)) +
        (k : ℝ) * (∑ i : Fin k, pairAbsAdjSum Γ col i i) /
          (∑ v : V, (Γ.degree v : ℝ)) := by
  classical
  have hone_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0; exact one_ne_zero (congrFun h0 v₀)
  have hrq1 : Γ.rayleighQuotient 1 = (c : ℝ) :=
    rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hone_ne
      (normLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc)
  have hdeg1 : Γ.degInner 1 1 = ∑ v : V, (Γ.degree v : ℝ) := by
    simp [degInner_def]
  have hpos1 : 0 < Γ.degInner 1 1 := hdeg1 ▸ sum_deg_pos hdeg
  have hadj1 :
      (∑ v : V, ∑ w : V, Γ.adjMatrix v w * (1 : V → ℝ) v * (1 : V → ℝ) w) =
        -∑ v : V, ∑ w : V, |Γ.adjMatrix v w| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [adjMatrix_eq_neg_abs_of_isUnoriented hu v w]
    simp
  have hc_eq := hrq1.symm.trans (rayleighQuotient_eq_one_sub_adj_div hpos1)
  rw [hadj1, hdeg1, ← sum_pairAbsAdjSum Γ col] at hc_eq
  have hD : (∑ v : V, (Γ.degree v : ℝ)) ≠ 0 := (sum_deg_pos hdeg).ne'
  rw [hc_eq]
  field_simp [hD]
  ring

private lemma sum_ne_add_self {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (f i + f j) =
      2 * ((k : ℝ) - 1) * ∑ i : Fin k, f i := by
  have hcard : ∀ i : Fin k, (#(Finset.univ.erase i) : ℝ) = (k : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk, Nat.cast_one]
  have h1 : (∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, f i) =
      ((k : ℝ) - 1) * ∑ i : Fin k, f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
  have h2 : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f j) =
      ((k : ℝ) - 1) * ∑ i : Fin k, f i := by
    have hinner : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, f j) = (∑ j : Fin k, f j) - f i := fun i ↦ by
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin k)) f (Finset.mem_univ i)]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp_rw [Finset.sum_add_distrib, h1, h2]
  ring

private lemma sum_ne_diff_eq {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (hk : 1 ≤ k) (col : V → Fin k) :
    2 * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
        ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (2 * pairAbsAdjSum Γ col i j - pairAbsAdjSum Γ col i i - pairAbsAdjSum Γ col j j) := by
  have h := sum_ne_add_self hk (fun i ↦ pairAbsAdjSum Γ col i i)
  have hsub : ∀ i : Fin k, ∀ j : Fin k,
      2 * pairAbsAdjSum Γ col i j - pairAbsAdjSum Γ col i i - pairAbsAdjSum Γ col j j =
        2 * pairAbsAdjSum Γ col i j - (pairAbsAdjSum Γ col i i + pairAbsAdjSum Γ col j j) :=
    fun _ _ ↦ by ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

private lemma colorDiffIndicator_ne_zero {V α : Type*} {col : V → α}
    (hsurj : Function.Surjective col) (i j : α) : colorDiffIndicator col i j ≠ 0 := by
  obtain ⟨v, hv⟩ := hsurj i
  intro h0
  have := congrFun h0 v
  rw [colorDiffIndicator_of_eq_left j hv, Pi.zero_apply] at this
  exact one_ne_zero this

private lemma degInner_colorDiffIndicator_eq {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) {i j : Fin k} (hij : i ≠ j) :
    Γ.degInner (colorDiffIndicator col i j) (colorDiffIndicator col i j) =
      classDeg Γ col i + classDeg Γ col j := by
  simp only [degInner_def, classDeg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvi : col v = i
  · rw [colorDiffIndicator_of_eq_left j hvi]
    simp [hvi, hij]
  · by_cases hvj : col v = j
    · rw [colorDiffIndicator_of_eq_right hij hvj]
      simp [hvj, hij.symm]
    · rw [colorDiffIndicator_of_ne hvi hvj]
      simp [hvi, hvj]

private lemma pairAbsAdjSum_comm {V : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    {k : ℕ} (col : V → Fin k) (i j : Fin k) :
    pairAbsAdjSum Γ col i j = pairAbsAdjSum Γ col j i := by
  simp only [pairAbsAdjSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Γ.isSymm_adjMatrix.apply v w]
  by_cases h : col v = i ∧ col w = j
  · rcases h with ⟨h1, h2⟩; simp [h1, h2]
  · have h' : ¬ (col w = j ∧ col v = i) := fun ⟨h2, h1⟩ ↦ h ⟨h1, h2⟩
    simp [h, h']

private lemma one_sub_rayleighQuotient_colorDiffIndicator_mul {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented)
    (hdeg : ∀ v, 0 < Γ.degree v) {k : ℕ} {col : V → Fin k} (hsurj : Function.Surjective col)
    {i j : Fin k} (hij : i ≠ j) :
    (1 - Γ.rayleighQuotient (colorDiffIndicator col i j)) *
        (classDeg Γ col i + classDeg Γ col j) =
      2 * pairAbsAdjSum Γ col i j - pairAbsAdjSum Γ col i i - pairAbsAdjSum Γ col j j := by
  have hpos_ij : 0 < classDeg Γ col i + classDeg Γ col j :=
    add_pos (classDeg_pos hdeg hsurj i) (classDeg_pos hdeg hsurj j)
  have hdeg_ij := degInner_colorDiffIndicator_eq Γ col hij
  have hrq := rayleighQuotient_eq_one_sub_adj_div (f := colorDiffIndicator col i j)
    (hdeg_ij ▸ hpos_ij)
  rw [hdeg_ij] at hrq
  have hadj :
      (∑ v : V, ∑ w : V,
          Γ.adjMatrix v w * colorDiffIndicator col i j v * colorDiffIndicator col i j w) =
        pairAbsAdjSum Γ col i j + pairAbsAdjSum Γ col j i -
          pairAbsAdjSum Γ col i i - pairAbsAdjSum Γ col j j := by
    simp only [pairAbsAdjSum]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [adjMatrix_eq_neg_abs_of_isUnoriented hu v w]
    by_cases hvi : col v = i
    · rw [colorDiffIndicator_of_eq_left j hvi]
      by_cases hwi : col w = i
      · rw [colorDiffIndicator_of_eq_left j hwi]
        simp [hvi, hwi, hij]
      · by_cases hwj : col w = j
        · rw [colorDiffIndicator_of_eq_right hij hwj]
          simp [hvi, hwj, hij, hij.symm]
        · rw [colorDiffIndicator_of_ne hwi hwj]
          simp [hvi, hwi, hwj]
    · by_cases hvj : col v = j
      · rw [colorDiffIndicator_of_eq_right hij hvj]
        by_cases hwi : col w = i
        · rw [colorDiffIndicator_of_eq_left j hwi]
          simp [hvj, hwi, hij, hij.symm]
        · by_cases hwj : col w = j
          · rw [colorDiffIndicator_of_eq_right hij hwj]
            simp [hvj, hwj, hij.symm]
          · rw [colorDiffIndicator_of_ne hwi hwj]
            simp [hvj, hwi, hwj]
      · rw [colorDiffIndicator_of_ne hvi hvj]
        simp [hvi, hvj]
  rw [hrq, hadj, pairAbsAdjSum_comm Γ col j i]
  field_simp [hpos_ij.ne']
  ring

private lemma cross_sub_intra_le_and_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c k : ℕ} (hc2 : 2 ≤ c) (hk : 2 ≤ k) (hu : Γ.IsUnoriented)
    (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v) {col : V → Fin k}
    (hsurj : Function.Surjective col) :
    ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
        ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) /
      (∑ v : V, (Γ.degree v : ℝ)) ≤
      ((k : ℝ) - 1) * (1 - Γ.smallestLapEig) ∧
      ((((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
          ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) /
        (∑ v : V, (Γ.degree v : ℝ)) = ((k : ℝ) - 1) * (1 - Γ.smallestLapEig)) →
        ∀ i j : Fin k, i ≠ j →
          Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig) := by
  let diffPair : Fin k → Fin k → ℝ := fun i j ↦
    2 * pairAbsAdjSum Γ col i j - pairAbsAdjSum Γ col i i - pairAbsAdjSum Γ col j j
  let degPair : Fin k → Fin k → ℝ := fun i j ↦ classDeg Γ col i + classDeg Γ col j
  let S : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  have hS_sum : ∀ f : Fin k → Fin k → ℝ,
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j) = ∑ p ∈ S, f p.1 p.2 := fun f ↦ by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) (fun x hx ↦ ?_) (fun a _ b _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · have hne : x.2 ≠ x.1 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hx).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hne.symm⟩
    · injection h with h1 h2; exact Sigma.ext h1 (heq_of_eq h2)
    · have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩⟩, rfl⟩
  have hD_pos : 0 < ∑ v : V, (Γ.degree v : ℝ) := sum_deg_pos hdeg
  have hden_eq : ∑ p ∈ S, degPair p.1 p.2 =
      2 * ((k : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
    rw [← hS_sum degPair]
    exact (sum_ne_add_self (by omega) (classDeg Γ col)).trans (by rw [sum_classDeg])
  have hnum_eq :
      ∑ p ∈ S, diffPair p.1 p.2 =
        2 * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
          ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) := by
    rw [← hS_sum diffPair, sum_ne_diff_eq Γ (by omega) col]
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hden_pos : 0 < ∑ p ∈ S, degPair p.1 p.2 := by rw [hden_eq]; positivity
  have hrew :
      ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
          ((k : ℝ) - 1) * ∑ i : Fin k, pairAbsAdjSum Γ col i i) /
        (∑ v : V, (Γ.degree v : ℝ)) =
        ((k : ℝ) - 1) * ((∑ p ∈ S, diffPair p.1 p.2) / (∑ p ∈ S, degPair p.1 p.2)) := by
    rw [hnum_eq, hden_eq]
    field_simp [hD_pos.ne', hk_pos.ne']
  have hterm_rq : ∀ p ∈ S, diffPair p.1 p.2 ≤ (1 - Γ.smallestLapEig) * degPair p.1 p.2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hdeg_p : 0 < degPair p.1 p.2 :=
      add_pos (classDeg_pos hdeg hsurj p.1) (classDeg_pos hdeg hsurj p.2)
    have hrq_ge : Γ.smallestLapEig ≤ Γ.rayleighQuotient (colorDiffIndicator col p.1 p.2) :=
      smallestLapEig_le_rayleighQuotient hdeg (colorDiffIndicator_ne_zero hsurj p.1 p.2)
    have hid := one_sub_rayleighQuotient_colorDiffIndicator_mul hu hdeg hsurj hne
    dsimp only [diffPair, degPair]
    rw [← hid]
    exact mul_le_mul_of_nonneg_right (by linarith) hdeg_p.le
  have hbound : ((k : ℝ) - 1) * ((∑ p ∈ S, diffPair p.1 p.2) / (∑ p ∈ S, degPair p.1 p.2)) ≤
      ((k : ℝ) - 1) * (1 - Γ.smallestLapEig) := by
    have hnum_le_max : (∑ p ∈ S, diffPair p.1 p.2) ≤ ∑ p ∈ S, max 0 (diffPair p.1 p.2) :=
      Finset.sum_le_sum fun p _ ↦ le_max_right 0 _
    have hmax_nonneg : 0 ≤ ∑ p ∈ S, max 0 (diffPair p.1 p.2) :=
      Finset.sum_nonneg fun p _ ↦ le_max_left 0 _
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    refine (div_le_div_of_nonneg_right hnum_le_max hden_pos.le).trans ?_
    rcases hmax_nonneg.eq_or_lt with hcase2 | hcase1
    · rw [← hcase2, zero_div]
      exact sub_nonneg.mpr (smallestLapEig_lt_one_of_isUniform hc2 hu hc hdeg).le
    · have hS_ne : S.Nonempty := by
        refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
        exact Fin.ne_of_val_ne (by simp)
      obtain ⟨p₀, hp₀, hp₀_max⟩ :=
        S.exists_max_image (fun p ↦ diffPair p.1 p.2 / degPair p.1 p.2) hS_ne
      have hcase1' : ∑ p ∈ S, (0 : ℝ) < ∑ p ∈ S, max 0 (diffPair p.1 p.2) := by
        simpa using hcase1
      obtain ⟨p₁, hp₁, hp₁_pos⟩ := Finset.exists_lt_of_sum_lt hcase1'
      have hp₁_diff : 0 < diffPair p₁.1 p₁.2 := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at hp₁_pos; exact lt_irrefl 0 hp₁_pos
      have hp₁_deg : 0 < degPair p₁.1 p₁.2 :=
        add_pos (classDeg_pos hdeg hsurj p₁.1) (classDeg_pos hdeg hsurj p₁.2)
      have hmax_pos : 0 < diffPair p₀.1 p₀.2 / degPair p₀.1 p₀.2 :=
        (div_pos hp₁_diff hp₁_deg).trans_le (hp₀_max p₁ hp₁)
      have hratio_le :
          (∑ p ∈ S, max 0 (diffPair p.1 p.2)) / (∑ p ∈ S, degPair p.1 p.2) ≤
            diffPair p₀.1 p₀.2 / degPair p₀.1 p₀.2 := by
        rw [div_le_iff₀ hden_pos, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_deg : 0 < degPair p.1 p.2 :=
          add_pos (classDeg_pos hdeg hsurj p.1) (classDeg_pos hdeg hsurj p.2)
        exact max_le (mul_nonneg hmax_pos.le hp_deg.le) ((div_le_iff₀ hp_deg).mp (hp₀_max p hp))
      have hp₀_deg : 0 < degPair p₀.1 p₀.2 :=
        add_pos (classDeg_pos hdeg hsurj p₀.1) (classDeg_pos hdeg hsurj p₀.2)
      exact hratio_le.trans ((div_le_iff₀ hp₀_deg).mpr (hterm_rq p₀ hp₀))
  refine ⟨hrew ▸ hbound, fun heq i j hij ↦ ?_⟩
  rw [hrew] at heq
  have hdiv_eq : (∑ p ∈ S, diffPair p.1 p.2) / (∑ p ∈ S, degPair p.1 p.2) =
      1 - Γ.smallestLapEig := mul_left_cancel₀ hk_pos.ne' heq
  have hsum_eq : ∑ p ∈ S, ((1 - Γ.smallestLapEig) * degPair p.1 p.2 - diffPair p.1 p.2) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul := (div_eq_iff hden_pos.ne').mp hdiv_eq
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
    sub_nonneg.mpr (hterm_rq p hp)).mp hsum_eq
  have hij_mem : (i, j) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
  have heq_ij : (1 - Γ.smallestLapEig) * degPair i j = diffPair i j :=
    sub_eq_zero.mp (hterm_zero (i, j) hij_mem)
  have hid := one_sub_rayleighQuotient_colorDiffIndicator_mul hu hdeg hsurj hij
  have hdeg_ij : 0 < degPair i j := add_pos (classDeg_pos hdeg hsurj i) (classDeg_pos hdeg hsurj j)
  have hmul_eq : (1 - Γ.rayleighQuotient (colorDiffIndicator col i j)) * degPair i j =
      (1 - Γ.smallestLapEig) * degPair i j := hid.trans heq_ij.symm
  linarith [mul_right_cancel₀ hdeg_ij.ne' hmul_eq]

private lemma intra_sum_le_and_eq {V : Type*} [Fintype V]
    {Γ : OrientedHypergraph V} {d k : ℕ} (hd1 : 1 ≤ d) (hu : Γ.IsUnoriented)
    {col : V → Fin k} (hcol : Γ.IsDProperColoring d col) :
    (∑ i : Fin k, pairAbsAdjSum Γ col i i) ≤ ((d : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) ∧
      ((∑ i : Fin k, pairAbsAdjSum Γ col i i) = ((d : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) →
        ∀ e ∈ Γ.edgeFinset, ∀ i : Fin k,
          #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) := by
  classical
  have hrow_sum :
      ∑ i : Fin k, pairAbsAdjSum Γ col i i =
        ∑ v : V, ∑ e ∈ Γ.incEdgeFinset v, (#((e.erase v).filter fun w ↦ col w = col v) : ℝ) := by
    have hswap :
        ∑ i : Fin k, pairAbsAdjSum Γ col i i =
          ∑ v : V, ∑ w : V, if col w = col v then |Γ.adjMatrix v w| else 0 := by
      simp only [pairAbsAdjSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [ite_and, eq_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun v _ ↦ sum_ite_abs_adjMatrix_eq hu (fun w ↦ col w = col v) v
  have hterm_le : ∀ v : V, ∀ e ∈ Γ.incEdgeFinset v,
      (#((e.erase v).filter fun w ↦ col w = col v) : ℝ) ≤ (d : ℝ) - 1 := fun v e he ↦ by
    have hve : v ∈ e := (mem_incEdgeFinset.mp he).2
    have heF : e ∈ Γ.edgeFinset := mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1
    have hcard : #(e.filter fun w ↦ col w = col v) ≤ d :=
      (isDProperColoring_iff_card_filter Γ d col).mp hcol e heF (col v)
    have hfilt : (e.erase v).filter (fun w ↦ col w = col v) =
        (e.filter fun w ↦ col w = col v).erase v := by ext w; simp [and_comm, and_left_comm]
    have hvmem : v ∈ e.filter fun w ↦ col w = col v := Finset.mem_filter.mpr ⟨hve, rfl⟩
    have hnat : #((e.erase v).filter fun w ↦ col w = col v) ≤ d - 1 := by
      rw [hfilt, Finset.card_erase_of_mem hvmem]; omega
    have hcast : (#((e.erase v).filter fun w ↦ col w = col v) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hd1, Nat.cast_one] at hcast
  have hdeg_sum :
      ((d : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) =
        ∑ v : V, ∑ _e ∈ Γ.incEdgeFinset v, ((d : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, Γ.card_incEdgeFinset v, mul_comm]
  have hle : (∑ i : Fin k, pairAbsAdjSum Γ col i i) ≤
      ((d : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
    rw [hrow_sum, hdeg_sum]
    exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e he ↦ hterm_le v e he
  refine ⟨hle, fun heq e heF i ↦ ?_⟩
  rw [hrow_sum, hdeg_sum] at heq
  have hdiff_zero :
      ∑ v : V, ∑ e' ∈ Γ.incEdgeFinset v,
        (((d : ℝ) - 1) - (#((e'.erase v).filter fun w ↦ col w = col v) : ℝ)) = 0 := by
    have hsub :
        (∑ v : V, ∑ e' ∈ Γ.incEdgeFinset v,
            (((d : ℝ) - 1) - (#((e'.erase v).filter fun w ↦ col w = col v) : ℝ))) =
          (∑ v : V, ∑ _e' ∈ Γ.incEdgeFinset v, ((d : ℝ) - 1)) -
            ∑ v : V, ∑ e' ∈ Γ.incEdgeFinset v,
              (#((e'.erase v).filter fun w ↦ col w = col v) : ℝ) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith
  have hv_zero := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
    Finset.sum_nonneg fun e' he' ↦ sub_nonneg.mpr (hterm_le v e' he')).mp hdiff_zero
  by_cases hne : (e.filter fun v ↦ col v = i).Nonempty
  · right
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨hv₀e, hcolv₀⟩ := Finset.mem_filter.mp hv₀
    have hv₀_inc : e ∈ Γ.incEdgeFinset v₀ :=
      mem_incEdgeFinset.mpr ⟨mem_edgeFinset.mp heF, hv₀e⟩
    have he_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' ↦
      sub_nonneg.mpr (hterm_le v₀ e' he')).mp (hv_zero v₀ (Finset.mem_univ v₀)) e hv₀_inc
    have hcard_er : (#((e.erase v₀).filter fun w ↦ col w = col v₀) : ℝ) = (d : ℝ) - 1 := by
      linarith
    have hfilt : (e.erase v₀).filter (fun w ↦ col w = col v₀) =
        (e.filter fun w ↦ col w = i).erase v₀ := by
      ext w; simp [hcolv₀, and_comm, and_left_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv₀e, hcolv₀⟩)] at hcard_er
    have hpos : 1 ≤ #(e.filter fun w ↦ col w = i) :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀e, hcolv₀⟩⟩
    rw [Nat.cast_sub hpos, Nat.cast_one] at hcard_er
    exact_mod_cast (by linarith : (#(e.filter fun w ↦ col w = i) : ℝ) = d)
  · left
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)

private lemma dProper_bound_and_equality_aux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v) :
    ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig) ≤
        ((Γ.dProperChromNum d).toNat : ℝ) ∧
      ((((Γ.dProperChromNum d).toNat : ℝ) =
          ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig)) →
        ∀ col : V → Fin (Γ.dProperChromNum d).toNat, Γ.IsDProperColoring d col →
          (∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
            #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) ∧
          (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
            Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig)) := by
  have hk2 : 2 ≤ (Γ.dProperChromNum d).toNat :=
    two_le_dProperChromNum_toNat hd1 (by omega) hc hdeg
  have hlt1 : Γ.smallestLapEig < 1 := smallestLapEig_lt_one_of_isUniform hc2 hu hc hdeg
  have hd_sub_pos : 0 < (d : ℝ) - Γ.smallestLapEig := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hD_pos : 0 < ∑ v : V, (Γ.degree v : ℝ) := sum_deg_pos hdeg
  have hk_nonneg : (0 : ℝ) ≤ ((Γ.dProperChromNum d).toNat : ℝ) := Nat.cast_nonneg _
  have hstep : ∀ col : V → Fin (Γ.dProperChromNum d).toNat, Γ.IsDProperColoring d col →
      (c : ℝ) ≤ 1 + (((Γ.dProperChromNum d).toNat : ℝ) - 1) * (1 - Γ.smallestLapEig) +
          ((Γ.dProperChromNum d).toNat : ℝ) * ((d : ℝ) - 1) ∧
      ((c : ℝ) = 1 + (((Γ.dProperChromNum d).toNat : ℝ) - 1) * (1 - Γ.smallestLapEig) +
          ((Γ.dProperChromNum d).toNat : ℝ) * ((d : ℝ) - 1) →
        (∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
          #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) ∧
        (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
          Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig)) := by
    intro col hcol
    have hsurj : Function.Surjective col := surjective_of_isDProperColoring_toNat hd1 hcol
    have hfrac := eq_fractions hu hc hdeg col
    obtain ⟨hcross, hcross_eq⟩ := cross_sub_intra_le_and_eq hc2 hk2 hu hc hdeg hsurj
    obtain ⟨hintra, hintra_eq⟩ := intra_sum_le_and_eq hd1 hu hcol
    have hintra_div :
        ((Γ.dProperChromNum d).toNat : ℝ) * (∑ i, pairAbsAdjSum Γ col i i) /
            (∑ v : V, (Γ.degree v : ℝ)) ≤
          ((Γ.dProperChromNum d).toNat : ℝ) * ((d : ℝ) - 1) := by
      rw [div_le_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_left hintra hk_nonneg
      linarith
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hcross_is_eq :
        ((∑ i, ∑ j ∈ Finset.univ.erase i, pairAbsAdjSum Γ col i j) -
            (((Γ.dProperChromNum d).toNat : ℝ) - 1) * ∑ i, pairAbsAdjSum Γ col i i) /
          (∑ v : V, (Γ.degree v : ℝ)) =
          (((Γ.dProperChromNum d).toNat : ℝ) - 1) * (1 - Γ.smallestLapEig) := by linarith
    have hintra_div_eq :
        ((Γ.dProperChromNum d).toNat : ℝ) * (∑ i, pairAbsAdjSum Γ col i i) /
            (∑ v : V, (Γ.degree v : ℝ)) =
          ((Γ.dProperChromNum d).toNat : ℝ) * ((d : ℝ) - 1) := by linarith
    have hk_pos : (0 : ℝ) < ((Γ.dProperChromNum d).toNat : ℝ) := by
      have : (2 : ℝ) ≤ (Γ.dProperChromNum d).toNat := by exact_mod_cast hk2
      linarith
    have hintra_is_eq :
        (∑ i, pairAbsAdjSum Γ col i i) = ((d : ℝ) - 1) * ∑ v : V, (Γ.degree v : ℝ) := by
      have hmul := (div_eq_iff hD_pos.ne').mp hintra_div_eq
      exact mul_left_cancel₀ hk_pos.ne' (by linarith)
    exact ⟨hintra_eq hintra_is_eq, hcross_eq hcross_is_eq⟩
  obtain ⟨col₀, hcol₀, -⟩ := Γ.exists_isDProperColoring_fin_dProperChromNum hd1
  refine ⟨?_, fun heq col hcol ↦ ?_⟩
  · rw [div_le_iff₀ hd_sub_pos]
    linarith [(hstep col₀ hcol₀).1]
  · have hmul : ((Γ.dProperChromNum d).toNat : ℝ) * ((d : ℝ) - Γ.smallestLapEig) =
        (c : ℝ) - Γ.smallestLapEig := (eq_div_iff hd_sub_pos.ne').mp heq
    exact (hstep col hcol).2 (by linarith)

/-- **Spectral lower bound for `d`-proper coloring (`thm:d-proper`, part 1)**:
for a `c`-uniform (`2 ≤ c`) unoriented hypergraph `Γ` on a nonempty finite vertex set with positive
vertex degrees and `1 ≤ d ≤ c - 1`,
`((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig) ≤ (Γ.dProperChromNum d).toNat`. -/
theorem thm_dProper_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v) :
    ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig) ≤
      ((Γ.dProperChromNum d).toNat : ℝ) :=
  (dProper_bound_and_equality_aux hc2 hd1 hdc hu hc hdeg).1

/-- Equality in `thm:d-proper` forces every optimal `d`-proper coloring `col` to satisfy both
`#(e.filter (col · = i)) ∈ {0, d}` on every edge and `RQ(colorDiffIndicator col i j) = λ₁` for all
distinct colors `i ≠ j`. -/
theorem dProper_equality_forces_partition_and_rayleigh {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d)
    (hdc : d ≤ c - 1) (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v)
    (heq : ((Γ.dProperChromNum d).toNat : ℝ) =
      ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig))
    (col : V → Fin (Γ.dProperChromNum d).toNat) (hcol : Γ.IsDProperColoring d col) :
    (∀ e ∈ Γ.edgeFinset, ∀ i : Fin (Γ.dProperChromNum d).toNat,
        #(e.filter fun v ↦ col v = i) = 0 ∨ #(e.filter fun v ↦ col v = i) = d) ∧
      (∀ i j : Fin (Γ.dProperChromNum d).toNat, i ≠ j →
        Γ.rayleighQuotient (colorDiffIndicator col i j) = Γ.smallestLapEig) :=
  (dProper_bound_and_equality_aux hc2 hd1 hdc hu hc hdeg).2 heq col hcol

private lemma hyperflower_rayleigh_zero_of_sum_zero {c p k : ℕ}
    {f : Fin k ⊕ (Fin p × Fin (c - k)) → ℝ}
    (hsum : ∀ j : Fin p, ∑ v ∈ hyperflowerEdgeFinset c p k j, f v = 0) :
    (hyperflower c p k).rayleighQuotient f = 0 := by
  rw [rayleighQuotient_def]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun e _ ↦ ?_))
  have heE : (e.1 : Set _) ∈ (hyperflower c p k).edges := mem_edgeFinset.mp e.2
  rw [hyperflower_edges] at heE
  obtain ⟨j, hj⟩ := heE
  have he_eq : e.1 = hyperflowerEdgeFinset c p k j := Finset.coe_injective hj.symm
  have hor : ∀ v ∈ e.1, (((hyperflower c p k).orient v (e.1 : Set _) : ℤ) : ℝ) = -1 := by
    intro v hv
    have hin := (isAllInput_iff_forall_mem.mp (hyperflower_isAllInput c p k))
      (e.1 : Set _) (mem_edgeFinset.mp e.2) v (Finset.mem_coe.mpr hv)
    rw [isInput_iff.mp hin]; norm_num
  have hsum0 : (∑ v ∈ e.1, (((hyperflower c p k).orient v (e.1 : Set _) : ℤ) : ℝ) * f v) = 0 := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hor v hv, neg_one_mul], Finset.sum_neg_distrib,
      neg_eq_zero, he_eq, hsum j]
  rw [hsum0, sq, mul_zero]

/-- For any `c`-uniform hyperflower `hyperflower c p k` with `1 ≤ p`, `1 ≤ k < c`, and
`k + 2 ≤ c ∨ 2 ≤ k`, the smallest normalized Laplacian eigenvalue vanishes: `smallestLapEig = 0`. -/
theorem smallestLapEig_hyperflower_eq_zero {c p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k)
    (hkc : k < c) (h2 : k + 2 ≤ c ∨ 2 ≤ k) :
    let _ : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk1⟩⟩
    (hyperflower c p k).smallestLapEig = 0 := by
  let _ : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk1⟩⟩
  have hdeg : ∀ v : Fin k ⊕ (Fin p × Fin (c - k)), 0 < (hyperflower c p k).degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl p hkc i]; exact hp
    · rw [degree_hyperflower_inr]; exact Nat.one_pos
  refine le_antisymm ?_ (hyperflower c p k).smallestLapEig_nonneg
  rcases h2 with hleaf | hcen
  · let f : Fin k ⊕ (Fin p × Fin (c - k)) → ℝ := fun
      | Sum.inl _ => 0
      | Sum.inr (j, m) => if j.1 = 0 ∧ m.1 = 0 then 1 else if j.1 = 0 ∧ m.1 = 1 then -1 else 0
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have hv := congrFun h0 (Sum.inr (⟨0, hp⟩, ⟨0, by omega⟩)); simp [f] at hv
    refine (smallestLapEig_le_rayleighQuotient hdeg hf_ne).trans_eq
      (hyperflower_rayleigh_zero_of_sum_zero fun j ↦ ?_)
    by_cases hj0 : j.1 = 0
    · let v0 : Fin k ⊕ (Fin p × Fin (c - k)) := Sum.inr (j, ⟨0, by omega⟩)
      let v1 : Fin k ⊕ (Fin p × Fin (c - k)) := Sum.inr (j, ⟨1, by omega⟩)
      have hv0 : v0 ∈ hyperflowerEdgeFinset c p k j :=
        (mem_hyperflowerEdgeFinset_inr c p k j j ⟨0, by omega⟩).mpr rfl
      have hv1 : v1 ∈ (hyperflowerEdgeFinset c p k j).erase v0 :=
        Finset.mem_erase.mpr ⟨by intro h; simp [v0, v1] at h,
          (mem_hyperflowerEdgeFinset_inr c p k j j ⟨1, by omega⟩).mpr rfl⟩
      rw [← Finset.add_sum_erase _ _ hv0, ← Finset.add_sum_erase _ _ hv1]
      have hrest : ∑ v ∈ ((hyperflowerEdgeFinset c p k j).erase v0).erase v1, f v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvne1 : v ≠ v1 := (Finset.mem_erase.mp hv).1
        have hvne0 : v ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hvm : v ∈ hyperflowerEdgeFinset c p k j :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
        rcases v with i | ⟨j', m⟩
        · rfl
        · have hj' : j' = j := (mem_hyperflowerEdgeFinset_inr c p k j j' m).mp hvm
          subst hj'
          have hm0 : m.1 ≠ 0 := fun hm ↦ hvne0 (congrArg (fun x ↦ Sum.inr (j', x)) (Fin.ext hm))
          have hm1 : m.1 ≠ 1 := fun hm ↦ hvne1 (congrArg (fun x ↦ Sum.inr (j', x)) (Fin.ext hm))
          simp [f, hm0, hm1]
      rw [hrest, add_zero]; simp [f, v0, v1, hj0]
    · refine Finset.sum_eq_zero fun v hv ↦ ?_
      rcases v with i | ⟨j', m⟩
      · rfl
      · have hj' : j' = j := (mem_hyperflowerEdgeFinset_inr c p k j j' m).mp hv
        subst hj'; simp [f, hj0]
  · let f : Fin k ⊕ (Fin p × Fin (c - k)) → ℝ := fun
      | Sum.inl i => if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
      | Sum.inr _ => 0
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have hv := congrFun h0 (Sum.inl ⟨0, hk1⟩); simp [f] at hv
    refine (smallestLapEig_le_rayleighQuotient hdeg hf_ne).trans_eq
      (hyperflower_rayleigh_zero_of_sum_zero fun j ↦ ?_)
    let v0 : Fin k ⊕ (Fin p × Fin (c - k)) := Sum.inl ⟨0, by omega⟩
    let v1 : Fin k ⊕ (Fin p × Fin (c - k)) := Sum.inl ⟨1, by omega⟩
    have hv0 : v0 ∈ hyperflowerEdgeFinset c p k j := mem_hyperflowerEdgeFinset_inl _ _ _ _ _
    have hv1 : v1 ∈ (hyperflowerEdgeFinset c p k j).erase v0 :=
      Finset.mem_erase.mpr ⟨by intro h; simp [v0, v1] at h,
        mem_hyperflowerEdgeFinset_inl _ _ _ _ _⟩
    rw [← Finset.add_sum_erase _ _ hv0, ← Finset.add_sum_erase _ _ hv1]
    have hrest : ∑ v ∈ ((hyperflowerEdgeFinset c p k j).erase v0).erase v1, f v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvne1 : v ≠ v1 := (Finset.mem_erase.mp hv).1
      have hvne0 : v ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rcases v with i | ⟨_, _⟩
      · have hi0 : i.1 ≠ 0 := fun hi ↦ hvne0 (congrArg Sum.inl (Fin.ext hi))
        have hi1 : i.1 ≠ 1 := fun hi ↦ hvne1 (congrArg Sum.inl (Fin.ext hi))
        simp [f, hi0, hi1]
      · rfl
    rw [hrest, add_zero]; simp [f, v0, v1]

/-- Every `c`-uniform hyperflower `hyperflower c p k` with `d ∣ c`, `1 ≤ d`, `1 ≤ p`, `1 ≤ k < c`,
and `k + 2 ≤ c ∨ 2 ≤ k` attains equality in `thm:d-proper` with `λ₁ = 0` and `χ_d = c / d`. -/
theorem hyperflower_dProper_sharp {c d p k : ℕ} (hd1 : 1 ≤ d) (hdc : d ∣ c) (hp : 1 ≤ p)
    (hk1 : 1 ≤ k) (hkc : k < c) (h2 : k + 2 ≤ c ∨ 2 ≤ k) :
    let _ : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk1⟩⟩
    (hyperflower c p k).IsUnoriented ∧
      (hyperflower c p k).IsUniform c ∧
      (∀ v, 0 < (hyperflower c p k).degree v) ∧
      (hyperflower c p k).smallestLapEig = 0 ∧
      (((hyperflower c p k).dProperChromNum d).toNat : ℝ) = ((c : ℝ) / (d : ℝ)) ∧
      (((hyperflower c p k).dProperChromNum d).toNat : ℝ) =
        ((c : ℝ) - (hyperflower c p k).smallestLapEig) /
          ((d : ℝ) - (hyperflower c p k).smallestLapEig) := by
  let _ : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk1⟩⟩
  have hdeg : ∀ v : Fin k ⊕ (Fin p × Fin (c - k)), 0 < (hyperflower c p k).degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl p hkc i]; exact hp
    · rw [degree_hyperflower_inr]; exact Nat.one_pos
  have hlam : (hyperflower c p k).smallestLapEig = 0 :=
    smallestLapEig_hyperflower_eq_zero hp hk1 hkc h2
  have hchi : ((hyperflower c p k).dProperChromNum d).toNat = c / d := by
    rw [hyperflower_dProperChromNum hd1 hdc hkc.le hp, ENat.toNat_natCast]
  have hdiv : ((c / d : ℕ) : ℝ) = (c : ℝ) / (d : ℝ) := Nat.cast_div hdc (by positivity)
  refine ⟨(hyperflower_isAllInput c p k).isUnoriented, hyperflower_isUniform p hkc.le, hdeg, hlam,
    by rw [hchi, hdiv], by rw [hchi, hdiv, hlam, sub_zero, sub_zero]⟩

/-- **Sharpness characterization (`thm:d-proper`, part 2)**: for integers `2 ≤ c` and
`1 ≤ d ≤ c - 1`, there exists an unoriented `c`-uniform hypergraph on a nonempty finite vertex set
with positive vertex degrees attaining equality in `thm:d-proper` if and only if `d ∣ c`. -/
theorem thm_dProper_sharp_iff_dvd {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c - 1) :
    (∃ (V₀ : Type) (_ : Fintype V₀) (_ : DecidableEq V₀) (_ : Nonempty V₀)
        (Γ₀ : OrientedHypergraph V₀),
        Γ₀.IsUnoriented ∧ Γ₀.IsUniform c ∧ (∀ v, 0 < Γ₀.degree v) ∧
        ((Γ₀.dProperChromNum d).toNat : ℝ) =
          ((c : ℝ) - Γ₀.smallestLapEig) / ((d : ℝ) - Γ₀.smallestLapEig)) ↔
      d ∣ c := by
  constructor
  · rintro ⟨V₀, _, _, _, Γ₀, hu, hc, hdeg, heq⟩
    obtain ⟨col, hcol, -⟩ := Γ₀.exists_isDProperColoring_fin_dProperChromNum hd1
    have h0d := (dProper_equality_forces_partition_and_rayleigh hc2 hd1 hdc hu hc hdeg heq
      col hcol).1
    obtain ⟨eSet, heSet⟩ := nonempty_edges_of_degree_pos hdeg
    let e : Finset V₀ := (Set.toFinite eSet).toFinset
    have heF : e ∈ Γ₀.edgeFinset := mem_edgeFinset.mpr (by simpa [e] using heSet)
    have hcard : #e = c := hc.card_eq_of_mem_edgeFinset heF
    have hsum :
        c = ∑ i : Fin (Γ₀.dProperChromNum d).toNat, #(e.filter fun v ↦ col v = i) := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter e
        (Finset.univ : Finset (Fin (Γ₀.dProperChromNum d).toNat)) col
      have hfilt : (e.filter fun v ↦ col v ∈ (Finset.univ : Finset _)) = e := by simp
      rw [hfilt, hcard] at hfib
      exact hfib.symm
    rw [hsum]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases h0d e heF i with h0 | hd
    · rw [h0]; exact dvd_zero d
    · rw [hd]
  · intro hdvd
    rcases (by omega : 3 ≤ c ∨ c = 2) with hc3 | rfl
    · have h := hyperflower_dProper_sharp (c := c) (d := d) (p := 2) (k := 1)
        hd1 hdvd (by omega) (by omega) (by omega) (Or.inl (by omega))
      exact ⟨Fin 1 ⊕ (Fin 2 × Fin (c - 1)), inferInstance, inferInstance, ⟨Sum.inl 0⟩,
        hyperflower c 2 1, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      let Γ₀ := hyperflower 2 1 1
      have hdeg0 : ∀ v : Fin 1 ⊕ (Fin 1 × Fin 1), 0 < Γ₀.degree v := by
        rintro (i | ⟨j, m⟩)
        · rw [degree_hyperflower_inl 1 (by decide) i]; decide
        · rw [degree_hyperflower_inr]; decide
      have hlam0 : Γ₀.smallestLapEig = 0 := by
        refine le_antisymm ?_ Γ₀.smallestLapEig_nonneg
        let f : Fin 1 ⊕ (Fin 1 × Fin 1) → ℝ := fun | Sum.inl _ => 1 | Sum.inr _ => -1
        have hf_ne : f ≠ 0 := fun h0 ↦ by have := congrFun h0 (Sum.inl 0); simp [f] at this
        refine (smallestLapEig_le_rayleighQuotient hdeg0 hf_ne).trans_eq
          (hyperflower_rayleigh_zero_of_sum_zero fun j ↦ ?_)
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        have huniv : hyperflowerEdgeFinset 2 1 1 0 = {Sum.inl 0, Sum.inr (0, 0)} := by
          ext (i | ⟨j', m⟩)
          · fin_cases i
            exact ⟨fun _ ↦ by simp, fun _ ↦ mem_hyperflowerEdgeFinset_inl 2 1 1 0 0⟩
          · fin_cases j'; fin_cases m
            exact ⟨fun _ ↦ by simp, fun _ ↦ (mem_hyperflowerEdgeFinset_inr 2 1 1 0 0 0).mpr rfl⟩
        rw [huniv, Finset.sum_pair (by decide)]
        norm_num [f]
      have hchi0 : (Γ₀.dProperChromNum 1).toNat = 2 := by
        rw [hyperflower_dProperChromNum (by decide) (by decide) (by decide) (by decide),
          ENat.toNat_natCast]
      refine ⟨Fin 1 ⊕ (Fin 1 × Fin 1), inferInstance, inferInstance, ⟨Sum.inl 0⟩, Γ₀,
        (hyperflower_isAllInput 2 1 1).isUnoriented, hyperflower_isUniform 1 (by decide), hdeg0, ?_⟩
      rw [hchi0, hlam0]; norm_num

/-- **Theorem (`thm:d-proper`)**: spectral lower bound and `d ∣ c` sharpness characterization for
the `d`-proper chromatic number of `c`-uniform unoriented hypergraphs (`2 ≤ c`, `1 ≤ d ≤ c - 1`). -/
theorem thm_dProper {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} {c d : ℕ} (hc2 : 2 ≤ c) (hd1 : 1 ≤ d) (hdc : d ≤ c - 1)
    (hu : Γ.IsUnoriented) (hc : Γ.IsUniform c) (hdeg : ∀ v, 0 < Γ.degree v) :
    ((c : ℝ) - Γ.smallestLapEig) / ((d : ℝ) - Γ.smallestLapEig) ≤
        ((Γ.dProperChromNum d).toNat : ℝ) ∧
      ((∃ (V₀ : Type) (_ : Fintype V₀) (_ : DecidableEq V₀) (_ : Nonempty V₀)
          (Γ₀ : OrientedHypergraph V₀),
          Γ₀.IsUnoriented ∧ Γ₀.IsUniform c ∧ (∀ v, 0 < Γ₀.degree v) ∧
          ((Γ₀.dProperChromNum d).toNat : ℝ) =
            ((c : ℝ) - Γ₀.smallestLapEig) / ((d : ℝ) - Γ₀.smallestLapEig)) ↔
        d ∣ c) :=
  ⟨thm_dProper_bound hc2 hd1 hdc hu hc hdeg, thm_dProper_sharp_iff_dvd hc2 hd1 hdc⟩

/-- **Figure 4 sharpness witness (`fig:hyperflowerbound`)**: the `9`-uniform hyperflower
`H^9_{3,2} = hyperflower 9 3 2` has `λ₁ = 0` and `χ₃ = 3 = (9 - λ₁) / (3 - λ₁)`, attaining equality
in `thm:d-proper` at `c = 9`, `d = 3`. -/
theorem fig_hyperflower_nine_three_two_sharp :
    (hyperflower 9 3 2).IsUnoriented ∧
      (hyperflower 9 3 2).IsUniform 9 ∧
      (∀ v, 0 < (hyperflower 9 3 2).degree v) ∧
      (hyperflower 9 3 2).smallestLapEig = 0 ∧
      (((hyperflower 9 3 2).dProperChromNum 3).toNat : ℝ) = 3 ∧
      (((hyperflower 9 3 2).dProperChromNum 3).toNat : ℝ) =
        ((9 : ℝ) - (hyperflower 9 3 2).smallestLapEig) /
          ((3 : ℝ) - (hyperflower 9 3 2).smallestLapEig) := by
  have h := hyperflower_dProper_sharp (c := 9) (d := 3) (p := 3) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
  rw [h.2.2.2.2.1]; norm_num

end DProperSpectralBound

end Papers.arxiv_2506_17659
