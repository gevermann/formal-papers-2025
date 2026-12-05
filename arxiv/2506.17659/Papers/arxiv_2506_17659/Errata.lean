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
public import PaperLib.Combinatorics.SpectralGraph.ImproperBound
public import Papers.arxiv_2506_17659.Background
public import Papers.arxiv_2506_17659.Defs
public import Papers.arxiv_2506_17659.EdgeColoring
public import Papers.arxiv_2506_17659.ImproperEquality
public import Papers.arxiv_2506_17659.QTailoredColoring

/-!
# Verified Counterexamples for Mathematical Discrepancies in `arXiv:2506.17659`

Self-contained compiling counterexamples on canonical `OrientedHypergraph` and `SimpleGraph`
carriers documenting each genuine mathematical discrepancy in Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`; see
`README.md#formalization-notes`).

## Main declarations

- **(E1) Remark 2.20 disconnected counterexample (L359–361)**:
  `Papers.arxiv_2506_17659.errataDisconnectedHypergraph`,
  `Papers.arxiv_2506_17659.errata_rmk_lambdaN_disconnected`.
- **(E2) Theorem 4.9 non-sharpness on `[(c - 1) / 2, c - 1)` and at `(c, q) = (3, 1)`
  (L1025–1031)**:
  `Papers.arxiv_2506_17659.errata_thm_q_tailored_not_sharp_interval`,
  `Papers.arxiv_2506_17659.errata_thm_q_tailored_not_sharp_nat`,
  `Papers.arxiv_2506_17659.errata_thm_q_tailored_not_sharp_three_one`,
  `Papers.arxiv_2506_17659.errata_thm_q_tailored_three_one_witness`.
- **(E3) Corollary 4.10 boundary failure at `q = c - 1` (L1054–1063)**:
  `Papers.arxiv_2506_17659.errata_cor_q_tailored_boundary`,
  `Papers.arxiv_2506_17659.errata_cor_q_tailored_exAZero_underlying`.
- **(E4) Theorem 5.4 counterexample at `d = 0` on `P_3` (L1142–1144)**:
  `Papers.arxiv_2506_17659.errata_thm_d_improperequality_zero`.
- **(E5) Remark 6.6 counterexample on `K_3^+` (L1312–1315)**:
  `Papers.arxiv_2506_17659.errata_rmk_edgecoloring_zero_multiplicity`.

## Source correspondence

Corresponds to the compiled discrepancies recorded in `README.md#formalization-notes` against
`hypergraphs.tex`:
- Remark 2.20 (L359–361): `errata_rmk_lambdaN_disconnected`.
- Theorem 4.9 (L1025–1031): `errata_thm_q_tailored_not_sharp_interval`,
  `errata_thm_q_tailored_not_sharp_nat`, `errata_thm_q_tailored_not_sharp_three_one`,
  `errata_thm_q_tailored_three_one_witness`.
- Corollary 4.10 (L1054–1063): `errata_cor_q_tailored_boundary`,
  `errata_cor_q_tailored_exAZero_underlying`.
- Theorem 5.4 (L1142–1144): `errata_thm_d_improperequality_zero`.
- Remark 6.6 (L1312–1315): `errata_rmk_edgecoloring_zero_multiplicity`.

See `README.md#formalization-notes` for full prose citations and corresponding repaired
theorems across `Background.lean`, `QTailoredColoring.lean`, `ImproperEquality.lean`, and
`EdgeColoring.lean`.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph SimpleGraph

/-! ### (E1) Remark 2.20 `\label{rmk:lambdaN=c}` Disconnected Counterexample (L359–361) -/

section RmkLambdaNDisconnected

/-- Disconnected all-input hypergraph on `Fin 5` with two disjoint nonempty edges `{0, 1}` (size
`2`) and `{2, 3, 4}` (size `3`), witnessing that Remark 2.20 requires
connectedness. -/
noncomputable def errataDisconnectedHypergraph : OrientedHypergraph (Fin 5) :=
  allInputOfEdgeSet {{0, 1}, {2, 3, 4}}

lemma errataDisconnectedHypergraph_def :
    errataDisconnectedHypergraph =
      allInputOfEdgeSet ({{0, 1}, {2, 3, 4}} : Set (Set (Fin 5))) := by
  rfl

/-- **(E1) Remark 2.20 `\label{rmk:lambdaN=c}` disconnected counterexample (L359–361)**: on
`Fin 5`, the all-input hypergraph with disjoint edges `{0, 1}` and `{2, 3, 4}` has nonempty edges,
positive vertex degrees `deg(v) = 1`, and `λ_N = 3 = max_{e ∈ E} |e|`, yet is disconnected and not
`c`-uniform for any `c`. -/
theorem errata_rmk_lambdaN_disconnected :
    let Γ := errataDisconnectedHypergraph
    Γ.edgeFinset = {{0, 1}, {2, 3, 4}} ∧
      Γ.IsAllInput ∧
      Γ.HasNonemptyEdges ∧
      (∀ v : Fin 5, 0 < Γ.degree v) ∧
      ¬ Γ.IsConnected ∧
      (∀ c, ¬ Γ.IsUniform c) ∧
      ∃ hne : Γ.edgeFinset.Nonempty,
        Γ.edgeFinset.sup' hne Finset.card = 3 ∧
        Γ.largestLapEig = 3 ∧
        Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
  dsimp only
  set Γ := errataDisconnectedHypergraph with hΓ_def
  have hmap : Γ.edgeFinset = {{0, 1}, {2, 3, 4}} := by
    ext s
    rw [OrientedHypergraph.mem_edgeFinset, hΓ_def, errataDisconnectedHypergraph_def,
      allInputOfEdgeSet_edges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Finset.coe_injective (by simpa using h1)))
      (fun h2 ↦ Or.inr (Finset.coe_injective (by simpa using h2))),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (by simp [h1])) (fun h2 ↦ Or.inr (by simp [h2]))⟩
  have hall : Γ.IsAllInput := by
    rw [hΓ_def, errataDisconnectedHypergraph_def]
    exact allInputOfEdgeSet_isAllInput _
  have hnon : Γ.HasNonemptyEdges := by
    rw [hasNonemptyEdges_iff, hΓ_def, errataDisconnectedHypergraph_def, allInputOfEdgeSet_edges]
    rintro _ (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  have hdeg1 : ∀ v : Fin 5, Γ.degree v = 1 := fun v ↦ by
    rw [← Γ.card_incEdgeFinset v, incEdgeFinset_def, hmap]
    fin_cases v <;> simp [Finset.filter_insert, Finset.filter_singleton]
  have hdeg_pos : ∀ v : Fin 5, 0 < Γ.degree v := fun v ↦ by rw [hdeg1 v]; decide
  have hnot_unif : ∀ c, ¬ Γ.IsUniform c := fun c hc ↦ by
    have he2 : ({0, 1} : Set (Fin 5)) ∈ Γ.edges := by
      rw [hΓ_def, errataDisconnectedHypergraph_def, allInputOfEdgeSet_edges]; exact Or.inl rfl
    have he3 : ({2, 3, 4} : Set (Fin 5)) ∈ Γ.edges := by
      rw [hΓ_def, errataDisconnectedHypergraph_def, allInputOfEdgeSet_edges]; exact Or.inr rfl
    have hc2 := hc.ncard_eq he2
    have hc3 := hc.ncard_eq he3
    rw [Set.ncard_pair (by decide)] at hc2
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)] at hc3
    omega
  have hne : Γ.edgeFinset.Nonempty := ⟨{0, 1}, hmap ▸ by simp⟩
  have hsup : Γ.edgeFinset.sup' hne Finset.card = 3 := by
    rw [show Γ.edgeFinset.sup' hne Finset.card =
      ({{0, 1}, {2, 3, 4}} : Finset (Finset (Fin 5))).sup' ⟨{0, 1}, by simp⟩ Finset.card by
      simp only [hmap]]
    decide
  have hlam : Γ.largestLapEig = 3 := by
    have hle : Γ.largestLapEig ≤ 3 := by
      simpa only [hsup, Nat.cast_ofNat] using
        Γ.largestLapEig_le_maxCard_of_forall_degree_pos hdeg_pos hne
    let f : Fin 5 → ℝ := ![0, 0, 1, 1, 1]
    have hf_ne : f ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 2)
    have hden : Γ.degInner f f = 3 := by
      rw [degInner_def, Fin.sum_univ_five]
      simp only [hdeg1, Nat.cast_one, one_mul, f]
      norm_num
    have hnum :
        (∑ e : Γ.Edge, (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set (Fin 5)) : ℤ) : ℝ) * f v) ^ 2) =
          9 := by
      rw [Finset.sum_coe_sort Γ.edgeFinset
          (fun s ↦ (∑ v ∈ s, ((Γ.orient v (s : Set (Fin 5)) : ℤ) : ℝ) * f v) ^ 2),
        hmap, Finset.sum_insert (by decide), Finset.sum_singleton]
      have hs1 : (∑ v ∈ ({0, 1} : Finset (Fin 5)),
          ((Γ.orient v (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) : ℤ) : ℝ) * f v) = 0 := by
        rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
        change _ * (0 : ℝ) + _ * (0 : ℝ) = 0
        ring
      have hs2 : (∑ v ∈ ({2, 3, 4} : Finset (Fin 5)),
          ((Γ.orient v (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) : ℤ) : ℝ) * f v) = -3 := by
        rw [Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
          Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
        have hcoe : (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = {2, 3, 4} := by simp
        have ho2 : Γ.orient 2 ({2, 3, 4} : Set (Fin 5)) = -1 := by
          rw [hΓ_def, errataDisconnectedHypergraph_def]
          exact allInputOfEdgeSet_orient_of_mem (Or.inr rfl) (by simp)
        have ho3 : Γ.orient 3 ({2, 3, 4} : Set (Fin 5)) = -1 := by
          rw [hΓ_def, errataDisconnectedHypergraph_def]
          exact allInputOfEdgeSet_orient_of_mem (Or.inr rfl) (by simp)
        have ho4 : Γ.orient 4 ({2, 3, 4} : Set (Fin 5)) = -1 := by
          rw [hΓ_def, errataDisconnectedHypergraph_def]
          exact allInputOfEdgeSet_orient_of_mem (Or.inr rfl) (by simp)
        rw [hcoe, ho2, ho3, ho4]
        norm_num [f]
      rw [hs1, hs2]
      norm_num
    have hrq : Γ.rayleighQuotient f = 3 := by
      rw [rayleighQuotient_def, hnum, hden]
      norm_num
    exact le_antisymm hle (hrq ▸ Γ.rayleighQuotient_le_largestLapEig hdeg_pos hf_ne)
  have hlam_eq : Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
    rw [hlam, hsup]; norm_num
  have hnot_conn : ¬ Γ.IsConnected := fun hconn ↦ by
    obtain ⟨c, hc⟩ := ((hconn.largestLapEig_eq_maxCard_iff hne hnon).mp hlam_eq).2
    exact hnot_unif c hc
  exact ⟨hmap, hall, hnon, hdeg_pos, hnot_conn, hnot_unif, hne, hsup, hlam, hlam_eq⟩

end RmkLambdaNDisconnected

/-! ### (E2) Theorem 4.9 `\label{thm:q-tailored}` Non-Sharpness on `[(c - 1) / 2, c - 1)` -/

section QTailoredNonSharpness

private lemma smallestLapEig_lt_one_unoriented_uniform {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) :
    Γ.smallestLapEig < 1 := by
  have hmax : Γ.largestLapEig = (c : ℝ) :=
    IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hc
  have hA : Γ.adjMatrix ≠ 0 := fun h0 ↦ by
    have h1 : Γ.largestLapEig = 1 := ((adjMatrix_eq_zero_tfae hdeg).out 1 5).mp h0
    have hc_ge : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc2
    linarith
  exact (smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero hdeg hA).1

/-- **(E2a) Universal non-sharpness of Theorem 4.9 across
`q ∈ [(c - 1) / 2, c - 1)`**: for every `2 ≤ c`, every
`q ∈ Set.Ico (((c : ℝ) - 1) / 2) ((c : ℝ) - 1)`, and every nonempty unoriented `c`-uniform
hypergraph `Γ` with positive vertex degrees,
`(c - λ₁) / (q + 1 - λ₁) < 2 ≤ (qTailoredChromNum Γ q).toNat`, so equality never holds. -/
theorem errata_thm_q_tailored_not_sharp_interval {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (hc2 : 2 ≤ c) {q : ℝ}
    (hq : q ∈ Set.Ico (((c : ℝ) - 1) / 2) ((c : ℝ) - 1)) :
    ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig) < 2 ∧
      2 ≤ (qTailoredChromNum Γ q).toNat ∧
      ((qTailoredChromNum Γ q).toNat : ℝ) ≠
        ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig) := by
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc2
  have hq0 : 0 ≤ q := by linarith [hq.1]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hk2 : 2 ≤ (qTailoredChromNum Γ q).toNat :=
    two_le_qTailoredChromNum hu hc ⟨v₀, hdeg v₀⟩ hq0 hq.2
  have hlt1 : Γ.smallestLapEig < 1 :=
    smallestLapEig_lt_one_unoriented_uniform hdeg hu hc hc2
  have hden : 0 < q + 1 - Γ.smallestLapEig := by linarith
  have hlt2 : ((c : ℝ) - Γ.smallestLapEig) / (q + 1 - Γ.smallestLapEig) < 2 := by
    rw [div_lt_iff₀ hden]
    linarith [hq.1]
  have hk2_real : (2 : ℝ) ≤ ((qTailoredChromNum Γ q).toNat : ℝ) := Nat.cast_le.mpr hk2
  exact ⟨hlt2, hk2, (hlt2.trans_le hk2_real).ne'⟩

/-- **(E2b) Integer-parameter non-sharpness of Theorem 4.9 for
`c / 2 - 1 < q ≤ c - 2`**: for every `3 ≤ c`, every integer `q : ℕ` with `(c : ℝ) / 2 - 1 < (q : ℝ)`
and `q ≤ c - 2`, and every nonempty unoriented `c`-uniform hypergraph `Γ` with positive vertex
degrees, equality in `\label{thm:q-tailored}` never holds. -/
theorem errata_thm_q_tailored_not_sharp_nat {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c q : ℕ}
    (hc : Γ.IsUniform c) (hc3 : 3 ≤ c) (hq_lo : (c : ℝ) / 2 - 1 < (q : ℝ)) (hq_hi : q ≤ c - 2) :
    ((qTailoredChromNum Γ (q : ℝ)).toNat : ℝ) ≠
      ((c : ℝ) - Γ.smallestLapEig) / ((q : ℝ) + 1 - Γ.smallestLapEig) := by
  have hc_lt_nat : c < 2 * q + 2 := by
    have hreal : (c : ℝ) < (2 * q + 2 : ℝ) := by linarith
    exact_mod_cast hreal
  have hle_nat : c + 1 ≤ 2 * q + 2 := by omega
  have hle_real : (c : ℝ) + 1 ≤ 2 * (q : ℝ) + 2 := by exact_mod_cast hle_nat
  have hhi_real : (q : ℝ) ≤ (c : ℝ) - 2 := by
    have h1 : (q : ℝ) ≤ ((c - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hq_hi
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1
    exact h1
  exact (errata_thm_q_tailored_not_sharp_interval Γ hdeg hu hc (by omega)
    ⟨by linarith, by linarith⟩).2.2

/-- **(E2c) Universal non-sharpness of Theorem 4.9 at `(c, q) = (3, 1)`
(L1025–1031)**: for *every* nonempty finite type `V` and *every* unoriented `3`-uniform hypergraph
`Γ` on `V` with positive vertex degrees,
`((3 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) < 2 ≤ (qTailoredChromNum Γ 1).toNat`,
so `((qTailoredChromNum Γ 1).toNat : ℝ) ≠ (3 - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig)`. -/
theorem errata_thm_q_tailored_not_sharp_three_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    (hc : Γ.IsUniform 3) :
    ((3 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) < 2 ∧
      2 ≤ (qTailoredChromNum Γ 1).toNat ∧
      ((qTailoredChromNum Γ 1).toNat : ℝ) ≠
        ((3 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) :=
  errata_thm_q_tailored_not_sharp_interval Γ hdeg hu hc (by decide) ⟨by norm_num, by norm_num⟩

/-- Concrete `3`-uniform intended-domain witness (`hyperflower 3 2 1`) for
`errata_thm_q_tailored_not_sharp_three_one`: all hypotheses hold jointly with `λ₁ = 0`, spectral
lower bound `(3 - 0) / (1 + 1 - 0) = 3 / 2`, and `(qTailoredChromNum Γ 1).toNat ≥ 2 > 3 / 2`. -/
theorem errata_thm_q_tailored_three_one_witness :
    let Γ := hyperflower 3 2 1
    Γ.IsAllInput ∧ Γ.IsUniform 3 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      Γ.smallestLapEig = 0 ∧
      ((3 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) = 3 / 2 ∧
      2 ≤ (qTailoredChromNum Γ 1).toNat ∧
      ((qTailoredChromNum Γ 1).toNat : ℝ) ≠
        ((3 : ℝ) - Γ.smallestLapEig) / (1 + 1 - Γ.smallestLapEig) := by
  intro Γ
  have hdeg : ∀ v : Fin 1 ⊕ (Fin 2 × Fin 2), 0 < Γ.degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl 2 (by decide) i]; decide
    · rw [degree_hyperflower_inr 3 2 1 j m]; decide
  have hc : Γ.IsUniform 3 := hyperflower_isUniform 2 (by decide)
  have hlam0 : Γ.smallestLapEig = 0 := hyperflower_smallestLapEig_eq_zero (by decide)
  have hno := errata_thm_q_tailored_not_sharp_three_one Γ hdeg
    (hyperflower_isAllInput 3 2 1).isUnoriented hc
  exact ⟨hyperflower_isAllInput 3 2 1, hc, isConnected_hyperflower 3 (by decide) (by decide),
    hdeg, hlam0, by rw [hlam0]; norm_num, hno.2.1, hno.2.2⟩

end QTailoredNonSharpness

/-! ### (E3) Corollary 4.10 `\label{cor:q-tailored}` Boundary Failure at `q = c - 1` -/

section CorQTailoredBoundary

/-- **(E3) Corollary 4.10 `\label{cor:q-tailored}` boundary failure at `q = c - 1` (L1054–1063)**:
on `hyperflower 3 2 1` (`c = 3`, `q = 2`), equality holds in Theorem 4.9
(`χ^{2-t} = 1 = (3 - 0) / (2 + 1 - 0)`), yet `χ^{2-t} - 1 = 0`, no distinct pair `i ≠ j` in
`Fin (qTailoredChromNum Γ 2).toNat` exists, and both numerator and denominator of
`((q + 1) * χ^{q-t} - c) / (χ^{q-t} - 1)` vanish (`0 / 0`). -/
theorem errata_cor_q_tailored_boundary :
    let Γ := hyperflower 3 2 1
    Γ.IsAllInput ∧ Γ.IsUniform 3 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      (2 : ℝ) ∈ Set.Icc (0 : ℝ) ((3 : ℝ) - 1) ∧
      Γ.smallestLapEig = 0 ∧
      qTailoredChromNum Γ 2 = 1 ∧
      ((qTailoredChromNum Γ 2).toNat : ℝ) =
        ((3 : ℝ) - Γ.smallestLapEig) / (2 + 1 - Γ.smallestLapEig) ∧
      (qTailoredChromNum Γ 2).toNat - 1 = 0 ∧
      (¬ ∃ i j : Fin (qTailoredChromNum Γ 2).toNat, i ≠ j) ∧
      (2 + 1) * ((qTailoredChromNum Γ 2).toNat : ℝ) - 3 = 0 ∧
      ((qTailoredChromNum Γ 2).toNat : ℝ) - 1 = 0 := by
  intro Γ
  have hdeg : ∀ v : Fin 1 ⊕ (Fin 2 × Fin 2), 0 < Γ.degree v := by
    rintro (i | ⟨j, m⟩)
    · rw [degree_hyperflower_inl 2 (by decide) i]; decide
    · rw [degree_hyperflower_inr 3 2 1 j m]; decide
  have hc : Γ.IsUniform 3 := hyperflower_isUniform 2 (by decide)
  have htop := thm_q_tailored_sharp_top Γ hdeg (hyperflower_isAllInput 3 2 1).isUnoriented hc
    (by decide)
  have hq2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [hq2] at htop
  have htoNat : (qTailoredChromNum Γ 2).toNat = 1 := by rw [htop.1]; rfl
  have hno_pair : ¬ ∃ i j : Fin (qTailoredChromNum Γ 2).toNat, i ≠ j := by
    rintro ⟨i, j, hij⟩
    exact hij (Fin.ext (by omega))
  exact ⟨hyperflower_isAllInput 3 2 1, hc, isConnected_hyperflower 3 (by decide) (by decide),
    hdeg, ⟨by norm_num, by norm_num⟩, hyperflower_smallestLapEig_eq_zero (by decide),
    htop.1, htop.2, by omega, hno_pair, by rw [htoNat]; norm_num, by rw [htoNat]; norm_num⟩

/-- On `exAZero.underlying` (`c = 3`, `q = 2`), equality holds in Theorem 4.9 while `λ₁ = 1 / 3
≠ 0`, so
`λ₁ ≠ ((2 + 1) * χ^{2-t} - 3) / (χ^{2-t} - 1)` even under `0 / 0 = 0` division totalization. -/
theorem errata_cor_q_tailored_exAZero_underlying :
    let Γ := exAZero.underlying
    Γ.IsAllOutput ∧ Γ.IsUniform 3 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      qTailoredChromNum Γ 2 = 1 ∧
      ((qTailoredChromNum Γ 2).toNat : ℝ) =
        ((3 : ℝ) - Γ.smallestLapEig) / (2 + 1 - Γ.smallestLapEig) ∧
      Γ.smallestLapEig ≠
        ((2 + 1) * ((qTailoredChromNum Γ 2).toNat : ℝ) - 3) /
          (((qTailoredChromNum Γ 2).toNat : ℝ) - 1) := by
  intro Γ
  have hdeg : ∀ v : Fin 4, 0 < Γ.degree v := fun v ↦ by
    rw [underlying_degree, exAZero_degree]; decide
  have hc : Γ.IsUniform 3 := isUniform_iff.mpr (isUniform_iff.mp exAZero_isUniform)
  have hu : Γ.IsUnoriented := exAZero.underlying_isUnoriented
  have htop := thm_q_tailored_sharp_top Γ hdeg hu hc (by decide)
  have hq2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [hq2] at htop
  have htoNat : (qTailoredChromNum Γ 2).toNat = 1 := by rw [htop.1]; rfl
  have hlam_pos : 0 < Γ.smallestLapEig := by
    by_contra hle0
    have hlam0 : Γ.smallestLapEig = 0 := le_antisymm (not_lt.mp hle0) Γ.smallestLapEig_nonneg
    obtain ⟨f₁, hf₁_ne, hf₁_eig, -⟩ := (normLap_rayleigh_characterization Γ hdeg).2.2.2.2.2.2.2.1
    rw [hlam0, zero_smul] at hf₁_eig
    have hquad : ∑ e : Γ.Edge,
        (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set _) : ℤ) : ℝ) * f₁ v) ^ 2 = 0 := by
      rw [← Γ.dotProduct_kirchhoffMatrix_mulVec, ← Γ.degInner_normLapMatrix_mulVec_eq hdeg,
        hf₁_eig, degInner_zero_right]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
    have hall_out := isAllOutput_iff_forall_mem.mp (underlying_isAllOutput exAZero)
    have hsum_edge : ∀ j : Fin 4, ∑ v ∈ exAZeroEdge j, f₁ v = 0 := fun j ↦ by
      have hmem : exAZeroEdge j ∈ Γ.edgeFinset := by
        rw [underlying_edgeFinset, OrientedHypergraph.mem_edgeFinset, exAZero_edges]
        exact ⟨j, rfl⟩
      have he0 := sq_eq_zero_iff.mp (hterm ⟨exAZeroEdge j, hmem⟩ (Finset.mem_univ _))
      have h1 : ∀ v ∈ exAZeroEdge j,
          ((Γ.orient v (exAZeroEdge j : Set (Fin 4)) : ℤ) : ℝ) * f₁ v = f₁ v := fun v hv ↦ by
        rw [isOutput_iff.mp (hall_out _
          (OrientedHypergraph.mem_edgeFinset.mp hmem) v (Finset.mem_coe.mpr hv))]
        norm_num
      exact (Finset.sum_congr rfl h1).symm.trans he0
    have h0 := hsum_edge 0
    have h1 := hsum_edge 1
    have h2 := hsum_edge 2
    have h3 := hsum_edge 3
    have he0 : exAZeroEdge 0 = {1, 2, 3} := by decide
    have he1 : exAZeroEdge 1 = {0, 2, 3} := by decide
    have he2 : exAZeroEdge 2 = {0, 1, 3} := by decide
    have he3 : exAZeroEdge 3 = {0, 1, 2} := by decide
    rw [he0] at h0; rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
    simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] at h0 h1 h2 h3
    refine hf₁_ne (funext fun v ↦ ?_)
    simp only [Pi.zero_apply]
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) v with
      rfl | rfl | rfl | rfl <;> linarith
  have hrhs0 : ((2 + 1) * ((qTailoredChromNum Γ 2).toNat : ℝ) - 3) /
      (((qTailoredChromNum Γ 2).toNat : ℝ) - 1) = 0 := by
    rw [htoNat]; norm_num
  exact ⟨underlying_isAllOutput exAZero, hc, (underlying_isConnected_iff exAZero).mpr
    exAZero_isConnected, hdeg, htop.1, htop.2, hrhs0 ▸ hlam_pos.ne'⟩

end CorQTailoredBoundary

/-! ### (E4) Theorem 5.4 `\label{thm:d-improperequality}` Counterexample at `d = 0` on `P_3` -/

section ImproperEqualityZero

/-- **(E4) Theorem 5.4 `\label{thm:d-improperequality}` counterexample at `d = 0` (L1142–1144)**:
the path graph `P_3` (`pathGraph 3` on `Fin 3`) satisfies `P_3 ≠ ⊥` and attains equality in
Theorem 5.3 at `d = 0`
(`χ^0(P_3) = 2 = λ_3 / (λ_3 - 1 + 0 / avgDegree)` with `λ_3 = 2`), yet `¬ P_3.IsRegular`
(`deg(0) = 1 ≠ 2 = deg(1)`). -/
theorem errata_thm_d_improperequality_zero :
    let G := pathGraph 3
    let lamMax := G.normLapEigenvaluesInc ⟨2, by simp⟩
    G ≠ ⊥ ∧
      G.improperChromaticNumber 0 = 2 ∧
      lamMax = 2 ∧
      ((G.improperChromaticNumber 0).toNat : ℝ) =
        lamMax / (lamMax - 1 + ((0 : ℕ) : ℝ) / G.avgDegree) ∧
      ¬ G.IsRegular := by
  intro G lamMax
  have hne : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj 0 1 := by simp [G, pathGraph_adj]
    rw [h] at hadj; exact hadj
  have hchi : G.improperChromaticNumber 0 = 2 := by
    rw [improperChromaticNumber_zero_eq_chromaticNumber]
    exact le_antisymm
      ((isTree_pathGraph.mpr (by decide : 3 ≠ 0)).chromaticNumber_le_two)
      (two_le_chromaticNumber_iff_ne_bot.mpr hne)
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
  have hlam : lamMax = 2 := by
    refine le_antisymm (G.normLapEigenvaluesInc_le_two _) ?_
    let x : Fin 3 → ℝ := ![1, -Real.sqrt 2, 1]
    have hx0 : x 0 = 1 := rfl
    have hx1 : x 1 = -Real.sqrt 2 := rfl
    have hx2 : x 2 = 1 := rfl
    have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [hx0] at this
    have hxx : x ⬝ᵥ x = 4 := by
      rw [dotProduct, Fin.sum_univ_three, hx0, hx1, hx2]
      have hsq : -Real.sqrt 2 * -Real.sqrt 2 = 2 := by
        rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]
      linarith
    have hxLx : x ⬝ᵥ (G.normLapMatrix *ᵥ x) = 8 := by
      rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, G, pathGraph_adj, Fin.val_zero, Fin.val_one, Fin.val_two,
        hx0, hx1, hx2, hdeg0, hdeg1, hdeg2, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, div_one]
      have hrt : -Real.sqrt 2 / Real.sqrt 2 = -1 := by
        rw [neg_div, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
      norm_num [hrt]
    have hray : Matrix.rayleighQuotient G.normLapMatrix x = 2 := by
      rw [Matrix.rayleighQuotient_def, hxLx, hxx]; norm_num
    simpa [lamMax, normLapEigenvaluesInc_def, hray] using
      G.isHermitian_normLapMatrix.rayleighQuotient_le_eigenvaluesInc_last hx_ne
  have heq : ((G.improperChromaticNumber 0).toNat : ℝ) =
      lamMax / (lamMax - 1 + ((0 : ℕ) : ℝ) / G.avgDegree) := by
    rw [hchi, hlam]; norm_num
  have hnotreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 : d = 1 := (hd 0).symm.trans hdeg0
    have h1 : d = 2 := (hd 1).symm.trans hdeg1
    omega
  exact ⟨hne, hchi, hlam, heq, hnotreg⟩

end ImproperEqualityZero

/-! ### (E5) Remark 6.6 Counterexample on `K_3^+` (L1312–1315) -/

section EdgeColoringRemark

/-- **(E5) Remark 6.6 counterexample (L1312–1315)**: on the all-input `2`-uniform triangle `K_3^+`
(`completeEquipartiteUniform 2 1 3`), `|V| = 3`, `|E| = 3`, and `χ' = 3`, so
`|E| = 3 < 5 = |V| + χ' - 1` and `|V| + χ' - 1 - |E| = 2`, yet `Γ.lapMultiplicity 0 = 0`
(because `μ₁ = 1 / 2 > 0` and equality does not hold in Theorem 6.4 `\label{thm:edgecoloring}`). -/
theorem errata_rmk_edgecoloring_zero_multiplicity :
    let Γ := completeEquipartiteUniform 2 1 3
    Γ.IsAllInput ∧ Γ.IsUniform 2 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      Fintype.card (Σ _ : Fin 3, Fin 1) = 3 ∧
      Fintype.card Γ.Edge = 3 ∧
      Γ.strongEdgeChromNum.toNat = 3 ∧
      Fintype.card Γ.Edge <
        Fintype.card (Σ _ : Fin 3, Fin 1) + Γ.strongEdgeChromNum.toNat - 1 ∧
      Fintype.card (Σ _ : Fin 3, Fin 1) + Γ.strongEdgeChromNum.toNat - 1 -
        Fintype.card Γ.Edge = 2 ∧
      Γ.lapMultiplicity 0 = 0 := by
  dsimp only
  obtain ⟨hall, hc, hconn, hdeg, hV, hE, hχ, hlt, hm0⟩ := rmk_edgecoloring_unrepaired_counterexample
  refine ⟨hall, hc, hconn, hdeg, hV, hE, hχ, hlt, ?_, hm0⟩
  rw [hV, hE, hχ]

end EdgeColoringRemark

end Papers.arxiv_2506_17659
