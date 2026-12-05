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
# Oriented Hypergraph Laplacians, Rayleigh Quotients, and Colorings (Sections 2.1–2.2)

Formalization of Sections 2.1 and 2.2 of Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`, lines 168–406), built on
`PaperLib.Combinatorics.Hypergraph` and `Papers.arxiv_2506_17659.Defs`.

## Main declarations

- **Normalized Laplacian off-diagonal formula and component spectrum**:
  `Papers.arxiv_2506_17659.normLapMatrix_apply_of_ne_cooriented_antioriented`,
  `Papers.arxiv_2506_17659.rmk_spectrum_connectedComponents`.
- **Zero-adjacency example (`\label{ex:A=0}`, Fig. 2) and dichotomy**:
  `Papers.arxiv_2506_17659.exAZeroEdge`, `Papers.arxiv_2506_17659.exAZero`,
  `Papers.arxiv_2506_17659.ex_aZero_hypergraph`, `Papers.arxiv_2506_17659.rmk_aZero_tfae`.
- **Degree inner product, Rayleigh quotients, and Courant–Fischer min–max**:
  `Papers.arxiv_2506_17659.rayleighQuotient_eq_sum_input_sub_output`,
  `Papers.arxiv_2506_17659.lapEigenvaluesInc_eq_minMax_maxMin`,
  `Papers.arxiv_2506_17659.normLap_rayleigh_characterization`.
- **Mulas eigenvalue bounds and bipartite isospectrality**:
  `Papers.arxiv_2506_17659.prop_eigenvalues_mulas`,
  `Papers.arxiv_2506_17659.prop_bipartite_isospectral`,
  `Papers.arxiv_2506_17659.rmk_lambdaN_eq_uniform`,
  `Papers.arxiv_2506_17659.rmk_lambdaN_eq_uniform_multiplicity`.
- **Hypergraph coloring reductions (§2.2) and joint non-vacuity witness**:
  `Papers.arxiv_2506_17659.isDProperColoring_one_iff_strong`,
  `Papers.arxiv_2506_17659.dProperChromNum_one_eq_strong`,
  `Papers.arxiv_2506_17659.qTailoredChromNum_sub_one_le_dProper`,
  `Papers.arxiv_2506_17659.exAZero_underlying_spectral_witness`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Sections 2.1–2.2 (lines 168–406):
- Remark 2.12 (L249–254): `normLapMatrix_apply_of_ne_cooriented_antioriented`.
- Remark 2.11 `\label{rmk:spectrumconcomp}` (L246–248): `rmk_spectrum_connectedComponents`.
- Example 2.3 & Example 2.13 `\label{ex:A=0}` (L183–185, L256–267): `exAZero`,
  `ex_aZero_hypergraph`.
- Remark 2.14 `\label{rmk:A=0}` (L275–284): `rmk_aZero_tfae`.
- `\label{eq:Lf}`, `\label{RQ}` (L289–344):
  `rayleighQuotient_eq_sum_input_sub_output`, `lapEigenvaluesInc_eq_minMax_maxMin`,
  `normLap_rayleigh_characterization`.
- Proposition 2.18 `\label{prop:eigenvalues}` (L347–353): `prop_eigenvalues_mulas`.
- Proposition 2.19 (L356–358): `prop_bipartite_isospectral`.
- Remark 2.20 `\label{rmk:lambdaN=c}` (L359–361): `rmk_lambdaN_eq_uniform`,
  `rmk_lambdaN_eq_uniform_multiplicity`.
- Section 2.2 coloring remarks (L380, L393) and joint non-vacuity witness:
  `isDProperColoring_one_iff_strong`, `dProperChromNum_one_eq_strong`,
  `qTailoredChromNum_sub_one_le_dProper`, `exAZero_underlying_spectral_witness`.

## Formalization Notes

- Standing hypergraph conventions (`∀ v, 0 < Γ.degree v`, `Γ.edgeFinset.Nonempty`, and
  `Γ.HasNonemptyEdges`) are made explicit where `D⁻¹`, positive definiteness of `degInner`, or
  `max_{e ∈ E} |e|` are used.
- Remark 2.20 `\label{rmk:lambdaN=c}` (L359–361) part 1 omits connectedness (`Γ.IsConnected`)
  inherited from Proposition 2.18: disjoint components with edges of
  different sizes can still attain `λ_N = max_{e ∈ E} |e|` without uniformity (counterexample
  `errata_rmk_lambdaN_disconnected` in `Errata.lean`, repaired in `rmk_lambdaN_eq_uniform`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

section NormalizedLaplacianAndSpectrum

/-- For distinct vertices `v ≠ w` with positive degree `0 < Γ.degree v`, the normalized Laplacian
entry `Γ.normLapMatrix v w` equals the difference of co-oriented and anti-oriented shared edge
counts divided by `Γ.degree v`. -/
theorem normLapMatrix_apply_of_ne_cooriented_antioriented {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) {v w : V} (hvw : v ≠ w) (hv : 0 < Γ.degree v) :
    Γ.normLapMatrix v w =
      ((Γ.pairCoorientedCount v w : ℝ) - (Γ.pairAntiorientedCount v w : ℝ)) /
        (Γ.degree v : ℝ) := by
  have hdeg : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [normLapMatrix_apply_of_ne hvw, adjMatrix_apply, pairAdjCoeff_of_ne hvw, eq_div_iff hdeg]
  push_cast
  field_simp [hdeg]
  ring

/-- Component-wise spectral decomposition: the characteristic polynomial, ascending eigenvalue
multiset, and eigenvalue multiplicities of `Γ.symNormLapMatrix` decompose across
`Γ.componentFinset`. -/
theorem rmk_spectrum_connectedComponents {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix.charpoly = ∏ C ∈ Γ.componentFinset,
        (Γ.symNormLapMatrix.submatrix (Subtype.val : ↥C → V) (Subtype.val : ↥C → V)).charpoly ∧
      Multiset.map Γ.lapEigenvaluesInc Finset.univ.val = ∑ C ∈ Γ.componentFinset, Multiset.map
        (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V)).eigenvaluesInc
        Finset.univ.val ∧
      ∀ μ : ℝ, Γ.lapMultiplicity μ = ∑ C ∈ Γ.componentFinset, by classical exact
        #(Finset.univ.filter fun i ↦
          (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V)).eigenvaluesInc i =
            μ) :=
  ⟨Γ.charpoly_symNormLapMatrix_eq_prod_components,
    Γ.map_lapEigenvaluesInc_eq_sum_components,
    Γ.lapMultiplicity_eq_sum_components⟩

section ExAZero

/-- Edge `j` of Example 2.13 (`\label{ex:A=0}`, Fig. 2), equal to `Finset.univ.erase j`. -/
@[expose] def exAZeroEdge (j : Fin 4) : Finset (Fin 4) := Finset.univ.erase j

private def exAZeroMat (v j : Fin 4) : SignType :=
  match v, j with
  | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1 | 1, 0 => 1 | 1, 2 => -1 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 3 => -1 | 3, 0 => 1 | 3, 1 => 1  | 3, 2 => 1
  | _, _ => 0

private lemma ite_eq_left' {α : Type*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := (@ite_eq_left_iff α P d a b).mpr fun hn ↦ absurd h hn

private lemma ite_eq_right' {α : Type*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := (@ite_eq_right_iff α P d a b).mpr fun hp ↦ absurd hp h

private lemma exAZeroMat_ne_zero_iff (v j : Fin 4) :
    exAZeroMat v j ≠ 0 ↔ v ∈ (exAZeroEdge j : Set (Fin 4)) := by
  fin_cases v <;> fin_cases j <;> decide

private lemma exAZeroEdge_injective :
    Function.Injective (fun j : Fin 4 ↦ (exAZeroEdge j : Set (Fin 4))) := by
  intro j₁ j₂ hEq; dsimp only at hEq; by_contra hne
  have hj1 : j₁ ∈ (exAZeroEdge j₂ : Set (Fin 4)) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [← hEq] at hj1; exact (Finset.mem_erase.mp (Finset.mem_coe.mp hj1)).1 rfl

private noncomputable def exAZeroIdx (e : Set (Fin 4)) : Fin 4 := by
  classical exact if 0 ∉ e then 0 else if 1 ∉ e then 1 else if 2 ∉ e then 2 else 3

private lemma exAZeroIdx_edge (j : Fin 4) : exAZeroIdx (exAZeroEdge j : Set (Fin 4)) = j := by
  classical fin_cases j <;> simp [exAZeroIdx, exAZeroEdge]

/-- The `4`-vertex `3`-uniform connected non-bipartite oriented hypergraph of Example 2.13
(`\label{ex:A=0}`, Fig. 2) with `adjMatrix = 0`. -/
noncomputable def exAZero : OrientedHypergraph (Fin 4) where
  edges := Set.range fun j : Fin 4 ↦ (exAZeroEdge j : Set (Fin 4))
  orient v e := by
    classical exact if e ∈ Set.range fun j : Fin 4 ↦ (exAZeroEdge j : Set (Fin 4))
      then exAZeroMat v (exAZeroIdx e) else 0
  orient_ne_zero_iff v e he := by
    classical obtain ⟨j, rfl⟩ := he
    change (if (exAZeroEdge j : Set (Fin 4)) ∈ _
      then exAZeroMat v (exAZeroIdx (exAZeroEdge j : Set (Fin 4))) else 0) ≠ 0 ↔ _
    rw [ite_eq_left' ⟨j, rfl⟩, exAZeroIdx_edge]; exact exAZeroMat_ne_zero_iff v j
  orient_of_notMem_edges v e he := by classical exact ite_eq_right' he

@[simp]
theorem exAZero_edges :
    exAZero.edges = Set.range fun j : Fin 4 ↦ (exAZeroEdge j : Set (Fin 4)) := by
  rfl

private lemma exAZero_orient_edge (v j : Fin 4) :
    exAZero.orient v (exAZeroEdge j : Set (Fin 4)) = exAZeroMat v j := by
  classical
  change (if (exAZeroEdge j : Set (Fin 4)) ∈ _
    then exAZeroMat v (exAZeroIdx (exAZeroEdge j : Set (Fin 4))) else 0) = exAZeroMat v j
  rw [ite_eq_left' ⟨j, rfl⟩, exAZeroIdx_edge]

/-- `exAZero` is `3`-uniform. -/
theorem exAZero_isUniform : exAZero.IsUniform 3 := by
  rw [isUniform_iff]; rintro _ ⟨j, rfl⟩
  refine ⟨(exAZeroEdge j).finite_toSet, ?_⟩; rw [Set.ncard_coe_finset]; fin_cases j <;> decide

/-- `exAZero` is connected. -/
theorem exAZero_isConnected : exAZero.IsConnected := by
  rw [isConnected_iff]; refine ⟨⟨0⟩, fun u v ↦ ?_⟩
  have h123 : ∀ x : Fin 4, x ≠ 0 → exAZero.VertReachable 1 x := fun x hx ↦
    VertReachable.of_mem_edges (⟨0, rfl⟩ : (exAZeroEdge 0 : Set (Fin 4)) ∈ exAZero.edges)
      (by decide) (by fin_cases x <;> simp_all [exAZeroEdge])
  have h01 : exAZero.VertReachable 0 1 :=
    VertReachable.of_mem_edges (⟨2, rfl⟩ : (exAZeroEdge 2 : Set (Fin 4)) ∈ exAZero.edges)
      (by decide) (by decide)
  have h0 : ∀ x : Fin 4, exAZero.VertReachable 0 x := fun x ↦ by
    by_cases hx : x = 0 <;> [exact hx ▸ VertReachable.refl exAZero 0; exact h01.trans (h123 x hx)]
  exact (h0 u).symm.trans (h0 v)

/-- Every vertex in `exAZero` has degree `3`. -/
theorem exAZero_degree (v : Fin 4) : exAZero.degree v = 3 := by
  rw [← exAZero.card_incEdgeFinset v]
  have hbij : #(exAZero.incEdgeFinset v) = #(Finset.univ.erase v) := by
    refine Eq.symm (Finset.card_bij (fun j _ ↦ exAZeroEdge j) (fun j hj ↦ mem_incEdgeFinset.mpr
      ⟨⟨j, rfl⟩, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ _⟩⟩)
      (fun j₁ _ j₂ _ hEq ↦ exAZeroEdge_injective (Finset.coe_inj.mpr hEq)) (fun s hs ↦ ?_))
    obtain ⟨⟨j, hj⟩, hvs⟩ := mem_incEdgeFinset.mp hs
    have hjs : exAZeroEdge j = s := Finset.coe_injective hj; subst hjs
    exact ⟨j, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hvs).1 h.symm, Finset.mem_univ _⟩, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- All entries of the oriented adjacency matrix of `exAZero` are `0`. -/
theorem exAZero_pairAdjCoeff_eq_zero (v w : Fin 4) : exAZero.pairAdjCoeff v w = 0 := by
  by_cases hvw : v = w
  · subst hvw; simp
  · rw [pairAdjCoeff_eq_neg_sum_orient hvw]
    have hmap : exAZero.edgeFinset = Finset.univ.image exAZeroEdge := by
      ext s; simp only [mem_edgeFinset, exAZero_edges, Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun _ ↦ Finset.coe_inj
    rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ exAZeroEdge_injective (Finset.coe_inj.mpr h))]
    simp only [exAZero_orient_edge]
    fin_cases v <;> fin_cases w <;> first | exact absurd rfl hvw | decide

/-- `exAZero` is not bipartite. -/
theorem exAZero_not_isBipartite : ¬ exAZero.IsBipartite :=
  not_isBipartite_of_isCooriented_of_isAntioriented
    (by simp [isCooriented_iff, exAZero_orient_edge, exAZeroMat] :
      exAZero.IsCooriented 2 3 (exAZeroEdge 0 : Set (Fin 4)))
    (by simp [isAntioriented_iff, exAZero_orient_edge, exAZeroMat] :
      exAZero.IsAntioriented 2 3 (exAZeroEdge 1 : Set (Fin 4)))

@[simp]
theorem exAZero_adjMatrix_eq_zero : exAZero.adjMatrix = 0 :=
  (adjMatrix_eq_zero_iff exAZero).mpr exAZero_pairAdjCoeff_eq_zero

theorem exAZero_normLapMatrix_eq_one : exAZero.normLapMatrix = 1 :=
  (normLapMatrix_eq_one_iff_adjMatrix_eq_zero (fun v ↦ by simp [exAZero_degree])).mpr
    exAZero_adjMatrix_eq_zero

private lemma exAZero_underlying_normLapMatrix_ne_one : exAZero.underlying.normLapMatrix ≠ 1 := by
  intro h
  have hdeg : ∀ v : Fin 4, 0 < exAZero.underlying.degree v := fun v ↦ by simp [exAZero_degree]
  have hu : exAZero.underlying.IsUniform 3 := isUniform_iff.mpr (isUniform_iff.mp exAZero_isUniform)
  have hmul := normLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg
    (underlying_isUnoriented exAZero) hu
  rw [h, Matrix.one_mulVec] at hmul
  have h0 := congrFun hmul 0
  simp at h0

/-- On the underlying all-output hypergraph `exAZero.underlying`, `adjMatrix ≠ 0`. -/
theorem exAZero_underlying_adjMatrix_ne_zero : exAZero.underlying.adjMatrix ≠ 0 := by
  have hdeg : ∀ v : Fin 4, 0 < exAZero.underlying.degree v := fun v ↦ by simp [exAZero_degree]
  rw [ne_eq, ← normLapMatrix_eq_one_iff_adjMatrix_eq_zero hdeg]
  exact exAZero_underlying_normLapMatrix_ne_one

private lemma exAZeroMat_cast_eq (v j : Fin 4) :
    ((exAZeroMat v j : ℤ) : ℝ) =
      (Matrix.of ![![(0 : ℝ), 1, -1, -1], ![1, 0, -1, 1],
        ![1, -1, 0, -1], ![1, 1, 1, 0]]) v j := by
  fin_cases v <;> fin_cases j <;>
    first
    | (change (((0 : SignType) : ℤ) : ℝ) = _; norm_num)
    | (change (((1 : SignType) : ℤ) : ℝ) = _; norm_num)
    | (change (((-1 : SignType) : ℤ) : ℝ) = _; norm_num)

private noncomputable def exAZeroEdgeEquiv : Fin 4 ≃ exAZero.Edge :=
  Equiv.ofBijective (fun j : Fin 4 ↦ ⟨exAZeroEdge j, mem_edgeFinset.mpr ⟨j, rfl⟩⟩)
    ⟨fun j₁ j₂ h ↦ exAZeroEdge_injective (Finset.coe_inj.mpr (congrArg Subtype.val h)),
      fun ⟨s, hs⟩ ↦ by
        obtain ⟨j, hj⟩ := mem_edgeFinset.mp hs
        exact ⟨j, Subtype.ext (Finset.coe_injective hj)⟩⟩

/-- Concrete zero-adjacency example on `Fin 4`: `exAZero` has edges `V \ {v_j}`, the explicit
`4 × 4` incidence matrix with off-diagonal `±1` entries, `adjMatrix = 0`, `normLapMatrix = 1`,
constant `1` spectrum (`lapEigenvaluesInc = 1`), and is `3`-uniform, connected, and
non-bipartite. -/
theorem ex_aZero_hypergraph :
    (∃ e : Fin 4 ≃ exAZero.Edge,
        (∀ j : Fin 4, (e j).1 = Finset.univ.erase j) ∧
        exAZero.incMatrix.submatrix id e =
          Matrix.of ![![(0 : ℝ), 1, -1, -1], ![1, 0, -1, 1],
            ![1, -1, 0, -1], ![1, 1, 1, 0]]) ∧
      exAZero.adjMatrix = 0 ∧
      exAZero.normLapMatrix = 1 ∧
      exAZero.lapEigenvaluesInc = 1 ∧
      exAZero.IsUniform 3 ∧
      exAZero.IsConnected ∧
      ¬ exAZero.IsBipartite := by
  have hdeg : ∀ v : Fin 4, 0 < exAZero.degree v := fun v ↦ by simp [exAZero_degree]
  have hall1 : ∀ i : Fin (Fintype.card (Fin 4)), exAZero.lapEigenvaluesInc i = 1 :=
    ((adjMatrix_eq_zero_tfae hdeg).out 1 3).mp exAZero_adjMatrix_eq_zero
  refine ⟨⟨exAZeroEdgeEquiv, fun _ ↦ rfl, ?_⟩, exAZero_adjMatrix_eq_zero,
    exAZero_normLapMatrix_eq_one, ?_, exAZero_isUniform, exAZero_isConnected,
    exAZero_not_isBipartite⟩
  · ext v j
    rw [Matrix.submatrix_apply, id_eq, incMatrix_apply]
    change ((exAZero.orient v (exAZeroEdge j : Set (Fin 4)) : ℤ) : ℝ) = _
    rw [exAZero_orient_edge]
    exact exAZeroMat_cast_eq v j
  · ext i
    exact hall1 i

end ExAZero

/-- Equivalence of vanishing adjacency (`A = 0`), identity normalized Laplacian (`L = I`),
constant `1` eigenvalues (`∀ i, λ_i = 1`), `λ₁ = 1`, and `λ_N = 1`, together with the strict
spread `λ₁ < 1 < λ_N` whenever `A ≠ 0`, under positive vertex degrees on nonempty `V`. -/
theorem rmk_aZero_tfae {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) :
    List.TFAE [Γ.adjMatrix = 0, Γ.normLapMatrix = 1, ∀ i, Γ.lapEigenvaluesInc i = 1,
        Γ.smallestLapEig = 1, Γ.largestLapEig = 1] ∧
      (Γ.adjMatrix ≠ 0 → Γ.smallestLapEig < 1 ∧ 1 < Γ.largestLapEig) :=
  ⟨adjMatrix_eq_zero_tfae hdeg,
    fun hA ↦ smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero hdeg hA⟩

/-- Input-minus-output edge expansion of the hypergraph Rayleigh quotient `RQ_Γ(f)`. -/
theorem rayleighQuotient_eq_sum_input_sub_output {V : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) (f : V → ℝ) :
    Γ.rayleighQuotient f =
      (∑ e : Γ.Edge, by classical exact
        ((∑ v ∈ e.1, if Γ.IsInput v (e.1 : Set V) then f v else 0) -
          (∑ w ∈ e.1, if Γ.IsOutput w (e.1 : Set V) then f w else 0)) ^ 2) /
        ∑ v : V, (Γ.degree v : ℝ) * f v ^ 2 := by
  classical
  rw [rayleighQuotient_def, degInner_def]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hdiff :
        (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set V) : ℤ) : ℝ) * f v) =
          (∑ w ∈ e.1, if Γ.IsOutput w (e.1 : Set V) then f w else 0) -
            (∑ v ∈ e.1, if Γ.IsInput v (e.1 : Set V) then f v else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rcases isOutput_or_isInput_of_mem (mem_edgeFinset.mp e.2) (Finset.mem_coe.mpr hv) with
        ho | hi
      · simp [isOutput_iff.mp ho]
      · simp [isInput_iff.mp hi]
    rw [hdiff, ← neg_sub, neg_sq]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring

/-- Under positive vertex degrees, the `k`-th ascending normalized Laplacian eigenvalue satisfies
the Courant–Fischer min–max and max–min characterizations in terms of `Γ.rayleighQuotient`. -/
theorem lapEigenvaluesInc_eq_minMax_maxMin {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (k : Fin (Fintype.card V)) :
    Γ.lapEigenvaluesInc k = Matrix.minMaxFunctional Γ.rayleighQuotient (k.1 + 1) ∧
      Γ.lapEigenvaluesInc k =
        Matrix.maxMinFunctional Γ.rayleighQuotient (Fintype.card V - k.1) := by
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
    { toFun := (Γ.sqrtDegMatrix *ᵥ ·)
      invFun := (Γ.invSqrtDegMatrix *ᵥ ·)
      left_inv := fun f ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
      right_inv := fun g ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mulVec_smul _ _ _ }
  have hcomp : Matrix.rayleighQuotient Γ.symNormLapMatrix ∘ e = Γ.rayleighQuotient :=
    funext fun f ↦ (Γ.rayleighQuotient_eq_matrix_rayleighQuotient f).symm
  have htop : (⊤ : Submodule ℝ (V → ℝ)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top]
    exact LinearEquiv.range e
  have hminmax := Matrix.minMaxSubspaceFunctional_map_linearEquiv
    (Matrix.rayleighQuotient Γ.symNormLapMatrix) e ⊤ (k.1 + 1)
  have hmaxmin := Matrix.maxMinSubspaceFunctional_map_linearEquiv
    (Matrix.rayleighQuotient Γ.symNormLapMatrix) e ⊤ (Fintype.card V - k.1)
  rw [htop, Matrix.minMaxSubspaceFunctional_top, Matrix.minMaxSubspaceFunctional_top, hcomp]
    at hminmax
  rw [htop, Matrix.maxMinSubspaceFunctional_top, Matrix.maxMinSubspaceFunctional_top, hcomp]
    at hmaxmin
  rw [lapEigenvaluesInc_def]
  exact ⟨(Γ.isHermitian_symNormLapMatrix.eigenvaluesInc_eq_minMaxFunctional k).trans hminmax,
    (Γ.isHermitian_symNormLapMatrix.eigenvaluesInc_eq_maxMinFunctional k).trans hmaxmin⟩

private lemma exists_eigenvector_lapEigenvaluesInc {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) (k : Fin (Fintype.card V)) :
    ∃ f : V → ℝ, f ≠ 0 ∧
      Γ.normLapMatrix *ᵥ f = Γ.lapEigenvaluesInc k • f ∧
      Γ.rayleighQuotient f = Γ.lapEigenvaluesInc k := by
  have hS : Γ.symNormLapMatrix.IsHermitian := Γ.isHermitian_symNormLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let g : V → ℝ := ⇑(hS.eigenvectorBasis (e k.rev))
  have hg_ne : g ≠ 0 := fun h0 ↦ hS.eigenvectorBasis.orthonormal.ne_zero (e k.rev)
    (WithLp.ofLp_injective 2 (by simpa [g] using h0))
  have hval : hS.eigenvalues (e k.rev) = Γ.lapEigenvaluesInc k := by
    rw [lapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [Matrix.IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  have hg_eig : Γ.symNormLapMatrix *ᵥ g = Γ.lapEigenvaluesInc k • g := by
    simpa only [hval] using hS.mulVec_eigenvectorBasis (e k.rev)
  let f : V → ℝ := Γ.invSqrtDegMatrix *ᵥ g
  have hsqrt : Γ.sqrtDegMatrix *ᵥ f = g := by
    dsimp [f]
    rw [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  have hf_ne : f ≠ 0 := fun h0 ↦ hg_ne (by rw [← hsqrt, h0, Matrix.mulVec_zero])
  have hf_eig : Γ.normLapMatrix *ᵥ f = Γ.lapEigenvaluesInc k • f :=
    (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg f (Γ.lapEigenvaluesInc k)).mp (hsqrt ▸ hg_eig)
  exact ⟨f, hf_ne, hf_eig, rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hf_ne hf_eig⟩

/-- Inner-product, operator, and Rayleigh-quotient characterization under positive vertex degrees
on nonempty `V`: symmetry and positive definiteness of `degInner`, self-adjointness and adjacency
expansion of `normLapMatrix`, Rayleigh bounds, eigenvector attainment, `sInf`/`sSup`
characterizations of `λ₁` and `λ_N`, `0 ≤ λ₁`, and Rayleigh equality forcing eigenvectors at
both extremes. -/
theorem normLap_rayleigh_characterization {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) (hdeg : ∀ v, 0 < Γ.degree v) :
    (∀ f g : V → ℝ, Γ.degInner f g = Γ.degInner g f) ∧
      (∀ f : V → ℝ, 0 ≤ Γ.degInner f f) ∧
      (∀ f : V → ℝ, 0 < Γ.degInner f f ↔ f ≠ 0) ∧
      (∀ f g : V → ℝ, Γ.degInner (Γ.normLapMatrix *ᵥ f) g =
        Γ.degInner f (Γ.normLapMatrix *ᵥ g)) ∧
      (∀ (f : V → ℝ) (v : V), (Γ.normLapMatrix *ᵥ f) v =
        f v - (Γ.degree v : ℝ)⁻¹ * ∑ w ∈ Finset.univ.erase v, Γ.adjMatrix v w * f w) ∧
      (∀ f : V → ℝ, Γ.rayleighQuotient f =
        Γ.degInner f (Γ.normLapMatrix *ᵥ f) / Γ.degInner f f) ∧
      (∀ f : V → ℝ, f ≠ 0 →
        Γ.smallestLapEig ≤ Γ.rayleighQuotient f ∧ Γ.rayleighQuotient f ≤ Γ.largestLapEig) ∧
      (∃ f₁ : V → ℝ, f₁ ≠ 0 ∧ Γ.normLapMatrix *ᵥ f₁ = Γ.smallestLapEig • f₁ ∧
        Γ.rayleighQuotient f₁ = Γ.smallestLapEig) ∧
      (∃ fN : V → ℝ, fN ≠ 0 ∧ Γ.normLapMatrix *ᵥ fN = Γ.largestLapEig • fN ∧
        Γ.rayleighQuotient fN = Γ.largestLapEig) ∧
      Γ.smallestLapEig = sInf {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ Γ.rayleighQuotient f = r} ∧
      Γ.largestLapEig = sSup {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ Γ.rayleighQuotient f = r} ∧
      0 ≤ Γ.smallestLapEig ∧
      (∀ f : V → ℝ, f ≠ 0 → Γ.rayleighQuotient f = Γ.smallestLapEig →
        Γ.normLapMatrix *ᵥ f = Γ.smallestLapEig • f) ∧
      (∀ f : V → ℝ, f ≠ 0 → Γ.rayleighQuotient f = Γ.largestLapEig →
        Γ.normLapMatrix *ᵥ f = Γ.largestLapEig • f) := by
  obtain ⟨f₁, hf₁_ne, hf₁_eig, hf₁_rq⟩ :=
    exists_eigenvector_lapEigenvaluesInc Γ hdeg ⟨0, Fintype.card_pos⟩
  obtain ⟨fN, hfN_ne, hfN_eig, hfN_rq⟩ :=
    exists_eigenvector_lapEigenvaluesInc Γ hdeg
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← smallestLapEig_def] at hf₁_eig hf₁_rq
  rw [← largestLapEig_def] at hfN_eig hfN_rq
  have hLf : ∀ (f : V → ℝ) (v : V), (Γ.normLapMatrix *ᵥ f) v =
      f v - (Γ.degree v : ℝ)⁻¹ * ∑ w ∈ Finset.univ.erase v, Γ.adjMatrix v w * f w := fun f v ↦ by
    rw [normLapMatrix_mulVec_apply f (hdeg v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      adjMatrix_apply_self, zero_mul, zero_add]
  have hsInf : Γ.smallestLapEig =
      sInf {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ Γ.rayleighQuotient f = r} := by
    refine le_antisymm ?_ ?_
    · exact le_csInf ⟨_, f₁, hf₁_ne, hf₁_rq⟩ fun _ ⟨f, hf, hr⟩ ↦
        hr ▸ Γ.smallestLapEig_le_rayleighQuotient hdeg hf
    · exact csInf_le ⟨Γ.smallestLapEig, fun _ ⟨f, hf, hr⟩ ↦
        hr ▸ Γ.smallestLapEig_le_rayleighQuotient hdeg hf⟩ ⟨f₁, hf₁_ne, hf₁_rq⟩
  have hsSup : Γ.largestLapEig =
      sSup {r : ℝ | ∃ f : V → ℝ, f ≠ 0 ∧ Γ.rayleighQuotient f = r} := by
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨Γ.largestLapEig, fun _ ⟨f, hf, hr⟩ ↦
        hr ▸ Γ.rayleighQuotient_le_largestLapEig hdeg hf⟩ ⟨fN, hfN_ne, hfN_rq⟩
    · exact csSup_le ⟨_, fN, hfN_ne, hfN_rq⟩ fun _ ⟨f, hf, hr⟩ ↦
        hr ▸ Γ.rayleighQuotient_le_largestLapEig hdeg hf
  exact ⟨Γ.degInner_comm, Γ.degInner_self_nonneg, degInner_self_pos_iff hdeg,
    degInner_normLapMatrix_mulVec_comm hdeg, hLf, rayleighQuotient_eq_degInner_div hdeg,
    fun _ hf ↦ ⟨smallestLapEig_le_rayleighQuotient hdeg hf,
      rayleighQuotient_le_largestLapEig hdeg hf⟩,
    ⟨f₁, hf₁_ne, hf₁_eig, hf₁_rq⟩, ⟨fN, hfN_ne, hfN_eig, hfN_rq⟩, hsInf, hsSup,
    Γ.smallestLapEig_nonneg,
    fun _ hf hrq ↦ normLapMatrix_mulVec_eq_smallestLapEig_of_rayleighQuotient hdeg hf hrq,
    fun _ hf hrq ↦ normLapMatrix_mulVec_eq_largestLapEig_of_rayleighQuotient hdeg hf hrq⟩

/-- Mulas (2021) largest-eigenvalue upper bound and sharpness characterization: for a connected
oriented hypergraph with at least one edge and nonempty edges, `λ_N ≤ max_{e ∈ E} |e|`, with
equality if and only if `Γ` is bipartite and `c`-uniform for some `c`. -/
theorem prop_eigenvalues_mulas {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hconn : Γ.IsConnected) (hne : Γ.edgeFinset.Nonempty)
    (hnon : Γ.HasNonemptyEdges) :
    Γ.largestLapEig ≤ ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) ∧
      (Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) ↔
        Γ.IsBipartite ∧ ∃ c, Γ.IsUniform c) :=
  ⟨hconn.largestLapEig_le_maxCard hne hnon, hconn.largestLapEig_eq_maxCard_iff hne hnon⟩

/-- Bipartite isospectrality: a bipartite oriented hypergraph has the same vertex normalized
Laplacian spectrum and edge Laplacian spectrum as its underlying hypergraph `Γ.underlying`. -/
theorem prop_bipartite_isospectral {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hbip : Γ.IsBipartite) :
    Γ.lapEigenvaluesInc = Γ.underlying.lapEigenvaluesInc ∧
      Γ.edgeLapEigenvaluesInc = Γ.underlying.edgeLapEigenvaluesInc :=
  ⟨hbip.lapEigenvaluesInc_eq_underlying, hbip.edgeLapEigenvaluesInc_eq_underlying⟩

/-- For a connected unoriented hypergraph with at least one edge and nonempty edges,
`λ_N = max_{e ∈ E} |e|` if and only if `Γ` is `c`-uniform for some `c`. -/
theorem rmk_lambdaN_eq_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hconn : Γ.IsConnected) (hne : Γ.edgeFinset.Nonempty)
    (hnon : Γ.HasNonemptyEdges) (hu : Γ.IsUnoriented) :
    Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) ↔ ∃ c, Γ.IsUniform c := by
  rw [hconn.largestLapEig_eq_maxCard_iff hne hnon]
  exact and_iff_right (isBipartite_of_isUnoriented hu)

/-- For an unoriented `c`-uniform hypergraph with positive vertex degrees, the multiplicity of `c`
equals `Γ.componentCount`, and the `c`-eigenspace consists of functions constant on each
connected component. -/
theorem rmk_lambdaN_eq_uniform_multiplicity {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ}
    (hc : Γ.IsUniform c) :
    Γ.lapMultiplicity (c : ℝ) = Γ.componentCount ∧
      ∀ f : V → ℝ, Γ.normLapMatrix *ᵥ f = (c : ℝ) • f ↔
        ∀ u v : V, Γ.VertReachable u v → f u = f v :=
  ⟨IsUnoriented.IsUniform.lapMultiplicity_eq_componentCount hdeg hu hc,
    IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff hdeg hu hc⟩

end NormalizedLaplacianAndSpectrum

section ColoringOverview

/-- A `1`-proper coloring is equivalently a strong vertex coloring. -/
theorem isDProperColoring_one_iff_strong {V α : Type*} (Γ : OrientedHypergraph V) (c : V → α) :
    Γ.IsDProperColoring 1 c ↔ Γ.IsStrongColoring c :=
  isDProperColoring_one_iff_isStrongColoring Γ c

/-- The `1`-proper chromatic number equals the strong chromatic number. -/
theorem dProperChromNum_one_eq_strong {V : Type*} (Γ : OrientedHypergraph V) :
    Γ.dProperChromNum 1 = Γ.strongChromNum :=
  dProperChromNum_one_eq_strongChromNum Γ

/-- For an unoriented hypergraph on `[Fintype V]` and `1 ≤ d`, the `((d : ℝ) - 1)`-tailored
chromatic number is at most the `d`-proper chromatic number. -/
theorem qTailoredChromNum_sub_one_le_dProper {V : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) (hu : Γ.IsUnoriented) {d : ℕ} (hd : 1 ≤ d) :
    qTailoredChromNum Γ ((d : ℝ) - 1) ≤ Γ.dProperChromNum d :=
  qTailoredChromNum_le_dProperChromNum Γ hu hd

/-- Joint non-vacuity witness on `exAZero.underlying`: it is `3`-uniform, all-output, connected,
has nonzero adjacency matrix, and satisfies `λ₁ < 1 < λ_N = 3` with `m(3) = 1`. -/
theorem exAZero_underlying_spectral_witness :
    exAZero.underlying.IsUniform 3 ∧ exAZero.underlying.IsAllOutput ∧
      exAZero.underlying.IsConnected ∧ exAZero.underlying.adjMatrix ≠ 0 ∧
      exAZero.underlying.smallestLapEig < 1 ∧ 1 < exAZero.underlying.largestLapEig ∧
      exAZero.underlying.largestLapEig = 3 ∧ exAZero.underlying.lapMultiplicity 3 = 1 := by
  have hdeg' : ∀ v : Fin 4, 0 < exAZero.underlying.degree v := fun v ↦ by
    rw [underlying_degree, exAZero_degree]; decide
  have hu3 : exAZero.underlying.IsUniform 3 :=
    isUniform_iff.mpr (isUniform_iff.mp exAZero_isUniform)
  have hl3 : exAZero.underlying.largestLapEig = 3 :=
    IsUnoriented.IsUniform.largestLapEig_eq hdeg' exAZero.underlying_isUnoriented hu3
  have hm3 : exAZero.underlying.lapMultiplicity 3 = 1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num,
      IsUnoriented.IsUniform.lapMultiplicity_eq_componentCount hdeg'
        exAZero.underlying_isUnoriented hu3,
      ← isConnected_iff_componentCount_eq_one, underlying_isConnected_iff]
    exact exAZero_isConnected
  exact ⟨hu3, underlying_isAllOutput exAZero,
    (underlying_isConnected_iff exAZero).mpr exAZero_isConnected,
    exAZero_underlying_adjMatrix_ne_zero,
    (smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero hdeg'
      exAZero_underlying_adjMatrix_ne_zero).1,
    by linarith, hl3, hm3⟩

end ColoringOverview

end Papers.arxiv_2506_17659
