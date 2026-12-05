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

public import PaperLib.Combinatorics.Hypergraph.OrientedSpectrum
public import Papers.arxiv_2506_17659.Defs

/-!
# Hypergraph Edge Laplacians and Strong Edge Coloring Bounds (Section 6)

Formalization of Section 6 (`sec:edgecol`, lines 1188–1315) of Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`), built on
`PaperLib.Combinatorics.Hypergraph` and `Papers.arxiv_2506_17659.Defs`.

## Main declarations

- **Edge Laplacian, zero-multiplicity duality, hyperflower spectrum, and Rayleigh quotient**:
  `Papers.arxiv_2506_17659.def_edgeLaplacian_spectrum`,
  `Papers.arxiv_2506_17659.rmk_multiplicity_zero_eq`,
  `Papers.arxiv_2506_17659.rmk_multiplicity_zero_duality`,
  `Papers.arxiv_2506_17659.hyperflowerEdge_nonempty`,
  `Papers.arxiv_2506_17659.ex_hyperflower_edgeLapSpectrum`,
  `Papers.arxiv_2506_17659.ex_hyperflower_smallestEdgeLapEig`,
  `Papers.arxiv_2506_17659.edgeRayleighQuotient_eq_sum_input_sub_output`.
- **Convention 2, strong edge coloring spectral bound, and hyperflower sharpness**:
  `Papers.arxiv_2506_17659.conv_two_smallestEdgeLapEig_eq_div_iff`,
  `Papers.arxiv_2506_17659.edgeRayleighQuotient_one_eq_uniform`,
  `Papers.arxiv_2506_17659.edgeRayleighQuotient_edgeColorDiffIndicator`,
  `Papers.arxiv_2506_17659.thm_edgecoloring_mul`,
  `Papers.arxiv_2506_17659.thm_edgecoloring`,
  `Papers.arxiv_2506_17659.thm_edgecoloring_conv`,
  `Papers.arxiv_2506_17659.thm_edgecoloring_sharp_hyperflower`.
- **Equality-case dichotomy, final remark on `0`-multiplicity, and intended-domain witnesses**:
  `Papers.arxiv_2506_17659.prop_edgecoloring_eq_zero`,
  `Papers.arxiv_2506_17659.prop_edgecoloring_pos`,
  `Papers.arxiv_2506_17659.prop_edgecoloring`,
  `Papers.arxiv_2506_17659.rmk_edgecoloring_card_lt`,
  `Papers.arxiv_2506_17659.rmk_edgecoloring_lapMultiplicity_zero_ge`,
  `Papers.arxiv_2506_17659.prop_edgecoloring_pos_witness`,
  `Papers.arxiv_2506_17659.completeEquipartiteUniformEdge_nonempty`,
  `Papers.arxiv_2506_17659.rmk_edgecoloring_zero_witness`,
  `Papers.arxiv_2506_17659.rmk_edgecoloring_unrepaired_counterexample`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 6 (lines 1188–1315):
- `\label{def:edgeLaplacian}` (L1199–1209): `def_edgeLaplacian_spectrum`.
- `\label{rmk:multiplicity0}`, `\label{eq:multiplicity0}` (L1210–1219):
  `rmk_multiplicity_zero_eq`, `rmk_multiplicity_zero_duality`.
- Example on `H^c_{p,k}` edge Laplacian spectrum (L1220–1226):
  `ex_hyperflower_edgeLapSpectrum`, `ex_hyperflower_smallestEdgeLapEig`.
- Edge Rayleigh quotient expansion (L1227–1230):
  `edgeRayleighQuotient_eq_sum_input_sub_output`.
- `\label{conv:2}` (L1245–1252): `conv_two_smallestEdgeLapEig_eq_div_iff`.
- `\label{thm:edgecoloring}`, `\label{eq:edgecoloring}` (L1234–1240, proof L1255–1291):
  `edgeRayleighQuotient_one_eq_uniform`, `edgeRayleighQuotient_edgeColorDiffIndicator`,
  `thm_edgecoloring_mul`, `thm_edgecoloring`, `thm_edgecoloring_conv`,
  `thm_edgecoloring_sharp_hyperflower`.
- `\label{prop:edgecoloring}` (L1293–1310): `prop_edgecoloring_eq_zero`,
  `prop_edgecoloring_pos`, `prop_edgecoloring`.
- Final Remark (L1312–1315) and intended-domain witnesses: `rmk_edgecoloring_card_lt`,
  `rmk_edgecoloring_lapMultiplicity_zero_ge`, `prop_edgecoloring_pos_witness`,
  `completeEquipartiteUniformEdge_nonempty`, `rmk_edgecoloring_zero_witness`,
  `rmk_edgecoloring_unrepaired_counterexample`.

## Formalization Notes

- Positive vertex degrees (`∀ v, 0 < Γ.degree v`) and `[Nonempty Γ.Edge]` are required for `D⁻¹`,
  the trace identity `∑ μ_i = |V|`, and `μ₁ ≤ |V| / |E| ≤ μ_M` in `\label{rmk:multiplicity0}`
  (where the source writes `μ_N` for `μ_M` at L1217 and L1250), and `[Nonempty V]` is required for
  positive `avgDegree` in `\label{conv:2}`, and
  `\label{prop:edgecoloring}`; all unoriented (`Γ.IsUnoriented`, covering `Γ.IsAllInput`) uniform
  hypergraphs are supported.
- In the hyperflower `L¹` example (L1220–1226) and sharpness proof (L1286–1290), the multiset
  `{c^{(1)}, (c - k)^{(p - 1)}}` holds for all `1 ≤ p` and `1 ≤ k < c`, whereas `μ₁ = c - k` and
  strict positivity of `c / avgDegree - μ₁` require `2 ≤ p` (at `p = 1`, `p - 1 = 0` so
  `μ₁ = c = c / avgDegree`, covered by `\label{conv:2}`).
- In the final Remark (L1312–1315), the conclusion `m_V(0) ≥ |V| + χ' - 1 - |E|` (and
  `0 < m_V(0)` when `|E| < |V| + χ' - 1`) requires `μ₁ = 0` together with equality in
  `\label{thm:edgecoloring}` so that `m_E(0) ≥ χ' - 1` from `\label{prop:edgecoloring}` Part 1
  applies; without equality in `\label{thm:edgecoloring}`, the all-input triangle `K_3^+` has
  `|V| = |E| = χ' = 3` (`|E| < |V| + χ' - 1`) yet `m_V(0) = 0`
  (`rmk_edgecoloring_unrepaired_counterexample`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

/-! ### 1. Edge Laplacian, Zero-Multiplicity Duality, Hyperflower Spectrum, and Rayleigh Quotient -/

section EdgeLaplacianAndDuality

/-- Edge Laplacian matrix definition `L¹ = Iᵀ D⁻¹ I`, ascending non-negative spectrum
`0 ≤ μ₁ ≤ ⋯ ≤ μ_M`, and variational Rayleigh-quotient bounds. -/
theorem def_edgeLaplacian_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    Γ.edgeLapMatrix = Γ.incMatrixᵀ * Γ.invDegMatrix * Γ.incMatrix ∧
      Monotone Γ.edgeLapEigenvaluesInc ∧
      (∀ i : Fin (Fintype.card Γ.Edge), 0 ≤ Γ.edgeLapEigenvaluesInc i) ∧
      0 ≤ Γ.smallestEdgeLapEig ∧
      (∀ γ : Γ.Edge → ℝ, γ ≠ 0 →
        Γ.smallestEdgeLapEig ≤ Γ.edgeRayleighQuotient γ ∧
          Γ.edgeRayleighQuotient γ ≤ Γ.largestEdgeLapEig) ∧
      (∀ γ : Γ.Edge → ℝ, γ ≠ 0 → Γ.edgeRayleighQuotient γ = Γ.smallestEdgeLapEig →
        Γ.edgeLapMatrix *ᵥ γ = Γ.smallestEdgeLapEig • γ) ∧
      (∀ γ : Γ.Edge → ℝ, γ ≠ 0 → Γ.edgeRayleighQuotient γ = Γ.largestEdgeLapEig →
        Γ.edgeLapMatrix *ᵥ γ = Γ.largestEdgeLapEig • γ) :=
  ⟨Γ.edgeLapMatrix_def, Γ.edgeLapEigenvaluesInc_mono, Γ.edgeLapEigenvaluesInc_nonneg,
    Γ.smallestEdgeLapEig_nonneg,
    fun _ hγ ↦ ⟨Γ.smallestEdgeLapEig_le_edgeRayleighQuotient hγ,
      Γ.edgeRayleighQuotient_le_largestEdgeLapEig hγ⟩,
    fun _ hγ hrq ↦ Γ.edgeLapMatrix_mulVec_eq_smallestEdgeLapEig_of_rayleighQuotient hγ hrq,
    fun _ hγ hrq ↦ Γ.edgeLapMatrix_mulVec_eq_largestEdgeLapEig_of_rayleighQuotient hγ hrq⟩

/-- Unconditional nonzero eigenvalue multiplicity agreement between `L` and `L¹` and zero
multiplicity difference `m_V(0) - m_E(0) = |V| - |E|`. -/
theorem rmk_multiplicity_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) :
    (∀ μ : ℝ, μ ≠ 0 → Γ.lapMultiplicity μ = Γ.edgeLapMultiplicity μ) ∧
      (Γ.lapMultiplicity 0 : ℤ) - (Γ.edgeLapMultiplicity 0 : ℤ) =
        (Fintype.card V : ℤ) - (Fintype.card Γ.Edge : ℤ) :=
  ⟨fun _ hμ ↦ Γ.lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hμ,
    Γ.lapMultiplicity_zero_sub_edgeLapMultiplicity_zero⟩

/-- Vertex-edge Laplacian spectral duality, vanishing of `μ₁` when `|V| < |E|`, trace sum
`∑ μ_i = |V|`, and average bounds `μ₁ ≤ |V| / |E| ≤ μ_M` under positive vertex degrees. -/
theorem rmk_multiplicity_zero_duality {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v) :
    (∀ μ : ℝ, μ ≠ 0 → Γ.lapMultiplicity μ = Γ.edgeLapMultiplicity μ) ∧
      (Γ.lapMultiplicity 0 : ℤ) - (Γ.edgeLapMultiplicity 0 : ℤ) =
        (Fintype.card V : ℤ) - (Fintype.card Γ.Edge : ℤ) ∧
      (Fintype.card V < Fintype.card Γ.Edge → Γ.smallestEdgeLapEig = 0) ∧
      ∑ i : Fin (Fintype.card Γ.Edge), Γ.edgeLapEigenvaluesInc i = (Fintype.card V : ℝ) ∧
      Γ.smallestEdgeLapEig ≤ (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ∧
      (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ≤ Γ.largestEdgeLapEig :=
  ⟨fun _ hμ ↦ Γ.lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hμ,
    Γ.lapMultiplicity_zero_sub_edgeLapMultiplicity_zero,
    fun hlt ↦ Γ.smallestEdgeLapEig_eq_zero_of_card_lt hlt,
    Γ.sum_edgeLapEigenvaluesInc_eq_card hdeg,
    Γ.smallestEdgeLapEig_le_div hdeg,
    Γ.div_le_largestEdgeLapEig hdeg⟩

/-- Inner-product ratio and input-minus-output vertex expansion of the edge Rayleigh quotient
`Γ.edgeRayleighQuotient γ` for `γ : Γ.Edge → ℝ` (L1227–1230). -/
theorem edgeRayleighQuotient_eq_sum_input_sub_output {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    Γ.edgeRayleighQuotient γ = ((Γ.edgeLapMatrix *ᵥ γ) ⬝ᵥ γ) / (γ ⬝ᵥ γ) ∧
      Γ.edgeRayleighQuotient γ =
        (∑ v : V, (Γ.degree v : ℝ)⁻¹ * (by classical exact
          (∑ e : Γ.Edge, if Γ.IsInput v (e.1 : Set V) then γ e else 0) -
            (∑ e : Γ.Edge, if Γ.IsOutput v (e.1 : Set V) then γ e else 0)) ^ 2) /
          (∑ e : Γ.Edge, γ e ^ 2) := by
  classical
  refine ⟨by rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def, dotProduct_comm], ?_⟩
  rw [edgeRayleighQuotient_eq_sum_vertices]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  have hdiff : (∑ e : Γ.Edge, ((Γ.orient v (e.1 : Set V) : ℤ) : ℝ) * γ e) =
      (∑ e : Γ.Edge, if Γ.IsOutput v (e.1 : Set V) then γ e else 0) -
        (∑ e : Γ.Edge, if Γ.IsInput v (e.1 : Set V) then γ e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hv : v ∈ e.1
    · rcases isOutput_or_isInput_of_mem (mem_edgeFinset.mp e.2) (Finset.mem_coe.mpr hv) with
        ho | hi
      · simp [isOutput_iff.mp ho]
      · simp [isInput_iff.mp hi]
    · have h0 : Γ.orient v (e.1 : Set V) = 0 := Γ.orient_eq_zero_of_notMem (by simpa using hv)
      simp [isOutput_iff, isInput_iff, h0]
  rw [hdiff, ← neg_sub, neg_sq]

section HyperflowerSpectrum

private noncomputable def hyperflowerEdgeEquiv {c p k : ℕ} (hkc : k < c) :
    Fin p ≃ (hyperflower c p k).Edge :=
  Equiv.ofBijective
    (fun j : Fin p ↦ ⟨hyperflowerEdgeFinset c p k j, mem_edgeFinset.mpr ⟨j, rfl⟩⟩)
    ⟨fun j₁ j₂ h ↦ hyperflowerEdgeFinset_injective p hkc <|
      congrArg (fun t : Finset (Fin k ⊕ (Fin p × Fin (c - k))) ↦
        (t : Set (Fin k ⊕ (Fin p × Fin (c - k))))) (congrArg Subtype.val h),
      fun ⟨s, hs⟩ ↦ by
        obtain ⟨j, hj⟩ := (hyperflower_edges c p k).symm ▸ mem_edgeFinset.mp hs
        exact ⟨j, Subtype.ext (Finset.coe_injective hj)⟩⟩

private lemma hyperflowerEdgeEquiv_val {c p k : ℕ} (hkc : k < c) (j : Fin p) :
    (hyperflowerEdgeEquiv hkc j).1 = hyperflowerEdgeFinset c p k j := rfl

/-- When `1 ≤ p`, the hyperflower `hyperflower c p k` has at least one active edge. -/
theorem hyperflowerEdge_nonempty {c p k : ℕ} (hp : 1 ≤ p) :
    Nonempty (hyperflower c p k).Edge :=
  ⟨⟨hyperflowerEdgeFinset c p k ⟨0, hp⟩, mem_edgeFinset.mpr ⟨⟨0, hp⟩, rfl⟩⟩⟩

private lemma hyperflower_degree_pos {c p k : ℕ} (hkc : k < c) (hp : 1 ≤ p)
    (v : Fin k ⊕ (Fin p × Fin (c - k))) : 0 < (hyperflower c p k).degree v := by
  rcases v with i | ⟨j, m⟩
  · rw [degree_hyperflower_inl p hkc i]; exact hp
  · rw [degree_hyperflower_inr c p k j m]; exact Nat.one_pos

private lemma hyperflower_edgeLapMatrix_apply {c p k : ℕ} (hkc : k < c)
    (e₁ e₂ : (hyperflower c p k).Edge) :
    (hyperflower c p k).edgeLapMatrix e₁ e₂ =
      (if e₁ = e₂ then ((c - k : ℕ) : ℝ) else 0) + (k : ℝ) * (p : ℝ)⁻¹ := by
  let V₀ := Fin k ⊕ (Fin p × Fin (c - k))
  let j₁ : Fin p := (hyperflowerEdgeEquiv hkc).symm e₁
  let j₂ : Fin p := (hyperflowerEdgeEquiv hkc).symm e₂
  have he₁ : e₁.1 = hyperflowerEdgeFinset c p k j₁ := by
    rw [← hyperflowerEdgeEquiv_val hkc j₁, (hyperflowerEdgeEquiv hkc).apply_symm_apply]
  have he₂ : e₂.1 = hyperflowerEdgeFinset c p k j₂ := by
    rw [← hyperflowerEdgeEquiv_val hkc j₂, (hyperflowerEdgeEquiv hkc).apply_symm_apply]
  have hall := isAllInput_iff_forall_mem.mp (hyperflower_isAllInput c p k)
  rw [edgeLapMatrix_apply, Fintype.sum_sum_type, add_comm]
  congr 1
  · rw [Fintype.sum_prod_type]
    by_cases heq : e₁ = e₂
    · subst heq; simp only [↓reduceIte]; rw [Finset.sum_eq_single j₁]
      · have hconst : ∀ m ∈ (Finset.univ : Finset (Fin (c - k))),
            ((hyperflower c p k).degree (Sum.inr (j₁, m)) : ℝ)⁻¹ *
              (((hyperflower c p k).orient (Sum.inr (j₁, m)) (e₁.1 : Set V₀) : ℤ) : ℝ) *
              (((hyperflower c p k).orient (Sum.inr (j₁, m)) (e₁.1 : Set V₀) : ℤ) : ℝ) = 1 := by
          intro m _
          have hm : Sum.inr (j₁, m) ∈ (e₁.1 : Set V₀) := by
            rw [he₁]
            exact Finset.mem_coe.mpr ((mem_hyperflowerEdgeFinset_inr c p k j₁ j₁ m).mpr rfl)
          rw [degree_hyperflower_inr, isInput_iff.mp (hall _ (mem_edgeFinset.mp e₁.2) _ hm)]
          norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      · intro j _ hjne; refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : Sum.inr (j, m) ∉ (e₁.1 : Set V₀) := by
          rw [he₁, Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]; exact hjne
        rw [(hyperflower c p k).orient_eq_zero_of_notMem hnot]; simp
      · exact fun h ↦ absurd (Finset.mem_univ j₁) h
    · simp only [heq, ↓reduceIte]
      have hjne : j₁ ≠ j₂ := fun h ↦ heq ((hyperflowerEdgeEquiv hkc).symm.injective h)
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hj1 : j = j₁
      · have hnot2 : Sum.inr (j, m) ∉ (e₂.1 : Set V₀) := by
          rw [he₂, Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]; exact hj1 ▸ hjne
        rw [(hyperflower c p k).orient_eq_zero_of_notMem hnot2]; simp
      · have hnot1 : Sum.inr (j, m) ∉ (e₁.1 : Set V₀) := by
          rw [he₁, Finset.mem_coe, mem_hyperflowerEdgeFinset_inr]; exact hj1
        rw [(hyperflower c p k).orient_eq_zero_of_notMem hnot1]; simp
  · have hconst : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ((hyperflower c p k).degree (Sum.inl i) : ℝ)⁻¹ *
          (((hyperflower c p k).orient (Sum.inl i) (e₁.1 : Set V₀) : ℤ) : ℝ) *
          (((hyperflower c p k).orient (Sum.inl i) (e₂.1 : Set V₀) : ℤ) : ℝ) = (p : ℝ)⁻¹ := by
      intro i _
      have hi1 : Sum.inl i ∈ (e₁.1 : Set V₀) := by
        rw [he₁]; exact Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j₁ i)
      have hi2 : Sum.inl i ∈ (e₂.1 : Set V₀) := by
        rw [he₂]; exact Finset.mem_coe.mpr (mem_hyperflowerEdgeFinset_inl c p k j₂ i)
      rw [degree_hyperflower_inl p hkc i,
        isInput_iff.mp (hall _ (mem_edgeFinset.mp e₁.2) _ hi1),
        isInput_iff.mp (hall _ (mem_edgeFinset.mp e₂.2) _ hi2)]
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]

private lemma hyperflower_edgeLapMatrix_mulVec_of_sum_eq_zero {c p k : ℕ} (hkc : k < c)
    {γ : (hyperflower c p k).Edge → ℝ} (hsum : ∑ e : (hyperflower c p k).Edge, γ e = 0) :
    (hyperflower c p k).edgeLapMatrix *ᵥ γ = ((c - k : ℕ) : ℝ) • γ := by
  ext e₁
  simp only [Matrix.mulVec, dotProduct, hyperflower_edgeLapMatrix_apply hkc, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hsum, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]

private lemma hyperflower_one_le_edgeLapMultiplicity_c {c p k : ℕ} (hkc : k < c) (hp : 1 ≤ p) :
    1 ≤ (hyperflower c p k).edgeLapMultiplicity (c : ℝ) := by
  have h1 : (1 : (hyperflower c p k).Edge → ℝ) ≠ 0 := by
    obtain ⟨e₀⟩ := hyperflowerEdge_nonempty (c := c) (k := k) hp
    exact fun h0 ↦ one_ne_zero (congrFun h0 e₀)
  have hli : LinearIndependent ℝ (fun _ : Fin 1 ↦ (1 : (hyperflower c p k).Edge → ℝ)) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      rw [Fin.sum_univ_one] at hg; rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp hg).resolve_right h1
  exact finrank_le_edgeLapMultiplicity_of_linearIndependent hli fun _ ↦
    edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform (hyperflower_degree_pos hkc hp)
      (hyperflower_isAllInput c p k).isUnoriented (hyperflower_isUniform p hkc.le)

private lemma hyperflower_pred_le_edgeLapMultiplicity_sub {c p k : ℕ} (hkc : k < c)
    (hp : 1 ≤ p) : p - 1 ≤ (hyperflower c p k).edgeLapMultiplicity ((c - k : ℕ) : ℝ) := by
  classical
  let eqv := hyperflowerEdgeEquiv (c := c) (p := p) (k := k) hkc
  let e₀ := eqv ⟨0, hp⟩
  let g : Fin (p - 1) → (hyperflower c p k).Edge → ℝ := fun t e ↦
    if e = e₀ then 1 else if e = eqv ⟨t.1 + 1, by omega⟩ then -1 else 0
  have hne0 : ∀ t : Fin (p - 1), eqv ⟨t.1 + 1, by omega⟩ ≠ e₀ := fun t h ↦ by
    have hval := congrArg Fin.val (eqv.injective h); dsimp only at hval; omega
  have hsum0 : ∀ t : Fin (p - 1), ∑ e : (hyperflower c p k).Edge, g t e = 0 := fun t ↦ by
    dsimp only [g]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]; simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hne0 t, Finset.mem_univ (eqv ⟨t.1 + 1, by omega⟩)⟩)]
    simp only [hne0 t, ↓reduceIte]
    rw [Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]]
    ring
  have hli : LinearIndependent ℝ g := linearIndependent_iff'.mpr fun s a hsum t ht ↦ by
    let et := eqv ⟨t.1 + 1, by omega⟩
    have heval := congrFun hsum et
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single t] at heval
    · dsimp only [g] at heval
      simpa only [et, hne0 t, ↓reduceIte, mul_neg, mul_one, neg_eq_zero] using heval
    · intro r _ hrt
      have hne_rt : et ≠ eqv ⟨r.1 + 1, by omega⟩ := fun h ↦ hrt <| Fin.ext <| by
        have h1 := congrArg Fin.val (eqv.injective h); dsimp only at h1; omega
      dsimp only [g]; simp [et, hne0 t, hne_rt]
    · exact fun hnot ↦ absurd ht hnot
  exact finrank_le_edgeLapMultiplicity_of_linearIndependent hli
    (fun t ↦ hyperflower_edgeLapMatrix_mulVec_of_sum_eq_zero hkc (hsum0 t))

/-- Complete edge Laplacian spectrum of the `c`-uniform hyperflower `H^c_{p,k}` (`1 ≤ k < c`,
`1 ≤ p`): eigenvalue `c` has multiplicity `1`, eigenvalue `c - k` has multiplicity `p - 1`,
the eigenvalue multiset is `{c^{(1)}, (c - k)^{(p - 1)}}`, and both nonzero multiplicities match
those of the vertex normalized Laplacian `L` (Example, L1220–1226). -/
theorem ex_hyperflower_edgeLapSpectrum {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c) (hp : 1 ≤ p) :
    (hyperflower c p k).edgeLapMultiplicity (c : ℝ) = 1 ∧
      (hyperflower c p k).edgeLapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 ∧
      Multiset.map (hyperflower c p k).edgeLapEigenvaluesInc Finset.univ.val =
        {(c : ℝ)} + Multiset.replicate (p - 1) ((c - k : ℕ) : ℝ) ∧
      (hyperflower c p k).lapMultiplicity (c : ℝ) = 1 ∧
      (hyperflower c p k).lapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 := by
  classical
  have hcard : Fintype.card (hyperflower c p k).Edge = p :=
    (hyperflower c p k).card_edge.trans (card_edgeFinset_hyperflower p hkc)
  have hge_c := hyperflower_one_le_edgeLapMultiplicity_c (k := k) hkc hp
  have hge_ck := hyperflower_pred_le_edgeLapMultiplicity_sub (k := k) hkc hp
  have hlt_eig : ((c - k : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast (show c - k < c by omega)
  let Sc := Finset.univ.filter fun i ↦ (hyperflower c p k).edgeLapEigenvaluesInc i = (c : ℝ)
  let Sck := Finset.univ.filter fun i ↦
    (hyperflower c p k).edgeLapEigenvaluesInc i = ((c - k : ℕ) : ℝ)
  have hSc : #Sc = (hyperflower c p k).edgeLapMultiplicity (c : ℝ) := by
    rw [edgeLapMultiplicity_def]
  have hSck : #Sck = (hyperflower c p k).edgeLapMultiplicity ((c - k : ℕ) : ℝ) := by
    rw [edgeLapMultiplicity_def]
  have hdisj : Disjoint Sc Sck := Finset.disjoint_left.mpr fun i hic hick ↦
    hlt_eig.ne' ((Finset.mem_filter.mp hic).2.symm.trans (Finset.mem_filter.mp hick).2)
  have hunion_le : #(Sc ∪ Sck) ≤ p := (Finset.card_le_card (Finset.subset_univ _)).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fin, hcard])
  rw [Finset.card_union_of_disjoint hdisj, hSc, hSck] at hunion_le
  have heq_c : (hyperflower c p k).edgeLapMultiplicity (c : ℝ) = 1 := by omega
  have heq_ck : (hyperflower c p k).edgeLapMultiplicity ((c - k : ℕ) : ℝ) = p - 1 := by omega
  have hunion_eq : Sc ∪ Sck = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_union_of_disjoint hdisj, hSc, hSck, Finset.card_univ, Fintype.card_fin,
      hcard]; omega)
  have hms_c : Multiset.map (hyperflower c p k).edgeLapEigenvaluesInc Sc.val = {(c : ℝ)} := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hSc.trans heq_c)
    have hmem0 : i₀ ∈ Sc := hi₀ ▸ Finset.mem_singleton_self i₀
    rw [hi₀, Finset.singleton_val, Multiset.map_singleton, (Finset.mem_filter.mp hmem0).2]
  have hms_ck : Multiset.map (hyperflower c p k).edgeLapEigenvaluesInc Sck.val =
      Multiset.replicate (p - 1) ((c - k : ℕ) : ℝ) := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, Finset.card_val, hSck, heq_ck], fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact (Finset.mem_filter.mp (Finset.mem_def.mpr hi)).2
  have hms : Multiset.map (hyperflower c p k).edgeLapEigenvaluesInc Finset.univ.val =
      {(c : ℝ)} + Multiset.replicate (p - 1) ((c - k : ℕ) : ℝ) := by
    rw [← hunion_eq, ← Finset.disjUnion_eq_union Sc Sck hdisj, Finset.disjUnion_val,
      Multiset.map_add, hms_c, hms_ck]
  have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have hck_ne : ((c - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show c - k ≠ 0 by omega)
  exact ⟨heq_c, heq_ck, hms,
    ((hyperflower c p k).lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hc_ne).trans heq_c,
    ((hyperflower c p k).lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero hck_ne).trans heq_ck⟩

/-- For `1 ≤ k < c` and `2 ≤ p`, the hyperflower `H^c_{p,k}` has smallest edge Laplacian eigenvalue
`μ₁ = c - k` and largest edge Laplacian eigenvalue `μ_M = c`. -/
theorem ex_hyperflower_smallestEdgeLapEig {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c) (hp : 2 ≤ p) :
    have hne : Nonempty (hyperflower c p k).Edge := hyperflowerEdge_nonempty (by omega)
    (hyperflower c p k).smallestEdgeLapEig = ((c - k : ℕ) : ℝ) ∧
      (hyperflower c p k).largestEdgeLapEig = (c : ℝ) := by
  classical
  have hne : Nonempty (hyperflower c p k).Edge := hyperflowerEdge_nonempty (by omega)
  obtain ⟨hm_c, hm_ck, hms, -, -⟩ :=
    ex_hyperflower_edgeLapSpectrum (c := c) (p := p) (k := k) hk hkc (by omega)
  have hmem : ∀ i : Fin (Fintype.card (hyperflower c p k).Edge),
      (hyperflower c p k).edgeLapEigenvaluesInc i = (c : ℝ) ∨
        (hyperflower c p k).edgeLapEigenvaluesInc i = ((c - k : ℕ) : ℝ) := fun i ↦ by
    have hi : (hyperflower c p k).edgeLapEigenvaluesInc i ∈
        Multiset.map (hyperflower c p k).edgeLapEigenvaluesInc Finset.univ.val :=
      Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ i))
    rw [hms, Multiset.mem_add, Multiset.mem_singleton] at hi
    exact hi.imp_right Multiset.eq_of_mem_replicate
  have hlt_eig : ((c - k : ℕ) : ℝ) < (c : ℝ) := by exact_mod_cast (show c - k < c by omega)
  have hm_ck_pos : 0 < (hyperflower c p k).edgeLapMultiplicity ((c - k : ℕ) : ℝ) := by omega
  have hm_c_pos : 0 < (hyperflower c p k).edgeLapMultiplicity (c : ℝ) := by omega
  rw [edgeLapMultiplicity_def] at hm_ck_pos hm_c_pos
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hm_ck_pos
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hm_c_pos
  have hi₁_eq := (Finset.mem_filter.mp hi₁).2
  have hi₂_eq := (Finset.mem_filter.mp hi₂).2
  refine ⟨?_, ?_⟩
  · have hle := ((hyperflower c p k).smallestEdgeLapEig_le_edgeLapEigenvaluesInc i₁).trans
      hi₁_eq.le
    rcases hmem ⟨0, Fintype.card_pos⟩ with hc0 | hck0
    · rw [smallestEdgeLapEig_def] at hle; linarith
    · exact hck0
  · have hge := hi₂_eq.symm.le.trans
      ((hyperflower c p k).edgeLapEigenvaluesInc_le_largestEdgeLapEig i₂)
    rcases hmem ⟨Fintype.card (hyperflower c p k).Edge - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ with hcM | hckM
    · exact hcM
    · rw [largestEdgeLapEig_def] at hge; linarith

end HyperflowerSpectrum

end EdgeLaplacianAndDuality

/-! ### 2. Convention 2, Strong Edge Coloring Spectral Bound, and Hyperflower Sharpness -/

section ConventionTwoAndEdgeColoringBound

private lemma pos_uniform_of_degree_pos {V : Type*} [Finite V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {c : ℕ} (hc : Γ.IsUniform c) :
    0 < c := by
  classical
  let _ := Fintype.ofFinite V
  let v₀ : V := Classical.arbitrary V
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp ((Γ.card_incEdgeFinset v₀).symm ▸ hdeg v₀)
  rw [← hc.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he₀).1)]
  exact Finset.card_pos.mpr ⟨v₀, (mem_incEdgeFinset.mp he₀).2⟩

private lemma avgDegree_pos_of_degree_pos {V : Type*} [Fintype V] [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) : 0 < Γ.avgDegree := by
  rw [avgDegree_def]
  exact div_pos (Finset.sum_pos (fun v _ ↦ Nat.cast_pos.mpr (hdeg v)) Finset.univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

private lemma uniform_div_avgDegree_eq_card_div {V : Type*} [Fintype V] [Nonempty V]
    {Γ : OrientedHypergraph V} [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    {c : ℕ} (hc : Γ.IsUniform c) :
    (c : ℝ) / Γ.avgDegree = (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) := by
  have havg_ne : Γ.avgDegree ≠ 0 := (avgDegree_pos_of_degree_pos hdeg).ne'
  have hM_ne : (Fintype.card Γ.Edge : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hmul : Γ.avgDegree * (Fintype.card V : ℝ) = (c : ℝ) * (Fintype.card Γ.Edge : ℝ) := by
    rw [Γ.card_edge]; exact hc.avgDegree_mul_card
  rw [div_eq_div_iff havg_ne hM_ne]
  linarith

private lemma edgeLapMatrix_apply_of_isUnoriented {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (e₁ e₂ : Γ.Edge) :
    Γ.edgeLapMatrix e₁ e₂ =
      ∑ v : V, if v ∈ e₁.1 ∧ v ∈ e₂.1 then (Γ.degree v : ℝ)⁻¹ else 0 := by
  rw [edgeLapMatrix_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hmem
  · rcases hu with hin | hout
    · simp [isInput_iff.mp ((isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp e₁.2) v hmem.1),
        isInput_iff.mp ((isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp e₂.2) v hmem.2)]
    · simp [isOutput_iff.mp
          ((isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp e₁.2) v hmem.1),
        isOutput_iff.mp ((isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp e₂.2) v hmem.2)]
  · by_cases hv1 : v ∈ e₁.1
    · have hv2 : v ∉ (e₂.1 : Set V) := fun h2 ↦ hmem ⟨hv1, Finset.mem_coe.mp h2⟩
      rw [Γ.orient_eq_zero_of_notMem hv2]; simp
    · have hv1' : v ∉ (e₁.1 : Set V) := by simpa using hv1
      rw [Γ.orient_eq_zero_of_notMem hv1']; simp

private lemma edgeLapMatrix_apply_eq_zero_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) {e₁ e₂ : Γ.Edge}
    (hdisj : Disjoint (e₁.1 : Set V) (e₂.1 : Set V)) : Γ.edgeLapMatrix e₁ e₂ = 0 := by
  rw [edgeLapMatrix_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv1 : v ∈ (e₁.1 : Set V)
  · rw [Γ.orient_eq_zero_of_notMem (Set.disjoint_left.mp hdisj hv1)]; simp
  · rw [Γ.orient_eq_zero_of_notMem hv1]; simp

private lemma dotProduct_one_edge_eq_card {V : Type*} [Fintype V] (Γ : OrientedHypergraph V) :
    (1 : Γ.Edge → ℝ) ⬝ᵥ (1 : Γ.Edge → ℝ) = (Fintype.card Γ.Edge : ℝ) := by
  simp [dotProduct]

/-- Characterization of the boundary case `μ₁ = c / avgDegree = |V| / |E|`:
`c / avgDegree = |V| / |E|`, `μ₁ ≤ c / avgDegree`, and equality holds if and only if
`μ₁ = μ_M = c` and every vertex has degree `1` (equivalently, `Γ` consists of `|V| / c` pairwise
disjoint `c`-edges, so `Γ.strongEdgeChromNum = 1`). -/
theorem conv_two_smallestEdgeLapEig_eq_div_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    (c : ℝ) / Γ.avgDegree = (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ∧
      Γ.smallestEdgeLapEig ≤ (c : ℝ) / Γ.avgDegree ∧
      (Γ.smallestEdgeLapEig = (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ↔
        (Γ.smallestEdgeLapEig = (c : ℝ) ∧ Γ.largestEdgeLapEig = (c : ℝ) ∧
          ∀ v : V, Γ.degree v = 1)) ∧
      ((∀ v : V, Γ.degree v = 1) ↔
        (Γ.edges.PairwiseDisjoint id ∧ #Γ.edgeFinset = Fintype.card V / c ∧
          c ∣ Fintype.card V)) ∧
      (Γ.smallestEdgeLapEig = (c : ℝ) / Γ.avgDegree → Γ.strongEdgeChromNum = 1) := by
  have hdiv_eq := uniform_div_avgDegree_eq_card_div hdeg hc
  have hle_div := Γ.smallestEdgeLapEig_le_div hdeg
  have hc_pos := pos_uniform_of_degree_pos hdeg hc
  have hM_pos : (0 : ℝ) < (Fintype.card Γ.Edge : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1_ne : (1 : Γ.Edge → ℝ) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary Γ.Edge))
  have hrq1 : Γ.edgeRayleighQuotient 1 = (c : ℝ) := by
    rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def,
      edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc, dotProduct_smul, smul_eq_mul,
      dotProduct_one_edge_eq_card, mul_div_cancel_right₀ _ hM_pos.ne']
  have hiff1 : Γ.smallestEdgeLapEig = (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ↔
      (Γ.smallestEdgeLapEig = (c : ℝ) ∧ Γ.largestEdgeLapEig = (c : ℝ) ∧
        ∀ v : V, Γ.degree v = 1) := by
    constructor
    · intro hμ_eq
      have hsum0 : ∑ i : Fin (Fintype.card Γ.Edge),
          (Γ.edgeLapEigenvaluesInc i - Γ.smallestEdgeLapEig) = 0 := by
        rw [Finset.sum_sub_distrib, Γ.sum_edgeLapEigenvaluesInc_eq_card hdeg, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hμ_eq,
          mul_div_cancel₀ _ hM_pos.ne', sub_self]
      have hall_eq : ∀ i, Γ.edgeLapEigenvaluesInc i = Γ.smallestEdgeLapEig := fun i ↦
        sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          sub_nonneg.mpr (Γ.smallestEdgeLapEig_le_edgeLapEigenvaluesInc j)).mp hsum0 i
          (Finset.mem_univ i))
      have hmax_eq : Γ.largestEdgeLapEig = Γ.smallestEdgeLapEig := hall_eq _
      have hc_le : (c : ℝ) ≤ Γ.largestEdgeLapEig :=
        hrq1 ▸ Γ.edgeRayleighQuotient_le_largestEdgeLapEig h1_ne
      have hle_c : Γ.smallestEdgeLapEig ≤ (c : ℝ) :=
        hrq1 ▸ Γ.smallestEdgeLapEig_le_edgeRayleighQuotient h1_ne
      have hμc : Γ.smallestEdgeLapEig = (c : ℝ) := le_antisymm hle_c (hmax_eq ▸ hc_le)
      have hcard_mul : Fintype.card V = c * #Γ.edgeFinset := by
        have hreal : (Fintype.card V : ℝ) = (c : ℝ) * (Fintype.card Γ.Edge : ℝ) := by
          rw [← div_eq_iff hM_pos.ne', ← hμ_eq, hμc]
        rw [Γ.card_edge] at hreal
        exact_mod_cast hreal
      have hdeg1 : ∀ v : V, Γ.degree v = 1 := fun v ↦ by
        have hsum_deg : ∑ u : V, (Γ.degree u - 1) = 0 := by
          have hadd : ∑ u : V, ((Γ.degree u - 1) + 1) = ∑ u : V, Γ.degree u :=
            Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg u)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
            hc.sum_degree_eq_mul_card, ← hcard_mul] at hadd
          omega
        have hv0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v)).trans hsum_deg.le)
        have hv_pos := hdeg v
        omega
      exact ⟨hμc, hmax_eq.trans hμc, hdeg1⟩
    · rintro ⟨hμc, -, hdeg1⟩
      have hsum : ∑ v : V, Γ.degree v = Fintype.card V := by simp [hdeg1]
      have hreal : (Fintype.card V : ℝ) = (c : ℝ) * (Fintype.card Γ.Edge : ℝ) := by
        rw [Γ.card_edge]; exact_mod_cast hsum.symm.trans hc.sum_degree_eq_mul_card
      rw [hμc, hreal, mul_div_cancel_right₀ _ hM_pos.ne']
  have hiff2 : (∀ v : V, Γ.degree v = 1) ↔
      (Γ.edges.PairwiseDisjoint id ∧ #Γ.edgeFinset = Fintype.card V / c ∧
        c ∣ Fintype.card V) := by
    constructor
    · intro hdeg1
      have hpd : Γ.edges.PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦ by
        rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
        intro v hv1 hv2
        let f₁ : Finset V := (Set.toFinite e₁).toFinset
        let f₂ : Finset V := (Set.toFinite e₂).toFinset
        have hf1 : f₁ ∈ Γ.incEdgeFinset v :=
          mem_incEdgeFinset.mpr ⟨by simpa [f₁] using he₁, by simpa [f₁] using hv1⟩
        have hf2 : f₂ ∈ Γ.incEdgeFinset v :=
          mem_incEdgeFinset.mpr ⟨by simpa [f₂] using he₂, by simpa [f₂] using hv2⟩
        have hfne : f₁ ≠ f₂ := fun h ↦ hne (by
          have hc' := congrArg (fun t : Finset V ↦ (t : Set V)) h
          simpa [f₁, f₂] using hc')
        have hle2 : 2 ≤ #(Γ.incEdgeFinset v) := by
          rw [← Finset.card_pair hfne]
          exact Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hf1, Finset.singleton_subset_iff.mpr hf2⟩)
        rw [Γ.card_incEdgeFinset v, hdeg1 v] at hle2
        omega
      have hcardV : Fintype.card V = c * #Γ.edgeFinset := by
        have hsum : ∑ v : V, Γ.degree v = Fintype.card V := by simp [hdeg1]
        exact hsum.symm.trans hc.sum_degree_eq_mul_card
      exact ⟨hpd, by rw [hcardV, Nat.mul_div_right _ hc_pos], ⟨#Γ.edgeFinset, hcardV⟩⟩
    · rintro ⟨hpd, -, -⟩ v
      have hv_pos := hdeg v
      rw [← Γ.card_incEdgeFinset v] at hv_pos ⊢
      have hle1 : #(Γ.incEdgeFinset v) ≤ 1 := Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
        by_contra hne
        obtain ⟨he₁, hv₁⟩ := mem_incEdgeFinset.mp hs₁
        obtain ⟨he₂, hv₂⟩ := mem_incEdgeFinset.mp hs₂
        exact Set.disjoint_left.mp (hpd he₁ he₂ (fun h ↦ hne (Finset.coe_injective h))) hv₁ hv₂
      omega
  refine ⟨hdiv_eq, hdiv_eq ▸ hle_div, hiff1, hiff2, fun hμ_avg ↦ ?_⟩
  have hpd := (hiff2.mp (hiff1.mp (hdiv_eq ▸ hμ_avg)).2.2).1
  refine le_antisymm ?_ (Order.one_le_iff_pos.mpr Γ.strongEdgeChromNum_pos)
  rw [← Nat.cast_one (R := ℕ∞), strongEdgeChromNum_le_iff]
  exact ⟨fun _ ↦ 0, fun e₁ he₁ e₂ he₂ _ hne ↦ hpd he₁ he₂ hne⟩

/-- On an unoriented `c`-uniform hypergraph with positive vertex degrees and `[Nonempty Γ.Edge]`,
the all-ones edge function has edge Rayleigh quotient `c`, matching its pairwise overlap expansion
(L1265–1267). -/
theorem edgeRayleighQuotient_one_eq_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    Γ.edgeRayleighQuotient 1 = (c : ℝ) ∧
      (c : ℝ) =
        (∑ e : Γ.Edge, ∑ e' : Γ.Edge,
          ∑ v : V, if v ∈ e.1 ∧ v ∈ e'.1 then (Γ.degree v : ℝ)⁻¹ else 0) /
          (Fintype.card Γ.Edge : ℝ) := by
  have hM_ne : (Fintype.card Γ.Edge : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hrq : Γ.edgeRayleighQuotient 1 = (c : ℝ) := by
    rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def,
      edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc, dotProduct_smul, smul_eq_mul,
      dotProduct_one_edge_eq_card, mul_div_cancel_right₀ _ hM_ne]
  refine ⟨hrq, hrq.symm.trans ?_⟩
  rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def, dotProduct_one_edge_eq_card]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one,
    edgeLapMatrix_apply_of_isUnoriented hu]

private lemma edgeColorDiffIndicator_dotProduct_self {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (c' : Set V → α) {i j : α} (hij : i ≠ j) :
    (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ (edgeColorDiffIndicator Γ c' i j) =
      (#(Finset.univ.filter fun e : Γ.Edge ↦
        c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [dotProduct, edgeColorDiffIndicator_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hi : c' (e.1 : Set V) = i
  · simp [hi]
  · by_cases hj : c' (e.1 : Set V) = j
    · simp [hj, hij.symm]
    · simp [hi, hj]

private lemma edgeColorDiffIndicator_ne_zero_of_exists_mem {V α : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) {c' : Set V → α} {i : α} (j : α)
    (hi : ∃ e ∈ Γ.edges, c' e = i) : edgeColorDiffIndicator Γ c' i j ≠ 0 := by
  classical
  obtain ⟨e, he, hce⟩ := hi
  let ef : Γ.Edge := ⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr (by simpa using he)⟩
  intro h0
  have heval := congrFun h0 ef
  rw [edgeColorDiffIndicator_apply, Pi.zero_apply] at heval
  have hcef : c' (ef.1 : Set V) = i := by simpa [ef] using hce
  simp [hcef] at heval

/-- Explicit expansion of `Γ.edgeRayleighQuotient (edgeColorDiffIndicator Γ c' i j)` for distinct
colors `i ≠ j` of a strong edge coloring `c'` on an unoriented hypergraph (L1275–1276). -/
theorem edgeRayleighQuotient_edgeColorDiffIndicator {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (Γ : OrientedHypergraph V) (hu : Γ.IsUnoriented) {c' : Set V → α}
    (hc' : Γ.IsStrongEdgeColoring c') {i j : α} (hij : i ≠ j) :
    Γ.edgeRayleighQuotient (edgeColorDiffIndicator Γ c' i j) =
      ((∑ e : Γ.Edge, if c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j
          then ∑ v ∈ e.1, (Γ.degree v : ℝ)⁻¹ else 0) -
        2 * ∑ e : Γ.Edge, ∑ e' : Γ.Edge,
          if c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j
            then ∑ v : V, if v ∈ e.1 ∧ v ∈ e'.1 then (Γ.degree v : ℝ)⁻¹ else 0 else 0) /
        (#(Finset.univ.filter fun e : Γ.Edge ↦
          c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j) : ℝ) := by
  rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def,
    edgeColorDiffIndicator_dotProduct_self Γ c' hij]
  congr 1
  have hquad : (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
      (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j) =
      ∑ e : Γ.Edge, ∑ e' : Γ.Edge,
        edgeColorDiffIndicator Γ c' i j e * edgeColorDiffIndicator Γ c' i j e' *
          Γ.edgeLapMatrix e e' := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  have hdiag : ∀ e : Γ.Edge, Γ.edgeLapMatrix e e = ∑ v ∈ e.1, (Γ.degree v : ℝ)⁻¹ := fun e ↦ by
    rw [edgeLapMatrix_apply_of_isUnoriented hu]; simp only [and_self]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsame : ∀ e e' : Γ.Edge, e ≠ e' → c' (e.1 : Set V) = c' (e'.1 : Set V) →
      Γ.edgeLapMatrix e e' = 0 := fun e e' hne hcol ↦
    edgeLapMatrix_apply_eq_zero_of_disjoint Γ (hc' _ (mem_edgeFinset.mp e.2) _
      (mem_edgeFinset.mp e'.2) hcol (fun h ↦ hne (Subtype.ext (Finset.coe_injective h))))
  have hsplit : ∀ e e' : Γ.Edge,
      edgeColorDiffIndicator Γ c' i j e * edgeColorDiffIndicator Γ c' i j e' *
        Γ.edgeLapMatrix e e' =
      (if e = e' ∧ (c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j)
        then Γ.edgeLapMatrix e e else 0) -
      (if c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j then Γ.edgeLapMatrix e e' else 0) -
      (if c' (e.1 : Set V) = j ∧ c' (e'.1 : Set V) = i then Γ.edgeLapMatrix e e' else 0) := by
    intro e e'
    by_cases hee : e = e'
    · subst hee
      by_cases hi : c' (e.1 : Set V) = i
      · simp [edgeColorDiffIndicator_apply, hi, hij]
      · by_cases hj : c' (e.1 : Set V) = j
        · simp [edgeColorDiffIndicator_apply, hj, hij.symm]
        · simp [edgeColorDiffIndicator_apply, hi, hj]
    · simp only [hee, false_and, ↓reduceIte, zero_sub]
      by_cases he1i : c' (e.1 : Set V) = i
      · by_cases he2i : c' (e'.1 : Set V) = i
        · simp [he1i, he2i, hij, hsame e e' hee (he1i.trans he2i.symm)]
        · by_cases he2j : c' (e'.1 : Set V) = j <;>
            simp [edgeColorDiffIndicator_apply, he1i, he2i, he2j, Ne.symm hij]
      · by_cases he1j : c' (e.1 : Set V) = j
        · by_cases he2i : c' (e'.1 : Set V) = i
          · simp [edgeColorDiffIndicator_apply, he1j, he2i, hij.symm]
          · by_cases he2j : c' (e'.1 : Set V) = j
            · simp [he1i, he2i, hsame e e' hee (he1j.trans he2j.symm)]
            · simp [edgeColorDiffIndicator_apply, he1j, he2i, he2j]
        · simp [edgeColorDiffIndicator_apply, he1i, he1j]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hsum_diag : (∑ e : Γ.Edge, ∑ e' : Γ.Edge,
      if e = e' ∧ (c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j)
        then Γ.edgeLapMatrix e e else 0) =
      ∑ e : Γ.Edge, if c' (e.1 : Set V) = i ∨ c' (e.1 : Set V) = j
        then ∑ v ∈ e.1, (Γ.degree v : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_eq_single e]
    · simp [hdiag e]
    · intro e' _ hne; simp [hne.symm]
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  have hsum_ji : (∑ e : Γ.Edge, ∑ e' : Γ.Edge,
      if c' (e.1 : Set V) = j ∧ c' (e'.1 : Set V) = i then Γ.edgeLapMatrix e e' else 0) =
      ∑ e : Γ.Edge, ∑ e' : Γ.Edge,
        if c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j then Γ.edgeLapMatrix e e' else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    by_cases h : c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j
    · simp [h.1, h.2, Γ.isSymm_edgeLapMatrix.apply e' e]
    · simp [h, show ¬ (c' (e'.1 : Set V) = j ∧ c' (e.1 : Set V) = i) from fun ⟨a, b⟩ ↦ h ⟨b, a⟩]
  rw [hsum_diag, hsum_ji, show (∑ e : Γ.Edge, ∑ e' : Γ.Edge,
      if c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j then Γ.edgeLapMatrix e e' else 0) =
      ∑ e : Γ.Edge, ∑ e' : Γ.Edge, if c' (e.1 : Set V) = i ∧ c' (e'.1 : Set V) = j
        then ∑ v : V, if v ∈ e.1 ∧ v ∈ e'.1 then (Γ.degree v : ℝ)⁻¹ else 0 else 0 from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [edgeLapMatrix_apply_of_isUnoriented hu]]
  ring

private lemma sum_pairs_edgeColorDiffIndicator_sq {V : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) {k : ℕ} (hk : 1 ≤ k) (c' : Set V → Fin k) (e : Γ.Edge) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (edgeColorDiffIndicator Γ c' i j e) ^ 2) =
      2 * ((k : ℝ) - 1) := by
  let a : Fin k := c' (e.1 : Set V)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have ha : (∑ j ∈ Finset.univ.erase a, (edgeColorDiffIndicator Γ c' a j e) ^ 2) =
      (k : ℝ) - 1 := by
    have h1 : ∀ j ∈ Finset.univ.erase a, (edgeColorDiffIndicator Γ c' a j e) ^ 2 = 1 :=
      fun j _ ↦ by simp [edgeColorDiffIndicator_apply, a]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
  have hna : ∀ i ∈ Finset.univ.erase a,
      (∑ j ∈ Finset.univ.erase i, (edgeColorDiffIndicator Γ c' i j e) ^ 2) = 1 := fun i hi ↦ by
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    rw [Finset.sum_eq_single a]
    · simp [edgeColorDiffIndicator_apply, a, hia.symm]
    · intro j _ hja; simp [edgeColorDiffIndicator_apply, a, hia.symm, hja.symm]
    · exact fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hia.symm, Finset.mem_univ a⟩) hnot
  rw [ha, Finset.sum_congr rfl hna, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hk, Nat.cast_one]
  ring

private lemma sum_pairs_edgeColorDiffIndicator_mul {V : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) {k : ℕ} (c' : Set V → Fin k)
    {e₁ e₂ : Γ.Edge} (hcol : c' (e₁.1 : Set V) ≠ c' (e₂.1 : Set V)) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) = -2 := by
  simp_rw [edgeColorDiffIndicator_apply]
  set a : Fin k := c' (e₁.1 : Set V)
  set b : Fin k := c' (e₂.1 : Set V)
  have hab : a ≠ b := hcol
  have hrow : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.erase i,
        (if a = i then (1 : ℝ) else if a = j then -1 else 0) *
          (if b = i then 1 else if b = j then -1 else 0)) =
      (if i = a then -1 else 0) + (if i = b then -1 else 0) := fun i ↦ by
    by_cases hia : i = a
    · subst hia; rw [Finset.sum_eq_single b]
      · simp [hab, hab.symm]
      · intro j _ hjb; simp [hab.symm, hjb.symm]
      · exact fun hb ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) hb
    · by_cases hib : i = b
      · subst hib; rw [Finset.sum_eq_single a]
        · simp [hab, hab.symm]
        · intro j _ hja; simp [hab, hja.symm]
        · exact fun ha ↦ absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) ha
      · simp only [hia, hib, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases haj : a = j
        · subst haj; simp [Ne.symm hia, Ne.symm hib, hab.symm]
        · simp [Ne.symm hia, haj]
  simp_rw [hrow, Finset.sum_add_distrib]
  norm_num [Finset.sum_ite_eq']

private lemma sum_pairs_edgeColorDiffIndicator_dotProduct_self {V : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) {k : ℕ} (hk : 1 ≤ k) (c' : Set V → Fin k) :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ (edgeColorDiffIndicator Γ c' i j)) =
      2 * ((k : ℝ) - 1) * (Fintype.card Γ.Edge : ℝ) := by
  simp only [dotProduct, ← sq]
  simp_rw [fun i : Fin k ↦ (Finset.sum_comm :
    (∑ j ∈ Finset.univ.erase i, ∑ e : Γ.Edge, (edgeColorDiffIndicator Γ c' i j e) ^ 2) = _)]
  rw [Finset.sum_comm]
  simp_rw [sum_pairs_edgeColorDiffIndicator_sq Γ hk c']
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma sum_pairs_edgeColorDiffIndicator_quad {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) {k : ℕ} (hk : 1 ≤ k) {c' : Set V → Fin k}
    (hc' : Γ.IsStrongEdgeColoring c') :
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
        (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j)) =
      2 * (k : ℝ) * (Fintype.card V : ℝ) - 2 * (Fintype.card Γ.Edge : ℝ) * (c : ℝ) := by
  have hexp : ∀ i j : Fin k, (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
      (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j) = ∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge,
        (edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
          Γ.edgeLapMatrix e₁ e₂ := fun _ _ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp, show ∀ i : Fin k,
    (∑ j ∈ Finset.univ.erase i, ∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge,
      (edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
        Γ.edgeLapMatrix e₁ e₂) =
    ∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge, ∑ j ∈ Finset.univ.erase i,
      (edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
        Γ.edgeLapMatrix e₁ e₂ from fun _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
  rw [Finset.sum_comm]
  simp_rw [show ∀ e₁ : Γ.Edge,
    (∑ i : Fin k, ∑ e₂ : Γ.Edge, ∑ j ∈ Finset.univ.erase i,
      (edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
        Γ.edgeLapMatrix e₁ e₂) =
    ∑ e₂ : Γ.Edge, (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
        Γ.edgeLapMatrix e₁ e₂ from fun _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_mul])]
  have hpoint : ∀ e₁ e₂ : Γ.Edge,
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        edgeColorDiffIndicator Γ c' i j e₁ * edgeColorDiffIndicator Γ c' i j e₂) *
        Γ.edgeLapMatrix e₁ e₂ =
      (if e₁ = e₂ then 2 * (k : ℝ) * Γ.edgeLapMatrix e₁ e₁ else 0) -
        2 * Γ.edgeLapMatrix e₁ e₂ := fun e₁ e₂ ↦ by
    by_cases hee : e₁ = e₂
    · subst hee; simp_rw [← sq]; rw [sum_pairs_edgeColorDiffIndicator_sq Γ hk c' e₁]
      simp only [↓reduceIte]; ring
    · simp only [hee, ↓reduceIte, zero_sub]
      by_cases hcol : c' (e₁.1 : Set V) = c' (e₂.1 : Set V)
      · rw [edgeLapMatrix_apply_eq_zero_of_disjoint Γ (hc' _ (mem_edgeFinset.mp e₁.2) _
          (mem_edgeFinset.mp e₂.2) hcol (fun h ↦ hee (Subtype.ext (Finset.coe_injective h))))]
        ring
      · rw [sum_pairs_edgeColorDiffIndicator_mul Γ c' hcol]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib]
  have htr : (∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge,
      if e₁ = e₂ then 2 * (k : ℝ) * Γ.edgeLapMatrix e₁ e₁ else 0) =
      2 * (k : ℝ) * (Fintype.card V : ℝ) := by
    rw [show (∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge,
        if e₁ = e₂ then 2 * (k : ℝ) * Γ.edgeLapMatrix e₁ e₁ else 0) =
        2 * (k : ℝ) * Γ.edgeLapMatrix.trace by
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.sum_eq_single e₁]; · simp
      · intro _ _ hne; simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ e₁) h,
      Γ.trace_edgeLapMatrix_eq_trace_symNormLapMatrix, Γ.trace_symNormLapMatrix_eq_card hdeg]
  have hall : (∑ e₁ : Γ.Edge, ∑ e₂ : Γ.Edge, 2 * Γ.edgeLapMatrix e₁ e₂) =
      2 * (Fintype.card Γ.Edge : ℝ) * (c : ℝ) := by
    have h1 := congrArg ((1 : Γ.Edge → ℝ) ⬝ᵥ ·)
      (edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc)
    simp only [dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one, Pi.smul_apply,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    simp_rw [← Finset.mul_sum]; rw [h1]; ring
  rw [htr, hall]

private lemma quad_sub_smallestEdgeLapEig_nonneg {V α : Type*} [Fintype V] [DecidableEq V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] {c' : Set V → α}
    {i : α} (j : α) (hi : ∃ e ∈ Γ.edges, c' e = i) :
    0 ≤ (edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
        (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j) -
      Γ.smallestEdgeLapEig *
        ((edgeColorDiffIndicator Γ c' i j) ⬝ᵥ (edgeColorDiffIndicator Γ c' i j)) := by
  let γ := edgeColorDiffIndicator Γ c' i j
  have hne : γ ≠ 0 := edgeColorDiffIndicator_ne_zero_of_exists_mem Γ j hi
  have hpos : 0 < γ ⬝ᵥ γ := by
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun e _ ↦ mul_self_nonneg (γ e))
      ⟨e₀, Finset.mem_univ e₀, mul_self_pos.mpr he₀⟩
  have hrq := Γ.smallestEdgeLapEig_le_edgeRayleighQuotient hne
  rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def, le_div_iff₀ hpos] at hrq
  linarith

private lemma one_le_strongEdgeChromNum_toNat {V : Type*} [Finite V] (Γ : OrientedHypergraph V) :
    1 ≤ Γ.strongEdgeChromNum.toNat := by
  have hfin : Γ.strongEdgeChromNum ≠ ⊤ := Γ.strongEdgeChromNum_ne_top_of_fintype
  have hp := Γ.strongEdgeChromNum_pos
  rw [← ENat.natCast_toNat hfin] at hp
  exact Nat.cast_pos.mp hp

/-- **Strong edge coloring spectral bound, multiplication form**:
for every unoriented `c`-uniform hypergraph on nonempty `V` with `[Nonempty Γ.Edge]` and positive
vertex degrees, `c - μ₁ ≤ χ'(Γ) * (c / avgDegree - μ₁)`. -/
theorem thm_edgecoloring_mul {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    ((c : ℝ) - Γ.smallestEdgeLapEig) ≤
      (Γ.strongEdgeChromNum.toNat : ℝ) * ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) := by
  have hne_edges : Γ.edges.Nonempty := by
    obtain ⟨e₀⟩ := ‹Nonempty Γ.Edge›
    exact ⟨(e₀.1 : Set V), mem_edgeFinset.mp e₀.2⟩
  let k : ℕ := Γ.strongEdgeChromNum.toNat
  have hk_pos : 1 ≤ k := one_le_strongEdgeChromNum_toNat Γ
  obtain ⟨c', hc', hsurj⟩ := Γ.exists_isStrongEdgeColoring_fin_strongEdgeChromNum hne_edges
    Γ.strongEdgeChromNum_ne_top_of_fintype
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ((edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
          (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j) -
        Γ.smallestEdgeLapEig *
          ((edgeColorDiffIndicator Γ c' i j) ⬝ᵥ (edgeColorDiffIndicator Γ c' i j))) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      quad_sub_smallestEdgeLapEig_nonneg Γ j (hsurj i)
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_nonneg
  rw [sum_pairs_edgeColorDiffIndicator_quad hdeg hu hc hk_pos hc',
    sum_pairs_edgeColorDiffIndicator_dotProduct_self Γ hk_pos c'] at hsum_nonneg
  have hM_pos : (0 : ℝ) < (Fintype.card Γ.Edge : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [uniform_div_avgDegree_eq_card_div hdeg hc]
  have hmul_le : ((c : ℝ) - Γ.smallestEdgeLapEig) * (Fintype.card Γ.Edge : ℝ) ≤
      (k : ℝ) * ((Fintype.card V : ℝ) - Γ.smallestEdgeLapEig * (Fintype.card Γ.Edge : ℝ)) := by
    nlinarith
  have hdiv : ((Fintype.card V : ℝ) - Γ.smallestEdgeLapEig * (Fintype.card Γ.Edge : ℝ)) =
      ((Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) - Γ.smallestEdgeLapEig) *
        (Fintype.card Γ.Edge : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hM_pos.ne']
  rw [hdiv, ← mul_assoc] at hmul_le
  exact le_of_mul_le_mul_right hmul_le hM_pos

/-- **Strong edge coloring spectral bound, ratio form**: when `μ₁ < c / avgDegree`,
`(c - μ₁) / (c / avgDegree - μ₁) ≤ χ'(Γ)`. -/
theorem thm_edgecoloring {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c)
    (hlt : Γ.smallestEdgeLapEig < (c : ℝ) / Γ.avgDegree) :
    ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) ≤
      (Γ.strongEdgeChromNum.toNat : ℝ) := by
  rw [div_le_iff₀ (sub_pos.mpr hlt)]
  exact thm_edgecoloring_mul Γ hdeg hu hc

/-- **Strong edge coloring spectral bound with Convention 2**: unconditionally across both `μ₁ <
c / avgDegree` and the disjoint-edge
boundary `μ₁ = c / avgDegree` (where the ratio is defined to be `1`), the bound is at most
`χ'(Γ)`. -/
theorem thm_edgecoloring_conv {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    (if Γ.smallestEdgeLapEig = (c : ℝ) / Γ.avgDegree then (1 : ℝ)
      else ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) ≤
      (Γ.strongEdgeChromNum.toNat : ℝ) := by
  have hconv := conv_two_smallestEdgeLapEig_eq_div_iff Γ hdeg hu hc
  split_ifs with heq
  · rw [hconv.2.2.2.2 heq]; norm_num
  · exact thm_edgecoloring Γ hdeg hu hc (lt_of_le_of_ne hconv.2.1 heq)

/-- **Sharpness of `\label{thm:edgecoloring}` on hyperflowers (`H^c_{p,k}`, L1286–1290)**:
for `1 ≤ k < c` and `2 ≤ p`, `hyperflower c p k` satisfies `μ₁ < c / avgDegree` and attains
exact equality `χ'(H^c_{p,k}) = (c - μ₁) / (c / avgDegree - μ₁) = p`. -/
theorem thm_edgecoloring_sharp_hyperflower {c p k : ℕ} (hk : 1 ≤ k) (hkc : k < c)
    (hp : 2 ≤ p) :
    have hne : Nonempty (hyperflower c p k).Edge := hyperflowerEdge_nonempty (by omega)
    (hyperflower c p k).smallestEdgeLapEig < (c : ℝ) / (hyperflower c p k).avgDegree ∧
      ((hyperflower c p k).strongEdgeChromNum.toNat : ℝ) =
        ((c : ℝ) - (hyperflower c p k).smallestEdgeLapEig) /
          ((c : ℝ) / (hyperflower c p k).avgDegree - (hyperflower c p k).smallestEdgeLapEig) ∧
      ((hyperflower c p k).strongEdgeChromNum.toNat : ℝ) = (p : ℝ) := by
  have hne : Nonempty (hyperflower c p k).Edge := hyperflowerEdge_nonempty (by omega)
  have hneV : Nonempty (Fin k ⊕ (Fin p × Fin (c - k))) := ⟨Sum.inl ⟨0, hk⟩⟩
  let Γ := hyperflower c p k
  have hdeg := hyperflower_degree_pos (c := c) (p := p) (k := k) hkc (by omega)
  have hc := hyperflower_isUniform p hkc.le
  have hμ1 := (ex_hyperflower_smallestEdgeLapEig (c := c) (p := p) (k := k) hk hkc hp).1
  have hχ : (Γ.strongEdgeChromNum.toNat : ℝ) = (p : ℝ) := by
    rw [hyperflower_strongEdgeChromNum hk hkc (by omega), ENat.toNat_natCast]
  have hcardV : (Fintype.card (Fin k ⊕ (Fin p × Fin (c - k))) : ℝ) =
      (k : ℝ) + (p : ℝ) * ((c - k : ℕ) : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast; rfl
  have hcardE : (Fintype.card Γ.Edge : ℝ) = (p : ℝ) := by
    rw [Γ.card_edge, card_edgeFinset_hyperflower p hkc]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv : (c : ℝ) / Γ.avgDegree = ((c - k : ℕ) : ℝ) + (k : ℝ) / (p : ℝ) := by
    rw [uniform_div_avgDegree_eq_card_div hdeg hc, hcardV, hcardE]
    field_simp [hp_pos.ne']
    ring
  have hsub : (c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig = (k : ℝ) / (p : ℝ) := by
    rw [hdiv, hμ1]; ring
  have hnum : (c : ℝ) - Γ.smallestEdgeLapEig = (k : ℝ) := by
    rw [hμ1, Nat.cast_sub hkc.le]; ring
  refine ⟨by linarith [div_pos hk_pos hp_pos], ?_, hχ⟩
  rw [hχ, hnum, hsub]
  field_simp [hp_pos.ne', hk_pos.ne']

end ConventionTwoAndEdgeColoringBound

/-! ### 3. Equality-Case Dichotomy (`prop:edgecoloring`) and Final Remark (L1293–1315) -/

section EdgeColoringEqualityAndRemark

private lemma pred_strongEdgeChromNum_le_edgeLapMultiplicity_of_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Γ : OrientedHypergraph V} [Nonempty Γ.Edge]
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c)
    (hlt : Γ.smallestEdgeLapEig < (c : ℝ) / Γ.avgDegree)
    (heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) :
    ∃ (c' : Set V → Fin Γ.strongEdgeChromNum.toNat) (i₀ : Fin Γ.strongEdgeChromNum.toNat),
      LinearIndependent ℝ
        (fun j : {j : Fin Γ.strongEdgeChromNum.toNat // j ≠ i₀} ↦
          edgeColorDiffIndicator Γ c' i₀ j.1) ∧
      (∀ j : {j : Fin Γ.strongEdgeChromNum.toNat // j ≠ i₀},
        Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i₀ j.1 =
          Γ.smallestEdgeLapEig • edgeColorDiffIndicator Γ c' i₀ j.1) ∧
      Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.edgeLapMultiplicity Γ.smallestEdgeLapEig := by
  classical
  have hne_edges : Γ.edges.Nonempty := by
    obtain ⟨e₀⟩ := ‹Nonempty Γ.Edge›
    exact ⟨(e₀.1 : Set V), mem_edgeFinset.mp e₀.2⟩
  let k : ℕ := Γ.strongEdgeChromNum.toNat
  have hk_pos : 1 ≤ k := one_le_strongEdgeChromNum_toNat Γ
  let i₀ : Fin k := ⟨0, hk_pos⟩
  obtain ⟨c', hc', hsurj⟩ := Γ.exists_isStrongEdgeColoring_fin_strongEdgeChromNum hne_edges
    Γ.strongEdgeChromNum_ne_top_of_fintype
  have hmul_eq : ((c : ℝ) - Γ.smallestEdgeLapEig) =
      (k : ℝ) * ((Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) - Γ.smallestEdgeLapEig) := by
    have h1 := (eq_div_iff (sub_pos.mpr hlt).ne').mp heq
    rw [uniform_div_avgDegree_eq_card_div hdeg hc] at h1
    linarith
  have hM_ne : (Fintype.card Γ.Edge : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hsum_zero : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ((edgeColorDiffIndicator Γ c' i j) ⬝ᵥ
          (Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i j) -
        Γ.smallestEdgeLapEig *
          ((edgeColorDiffIndicator Γ c' i j) ⬝ᵥ (edgeColorDiffIndicator Γ c' i j))) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_pairs_edgeColorDiffIndicator_quad hdeg hu hc hk_pos hc',
      sum_pairs_edgeColorDiffIndicator_dotProduct_self Γ hk_pos c']
    have hdiv : ((Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) - Γ.smallestEdgeLapEig) *
        (Fintype.card Γ.Edge : ℝ) =
        (Fintype.card V : ℝ) - Γ.smallestEdgeLapEig * (Fintype.card Γ.Edge : ℝ) := by
      rw [sub_mul, div_mul_cancel₀ _ hM_ne]
    have hmulM : ((c : ℝ) - Γ.smallestEdgeLapEig) * (Fintype.card Γ.Edge : ℝ) =
        (k : ℝ) * ((Fintype.card V : ℝ) - Γ.smallestEdgeLapEig * (Fintype.card Γ.Edge : ℝ)) := by
      rw [hmul_eq, mul_assoc, hdiv]
    nlinarith
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    quad_sub_smallestEdgeLapEig_nonneg Γ j (hsurj i)).mp hsum_zero i₀ (Finset.mem_univ i₀)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    quad_sub_smallestEdgeLapEig_nonneg Γ j (hsurj i₀)).mp houter
  have heig : ∀ j : {j : Fin k // j ≠ i₀},
      Γ.edgeLapMatrix *ᵥ edgeColorDiffIndicator Γ c' i₀ j.1 =
        Γ.smallestEdgeLapEig • edgeColorDiffIndicator Γ c' i₀ j.1 := fun j ↦ by
    let γ := edgeColorDiffIndicator Γ c' i₀ j.1
    have hne : γ ≠ 0 := edgeColorDiffIndicator_ne_zero_of_exists_mem Γ j.1 (hsurj i₀)
    have hpos : 0 < γ ⬝ᵥ γ := by
      obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun e _ ↦ mul_self_nonneg (γ e))
        ⟨e₀, Finset.mem_univ e₀, mul_self_pos.mpr he₀⟩
    have hj0 := hinner j.1 (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
    have hrq : Γ.edgeRayleighQuotient γ = Γ.smallestEdgeLapEig := by
      rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def, div_eq_iff hpos.ne']; linarith
    exact Γ.edgeLapMatrix_mulVec_eq_smallestEdgeLapEig_of_rayleighQuotient hne hrq
  have hli := linearIndependent_edgeColorDiffIndicator Γ hsurj i₀
  have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqv := Fintype.equivOfCardEq (hcard_sub.trans (Fintype.card_fin (k - 1)).symm)
  exact ⟨c', i₀, hli, heig, finrank_le_edgeLapMultiplicity_of_linearIndependent
    (hli.comp eqv.symm eqv.symm.injective) (fun t ↦ heig (eqv.symm t))⟩

/-- **Equality case `μ₁ = 0` (`\label{prop:edgecoloring}` Part 1)**: if equality holds in
`\label{eq:edgecoloring}` and `μ₁ = 0`, then `Γ` is regular of degree `χ'(Γ)`,
`Γ.avgDegree = χ'(Γ)`, and `χ'(Γ) - 1 ≤ Γ.edgeLapMultiplicity 0`. -/
theorem prop_edgecoloring_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) (hμ0 : Γ.smallestEdgeLapEig = 0)
    (heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) :
    (∀ v : V, Γ.degree v = Γ.strongEdgeChromNum.toNat) ∧
      Γ.avgDegree = (Γ.strongEdgeChromNum.toNat : ℝ) ∧
      Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.edgeLapMultiplicity 0 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (pos_uniform_of_degree_pos hdeg hc)
  have hlt : Γ.smallestEdgeLapEig < (c : ℝ) / Γ.avgDegree := by
    rw [hμ0]; exact div_pos hc_pos (avgDegree_pos_of_degree_pos hdeg)
  have havg_eq : Γ.avgDegree = (Γ.strongEdgeChromNum.toNat : ℝ) := by
    have h1 := heq; rw [hμ0, sub_zero, sub_zero, div_div_cancel₀ hc_pos.ne'] at h1; exact h1.symm
  have hreg : ∀ v : V, Γ.degree v = Γ.strongEdgeChromNum.toNat := fun v ↦ by
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum_eq : ∑ u : V, ((Γ.strongEdgeChromNum.toNat : ℝ) - (Γ.degree u : ℝ)) = 0 := by
      have havg_def := havg_eq
      rw [avgDegree_def, div_eq_iff hV_ne] at havg_def
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, havg_def,
        mul_comm, sub_self]
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      sub_nonneg.mpr (Nat.cast_le.mpr (Γ.degree_le_strongEdgeChromNum u))).mp hsum_eq v
      (Finset.mem_univ v)
    exact Nat.cast_injective (sub_eq_zero.mp hv0).symm
  obtain ⟨-, -, -, -, hmult⟩ :=
    pred_strongEdgeChromNum_le_edgeLapMultiplicity_of_eq hdeg hu hc hlt heq
  exact ⟨hreg, havg_eq, hμ0 ▸ hmult⟩

/-- **Equality case `0 < μ₁` (`\label{prop:edgecoloring}` Part 2)**: if `0 < μ₁ < c / avgDegree`
and equality holds in `\label{eq:edgecoloring}`, then `1 ≤ χ'(Γ) - 1` and `μ₁` has multiplicity at
least `χ'(Γ) - 1` in both `L¹` and `L` (via lifting `γ_{1j} ↦ D⁻¹ I γ_{1j}`). -/
theorem prop_edgecoloring_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c)
    (hlt : Γ.smallestEdgeLapEig < (c : ℝ) / Γ.avgDegree) (hμ_pos : 0 < Γ.smallestEdgeLapEig)
    (heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) :
    1 ≤ Γ.strongEdgeChromNum.toNat - 1 ∧
      Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.edgeLapMultiplicity Γ.smallestEdgeLapEig ∧
      Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.lapMultiplicity Γ.smallestEdgeLapEig := by
  classical
  obtain ⟨c', i₀, hli, heig, hmultE⟩ :=
    pred_strongEdgeChromNum_le_edgeLapMultiplicity_of_eq hdeg hu hc hlt heq
  let k : ℕ := Γ.strongEdgeChromNum.toNat
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hcol1 : Γ.StrongEdgeColorable 1 := by
      rw [← strongEdgeChromNum_le_iff, ← ENat.natCast_toNat Γ.strongEdgeChromNum_ne_top_of_fintype]
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨col1, hcol1'⟩ := hcol1
    have hpd : Γ.edges.PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦
      hcol1' e₁ he₁ e₂ he₂ (Subsingleton.elim _ _) hne
    have hdeg1 : ∀ v : V, Γ.degree v = 1 := fun v ↦ by
      have hv_pos := hdeg v
      rw [← Γ.card_incEdgeFinset v] at hv_pos ⊢
      have hle1 : #(Γ.incEdgeFinset v) ≤ 1 := Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hpd (mem_incEdgeFinset.mp hs₁).1 (mem_incEdgeFinset.mp hs₂).1
          (fun h ↦ hne (Finset.coe_injective h)))
          (mem_incEdgeFinset.mp hs₁).2 (mem_incEdgeFinset.mp hs₂).2
      omega
    have hmat : Γ.edgeLapMatrix = Matrix.diagonal fun _ : Γ.Edge ↦ (c : ℝ) := by
      ext e₁ e₂
      by_cases hee : e₁ = e₂
      · subst hee
        rw [edgeLapMatrix_apply_of_isUnoriented hu, Matrix.diagonal_apply_eq]
        simp only [and_self, hdeg1, Nat.cast_one, inv_one, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
          hc.card_eq_of_mem_edgeFinset e₁.2]
      · rw [edgeLapMatrix_apply_eq_zero_of_disjoint Γ (hpd (mem_edgeFinset.mp e₁.2)
          (mem_edgeFinset.mp e₂.2) (fun h ↦ hee (Subtype.ext (Finset.coe_injective h)))),
          Matrix.diagonal_apply_ne _ hee]
    have hroot : ∀ r ∈ Γ.edgeLapMatrix.charpoly.roots, r = (c : ℝ) := fun r hr ↦ by
      rw [hmat, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
        Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.mem_nsmul] at hr
      exact Multiset.mem_singleton.mp hr.2
    have hμc : Γ.smallestEdgeLapEig = (c : ℝ) := hroot _ <| by
      rw [roots_charpoly_edgeLapMatrix, smallestEdgeLapEig_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ _))
    have hMc : Γ.largestEdgeLapEig = (c : ℝ) := hroot _ <| by
      rw [roots_charpoly_edgeLapMatrix, largestEdgeLapEig_def]
      exact Multiset.mem_map_of_mem _ (Finset.mem_def.mp (Finset.mem_univ _))
    have hconv := conv_two_smallestEdgeLapEig_eq_div_iff Γ hdeg hu hc
    linarith [hconv.1, hconv.2.2.1.mpr ⟨hμc, hMc, hdeg1⟩]
  have hcard_sub : Fintype.card {j : Fin k // j ≠ i₀} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqv := Fintype.equivOfCardEq (hcard_sub.trans (Fintype.card_fin (k - 1)).symm)
  obtain ⟨hli_L, heig_L⟩ := Γ.linearIndependent_normLapMatrix_of_edgeLapMatrix hμ_pos.ne'
    (hli.comp eqv.symm eqv.symm.injective) (fun t ↦ heig (eqv.symm t))
  exact ⟨by omega, hmultE, finrank_le_lapMultiplicity_of_linearIndependent hdeg hli_L heig_L⟩

/-- **Complete equality-case dichotomy**: under `μ₁ < c / avgDegree`
and equality `χ'(Γ) = (c - μ₁) / (c / avgDegree - μ₁)`, either `μ₁ = 0` (forcing `Γ` to be
`χ'(Γ)`-regular with `χ'(Γ) - 1 ≤ m_E(0)`) or `0 < μ₁` (forcing `χ'(Γ) - 1 ≤ m_E(μ₁)` and
`χ'(Γ) - 1 ≤ m_V(μ₁)`). -/
theorem prop_edgecoloring {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c)
    (hlt : Γ.smallestEdgeLapEig < (c : ℝ) / Γ.avgDegree)
    (heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) :
    (Γ.smallestEdgeLapEig = 0 ∨ 0 < Γ.smallestEdgeLapEig) ∧
      (Γ.smallestEdgeLapEig = 0 →
        (∀ v : V, Γ.degree v = Γ.strongEdgeChromNum.toNat) ∧
          Γ.avgDegree = (Γ.strongEdgeChromNum.toNat : ℝ) ∧
          Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.edgeLapMultiplicity 0) ∧
      (0 < Γ.smallestEdgeLapEig →
        1 ≤ Γ.strongEdgeChromNum.toNat - 1 ∧
          Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.edgeLapMultiplicity Γ.smallestEdgeLapEig ∧
          Γ.strongEdgeChromNum.toNat - 1 ≤ Γ.lapMultiplicity Γ.smallestEdgeLapEig) :=
  ⟨eq_or_lt_of_le Γ.smallestEdgeLapEig_nonneg |>.imp_left Eq.symm,
    fun h0 ↦ prop_edgecoloring_eq_zero Γ hdeg hu hc h0 heq,
    fun hpos ↦ prop_edgecoloring_pos Γ hdeg hu hc hlt hpos heq⟩

/-- **Final Remark, part 1 (L1312–1314)**: when `|V| < |E|`, `μ₁ = 0` and the spectral ratio
`(c - μ₁) / (c / avgDegree - μ₁)` collapses to `Γ.avgDegree`, which is bounded above by the
maximum vertex degree and hence by `χ'(Γ)`. -/
theorem rmk_edgecoloring_card_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    {c : ℕ} (hc : Γ.IsUniform c) (hMN : Fintype.card V < Fintype.card Γ.Edge) :
    Γ.smallestEdgeLapEig = 0 ∧
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) =
        Γ.avgDegree ∧
      Γ.avgDegree ≤ ((Finset.univ.sup' Finset.univ_nonempty Γ.degree : ℕ) : ℝ) ∧
      ((Finset.univ.sup' Finset.univ_nonempty Γ.degree : ℕ) : ℝ) ≤
        (Γ.strongEdgeChromNum.toNat : ℝ) := by
  have hμ0 : Γ.smallestEdgeLapEig = 0 := Γ.smallestEdgeLapEig_eq_zero_of_card_lt hMN
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (pos_uniform_of_degree_pos hdeg hc)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hμ0, by rw [hμ0, sub_zero, sub_zero, div_div_cancel₀ hc_pos.ne'], ?_,
    Nat.cast_le.mpr (Finset.sup'_le _ _ fun v _ ↦ Γ.degree_le_strongEdgeChromNum v)⟩
  rw [avgDegree_def, div_le_iff₀ hV_pos]
  calc (∑ v : V, (Γ.degree v : ℝ))
      ≤ ∑ _ : V, ((Finset.univ.sup' Finset.univ_nonempty Γ.degree : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v _ ↦
          Nat.cast_le.mpr (Finset.le_sup' Γ.degree (Finset.mem_univ v))
    _ = ((Finset.univ.sup' Finset.univ_nonempty Γ.degree : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Final Remark, part 2, repaired (L1314–1315)**: when `μ₁ = 0` and equality holds in
`\label{thm:edgecoloring}`, zero-multiplicity duality combined with
`χ'(Γ) - 1 ≤ m_E(0)` yields `|V| + χ'(Γ) - 1 - |E| ≤ m_V(0)` (and `0 < m_V(0)` whenever
`|E| < |V| + χ'(Γ) - 1`). -/
theorem rmk_edgecoloring_lapMultiplicity_zero_ge {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] (hdeg : ∀ v, 0 < Γ.degree v)
    (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) (hμ0 : Γ.smallestEdgeLapEig = 0)
    (heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((c : ℝ) - Γ.smallestEdgeLapEig) / ((c : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig)) :
    ((Fintype.card V : ℤ) + (Γ.strongEdgeChromNum.toNat : ℤ) - 1 -
        (Fintype.card Γ.Edge : ℤ) ≤ (Γ.lapMultiplicity 0 : ℤ)) ∧
      (Fintype.card V + Γ.strongEdgeChromNum.toNat - 1 - Fintype.card Γ.Edge ≤
        Γ.lapMultiplicity 0) ∧
      (Fintype.card Γ.Edge < Fintype.card V + Γ.strongEdgeChromNum.toNat - 1 →
        0 < Γ.lapMultiplicity 0) := by
  have hmE := (prop_edgecoloring_eq_zero Γ hdeg hu hc hμ0 heq).2.2
  have hadd := Γ.lapMultiplicity_zero_add_card_edge
  have hk_pos := one_le_strongEdgeChromNum_toNat Γ
  exact ⟨by omega, by omega, fun _ ↦ by omega⟩

end EdgeColoringEqualityAndRemark

/-! ### 4. Intended-Domain Witnesses and Final Remark Counterexample -/

section Witnesses

/-- Joint non-vacuity witness on `hyperflower 3 3 1` for `\label{prop:edgecoloring}` Part 2:
it is `3`-uniform, all-input, connected, non-regular, and satisfies `0 < μ₁ = 2 < 3 / avgDegree`
with equality `χ' = 3` and `m_E(2) = m_V(2) = 2 = χ' - 1`. -/
theorem prop_edgecoloring_pos_witness :
    let Γ := hyperflower 3 3 1
    have hne : Nonempty Γ.Edge := hyperflowerEdge_nonempty (by decide)
    Γ.IsAllInput ∧ Γ.IsUniform 3 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      0 < Γ.smallestEdgeLapEig ∧ Γ.smallestEdgeLapEig < (3 : ℝ) / Γ.avgDegree ∧
      (Γ.strongEdgeChromNum.toNat : ℝ) =
        ((3 : ℝ) - Γ.smallestEdgeLapEig) / ((3 : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) ∧
      Γ.strongEdgeChromNum.toNat - 1 = 2 ∧
      Γ.edgeLapMultiplicity Γ.smallestEdgeLapEig = 2 ∧
      Γ.lapMultiplicity Γ.smallestEdgeLapEig = 2 := by
  intro Γ
  have hne : Nonempty Γ.Edge := hyperflowerEdge_nonempty (by decide)
  have hspec := ex_hyperflower_edgeLapSpectrum (c := 3) (p := 3) (k := 1)
    (by decide) (by decide) (by decide)
  have hμ1 := (ex_hyperflower_smallestEdgeLapEig (c := 3) (p := 3) (k := 1)
    (by decide) (by decide) (by decide)).1
  have hsharp := thm_edgecoloring_sharp_hyperflower (c := 3) (p := 3) (k := 1)
    (by decide) (by decide) (by decide)
  have hχ_nat : Γ.strongEdgeChromNum.toNat = 3 := by
    rw [hyperflower_strongEdgeChromNum (by decide) (by decide) (by decide), ENat.toNat_natCast]
  refine ⟨hyperflower_isAllInput 3 3 1, hyperflower_isUniform 3 (by decide),
    isConnected_hyperflower 3 (by decide) (by decide),
    hyperflower_degree_pos (by decide) (by decide), by rw [hμ1]; norm_num, hsharp.1, hsharp.2.1,
    by omega, ?_, ?_⟩
  · rw [hμ1]; exact hspec.2.1
  · rw [hμ1]; exact hspec.2.2.2.2

private noncomputable def octahedronEdgeColor (e : Set (Σ _ : Fin 3, Fin 2)) : Fin 4 := by
  classical
  let b0 : Bool := decide ((⟨0, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e)
  let b1 : Bool := decide ((⟨1, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e)
  let b2 : Bool := decide ((⟨2, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e)
  exact ⟨(if xor b0 b2 then 2 else 0) + (if xor b1 b2 then 1 else 0), by
    cases xor b0 b2 <;> cases xor b1 b2 <;> decide⟩

private lemma octahedron_xor_cases (b0₁ b1₁ b2₁ b0₂ b1₂ b2₂ : Bool)
    (h : (if xor b0₁ b2₁ then 2 else 0) + (if xor b1₁ b2₁ then 1 else 0) =
      (if xor b0₂ b2₂ then 2 else 0) + (if xor b1₂ b2₂ then 1 else 0)) :
    (b0₁ = b0₂ ∧ b1₁ = b1₂ ∧ b2₁ = b2₂) ∨ (b0₁ ≠ b0₂ ∧ b1₁ ≠ b1₂ ∧ b2₁ ≠ b2₂) := by
  revert h
  cases b0₁ <;> cases b1₁ <;> cases b2₁ <;> cases b0₂ <;> cases b1₂ <;> cases b2₂ <;> decide

private lemma octahedron_fiber_mem_iff {e : Set (Σ _ : Fin 3, Fin 2)}
    (he : e ∈ (completeEquipartiteUniform 3 2 3).edges) (i : Fin 3) :
    ((⟨i, 1⟩ : Σ _ : Fin 3, Fin 2) ∈ e) ↔ ¬ ((⟨i, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e) := by
  rw [completeEquipartiteUniform_def, mem_completePartiteUniform_edges_iff] at he
  refine ⟨fun h1 h0 ↦ by
      have h := congrArg Sigma.snd (he.2 h1 h0 rfl); dsimp only at h
      exact absurd h (by decide),
    fun hnot0 ↦ ?_⟩
  let ef : Finset (Σ _ : Fin 3, Fin 2) := (Set.toFinite e).toFinset
  have hef : (ef : Set (Σ _ : Fin 3, Fin 2)) = e := (Set.toFinite e).coe_toFinset
  have hinj : Set.InjOn Sigma.fst (ef : Set (Σ _ : Fin 3, Fin 2)) := hef.symm ▸ he.2
  have hcard : #(ef.image Sigma.fst) = 3 := by
    rw [Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, hef, he.1]
  have himg : ef.image Sigma.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
  obtain ⟨⟨j, a⟩, hmem, hji⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
  dsimp only at hji; subst hji
  have hmem' : (⟨j, a⟩ : Σ _ : Fin 3, Fin 2) ∈ e := hef ▸ Finset.mem_coe.mpr hmem
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
  · exact absurd hmem' hnot0
  · exact hmem'

private lemma completeEquipartiteUniform_three_two_three_strongEdgeColorable :
    (completeEquipartiteUniform 3 2 3).StrongEdgeColorable 4 := by
  classical
  refine ⟨octahedronEdgeColor, fun e₁ he₁ e₂ he₂ hcol hne ↦ ?_⟩
  have hval := congrArg Fin.val hcol
  dsimp only [octahedronEdgeColor] at hval
  rcases octahedron_xor_cases _ _ _ _ _ _ hval with ⟨hb0, hb1, hb2⟩ | ⟨hb0, hb1, hb2⟩
  · refine absurd (Set.ext fun ⟨i, a⟩ ↦ ?_) hne
    have h0_eq : ∀ j : Fin 3, ((⟨j, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e₁) ↔
        ((⟨j, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e₂) := fun j ↦ by
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
      · simpa [decide_eq_decide] using hb0
      · simpa [decide_eq_decide] using hb1
      · simpa [decide_eq_decide] using hb2
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
    · exact h0_eq i
    · rw [octahedron_fiber_mem_iff he₁ i, octahedron_fiber_mem_iff he₂ i, h0_eq i]
  · rw [Set.disjoint_left]
    rintro ⟨i, a⟩ hx1 hx2
    have h0_ne : ∀ j : Fin 3,
        ¬ (((⟨j, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e₁) ↔ ((⟨j, 0⟩ : Σ _ : Fin 3, Fin 2) ∈ e₂)) := by
      intro j; rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
      · exact fun hiff ↦ hb0 (decide_eq_decide.mpr hiff)
      · exact fun hiff ↦ hb1 (decide_eq_decide.mpr hiff)
      · exact fun hiff ↦ hb2 (decide_eq_decide.mpr hiff)
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
    · exact h0_ne i ⟨fun _ ↦ hx2, fun _ ↦ hx1⟩
    · exact h0_ne i ⟨fun h ↦ absurd h ((octahedron_fiber_mem_iff he₁ i).mp hx1),
        fun h ↦ absurd h ((octahedron_fiber_mem_iff he₂ i).mp hx2)⟩

/-- When `c ≤ k` and `1 ≤ s`, `completeEquipartiteUniform c s k` has at least one active edge. -/
theorem completeEquipartiteUniformEdge_nonempty {c s k : ℕ} (hck : c ≤ k) (hs : 1 ≤ s) :
    Nonempty (completeEquipartiteUniform c s k).Edge := by
  obtain ⟨e, he⟩ := completeEquipartiteUniform_edges_nonempty (c := c) (s := s) (k := k) hck hs
  exact ⟨⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr (by simpa using he)⟩⟩

/-- Joint non-vacuity witness on `completeEquipartiteUniform 3 2 3` (`Γ^3(2, 3)`, `6` vertices,
`8` edges) for `\label{prop:edgecoloring}` Part 1 and the repaired Final Remark:
`|V| = 6 < 8 = |E|`, `μ₁ = 0`, `χ' = 4 = avgDegree` (attaining equality in
`\label{thm:edgecoloring}`), `|E| = 8 < 9 = |V| + χ' - 1`, and `0 < m_V(0)`. -/
theorem rmk_edgecoloring_zero_witness :
    let Γ := completeEquipartiteUniform 3 2 3
    have hne : Nonempty Γ.Edge :=
      completeEquipartiteUniformEdge_nonempty (by decide) (by decide)
    Γ.IsAllInput ∧ Γ.IsUniform 3 ∧ Γ.IsConnected ∧ (∀ v, Γ.degree v = 4) ∧
      Fintype.card (Σ _ : Fin 3, Fin 2) < Fintype.card Γ.Edge ∧
      Γ.smallestEdgeLapEig = 0 ∧
      Γ.strongEdgeChromNum.toNat = 4 ∧
      (Γ.strongEdgeChromNum.toNat : ℝ) =
        ((3 : ℝ) - Γ.smallestEdgeLapEig) / ((3 : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) ∧
      Fintype.card Γ.Edge <
        Fintype.card (Σ _ : Fin 3, Fin 2) + Γ.strongEdgeChromNum.toNat - 1 ∧
      0 < Γ.lapMultiplicity 0 := by
  intro Γ
  have hne : Nonempty Γ.Edge :=
    completeEquipartiteUniformEdge_nonempty (by decide) (by decide)
  have hdeg4 : ∀ v : Σ _ : Fin 3, Fin 2, Γ.degree v = 4 := fun v ↦ by
    rw [degree_completeEquipartiteUniform (by decide) 2 3 v]; decide
  have hdeg_pos : ∀ v : Σ _ : Fin 3, Fin 2, 0 < Γ.degree v := fun v ↦ by rw [hdeg4 v]; decide
  have hcardV : Fintype.card (Σ _ : Fin 3, Fin 2) = 6 := by decide
  have hc : Γ.IsUniform 3 := completeEquipartiteUniform_isUniform 3 2 3
  have hcardE : Fintype.card Γ.Edge = 8 := by
    have hsum := hc.sum_degree_eq_mul_card
    simp only [hdeg4, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul] at hsum
    rw [Γ.card_edge]; omega
  have hMN : Fintype.card (Σ _ : Fin 3, Fin 2) < Fintype.card Γ.Edge := by omega
  have hμ0 : Γ.smallestEdgeLapEig = 0 := Γ.smallestEdgeLapEig_eq_zero_of_card_lt hMN
  have hχ : Γ.strongEdgeChromNum.toNat = 4 := by
    have hge : 4 ≤ Γ.strongEdgeChromNum.toNat := by
      simpa only [hdeg4 ⟨0, 0⟩] using Γ.degree_le_strongEdgeChromNum ⟨0, 0⟩
    have hle : Γ.strongEdgeChromNum ≤ ((4 : ℕ) : ℕ∞) :=
      completeEquipartiteUniform_three_two_three_strongEdgeColorable.strongEdgeChromNum_le
    rw [← ENat.natCast_toNat Γ.strongEdgeChromNum_ne_top_of_fintype, Nat.cast_le] at hle; omega
  have havg4 : Γ.avgDegree = 4 := by
    rw [avgDegree_def]
    simp only [hdeg4, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]
    norm_num
  have heq : (Γ.strongEdgeChromNum.toNat : ℝ) =
      ((3 : ℝ) - Γ.smallestEdgeLapEig) / ((3 : ℝ) / Γ.avgDegree - Γ.smallestEdgeLapEig) := by
    rw [hχ, hμ0, havg4]; norm_num
  have hlt_bound : Fintype.card Γ.Edge <
      Fintype.card (Σ _ : Fin 3, Fin 2) + Γ.strongEdgeChromNum.toNat - 1 := by omega
  have hpos_mV := (rmk_edgecoloring_lapMultiplicity_zero_ge Γ hdeg_pos
    (completeEquipartiteUniform_isAllInput 3 2 3).isUnoriented hc hμ0 heq).2.2 hlt_bound
  exact ⟨completeEquipartiteUniform_isAllInput 3 2 3, hc,
    completeEquipartiteUniform_isConnected (by decide) (by decide) (by decide),
    hdeg4, hMN, hμ0, hχ, heq, hlt_bound, hpos_mV⟩

/-- Genuine-carrier counterexample (`K_3^+`, `completeEquipartiteUniform 2 1 3`) showing that in
the final Remark (L1314–1315), `|E| < |V| + χ' - 1` alone does not imply `0 < m_V(0)` without
`μ₁ = 0` and equality in `\label{thm:edgecoloring}`. -/
theorem rmk_edgecoloring_unrepaired_counterexample :
    let Γ := completeEquipartiteUniform 2 1 3
    Γ.IsAllInput ∧ Γ.IsUniform 2 ∧ Γ.IsConnected ∧ (∀ v, 0 < Γ.degree v) ∧
      Fintype.card (Σ _ : Fin 3, Fin 1) = 3 ∧
      Fintype.card Γ.Edge = 3 ∧
      Γ.strongEdgeChromNum.toNat = 3 ∧
      Fintype.card Γ.Edge <
        Fintype.card (Σ _ : Fin 3, Fin 1) + Γ.strongEdgeChromNum.toNat - 1 ∧
      Γ.lapMultiplicity 0 = 0 := by
  dsimp only
  set Γ := completeEquipartiteUniform 2 1 3 with hΓ_def
  have hdeg2 : ∀ v : Σ _ : Fin 3, Fin 1, Γ.degree v = 2 := fun v ↦ by
    rw [hΓ_def, degree_completeEquipartiteUniform (by decide) 1 3 v]; decide
  have hdeg_pos : ∀ v : Σ _ : Fin 3, Fin 1, 0 < Γ.degree v := fun v ↦ by rw [hdeg2 v]; decide
  have hcardV : Fintype.card (Σ _ : Fin 3, Fin 1) = 3 := by decide
  have hc : Γ.IsUniform 2 := completeEquipartiteUniform_isUniform 2 1 3
  have hcardE : Fintype.card Γ.Edge = 3 := by
    have hsum := hc.sum_degree_eq_mul_card
    simp only [hdeg2, Finset.sum_const, Finset.card_univ, hcardV, smul_eq_mul] at hsum
    rw [Γ.card_edge]; omega
  have hχ : Γ.strongEdgeChromNum.toNat = 3 := by
    have hfin := Γ.strongEdgeChromNum_ne_top_of_fintype
    have hle : Γ.strongEdgeChromNum.toNat ≤ 3 := by
      have hcol := Γ.strongEdgeColorable_of_fintype.strongEdgeChromNum_le
      rw [← Γ.card_edge, hcardE, show max 1 3 = 3 by decide,
        ← ENat.natCast_toNat hfin, Nat.cast_le] at hcol
      exact hcol
    obtain ⟨c', hc'⟩ := (Γ.strongEdgeChromNum_le_iff Γ.strongEdgeChromNum.toNat).mp
      (ENat.natCast_toNat hfin).ge
    have hinj : Function.Injective (fun e : Γ.Edge ↦ c' (e.1 : Set _)) := fun e₁ e₂ heq ↦ by
      by_contra hne
      have hdisj : Disjoint e₁.1 e₂.1 := Finset.disjoint_coe.mp
        (hc' _ (mem_edgeFinset.mp e₁.2) _ (mem_edgeFinset.mp e₂.2) heq
          (fun h ↦ hne (Subtype.ext (Finset.coe_injective h))))
      have hunion : #(e₁.1 ∪ e₂.1) ≤ 3 :=
        (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by rw [Finset.card_univ, hcardV])
      rw [Finset.card_union_of_disjoint hdisj, hc.card_eq_of_mem_edgeFinset e₁.2,
        hc.card_eq_of_mem_edgeFinset e₂.2] at hunion; omega
    have hge : 3 ≤ Γ.strongEdgeChromNum.toNat := by
      simpa [hcardE] using Fintype.card_le_of_injective _ hinj
    omega
  have hm0 : Γ.lapMultiplicity 0 = 0 := by
    rw [Γ.lapMultiplicity_eq_finrank_ker_normLapMatrix hdeg_pos 0]
    have hzero : ∀ h : (Σ _ : Fin 3, Fin 1) → ℝ, Γ.normLapMatrix *ᵥ h = 0 → h = 0 := fun h hh ↦ by
      have hquad : ∑ e : Γ.Edge,
          (∑ v ∈ e.1, ((Γ.orient v (e.1 : Set _) : ℤ) : ℝ) * h v) ^ 2 = 0 := by
        rw [← Γ.dotProduct_kirchhoffMatrix_mulVec, ← Γ.degInner_normLapMatrix_mulVec_eq hdeg_pos,
          hh, degInner_zero_right]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hquad
      have hall_in := isAllInput_iff_forall_mem.mp (completeEquipartiteUniform_isAllInput 2 1 3)
      have hpair : ∀ i j : Fin 3, i ≠ j → h ⟨i, 0⟩ + h ⟨j, 0⟩ = 0 := fun i j hij ↦ by
        let s : Finset (Σ _ : Fin 3, Fin 1) := {⟨i, 0⟩, ⟨j, 0⟩}
        have hne_ij : (⟨i, 0⟩ : Σ _ : Fin 3, Fin 1) ≠ ⟨j, 0⟩ :=
          fun hEq ↦ hij (congrArg Sigma.fst hEq)
        have hs_mem : s ∈ Γ.edgeFinset := by
          rw [mem_edgeFinset, hΓ_def, completeEquipartiteUniform_def,
            mem_completePartiteUniform_edges_iff]
          refine ⟨by rw [Set.ncard_coe_finset]; exact Finset.card_pair hne_ij, ?_⟩
          intro x hx y hy hfst
          rcases (by simpa [s] using hx : x = ⟨i, 0⟩ ∨ x = ⟨j, 0⟩) with rfl | rfl <;>
            rcases (by simpa [s] using hy : y = ⟨i, 0⟩ ∨ y = ⟨j, 0⟩) with rfl | rfl <;>
            first | rfl | exact absurd hfst hij | exact absurd hfst.symm hij
        have he0 := sq_eq_zero_iff.mp (hterm ⟨s, hs_mem⟩ (Finset.mem_univ _))
        change (∑ v ∈ s, ((Γ.orient v (s : Set _) : ℤ) : ℝ) * h v) = 0 at he0
        rw [Finset.sum_pair hne_ij,
          isInput_iff.mp (hall_in _ (hΓ_def ▸ mem_edgeFinset.mp hs_mem) ⟨i, 0⟩ (by simp [s])),
          isInput_iff.mp (hall_in _ (hΓ_def ▸ mem_edgeFinset.mp hs_mem) ⟨j, 0⟩ (by simp [s]))]
          at he0
        simp only [SignType.coe_neg, SignType.coe_one, Int.cast_neg, Int.cast_one] at he0; linarith
      have h01 := hpair 0 1 (by decide)
      have h12 := hpair 1 2 (by decide)
      have h02 := hpair 0 2 (by decide)
      ext ⟨i, a⟩
      simp only [Pi.zero_apply]
      rw [Subsingleton.elim a 0]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;> linarith
    have hsub : Subsingleton
        ↥(LinearMap.ker (Γ.normLapMatrix.mulVecLin - (0 : ℝ) • LinearMap.id)) :=
      ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ Subtype.ext <| by
        simp only [LinearMap.mem_ker, zero_smul, sub_zero, Matrix.mulVecLin_apply] at hf hg
        exact (hzero f hf).trans (hzero g hg).symm⟩
    exact Module.finrank_zero_of_subsingleton
  exact ⟨completeEquipartiteUniform_isAllInput 2 1 3, hc,
    completeEquipartiteUniform_isConnected (by decide) (by decide) (by decide),
    hdeg_pos, hcardV, hcardE, hχ, by omega, hm0⟩

end Witnesses

end Papers.arxiv_2506_17659
