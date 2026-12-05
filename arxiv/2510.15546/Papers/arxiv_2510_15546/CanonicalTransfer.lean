module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.HodgeIdentities
public import Papers.arxiv_2510_15546.UnitaryColor

/-!
# Canonical Friedrichs Realizations, Unitary Transfer, and Intended Witness

Formalizes the canonical-basis Friedrichs realizations, unitary spectral/dynamical transfer
corollaries (`thm:unitary-color`, `cor:unitary-conseq`, `cor:transfer`), normalized intertwining,
and the non-degenerate `triangleFlagComplex` witness (`arXiv:2510.15546`; the locally finite
counterexample to the unqualified operator-sum inclusion in `rem:4-7-forms` lives in
`OperatorSumCounterexample.lean`):

1. **Canonical realizations and unitary transfer (`thm:unitary-color`, `cor:unitary-conseq`,
   `cor:transfer`)**: `canonicalHodgeBlockForm`, `canonicalHodgeBlockOp`,
   `canonicalHodgeBlockFriedrichs`, `canonicalHodgeBlockSemigroup`,
   `unitaryConj_hodgeBlockFriedrichs_eq_canonical`, `realSpectralPVM_canonicalHodgeBlockFriedrichs`,
   `resolventSet_canonicalHodgeBlockFriedrichs`, `spectrum_canonicalHodgeBlockFriedrichs`,
   `isEssentiallySelfAdjoint_canonicalHodgeBlockOp_iff`, `hodgeBlockSemigroup_unitaryConj`,
   `resolvent_canonicalHodgeBlockFriedrichs_neg`, `kerHodgeBlockEquivCanonical`,
   `canonicalHodgeBlockFriedrichs_bound_iff`, `canonicalHodgeBlockFriedrichs_spectrum_subset_iff`,
   and `unweightedColorUnitary_normalizedFriedrichs`.
2. **Non-vacuous intended-domain witness**: `triangleFlagComplex_friedrichsBlocks_witness`.

## Formalization Notes

None (see `OperatorSumCounterexample.lean` for the `rem:4-7-forms` counterexample).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Canonical realizations and unitary spectral/dynamical transfer -/

section CanonicalFriedrichsAndTransfer

variable {V C : Type*} {n : ℕ} [LinearOrder C]

/-- Canonical-basis Hodge sesquilinear form `\mathfrak{q}_{k,\mathrm{can}}` on
`compactCanonicalCore S k hk`, transported from `hodgeBlockForm` via `compactCoreColorEquiv`. -/
@[expose] def canonicalHodgeBlockForm (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    compactCanonicalCore S k hk →ₗ⋆[ℂ] compactCanonicalCore S k hk →ₗ[ℂ] ℂ where
  toFun u :=
    (hodgeBlockForm S k hk hdeg ((compactCoreColorEquiv S c k hk).symm u)).comp
      (compactCoreColorEquiv S c k hk).symm.toLinearMap
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smulₛₗ]

theorem canonicalHodgeBlockForm_apply (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactCanonicalCore S k hk) :
    canonicalHodgeBlockForm S c k hk hdeg u v =
      hodgeBlockForm S k hk hdeg ((compactCoreColorEquiv S c k hk).symm u)
        ((compactCoreColorEquiv S c k hk).symm v) := rfl

theorem canonicalHodgeBlockForm_eq_tsum (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactCanonicalCore S k hk) :
    canonicalHodgeBlockForm S c k hk hdeg u v =
      (if k < n then ∑' s, (S.weightOnUnoriented s : ℂ) *
          star (canonicalCoboundary S.graph.toSimpleGraph c k u.1.toCochain s) *
          canonicalCoboundary S.graph.toSimpleGraph c k v.1.toCochain s else 0) +
      (match k with
        | 0 => 0
        | k' + 1 => ∑' s, (S.weightOnUnoriented s : ℂ) *
            star (canonicalCodifferential S c k' u.1.toCochain s) *
            canonicalCodifferential S c k' v.1.toCochain s) := by
  rw [canonicalHodgeBlockForm_apply, hodgeBlockForm_apply]
  congr 1
  · rw [upBlockForm_apply]
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, weightedL2_inner_eq_tsum,
        toCochain_coboundaryWeighted]
      exact (tsum_canonicalCoboundary_inner_eq_tsum_coboundary S c hk u.1 v.1).symm
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · cases k with
    | zero => simp only [downBlockForm_zero, LinearMap.zero_apply]
    | succ k' =>
      rw [downBlockForm_succ_apply, weightedL2_inner_eq_tsum,
        toCochain_codifferentialWeighted, toCochain_codifferentialWeighted]
      exact (tsum_canonicalCodifferential_inner_eq_tsum_codifferential S c hk u.1 v.1).symm

theorem canonicalHodgeBlockForm_conj_symm (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactCanonicalCore S k hk) :
    conj (canonicalHodgeBlockForm S c k hk hdeg u v) =
      canonicalHodgeBlockForm S c k hk hdeg v u :=
  hodgeBlockForm_conj_symm S k hk hdeg _ _

theorem canonicalHodgeBlockForm_nonneg (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (u : compactCanonicalCore S k hk) :
    0 ≤ (canonicalHodgeBlockForm S c k hk hdeg u u).re :=
  (hodgeBlockForm_nonneg S k hk hdeg _).1

theorem canonicalHodgeBlockForm_closable (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    {f : ℕ → compactCanonicalCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : CanonicalL2Cochain S k hk)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦
        canonicalHodgeBlockForm S c k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ canonicalHodgeBlockForm S c k hk hdeg (f j) (f j)) atTop (nhds 0) := by
  let g : ℕ → compactSkewCore S k hk := fun j ↦ (compactCoreColorEquiv S c k hk).symm (f j)
  have hg0 : Tendsto (fun j ↦ (g j : WeightedL2Cochain S k hk)) atTop (nhds 0) := by
    have hlim := ((colorUnitary S c k hk).symm.continuous.continuousAt.tendsto.comp hf0)
    rw [map_zero] at hlim
    exact hlim.congr fun _ ↦ rfl
  have hgq : Tendsto (fun p : ℕ × ℕ ↦ hodgeBlockForm S k hk hdeg (g p.1 - g p.2) (g p.1 - g p.2))
      (atTop ×ˢ atTop) (nhds 0) :=
    hfq.congr fun p ↦ by simp [g, canonicalHodgeBlockForm_apply]
  exact (hodgeBlockForm_closable S k hk hdeg hg0 hgq).congr fun _ ↦ rfl

/-- Canonical-basis core Hodge Laplacian `\Delta_{k,\mathrm{sym}}^{\mathrm{can}}` on
`compactCanonicalCore S k hk` under local finiteness (`def:canonical-basis`). -/
@[expose] def canonicalHodgeBlockOp (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    CanonicalL2Cochain S k hk →ₗ.[ℂ] CanonicalL2Cochain S k hk :=
  LinearPMap.unitaryConj (colorUnitary S c k hk) (hodgeBlockOp S k hk hlf)

theorem canonicalHodgeBlockOp_domain (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (canonicalHodgeBlockOp S c k hk hlf).domain = compactCanonicalCore S k hk := by
  ext g
  rw [canonicalHodgeBlockOp, LinearPMap.mem_unitaryConj_domain_iff, hodgeBlockOp_domain,
    mem_compactSkewCore_colorUnitary_symm_iff]

theorem toCochain_canonicalHodgeBlockOp (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (g : (canonicalHodgeBlockOp S c k hk hlf).domain) :
    (canonicalHodgeBlockOp S c k hk hlf g).toCochain =
      canonicalHodgeBlock S c k g.1.toCochain := by
  ext s
  dsimp only [canonicalHodgeBlockOp] at g ⊢
  rw [LinearPMap.unitaryConj_apply, colorUnitary_toCochain, toCochain_hodgeBlockOp]
  have heq : hodgeBlockFun S k = skewHodgeBlock S k := by
    funext f x
    rw [hodgeBlockFun_def]
    change downBlockFun S k f x + upBlockFun S k f x =
      skewDownBlock S k f x + skewUpBlock S k f x
    congr 1
  rw [heq]
  exact colorUnitary_skewHodgeBlock_symm S c hk g.1 s

theorem unitaryConj_hodgeBlockOp_eq_canonical (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    LinearPMap.unitaryConj (colorUnitary S c k hk) (hodgeBlockOp S k hk hlf) =
      canonicalHodgeBlockOp S c k hk hlf := rfl

/-- Canonical-basis Friedrichs realization `(\Delta_{k,\mathrm{sym}}^{\mathrm{can}})^{\mathrm{F}}`.
-/
@[expose] def canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    CanonicalL2Cochain S k hk →ₗ.[ℂ] CanonicalL2Cochain S k hk :=
  closableFormOp (canonicalHodgeBlockForm S c k hk hdeg)
    (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg) (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq)

/-- Contraction semigroup generated by `-canonicalHodgeBlockFriedrichs`. -/
@[expose] def canonicalHodgeBlockSemigroup (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (t : ℝ≥0) : CanonicalL2Cochain S k hk →L[ℂ] CanonicalL2Cochain S k hk :=
  closableFormSemigroup (canonicalHodgeBlockForm S c k hk hdeg)
    (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg) (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq) t

theorem isSelfAdjoint_canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    IsSelfAdjoint (canonicalHodgeBlockFriedrichs S c k hk hdeg) :=
  isSelfAdjoint_closableFormOp (canonicalHodgeBlockForm S c k hk hdeg)
    (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg) (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq)

theorem isNonnegative_canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp (canonicalHodgeBlockForm S c k hk hdeg)
    (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg) (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq)

private theorem canonicalForm_colorUnitary_eq (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactSkewCore S k hk) :
    canonicalHodgeBlockForm S c k hk hdeg
        ⟨colorUnitary S c k hk u.1, (mem_compactCanonicalCore_colorUnitary_iff S c u.1).mpr u.2⟩
        ⟨colorUnitary S c k hk v.1, (mem_compactCanonicalCore_colorUnitary_iff S c v.1).mpr v.2⟩ =
      hodgeBlockForm S k hk hdeg u v := by
  rw [canonicalHodgeBlockForm_apply]
  have hu := (compactCoreColorEquiv S c k hk).symm_apply_apply u
  have hv := (compactCoreColorEquiv S c k hk).symm_apply_apply v
  change hodgeBlockForm S k hk hdeg ((compactCoreColorEquiv S c k hk).symm
      ((compactCoreColorEquiv S c k hk) u))
    ((compactCoreColorEquiv S c k hk).symm ((compactCoreColorEquiv S c k hk) v)) = _
  rw [hu, hv]

private theorem unitaryConj_hodge_eq (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (colorUnitary S c k hk) (hodgeBlockFriedrichs S k hk hdeg) =
      canonicalHodgeBlockFriedrichs S c k hk hdeg :=
  unitaryConj_closableFormOp (colorUnitary S c k hk)
    (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (canonicalHodgeBlockForm S c k hk hdeg) (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg)
    (fun u ↦ (mem_compactCanonicalCore_colorUnitary_iff S c u).symm)
    (canonicalForm_colorUnitary_eq S c k hk hdeg) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq)

/-- **Theorem (`thm:unitary-color`)**: unitary intertwining extends to the Friedrichs
realizations `U_k \Delta_{k,\mathrm{skew}}^{\mathrm{F}} U_k^{-1} =
(\Delta_{k,\mathrm{sym}}^{\mathrm{can}})^{\mathrm{F}}`. -/
theorem unitaryConj_hodgeBlockFriedrichs_eq_canonical (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (colorUnitary S c k hk) (hodgeBlockFriedrichs S k hk hdeg) =
      canonicalHodgeBlockFriedrichs S c k hk hdeg :=
  unitaryConj_hodge_eq S c k hk hdeg

/-- **Corollary (`cor:unitary-conseq`)**: spectral measure intertwining. -/
theorem realSpectralPVM_canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).realSpectralPVM
        (isSelfAdjoint_canonicalHodgeBlockFriedrichs S c k hk hdeg) =
      ((hodgeBlockFriedrichs S k hk hdeg).realSpectralPVM
        (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)).unitaryConj (colorUnitary S c k hk) := by
  have heq := unitaryConj_hodge_eq S c k hk hdeg
  have h0 := LinearPMap.realSpectralPVM_unitaryConj (colorUnitary S c k hk)
    (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
  simpa only [heq] using h0

/-- **Corollary (`cor:unitary-conseq`)**: equality of resolvent sets. -/
theorem resolventSet_canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).resolventSet =
      (hodgeBlockFriedrichs S k hk hdeg).resolventSet := by
  ext z
  rw [← unitaryConj_hodge_eq S c k hk hdeg]
  exact LinearPMap.mem_resolventSet_unitaryConj_iff (colorUnitary S c k hk) _ z

/-- **Corollary (`cor:unitary-conseq`)**: equality of spectra. -/
theorem spectrum_canonicalHodgeBlockFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).spectrum =
      (hodgeBlockFriedrichs S k hk hdeg).spectrum := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, resolventSet_canonicalHodgeBlockFriedrichs S c k hk hdeg]

/-- **Corollary (`cor:unitary-conseq`)**: essential self-adjointness on the core holds for
one model iff it holds for the other. -/
theorem isEssentiallySelfAdjoint_canonicalHodgeBlockOp_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hlf : S.graph.IsLocallyFinite) :
    (canonicalHodgeBlockOp S c k hk hlf).IsEssentiallySelfAdjoint ↔
      (hodgeBlockOp S k hk hlf).IsEssentiallySelfAdjoint :=
  LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff (colorUnitary S c k hk)
    (hodgeBlockOp S k hk hlf)

/-- **Corollary (`cor:unitary-conseq`)**: semigroup intertwining
`U_k e^{-t \Delta_k^{\mathrm{F}}} U_k^{-1} = e^{-t (\Delta_k^{\mathrm{can}})^{\mathrm{F}}}`. -/
theorem hodgeBlockSemigroup_unitaryConj (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (t : ℝ≥0) (g : CanonicalL2Cochain S k hk) :
    colorUnitary S c k hk (hodgeBlockSemigroup S k hk hdeg t ((colorUnitary S c k hk).symm g)) =
      canonicalHodgeBlockSemigroup S c k hk hdeg t g :=
  closableFormSemigroup_unitaryConj (colorUnitary S c k hk)
    (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (canonicalHodgeBlockForm S c k hk hdeg) (canonicalHodgeBlockForm_conj_symm S c k hk hdeg)
    (canonicalHodgeBlockForm_nonneg S c k hk hdeg)
    (fun u ↦ (mem_compactCanonicalCore_colorUnitary_iff S c u).symm)
    (canonicalForm_colorUnitary_eq S c k hk hdeg) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
    (dense_compactCanonicalCore S k hk)
    (fun _ hf0 hfq ↦ canonicalHodgeBlockForm_closable S c k hk hdeg hf0 hfq) t g

/-- **Corollary (`cor:unitary-conseq`)**: resolvent intertwining at `-\lambda` for
`\lambda > 0`. -/
theorem resolvent_canonicalHodgeBlockFriedrichs_neg (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    {lam : ℝ} (hlam : 0 < lam) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).resolvent (-(lam : ℂ)) =
      (colorUnitary S c k hk : WeightedL2Cochain S k hk →L[ℂ] CanonicalL2Cochain S k hk) ∘L
        (hodgeBlockFriedrichs S k hk hdeg).resolvent (-(lam : ℂ)) ∘L
        ((colorUnitary S c k hk).symm :
          CanonicalL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk) := by
  have hres := (isNonnegative_hodgeBlockFriedrichs S k hk hdeg).neg_ofReal_mem_resolventSet
    (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg) hlam
  rw [← unitaryConj_hodge_eq S c k hk hdeg]
  exact LinearPMap.resolvent_unitaryConj (colorUnitary S c k hk) hres

/-- **Corollary (`cor:unitary-conseq`)**: `colorUnitary` maps `\ker \Delta_k^{\mathrm{F}}`
isometrically onto `\ker (\Delta_k^{\mathrm{can}})^{\mathrm{F}}`. -/
def kerHodgeBlockEquivCanonical (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    (hodgeBlockFriedrichs S k hk hdeg).ker ≃ₗᵢ[ℂ]
      (canonicalHodgeBlockFriedrichs S c k hk hdeg).ker where
  toFun u := ⟨colorUnitary S c k hk u.1, by
    rw [← unitaryConj_hodgeBlockFriedrichs_eq_canonical S c k hk hdeg]
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp u.2
    have hdom : colorUnitary S c k hk u.1 ∈
        (LinearPMap.unitaryConj (colorUnitary S c k hk)
          (hodgeBlockFriedrichs S k hk hdeg)).domain :=
      LinearPMap.mem_unitaryConj_domain_iff.mpr (by simp [hy])
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨colorUnitary S c k hk u.1, hdom⟩, rfl, ?_⟩
    rw [LinearPMap.unitaryConj_apply]
    have hs : (⟨(colorUnitary S c k hk).symm (colorUnitary S c k hk u.1),
        LinearPMap.mem_unitaryConj_domain_iff.mp hdom⟩ :
        (hodgeBlockFriedrichs S k hk hdeg).domain) = y :=
      Subtype.ext (((colorUnitary S c k hk).symm_apply_apply u.1).trans hy)
    rw [hs, hy0, map_zero]⟩
  invFun v := ⟨(colorUnitary S c k hk).symm v.1, by
    have hv : v.1 ∈ (LinearPMap.unitaryConj (colorUnitary S c k hk)
        (hodgeBlockFriedrichs S k hk hdeg)).ker :=
      (unitaryConj_hodgeBlockFriedrichs_eq_canonical S c k hk hdeg).symm ▸ v.2
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp hv
    have hdom : (colorUnitary S c k hk).symm v.1 ∈ (hodgeBlockFriedrichs S k hk hdeg).domain := by
      rw [hy]; exact LinearPMap.mem_unitaryConj_domain_iff.mp y.2
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨(colorUnitary S c k hk).symm v.1, hdom⟩, rfl, ?_⟩
    have hy0' : colorUnitary S c k hk (hodgeBlockFriedrichs S k hk hdeg
        ⟨(colorUnitary S c k hk).symm y.1, LinearPMap.mem_unitaryConj_domain_iff.mp y.2⟩) = 0 := by
      simpa only [LinearPMap.unitaryConj_apply] using hy0
    have h0 := (colorUnitary S c k hk).injective (hy0'.trans (map_zero _).symm)
    have hs : (⟨(colorUnitary S c k hk).symm v.1, hdom⟩ :
        (hodgeBlockFriedrichs S k hk hdeg).domain) =
        ⟨(colorUnitary S c k hk).symm y.1, LinearPMap.mem_unitaryConj_domain_iff.mp y.2⟩ :=
      Subtype.ext (congrArg (colorUnitary S c k hk).symm hy)
    rw [hs]; exact h0⟩
  left_inv u := Subtype.ext ((colorUnitary S c k hk).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((colorUnitary S c k hk).apply_symm_apply v.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  norm_map' u := (colorUnitary S c k hk).norm_map u.1

/-- **Corollary (`cor:transfer`)**: operator-norm bound transfer between the skew and canonical
Friedrichs realizations. -/
theorem canonicalHodgeBlockFriedrichs_bound_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (M : ℝ) :
    (∀ g : (canonicalHodgeBlockFriedrichs S c k hk hdeg).domain,
        ‖canonicalHodgeBlockFriedrichs S c k hk hdeg g‖ ≤ M * ‖(g : CanonicalL2Cochain S k hk)‖) ↔
      ∀ f : (hodgeBlockFriedrichs S k hk hdeg).domain,
        ‖hodgeBlockFriedrichs S k hk hdeg f‖ ≤ M * ‖(f : WeightedL2Cochain S k hk)‖ := by
  have heq := unitaryConj_hodgeBlockFriedrichs_eq_canonical S c k hk hdeg
  constructor
  · intro h f
    have hdom_u := LinearPMap.map_mem_unitaryConj_domain (colorUnitary S c k hk)
      (hodgeBlockFriedrichs S k hk hdeg) f
    have hdom : colorUnitary S c k hk f.1 ∈ (canonicalHodgeBlockFriedrichs S c k hk hdeg).domain :=
      heq ▸ hdom_u
    have hf := h ⟨colorUnitary S c k hk f.1, hdom⟩
    have happly : canonicalHodgeBlockFriedrichs S c k hk hdeg ⟨colorUnitary S c k hk f.1, hdom⟩ =
        colorUnitary S c k hk (hodgeBlockFriedrichs S k hk hdeg f) :=
      ((LinearPMap.ext_iff.mp heq.symm).2 (hf := hdom) (hg := hdom_u)).trans
        (LinearPMap.unitaryConj_apply_map (colorUnitary S c k hk) _ f)
    rw [happly, (colorUnitary S c k hk).norm_map, (colorUnitary S c k hk).norm_map] at hf
    exact hf
  · intro h g
    have hdom_u : g.1 ∈ (LinearPMap.unitaryConj (colorUnitary S c k hk)
        (hodgeBlockFriedrichs S k hk hdeg)).domain := heq.symm ▸ g.2
    have hdom_f := LinearPMap.mem_unitaryConj_domain_iff.mp hdom_u
    have hg := h ⟨(colorUnitary S c k hk).symm g.1, hdom_f⟩
    have happly : canonicalHodgeBlockFriedrichs S c k hk hdeg g =
        colorUnitary S c k hk
          (hodgeBlockFriedrichs S k hk hdeg ⟨(colorUnitary S c k hk).symm g.1, hdom_f⟩) :=
      ((LinearPMap.ext_iff.mp heq.symm).2 (hf := g.2) (hg := hdom_u)).trans
        (LinearPMap.unitaryConj_apply (colorUnitary S c k hk) _ ⟨g.1, hdom_u⟩)
    rw [happly, (colorUnitary S c k hk).norm_map]
    simpa only [(colorUnitary S c k hk).symm.norm_map] using hg

/-- **Corollary (`cor:transfer`)**: spectral containment transfer between the skew and
canonical Friedrichs realizations. -/
theorem canonicalHodgeBlockFriedrichs_spectrum_subset_iff (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees)
    (K : Set ℂ) :
    (canonicalHodgeBlockFriedrichs S c k hk hdeg).spectrum ⊆ K ↔
      (hodgeBlockFriedrichs S k hk hdeg).spectrum ⊆ K := by
  rw [spectrum_canonicalHodgeBlockFriedrichs S c k hk hdeg]

private lemma unitaryConj_unitaryConj {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (U₁ : H₁ ≃ₗᵢ[ℂ] H₂) (U₂ : H₂ ≃ₗᵢ[ℂ] H₃) (A : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj U₂ (LinearPMap.unitaryConj U₁ A) =
      LinearPMap.unitaryConj (U₁.trans U₂) A :=
  LinearPMap.ext (by ext y; simp [LinearPMap.mem_unitaryConj_domain_iff]) fun _ _ _ ↦ by
    simp only [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.trans_apply]; rfl

/-- **Normalized transfer remark**: `unweightedColorUnitary` intertwines the normalized skew and
canonical Friedrichs realizations via conjugation by `unweightedToWeightedEquiv` and
`unweightedToCanonicalEquiv`. -/
theorem unweightedColorUnitary_normalizedFriedrichs (S : WeightedFlagComplex V n)
    (c : S.graph.toSimpleGraph.Coloring C) (k : ℕ) (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) :
    LinearPMap.unitaryConj (unweightedColorUnitary S.graph.toSimpleGraph c k)
        (LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm
          (hodgeBlockFriedrichs S k hk hdeg)) =
      LinearPMap.unitaryConj (unweightedToCanonicalEquiv S k hk).symm
        (canonicalHodgeBlockFriedrichs S c k hk hdeg) := by
  rw [← unitaryConj_hodgeBlockFriedrichs_eq_canonical S c k hk hdeg,
    unitaryConj_unitaryConj (unweightedToWeightedEquiv S k hk).symm
      (unweightedColorUnitary S.graph.toSimpleGraph c k),
    unitaryConj_unitaryConj (colorUnitary S c k hk) (unweightedToCanonicalEquiv S k hk).symm]
  congr 1

end CanonicalFriedrichsAndTransfer

/-! ### 2. Non-vacuous intended-domain witness on `triangleFlagComplex` -/

section IntendedWitness

/-- Non-vacuous intended-domain witness on `triangleFlagComplex` exercising the total and block
Friedrichs realizations, canonical unitary intertwining at `k = 0, 1, 2`, and a non-zero harmonic
`0`-cochain in `\ker \Delta_0^{\mathrm{F}}`. -/
theorem triangleFlagComplex_friedrichsBlocks_witness :
    (hodgeTotalOp triangleFlagComplex isLocallyFinite_triangleFlagComplex).friedrichsExtension
        (hodgeTotalOp_isFormalAdjoint triangleFlagComplex isLocallyFinite_triangleFlagComplex)
        (hodgeTotalOp_isNonnegative triangleFlagComplex isLocallyFinite_triangleFlagComplex) =
      hodgeTotalFriedrichs triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex ∧
    (∀ k : Fin 3,
      LinearPMap.unitaryConj
          (colorUnitary triangleFlagComplex triangleColoring k.1 (Nat.le_of_lt_succ k.2))
          (hodgeBlockFriedrichs triangleFlagComplex k.1 (Nat.le_of_lt_succ k.2)
            hasFiniteUpDegrees_triangleFlagComplex) =
        canonicalHodgeBlockFriedrichs triangleFlagComplex triangleColoring k.1
          (Nat.le_of_lt_succ k.2) hasFiniteUpDegrees_triangleFlagComplex) ∧
    (∃ u : (hodgeBlockFriedrichs triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex).domain,
      u.1 ≠ 0 ∧
      hodgeBlockFriedrichs triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex u = 0) := by
  refine ⟨friedrichsExtension_hodgeTotalOp_eq triangleFlagComplex
      isLocallyFinite_triangleFlagComplex,
    fun k ↦ unitaryConj_hodgeBlockFriedrichs_eq_canonical triangleFlagComplex triangleColoring
      k.1 (Nat.le_of_lt_succ k.2) hasFiniteUpDegrees_triangleFlagComplex, ?_⟩
  let G := triangleFlagComplex.graph.toSimpleGraph
  let c1 : OrderedClique G 0 → ℂ := fun _ ↦ 1
  have hc1_skew : IsSkewCochain G 0 c1 := fun _ π ↦ by
    have hπ : π = 1 :=
      Equiv.ext fun i ↦ (Fin.eq_zero (π i)).trans (Fin.eq_zero i).symm
    subst hπ; simp [c1]
  have hfin0 : Finite (OrderedClique G 0) := Finite.of_injective Subtype.val Subtype.val_injective
  let w0 := weightedL2OfCompact triangleFlagComplex (Nat.zero_le 2) c1 hc1_skew (Set.toFinite _)
  have hw0_mem : w0 ∈ compactSkewCore triangleFlagComplex 0 (Nat.zero_le 2) :=
    weightedL2OfCompact_mem_compactSkewCore triangleFlagComplex (Nat.zero_le 2) c1 hc1_skew
      (Set.toFinite _)
  have hw0_ne : w0 ≠ 0 := by
    intro h0
    let v0 : OrderedClique G 0 :=
      ⟨fun _ ↦ 0, fun i j hij ↦ absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij⟩
    have hv := congrFun (congrArg WeightedL2Cochain.toCochain h0) v0
    rw [WeightedL2Cochain.toCochain_zero, toCochain_weightedL2OfCompact] at hv
    exact one_ne_zero hv
  have hker_form : w0 ∈ (hodgeBlockFriedrichs triangleFlagComplex 0 (Nat.zero_le 2)
      hasFiniteUpDegrees_triangleFlagComplex).ker := by
    rw [mem_ker_hodgeBlockFriedrichs_iff_form]
    let u0 : FormCore (hodgeBlockForm triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex)
      (hodgeBlockForm_conj_symm triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex)
      (fun w ↦ (hodgeBlockForm_nonneg triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex w).1) := ⟨⟨w0, hw0_mem⟩⟩
    refine ⟨(u0 : hodgeBlockFormSpace triangleFlagComplex 0 (Nat.zero_le 2)
        hasFiniteUpDegrees_triangleFlagComplex), by simp [u0], ?_⟩
    rw [hodgeBlockClosedForm_apply, closedForm_coe]
    have hd0 : coboundary G 0 w0.toCochain = 0 := by
      ext e; rw [toCochain_weightedL2OfCompact, coboundary_def, Fin.sum_univ_two]; simp [c1]
    have hcb : coboundaryWeighted triangleFlagComplex 0 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex w0 hw0_mem = 0 :=
      WeightedL2Cochain.toCochain_injective (by rw [toCochain_coboundaryWeighted, hd0]; ext; simp)
    rw [hodgeBlockForm_apply, upBlockForm_apply, downBlockForm_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
    simp only [show (0 : ℕ) < 2 by norm_num, ↓reduceDIte]
    change (⟪coboundaryWeighted _ _ _ _ w0 hw0_mem,
      coboundaryWeighted _ _ _ _ w0 hw0_mem⟫_ℂ).re = 0
    rw [hcb, inner_zero_left, Complex.zero_re]
  obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.mp hker_form
  exact ⟨y, hy ▸ hw0_ne, hy0⟩

end IntendedWitness

end Papers.arxiv_2510_15546
