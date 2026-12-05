module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.Cryptosystem
public import Papers.arxiv_2510_10901.EquivariantDegreeO2
public import Papers.arxiv_2510_10901.RepDecompositionO2
import PaperLib.Dynamics.FixedPoints.RegularApproximation
import Mathlib.Order.Extension.Linear
import Papers.arxiv_2510_10901.Z2BrouwerParity

/-!
# Compiled-Source Counterexamples and Refuted Claims (`arXiv:2510.10901v1`)

This module provides compiling Lean 4 counterexamples and unconditional refutations on canonical
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the
compiled-source discrepancies documented in `Papers/arxiv_2510_10901/README.md`
(`## Refuted Key Results` and `## Formalization Notes`):

1. **`thm:GpropDeg` (`main.tex:333-359`)**: `(G1)` Additivity, `(G2)` Homotopy, and `(G3)`
   Normalization alone do not determine $\deg_{O(2)} : \mathcal{M}^{O(2)} \to A(O(2))$ uniquely
   (`not_unique_equivariantDegreeO2_of_G1G2G3`) without Multiplicativity `(G5)` or the Burnside
   recurrence `(G6)` (`eq:RF-0`); we also give the `(G5)` failure witness
   `not_satisfiesMultiplicativity_perturbedProjDegreeO2` and standing-hypothesis non-vacuity
   witness `exists_orthogonalO2Rep_admissibleGPair_witness`.
2. **Pairwise basic-degree product (`main.tex:86`)**: sign typo `- 2(D_l)` instead of `+ 2(D_l)` in
   $\deg_{\mathcal{V}_m} \cdot \deg_{\mathcal{V}_k}$
   (`counterexample_pairwise_basic_degree_sign_typo`).
3. **Proof construction in `cor:infinite-nonid` (`main.tex:228-235`) at $S = \emptyset$**:
   `Cryptosystem.exists_infinite_indistinguishable_keys` holds unconditionally even for
   $S = \emptyset$ (via 2-element keys $\{2 L! q_j, 3 L! q_j\}$), whereas the paper's proof
   construction $S'_j = \{s \cdot q_j \mid s \in S\}$ (`scaleKeySet q S`, `main.tex:234`) fails
   for $S = \emptyset$ (`counterexample_empty_key_nonidentifiability`,
   `counterexample_scaleKeySet_empty_proof`).
4. **Order-preserving enumeration (`main.tex:38-40`) and Burnside product recurrence
   (`main.tex:56`)**: impossibility of an order-preserving $\mathbb{N}$-enumeration of
   $\Phi_0^{\mathrm{closed}}(O(2))$ (`no_order_preserving_enum_closedFiniteWeylOrbitTypes`,
   `no_subconjugacy_monotone_enum_closedFiniteWeylOrbitTypes`), failure of the reversed
   $(\tilde{L}) \prec (L)$ summation order for any strict total order extending subconjugacy
   (`counterexample_burnside_product_recurrence_strictOrder`,
   `counterexample_burnside_product_recurrence_order`), and non-vacuity witness showing that
   strict total orders extending subconjugacy exist
   (`exists_strictTotalOrder_extending_subconjugacy_witness`).
5. **Trivial representation basic degree (`main.tex:78` vs `eq:RF-1`, `main.tex:418`)**:
   $\deg_{\mathcal{V}_0} = (O(2))$ vs $(-1)^{\dim \mathcal{V}_0^H} = -1$ giving $-(O(2))$
   (`counterexample_trivial_rep_basic_degree_rf1`).
6. **Omitted determinant representation $\mathcal{V}_-$ (`main.tex:72, 385`)**: `DetRepSpace`
   is an irreducible orthogonal $O(2)$-representation not isomorphic to `TrivialRepSpace` or any
   `FoldedRepSpace m` (`detRepSpace_not_equiv_trivial_or_folded`), and
   $\deg_{O(2)}(-\mathrm{Id}, B(\mathcal{V}_-)) = (O(2)) - (SO(2))$ has $(SO(2))$-coefficient
   `-1`, so it cannot be expressed as a product of `basicDegreeO2 k` alone
   (`detRepSpace_irreducible_and_degO2_neg_ball`).
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

/-! ### 1. Non-uniqueness in `thm:GpropDeg` (`main.tex:333-359`) without `(G5)`/`(G6)` -/

/-- The three axioms `(G1)` Additivity, `(G2)` Homotopy, and `(G3)` Normalization listed in
Theorem `thm:GpropDeg` (`main.tex:341-358`). -/
def SatisfiesG1G2G3O2 (deg : EquivariantDegreeMapO2) : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
      (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω Ω₁ Ω₂ : Set V}
      (_hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
      (_hadm₁ : Dynamics.IsAdmissibleGPair O2 f Ω₁)
      (_hadm₂ : Dynamics.IsAdmissibleGPair O2 f Ω₂),
      MulAction.IsInvariantSet O2 Ω₁ → MulAction.IsInvariantSet O2 Ω₂ →
      Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω →
      {x ∈ Ω | f x = 0} ⊆ Ω₁ ∪ Ω₂ →
      deg f Ω = deg f Ω₁ + deg f Ω₂) ∧
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
      (_horth : IsOrthogonalO2Rep V) {H : ℝ → V → V} {Ω : Set V},
      Dynamics.IsAdmissibleGHomotopy O2 H Ω →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, deg (H t) Ω = deg (H 0) Ω) ∧
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
      (_horth : IsOrthogonalO2Rep V) {Ω : Set V},
      Dynamics.IsAdmissibleGPair O2 id Ω → (0 : V) ∈ Ω → deg id Ω = basisO2)

/-- Unfolding lemma for `SatisfiesG1G2G3O2`. -/
theorem satisfiesG1G2G3O2_def (deg : EquivariantDegreeMapO2) :
    SatisfiesG1G2G3O2 deg =
      ((∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {f : V → V} {Ω Ω₁ Ω₂ : Set V}
          (_hadm : Dynamics.IsAdmissibleGPair O2 f Ω)
          (_hadm₁ : Dynamics.IsAdmissibleGPair O2 f Ω₁)
          (_hadm₂ : Dynamics.IsAdmissibleGPair O2 f Ω₂),
          MulAction.IsInvariantSet O2 Ω₁ → MulAction.IsInvariantSet O2 Ω₂ →
          Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω →
          {x ∈ Ω | f x = 0} ⊆ Ω₁ ∪ Ω₂ →
          deg f Ω = deg f Ω₁ + deg f Ω₂) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {H : ℝ → V → V} {Ω : Set V},
          Dynamics.IsAdmissibleGHomotopy O2 H Ω →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, deg (H t) Ω = deg (H 0) Ω) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
          (_horth : IsOrthogonalO2Rep V) {Ω : Set V},
          Dynamics.IsAdmissibleGPair O2 id Ω → (0 : V) ∈ Ω → deg id Ω = basisO2)) := rfl

/-- The canonical $O(2)$-equivariant degree `degO2` satisfies `(G1)`, `(G2)`, and `(G3)`. -/
theorem satisfiesG1G2G3O2_degO2 : SatisfiesG1G2G3O2 degO2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ _ _ _ _ f Ω Ω₁ Ω₂ hadm hadm₁ hadm₂ hI₁ hI₂ hdisj hsub₁ hsub₂ hzeros
    exact degO2_additivity hadm hadm₁.isOpen hadm₂.isOpen hI₁ hI₂ hdisj hsub₁ hsub₂ hzeros
  · intro V _ _ _ _ _ _ _ H Ω hH t ht
    exact degO2_homotopy hH ht ⟨le_rfl, zero_le_one⟩
  · intro V _ _ _ _ _ _ _ Ω hadm h0
    exact degO2_normalization hadm h0

/-- Type of a Brouwer degree assignment across finite-dimensional real normed spaces. -/
abbrev GenericBrouwerDegree : Type _ :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    (E → E) → Set E → E → ℤ

/-- Canonical Brouwer degree `TauCeti.brouwerDegree` packaged as a `GenericBrouwerDegree`. -/
noncomputable def tauCetiBrouwerDegree : GenericBrouwerDegree :=
  fun f Ω p ↦ TauCeti.brouwerDegree f Ω p

/-- Unfolding lemma for `tauCetiBrouwerDegree`. -/
theorem tauCetiBrouwerDegree_def :
    @Eq GenericBrouwerDegree tauCetiBrouwerDegree
      (fun {E} _ _ _ (f : E → E) (Ω : Set E) (p : E) ↦ TauCeti.brouwerDegree f Ω p) := rfl

/-- Evaluation of `tauCetiBrouwerDegree`. -/
@[simp]
theorem tauCetiBrouwerDegree_apply
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E) (Ω : Set E) (p : E) :
    tauCetiBrouwerDegree f Ω p = TauCeti.brouwerDegree f Ω p := rfl

/-- First candidate $O(2)$-equivariant degree map:
$\deg_1(f, \Omega) = \deg(f, \Omega) \cdot (O(2))$. -/
noncomputable def trivialProjDegreeO2 (d : GenericBrouwerDegree) : EquivariantDegreeMapO2 :=
  fun {_} _ _ _ _ _ _ f Ω ↦ d f Ω 0 • basisO2

/-- Unfolding lemma for `trivialProjDegreeO2`. -/
theorem trivialProjDegreeO2_def (d : GenericBrouwerDegree) :
    @Eq EquivariantDegreeMapO2 (trivialProjDegreeO2 d)
      (fun {_} _ _ _ _ _ _ f Ω ↦ d f Ω 0 • basisO2) := rfl

/-- Evaluation of `trivialProjDegreeO2`. -/
@[simp]
theorem trivialProjDegreeO2_apply (d : GenericBrouwerDegree)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (f : V → V) (Ω : Set V) :
    trivialProjDegreeO2 d f Ω = d f Ω 0 • basisO2 := rfl

/-- Second candidate $O(2)$-equivariant degree map:
$\deg_2(f, \Omega) = \deg(f, \Omega) \cdot (O(2)) +
(\deg(f, \Omega) - \deg(f^{D_1}, \Omega^{D_1})) \cdot (D_1)$. -/
noncomputable def perturbedProjDegreeO2 (d : GenericBrouwerDegree) :
    EquivariantDegreeMapO2 := by
  classical
  exact fun {_} _ _ _ _ _ _ f Ω ↦
    if hf : MulAction.IsEquivariant O2 f then
      d f Ω 0 • basisO2 +
        (d f Ω 0 -
          d (fixedRestrictionO2 hf (dihedralSubgroupO2 1))
            (fixedSliceO2 Ω (dihedralSubgroupO2 1)) 0) • basisDihedral 1
    else 0

/-- Evaluation of `perturbedProjDegreeO2` on an $O(2)$-equivariant map. -/
theorem perturbedProjDegreeO2_apply_of_isEquivariant (d : GenericBrouwerDegree)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V) :
    perturbedProjDegreeO2 d f Ω =
      d f Ω 0 • basisO2 +
        (d f Ω 0 -
          d (fixedRestrictionO2 hf (dihedralSubgroupO2 1))
            (fixedSliceO2 Ω (dihedralSubgroupO2 1)) 0) • basisDihedral 1 := by
  classical
  simp only [perturbedProjDegreeO2, hf, ↓reduceDIte]

/-- Concrete first candidate degree map instantiated with `tauCetiBrouwerDegree`. -/
noncomputable def tauCetiTrivialProjDegreeO2 : EquivariantDegreeMapO2 :=
  trivialProjDegreeO2 tauCetiBrouwerDegree

/-- Unfolding lemma for `tauCetiTrivialProjDegreeO2`. -/
theorem tauCetiTrivialProjDegreeO2_def :
    (@tauCetiTrivialProjDegreeO2 : EquivariantDegreeMapO2) =
      @trivialProjDegreeO2 @tauCetiBrouwerDegree := rfl

/-- Evaluation of `tauCetiTrivialProjDegreeO2`. -/
@[simp]
theorem tauCetiTrivialProjDegreeO2_apply
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    (f : V → V) (Ω : Set V) :
    tauCetiTrivialProjDegreeO2 f Ω = TauCeti.brouwerDegree f Ω 0 • basisO2 := rfl

/-- Concrete second candidate degree map instantiated with `tauCetiBrouwerDegree`. -/
noncomputable def tauCetiPerturbedProjDegreeO2 : EquivariantDegreeMapO2 :=
  perturbedProjDegreeO2 tauCetiBrouwerDegree

/-- Unfolding lemma for `tauCetiPerturbedProjDegreeO2`. -/
theorem tauCetiPerturbedProjDegreeO2_def :
    (@tauCetiPerturbedProjDegreeO2 : EquivariantDegreeMapO2) =
      @perturbedProjDegreeO2 @tauCetiBrouwerDegree := rfl

/-- Evaluation of `tauCetiPerturbedProjDegreeO2` on an $O(2)$-equivariant map. -/
theorem tauCetiPerturbedProjDegreeO2_apply_of_isEquivariant
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] [ContinuousSMul O2 V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) (Ω : Set V) :
    tauCetiPerturbedProjDegreeO2 f Ω =
      TauCeti.brouwerDegree f Ω 0 • basisO2 +
        (TauCeti.brouwerDegree f Ω 0 -
          fixedBrouwerDegreeO2 hf Ω (dihedralSubgroupO2 1)) • basisDihedral 1 :=
  perturbedProjDegreeO2_apply_of_isEquivariant tauCetiBrouwerDegree hf Ω

private lemma fixedSliceO2_isOpen {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] {Ω : Set V} (hΩ : IsOpen Ω)
    (H : Subgroup O2) :
    IsOpen (fixedSliceO2 Ω H) :=
  hΩ.preimage continuous_subtype_val

private lemma fixedSliceO2_isBounded {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V] {Ω : Set V} (hbdd : Bornology.IsBounded Ω)
    (H : Subgroup O2) :
    Bornology.IsBounded (fixedSliceO2 Ω H) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  exact Metric.isBounded_iff.mpr ⟨C, fun _ hx _ hy ↦ hC hx hy⟩

private lemma fixedRestrictionO2_continuousOn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]
    {f : V → V} (hf : MulAction.IsEquivariant O2 f) {Ω : Set V}
    (hcont : ContinuousOn f (closure Ω)) (H : Subgroup O2) :
    ContinuousOn (fixedRestrictionO2 hf H) (closure (fixedSliceO2 Ω H)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hval₁ :
      Continuous (Subtype.val : ↥(closure (fixedSliceO2 Ω H)) → Dynamics.fixedSubmodule ℝ H V) :=
    continuous_subtype_val
  have hval₂ : Continuous (Subtype.val : Dynamics.fixedSubmodule ℝ H V → V) :=
    continuous_subtype_val
  exact (hcont.comp_continuous (hval₂.comp hval₁) fun y ↦
    hval₂.closure_preimage_subset Ω y.2).subtype_mk _

/-- `trivialProjDegreeO2 d` satisfies `(G1)`, `(G2)`, and `(G3)` for any Brouwer degree `d`. -/
theorem satisfiesG1G2G3O2_trivialProjDegreeO2 (d : GenericBrouwerDegree)
    (hd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Dynamics.IsBrouwerDegree (d (E := E))) :
    SatisfiesG1G2G3O2 (trivialProjDegreeO2 d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ _ _ _ _ f Ω Ω₁ Ω₂ hadm hadm₁ hadm₂ _ _ hdisj hsub₁ hsub₂ hzeros
    obtain ⟨hΩ, hbdd, _, _, hcont, hfront⟩ := hadm
    obtain ⟨hΩ₁, _, _, _, _, _⟩ := hadm₁
    obtain ⟨hΩ₂, _, _, _, _, _⟩ := hadm₂
    have hnotMem : (0 : V) ∉ f '' (closure Ω \ (Ω₁ ∪ Ω₂)) := by
      rintro ⟨x, ⟨hxcl, hxnot⟩, hfx⟩
      by_cases hxΩ : x ∈ Ω
      · exact hxnot (hzeros ⟨hxΩ, hfx⟩)
      · exact hfront x (hΩ.frontier_eq ▸ ⟨hxcl, hxΩ⟩) hfx
    have hadd := hd.2.2.2.1 hΩ hbdd hcont hΩ₁ hΩ₂ hdisj hsub₁ hsub₂ hnotMem
    simp only [trivialProjDegreeO2_apply, hadd, add_smul]
  · intro V _ _ _ _ _ _ _ H Ω hH t ht
    obtain ⟨hH_pair, hH_cont⟩ := hH
    obtain ⟨hΩ, hbdd, _, _, _, _⟩ := hH_pair 0 ⟨le_rfl, zero_le_one⟩
    have hhom := hd.2.2.2.2 hΩ hbdd hH_cont continuousOn_const
      (fun s hs ↦ by
        rintro ⟨x, hx, hHx⟩
        exact (hH_pair s hs).2.2.2.2.2 x hx hHx)
      t ht
    simp only [trivialProjDegreeO2_apply, hhom]
  · intro V _ _ _ _ _ _ _ Ω hadm h0
    obtain ⟨hΩ, hbdd, _, _, _, _⟩ := hadm
    have hid := hd.2.2.1 hΩ hbdd h0
    simp only [trivialProjDegreeO2_apply, hid, one_smul]

/-- `perturbedProjDegreeO2 d` also satisfies `(G1)`, `(G2)`, and `(G3)` for any Brouwer
degree `d`. -/
theorem satisfiesG1G2G3O2_perturbedProjDegreeO2 (d : GenericBrouwerDegree)
    (hd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Dynamics.IsBrouwerDegree (d (E := E))) :
    SatisfiesG1G2G3O2 (perturbedProjDegreeO2 d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ _ _ _ _ f Ω Ω₁ Ω₂ hadm hadm₁ hadm₂ _ _ hdisj hsub₁ hsub₂ hzeros
    obtain ⟨hΩ, hbdd, _, hf, hcont, hfront⟩ := hadm
    obtain ⟨hΩ₁, _, _, _, _, _⟩ := hadm₁
    obtain ⟨hΩ₂, _, _, _, _, _⟩ := hadm₂
    have hnotMem : (0 : V) ∉ f '' (closure Ω \ (Ω₁ ∪ Ω₂)) := by
      rintro ⟨x, ⟨hxcl, hxnot⟩, hfx⟩
      by_cases hxΩ : x ∈ Ω
      · exact hxnot (hzeros ⟨hxΩ, hfx⟩)
      · exact hfront x (hΩ.frontier_eq ▸ ⟨hxcl, hxΩ⟩) hfx
    have hadd := hd.2.2.2.1 hΩ hbdd hcont hΩ₁ hΩ₂ hdisj hsub₁ hsub₂ hnotMem
    have hdisjH :
        Disjoint (fixedSliceO2 Ω₁ (dihedralSubgroupO2 1))
          (fixedSliceO2 Ω₂ (dihedralSubgroupO2 1)) :=
      Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ Set.disjoint_left.mp hdisj hy₁ hy₂
    have hnotMemH :
        (0 : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V) ∉
          fixedRestrictionO2 hf (dihedralSubgroupO2 1) ''
            (closure (fixedSliceO2 Ω (dihedralSubgroupO2 1)) \
              (fixedSliceO2 Ω₁ (dihedralSubgroupO2 1) ∪
                fixedSliceO2 Ω₂ (dihedralSubgroupO2 1))) := by
      rintro ⟨y, ⟨hycl, hynot⟩, hfy⟩
      have hfy0 : f y.1 = 0 := congrArg Subtype.val hfy
      by_cases hyΩ : (y : V) ∈ Ω
      · rcases hzeros ⟨hyΩ, hfy0⟩ with hy₁ | hy₂
        · exact hynot (Or.inl hy₁)
        · exact hynot (Or.inr hy₂)
      · exact hfront y.1
          (hΩ.frontier_eq ▸ ⟨continuous_subtype_val.closure_preimage_subset Ω hycl, hyΩ⟩) hfy0
    have haddH := hd.2.2.2.1 (fixedSliceO2_isOpen hΩ (dihedralSubgroupO2 1))
      (fixedSliceO2_isBounded hbdd (dihedralSubgroupO2 1))
      (fixedRestrictionO2_continuousOn hf hcont (dihedralSubgroupO2 1))
      (fixedSliceO2_isOpen hΩ₁ (dihedralSubgroupO2 1))
      (fixedSliceO2_isOpen hΩ₂ (dihedralSubgroupO2 1))
      hdisjH (fun _ hy ↦ hsub₁ hy) (fun _ hy ↦ hsub₂ hy) hnotMemH
    dsimp only
    rw [perturbedProjDegreeO2_apply_of_isEquivariant _ hf Ω,
      perturbedProjDegreeO2_apply_of_isEquivariant _ hf Ω₁,
      perturbedProjDegreeO2_apply_of_isEquivariant _ hf Ω₂, hadd, haddH]
    module
  · intro V _ _ _ _ _ _ _ H Ω hH t ht
    obtain ⟨hH_pair, hH_cont⟩ := hH
    obtain ⟨hΩ, hbdd, _, _, _, _⟩ := hH_pair 0 ⟨le_rfl, zero_le_one⟩
    have hft : MulAction.IsEquivariant O2 (H t) := (hH_pair t ht).2.2.2.1
    have hf0 : MulAction.IsEquivariant O2 (H 0) := (hH_pair 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
    have hhom := hd.2.2.2.2 hΩ hbdd hH_cont continuousOn_const
      (fun s hs ↦ by
        rintro ⟨x, hx, hHx⟩
        exact (hH_pair s hs).2.2.2.2.2 x hx hHx)
      t ht
    let HH : ℝ → Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V →
        Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V :=
      fun s y ↦
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then
          ⟨H s y.1, (hH_pair s hs).2.2.2.1.mapsTo_fixedSubmodule (dihedralSubgroupO2 1) y.2⟩
        else 0
    have hHH_cont : ContinuousOn (Function.uncurry HH)
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (fixedSliceO2 Ω (dihedralSubgroupO2 1))) := by
      let S := Set.Icc (0 : ℝ) 1 ×ˢ closure (fixedSliceO2 Ω (dihedralSubgroupO2 1))
      change ContinuousOn (Function.uncurry HH) S
      rw [continuousOn_iff_continuous_domRestrict]
      have hval₁ :
          Continuous (Subtype.val : ↥S → ℝ × Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V) :=
        continuous_subtype_val
      have hval₂ :
          Continuous (Subtype.val : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V → V) :=
        continuous_subtype_val
      have hbase := hH_cont.comp_continuous
        ((continuous_fst.comp hval₁).prodMk (hval₂.comp (continuous_snd.comp hval₁)))
        fun x ↦ ⟨(Set.mem_prod.mp x.2).1,
          hval₂.closure_preimage_subset Ω (Set.mem_prod.mp x.2).2⟩
      have hsub : Continuous
          (fun x : ↥S ↦ (⟨H x.1.1 x.1.2.1,
            (hH_pair x.1.1 (Set.mem_prod.mp x.2).1).2.2.2.1.mapsTo_fixedSubmodule
              (dihedralSubgroupO2 1) x.1.2.2⟩ :
            Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V)) :=
        hbase.subtype_mk _
      refine hsub.congr fun x ↦ ?_
      dsimp only [Set.domRestrict, Function.uncurry, HH]
      have hs : x.1.1 ∈ Set.Icc (0 : ℝ) 1 := (Set.mem_prod.mp x.2).1
      simp only [hs, ↓reduceDIte]
    have hHH_front : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (0 : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V) ∉
          HH s '' frontier (fixedSliceO2 Ω (dihedralSubgroupO2 1)) := by
      intro s hs
      rintro ⟨y, hy, hHy⟩
      have hy_front : (y : V) ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        rw [(fixedSliceO2_isOpen hΩ (dihedralSubgroupO2 1)).frontier_eq] at hy
        exact ⟨continuous_subtype_val.closure_preimage_subset Ω hy.1, hy.2⟩
      have hHy' : H s y.1 = 0 := by
        have hval := congrArg Subtype.val hHy
        dsimp only [HH] at hval
        simp only [hs, ↓reduceDIte] at hval
        exact hval
      exact (hH_pair s hs).2.2.2.2.2 y.1 hy_front hHy'
    have hhomH := hd.2.2.2.2 (fixedSliceO2_isOpen hΩ (dihedralSubgroupO2 1))
      (fixedSliceO2_isBounded hbdd (dihedralSubgroupO2 1)) hHH_cont continuousOn_const
      hHH_front t ht
    dsimp only
    rw [perturbedProjDegreeO2_apply_of_isEquivariant _ hft Ω,
      perturbedProjDegreeO2_apply_of_isEquivariant _ hf0 Ω, hhom]
    have hrest_t : fixedRestrictionO2 hft (dihedralSubgroupO2 1) = HH t := by
      ext y
      rw [fixedRestrictionO2_apply]
      dsimp only [HH]
      simp only [ht, ↓reduceDIte]
    have hrest_0 : fixedRestrictionO2 hf0 (dihedralSubgroupO2 1) = HH 0 := by
      ext y
      rw [fixedRestrictionO2_apply]
      dsimp only [HH]
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      simp only [h0_mem, ↓reduceDIte]
    rw [hrest_t, hrest_0, hhomH]
  · intro V _ _ _ _ _ _ _ Ω hadm h0
    obtain ⟨hΩ, hbdd, _, hf, _, _⟩ := hadm
    have hid := hd.2.2.1 hΩ hbdd h0
    have hidH := hd.2.2.1 (fixedSliceO2_isOpen hΩ (dihedralSubgroupO2 1))
      (fixedSliceO2_isBounded hbdd (dihedralSubgroupO2 1))
      (show (0 : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 1) V) ∈ _ from h0)
    have hrest : fixedRestrictionO2 hf (dihedralSubgroupO2 1) = id := rfl
    dsimp only
    rw [perturbedProjDegreeO2_apply_of_isEquivariant _ hf Ω, hid, hrest, hidH, sub_self, zero_smul,
      add_zero, one_smul]

/-- `tauCetiTrivialProjDegreeO2` satisfies `(G1)`, `(G2)`, and `(G3)`. -/
theorem satisfiesG1G2G3O2_tauCetiTrivialProjDegreeO2 :
    SatisfiesG1G2G3O2 tauCetiTrivialProjDegreeO2 :=
  satisfiesG1G2G3O2_trivialProjDegreeO2 tauCetiBrouwerDegree Dynamics.isBrouwerDegree_tauCeti

/-- `tauCetiPerturbedProjDegreeO2` satisfies `(G1)`, `(G2)`, and `(G3)`. -/
theorem satisfiesG1G2G3O2_tauCetiPerturbedProjDegreeO2 :
    SatisfiesG1G2G3O2 tauCetiPerturbedProjDegreeO2 :=
  satisfiesG1G2G3O2_perturbedProjDegreeO2 tauCetiBrouwerDegree Dynamics.isBrouwerDegree_tauCeti

/-- On the $1$-folded irreducible representation `FoldedRepSpace 1`, the antipodal map `-id` has
Brouwer degree `1` on the unit ball, whereas its $D_1$-fixed restriction has Brouwer degree `-1`. -/
theorem brouwerDegree_neg_foldedRepSpace_one_and_D1 :
    TauCeti.brouwerDegree (fun v : FoldedRepSpace 1 ↦ -v) (Metric.ball 0 1) 0 = 1 ∧
    fixedBrouwerDegreeO2
      (isAdmissibleGPair_neg_id_ball (isOrthogonalO2Rep_foldedRepSpace 1)).2.2.2.1
      (Metric.ball 0 1) (dihedralSubgroupO2 1) = -1 := by
  constructor
  · have hdim : Module.finrank ℝ (FoldedRepSpace 1) = 2 := by
      change Module.finrank ℝ ℂ = 2
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    have hdet : (-ContinuousLinearMap.id ℝ (FoldedRepSpace 1)).det = 1 := by
      have hsmul : ((-ContinuousLinearMap.id ℝ (FoldedRepSpace 1)).toLinearMap) =
          (-1 : ℝ) • LinearMap.id := by
        ext x; simp
      rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, hdim, LinearMap.det_id]
      norm_num
    have h := TauCeti.brouwerDegree_eq_sign_det_of_unique Metric.isOpen_ball Metric.isBounded_ball
      continuous_neg.continuousOn (Metric.mem_ball_self zero_lt_one) neg_zero
      (fun x _ hx ↦ neg_eq_zero.1 hx) (hasFDerivAt_id (0 : FoldedRepSpace 1)).neg
      (by rw [hdet]; exact one_ne_zero)
    rw [h, hdet]
    simp
  · let D₁ := dihedralSubgroupO2 1
    have hdim : Module.finrank ℝ (Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1)) = 1 := by
      rw [finrank_fixedSubmodule_foldedRepSpace_dihedral 1 1]
      simp
    have hdet :
        (-ContinuousLinearMap.id ℝ
          (Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1))).det = -1 := by
      have hsmul :
          ((-ContinuousLinearMap.id ℝ
            (Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1))).toLinearMap) =
            (-1 : ℝ) • LinearMap.id := by
        ext x; simp
      rw [ContinuousLinearMap.det, hsmul, LinearMap.det_smul, hdim, LinearMap.det_id]
      norm_num
    have h := TauCeti.brouwerDegree_eq_sign_det_of_unique
      (fixedSliceO2_isOpen Metric.isOpen_ball D₁)
      (fixedSliceO2_isBounded Metric.isBounded_ball D₁)
      continuous_neg.continuousOn
      (show (0 : Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1)) ∈
        fixedSliceO2 (Metric.ball 0 1) D₁ from Metric.mem_ball_self zero_lt_one)
      neg_zero (fun x _ hx ↦ neg_eq_zero.1 hx)
      (hasFDerivAt_id (0 : Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1))).neg
      (by rw [hdet]; norm_num)
    rw [fixedBrouwerDegreeO2_def]
    change TauCeti.brouwerDegree (fun y : Dynamics.fixedSubmodule ℝ D₁ (FoldedRepSpace 1) ↦ -y)
      (fixedSliceO2 (Metric.ball 0 1) D₁) 0 = -1
    rw [h, hdet]
    simp

/-- **Counterexample to uniqueness in `thm:GpropDeg` (`main.tex:333-359`)**:
`tauCetiTrivialProjDegreeO2` and `tauCetiPerturbedProjDegreeO2` disagree on the genuine admissible
$O(2)$-pair `(-id, Metric.ball 0 1)` on `FoldedRepSpace 1`. -/
theorem counterexample_thm_GpropDeg_nonunique :
    tauCetiTrivialProjDegreeO2 (fun v : FoldedRepSpace 1 ↦ -v) (Metric.ball 0 1) ≠
      tauCetiPerturbedProjDegreeO2 (fun v : FoldedRepSpace 1 ↦ -v) (Metric.ball 0 1) := by
  obtain ⟨hV, hVH⟩ := brouwerDegree_neg_foldedRepSpace_one_and_D1
  have hadm := isAdmissibleGPair_neg_id_ball (isOrthogonalO2Rep_foldedRepSpace 1)
  have hf := hadm.2.2.2.1
  intro heq
  have hcoeff := congrArg (fun x ↦ coeffO2 x (OrbitType.mk (dihedralSubgroupO2 1))) heq
  rw [tauCetiTrivialProjDegreeO2_apply,
    tauCetiPerturbedProjDegreeO2_apply_of_isEquivariant hf] at hcoeff
  simp only [coeffO2_zsmul, coeffO2_basisO2_dihedral, mul_zero, coeffO2_add,
    coeffO2_basisDihedral_dihedral, ↓reduceIte, mul_one, zero_add] at hcoeff
  omega

/-- **Unconditional refutation of uniqueness in `thm:GpropDeg` (`main.tex:333-359`)**:
there is no unique `deg : EquivariantDegreeMapO2` satisfying `(G1)`, `(G2)`, and `(G3)` alone
(without `(G5)` Multiplicativity or `(G6)` Recurrence). -/
theorem not_unique_equivariantDegreeO2_of_G1G2G3 :
    ¬ ∃! deg : EquivariantDegreeMapO2, SatisfiesG1G2G3O2 deg := by
  rintro ⟨deg, _, huniq⟩
  have h1 : @Eq EquivariantDegreeMapO2 tauCetiTrivialProjDegreeO2 deg :=
    huniq tauCetiTrivialProjDegreeO2 satisfiesG1G2G3O2_tauCetiTrivialProjDegreeO2
  have h2 : @Eq EquivariantDegreeMapO2 tauCetiPerturbedProjDegreeO2 deg :=
    huniq tauCetiPerturbedProjDegreeO2 satisfiesG1G2G3O2_tauCetiPerturbedProjDegreeO2
  have heq :
      @Eq EquivariantDegreeMapO2 tauCetiTrivialProjDegreeO2 tauCetiPerturbedProjDegreeO2 :=
    h1.trans h2.symm
  exact counterexample_thm_GpropDeg_nonunique
    (congrArg (fun d : EquivariantDegreeMapO2 ↦
      d (fun v : FoldedRepSpace 1 ↦ -v) (Metric.ball 0 1)) heq)

/-- **Non-vacuity witness for Appendix A standing hypotheses**:
`FoldedRepSpace 1` equipped with `(-id, Metric.ball 0 1)` is a nontrivial finite-dimensional
continuous orthogonal $O(2)$-representation with a nonempty admissible $O(2)$-pair. -/
theorem exists_orthogonalO2Rep_admissibleGPair_witness :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (_ : DistribMulAction O2 V) (_ : SMulCommClass O2 ℝ V) (_ : ContinuousSMul O2 V)
      (f : V → V) (Ω : Set V),
      IsOrthogonalO2Rep V ∧ Dynamics.IsAdmissibleGPair O2 f Ω ∧
        Nontrivial V ∧ Ω.Nonempty ∧ (0 : V) ∈ Ω :=
  ⟨FoldedRepSpace 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun v : FoldedRepSpace 1 ↦ -v, Metric.ball 0 1,
    isOrthogonalO2Rep_foldedRepSpace 1,
    isAdmissibleGPair_neg_id_ball (isOrthogonalO2Rep_foldedRepSpace 1),
    ⟨⟨FoldedRepSpace.ofComplex 1, FoldedRepSpace.ofComplex 0,
      fun h ↦ one_ne_zero (congrArg FoldedRepSpace.toComplex h)⟩⟩,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, Metric.mem_ball_self zero_lt_one⟩

/-- **Property `(G5)` Multiplicativity on Cartesian products (`main.tex:364-370`)** for an
$O(2)$-equivariant degree map `deg`. -/
def SatisfiesMultiplicativityProdO2 (deg : EquivariantDegreeMapO2) : Prop :=
  ∀ {V₁ V₂ : Type}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
    (_horth₁ : IsOrthogonalO2Rep V₁) (_horth₂ : IsOrthogonalO2Rep V₂)
    {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (_hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
    {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (_hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂),
    deg (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg f₁ Ω₁ * deg f₂ Ω₂

/-- Unfolding lemma for `SatisfiesMultiplicativityProdO2`. -/
theorem satisfiesMultiplicativityProdO2_def (deg : EquivariantDegreeMapO2) :
    SatisfiesMultiplicativityProdO2 deg =
      (∀ {V₁ V₂ : Type}
        [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
        [DistribMulAction O2 V₁] [SMulCommClass O2 ℝ V₁] [ContinuousSMul O2 V₁]
        [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
        [DistribMulAction O2 V₂] [SMulCommClass O2 ℝ V₂] [ContinuousSMul O2 V₂]
        (_horth₁ : IsOrthogonalO2Rep V₁) (_horth₂ : IsOrthogonalO2Rep V₂)
        {f₁ : V₁ → V₁} {Ω₁ : Set V₁} (_hf₁ : Dynamics.IsAdmissibleGPair O2 f₁ Ω₁)
        {f₂ : V₂ → V₂} {Ω₂ : Set V₂} (_hf₂ : Dynamics.IsAdmissibleGPair O2 f₂ Ω₂),
        deg (Prod.map f₁ f₂) (Ω₁ ×ˢ Ω₂) = deg f₁ Ω₁ * deg f₂ Ω₂) := rfl

/-- The canonical $O(2)$-equivariant degree `degO2` satisfies `(G5)` Multiplicativity. -/
theorem satisfiesMultiplicativityProdO2_degO2 : SatisfiesMultiplicativityProdO2 degO2 := by
  intro V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ Ω₁ hf₁ f₂ Ω₂ hf₂
  exact degO2_multiplicativity_prod hf₁ hf₂

/-- **`(G5)` Multiplicativity witness separating `tauCetiPerturbedProjDegreeO2` from `degO2`**:
`tauCetiPerturbedProjDegreeO2` fails Cartesian product multiplicativity `(G5)` on
`(-id, B(V_1)) × (-id, B(V_1))` (where the $(D_1)$-coefficient is `0` on the product vs `12` in
the Burnside square). -/
theorem not_satisfiesMultiplicativity_perturbedProjDegreeO2 :
    ¬ SatisfiesMultiplicativityProdO2 tauCetiPerturbedProjDegreeO2 := by
  intro hmult
  let V := FoldedRepSpace 1
  let f : V → V := fun v ↦ -v
  let Ω : Set V := Metric.ball 0 1
  let D₁ := dihedralSubgroupO2 1
  have hadm : Dynamics.IsAdmissibleGPair O2 f Ω :=
    isAdmissibleGPair_neg_id_ball (isOrthogonalO2Rep_foldedRepSpace 1)
  have hf : MulAction.IsEquivariant O2 f := hadm.isEquivariant
  obtain ⟨hV, hVH⟩ := brouwerDegree_neg_foldedRepSpace_one_and_D1
  have hval₁ : tauCetiPerturbedProjDegreeO2 f Ω = basisO2 + (2 : ℤ) • basisDihedral 1 := by
    rw [tauCetiPerturbedProjDegreeO2_apply_of_isEquivariant hf Ω, hV, hVH]
    simp
  have hprod_deg : TauCeti.brouwerDegree (Prod.map f f) (Ω ×ˢ Ω) (0, 0) = 1 := by
    rw [Dynamics.tauCeti_brouwerDegree_prodMap hadm.isOpen hadm.isBounded hadm.continuousOn
      hadm.notMem_image_frontier hadm.isOpen hadm.isBounded hadm.continuousOn
      hadm.notMem_image_frontier, hV, mul_one]
  have hf₁₂ : MulAction.IsEquivariant O2 (Prod.map f f) :=
    MulAction.isEquivariant_iff.mpr fun g ⟨x₁, x₂⟩ ↦
      Prod.ext (MulAction.isEquivariant_iff.mp hf g x₁) (MulAction.isEquivariant_iff.mp hf g x₂)
  let eH : Dynamics.fixedSubmodule ℝ D₁ (V × V) ≃L[ℝ]
      Dynamics.fixedSubmodule ℝ D₁ V × Dynamics.fixedSubmodule ℝ D₁ V :=
    { toFun := fun y ↦
        (⟨y.1.1, Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
            congrArg Prod.fst ((Dynamics.mem_fixedSubmodule_iff.mp y.2) g hg)⟩,
         ⟨y.1.2, Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
            congrArg Prod.snd ((Dynamics.mem_fixedSubmodule_iff.mp y.2) g hg)⟩)
      invFun := fun y ↦
        ⟨(y.1.1, y.2.1), Dynamics.mem_fixedSubmodule_iff.mpr fun g hg ↦
            Prod.ext ((Dynamics.mem_fixedSubmodule_iff.mp y.1.2) g hg)
              ((Dynamics.mem_fixedSubmodule_iff.mp y.2.2) g hg)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have himg : eH '' fixedSliceO2 (Ω ×ˢ Ω) D₁ = fixedSliceO2 Ω D₁ ×ˢ fixedSliceO2 Ω D₁ := by
    ext y
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx,
      fun ⟨hx₁, hx₂⟩ ↦ ⟨eH.symm y, ⟨hx₁, hx₂⟩, eH.apply_symm_apply y⟩⟩
  have hmap : eH ∘ fixedRestrictionO2 hf₁₂ D₁ ∘ eH.symm =
      Prod.map (fixedRestrictionO2 hf D₁) (fixedRestrictionO2 hf D₁) := by
    ext y <;> rfl
  have hfrontH : (0 : Dynamics.fixedSubmodule ℝ D₁ V) ∉
      fixedRestrictionO2 hf D₁ '' frontier (fixedSliceO2 Ω D₁) := by
    rintro ⟨y, hy, hfy⟩
    have hy0 : y = 0 := Subtype.ext (neg_eq_zero.mp (congrArg Subtype.val hfy))
    rw [hy0] at hy
    exact hy.2 ((fixedSliceO2_isOpen hadm.isOpen D₁).interior_eq.symm ▸
      Metric.mem_ball_self zero_lt_one)
  have hconj := TauCeti.brouwerDegree_conj_continuousLinearEquiv eH
    (fixedRestrictionO2 hf₁₂ D₁) (fixedSliceO2 (Ω ×ˢ Ω) D₁) 0
  rw [himg, hmap, map_zero] at hconj
  change TauCeti.brouwerDegree (Prod.map (fixedRestrictionO2 hf D₁) (fixedRestrictionO2 hf D₁))
      (fixedSliceO2 Ω D₁ ×ˢ fixedSliceO2 Ω D₁) (0, 0) =
    TauCeti.brouwerDegree (fixedRestrictionO2 hf₁₂ D₁) (fixedSliceO2 (Ω ×ˢ Ω) D₁) 0 at hconj
  rw [Dynamics.tauCeti_brouwerDegree_prodMap
    (fixedSliceO2_isOpen hadm.isOpen D₁) (fixedSliceO2_isBounded hadm.isBounded D₁)
    (fixedRestrictionO2_continuousOn hf hadm.continuousOn D₁) hfrontH
    (fixedSliceO2_isOpen hadm.isOpen D₁) (fixedSliceO2_isBounded hadm.isBounded D₁)
    (fixedRestrictionO2_continuousOn hf hadm.continuousOn D₁) hfrontH] at hconj
  have hfixed_prod : fixedBrouwerDegreeO2 hf₁₂ (Ω ×ˢ Ω) D₁ = 1 := by
    rw [fixedBrouwerDegreeO2_def, ← hconj]
    change fixedBrouwerDegreeO2 hf Ω D₁ * fixedBrouwerDegreeO2 hf Ω D₁ = 1
    rw [hVH]
    norm_num
  have hval₁₂ : tauCetiPerturbedProjDegreeO2 (Prod.map f f) (Ω ×ˢ Ω) = basisO2 := by
    rw [tauCetiPerturbedProjDegreeO2_apply_of_isEquivariant hf₁₂ (Ω ×ˢ Ω)]
    change TauCeti.brouwerDegree (Prod.map f f) (Ω ×ˢ Ω) (0, 0) • basisO2 +
      (TauCeti.brouwerDegree (Prod.map f f) (Ω ×ˢ Ω) (0, 0) -
        fixedBrouwerDegreeO2 hf₁₂ (Ω ×ˢ Ω) D₁) • basisDihedral 1 = basisO2
    rw [hprod_deg, hfixed_prod]
    simp
  have heq := hmult (isOrthogonalO2Rep_foldedRepSpace 1)
    (isOrthogonalO2Rep_foldedRepSpace 1) hadm hadm
  dsimp only at heq
  rw [hval₁, hval₁₂] at heq
  have hcoeff := congrArg (fun x ↦ coeffO2 x (OrbitType.mk D₁)) heq
  have hg11 : pnatGcd 1 1 = 1 := Subtype.ext (Nat.gcd_self 1)
  dsimp only [D₁] at hcoeff
  simp only [add_mul, mul_add, basisO2_mul_basisO2, smul_mul_assoc, basisDihedral_mul_basisO2,
    mul_smul_comm, basisO2_mul_basisDihedral, basisDihedral_mul_basisDihedral, hg11,
    coeffO2_basisO2_dihedral, coeffO2_add, coeffO2_zsmul, coeffO2_basisDihedral_dihedral,
    ↓reduceIte, mul_one] at hcoeff
  norm_num at hcoeff

/-! ### 2. Pairwise basic-degree product sign typo (`main.tex:86`) -/

/-- **Counterexample to `main.tex:86`**:
$\deg_{\mathcal{V}_1} \cdot \deg_{\mathcal{V}_1} = (O(2)) \neq (O(2)) - (D_1) - (D_1) - 2(D_1)$
(the printed sign before $2(D_l)$ is minus instead of plus). -/
theorem counterexample_pairwise_basic_degree_sign_typo :
    basicDegreeO2 1 * basicDegreeO2 1 ≠
      basisO2 - basisDihedral 1 - basisDihedral 1 - (2 : ℤ) • basisDihedral 1 := by
  intro h
  have hcoeff := congrArg (fun x ↦ coeffO2 x (OrbitType.mk (dihedralSubgroupO2 1))) h
  rw [basicDegreeO2_mul_self] at hcoeff
  simp only [coeffO2_basisO2_dihedral, coeffO2_sub, coeffO2_zsmul,
    coeffO2_basisDihedral_dihedral, ↓reduceIte] at hcoeff
  norm_num at hcoeff

/-! ### 3. Proof construction in `cor:infinite-nonid` (`main.tex:228-235`) at $S = \emptyset$ -/

/-- **Failure of the proof construction in `cor:infinite-nonid` (`main.tex:233-235`) at
$S = \emptyset$**:
while `Cryptosystem.exists_infinite_indistinguishable_keys` holds unconditionally even for
$S = \emptyset$ (via 2-element keys $\{2 L! q_j, 3 L! q_j\}$),
1. the paper's prime-scaling construction `scaleKeySet q ∅` (`main.tex:234`) collapses to `∅`,
   producing a single set rather than infinitely many distinct sets;
2. on $W_1$, no nonempty singleton key $\{s\}$ induces the same encryption operator as `∅`. -/
theorem counterexample_empty_key_nonidentifiability (q s : ℕ+) :
    scaleKeySet q (∅ : Finset ℕ+) = ∅ ∧
    encrypt (keyElementO2 (∅ : Finset ℕ+)) (basisDihedral 1) ≠
      encrypt (keyElementO2 ({s} : Finset ℕ+)) (basisDihedral 1) := by
  refine ⟨scaleKeySet_empty q, ?_⟩
  rw [encrypt_def, encrypt_def, keyElementO2_empty, keyElementO2_singleton,
    basisDihedral_mul_basisO2, basicDegreeO2_pnat, mul_sub, basisDihedral_mul_basisO2,
    basisDihedral_mul_basisDihedral]
  intro heq
  have hcoeff := congrArg (fun x ↦ coeffO2 x (OrbitType.mk (dihedralSubgroupO2 1))) heq
  have hg : pnatGcd 1 s = 1 := Subtype.ext (Nat.gcd_one_left _)
  rw [hg] at hcoeff
  simp only [coeffO2_basisDihedral_dihedral, ↓reduceIte, coeffO2_sub, coeffO2_zsmul] at hcoeff
  norm_num at hcoeff

/-- **Comparison of `main.tex:234` vs `Cryptosystem.exists_infinite_indistinguishable_keys`**:
the range of `scaleKeySet · ∅` is the singleton `{∅}` (so `main.tex:234` fails to produce
infinitely many keys at $S = \emptyset$), whereas `cor:infinite-nonid` itself holds unconditionally
at $S = \emptyset$ via 2-element keys. -/
theorem counterexample_scaleKeySet_empty_proof (L : ℕ) :
    ¬ (Set.range (fun q : ℕ+ ↦ scaleKeySet q (∅ : Finset ℕ+))).Infinite ∧
      {S' : Finset ℕ+ | ∀ p ∈ dihedralWindow L,
        encrypt (keyElementO2 S') p = encrypt (keyElementO2 ∅) p}.Infinite := by
  refine ⟨?_, exists_infinite_indistinguishable_keys L ∅⟩
  have hrange : Set.range (fun q : ℕ+ ↦ scaleKeySet q (∅ : Finset ℕ+)) = {∅} := by
    ext T
    simp [scaleKeySet_empty]
  rw [hrange]
  exact (Set.finite_singleton (∅ : Finset ℕ+)).not_infinite

/-! ### 4. Order-preserving enumeration (`main.tex:38-40`) and Burnside recurrence
(`main.tex:56`) -/

/-- Strict subconjugacy between dihedral orbit types:
`(D_k) < (D_m)` iff `k ∣ m` and `¬ (m ∣ k)`. -/
theorem orbitType_dihedral_lt_dihedral_iff (k m : ℕ+) :
    OrbitType.mk (dihedralSubgroupO2 k) < OrbitType.mk (dihedralSubgroupO2 m) ↔
      (k : ℕ) ∣ (m : ℕ) ∧ ¬ ((m : ℕ) ∣ (k : ℕ)) := by
  rw [lt_iff_le_not_ge, orbitType_dihedral_le_iff, orbitType_dihedral_le_iff]

/-- Every dihedral orbit type `(D_k)` lies strictly below `(O(2))` in subconjugacy order. -/
theorem orbitType_dihedral_lt_top (k : ℕ+) :
    OrbitType.mk (dihedralSubgroupO2 k) < OrbitType.mk (⊤ : Subgroup O2) :=
  lt_iff_le_not_ge.mpr ⟨OrbitType.mk_le_mk_iff.mpr ⟨1, le_top⟩, not_le_top_dihedral k⟩

/-- **Strict-total-order lemma (`main.tex:56`)**:
for any strict order `prec` on `OrbitType O2` extending strict subconjugacy (`x < y → prec x y`),
we have `prec (D_1) (D_2)` and `¬ prec (D_2) (D_1)`. -/
theorem strictOrder_dihedral_one_two (prec : OrbitType O2 → OrbitType O2 → Prop)
    [IsStrictOrder (OrbitType O2) prec]
    (hext : ∀ x y : OrbitType O2, x < y → prec x y) :
    prec (OrbitType.mk (dihedralSubgroupO2 1)) (OrbitType.mk (dihedralSubgroupO2 2)) ∧
      ¬ prec (OrbitType.mk (dihedralSubgroupO2 2)) (OrbitType.mk (dihedralSubgroupO2 1)) := by
  have h12 : OrbitType.mk (dihedralSubgroupO2 1) < OrbitType.mk (dihedralSubgroupO2 2) :=
    (orbitType_dihedral_lt_dihedral_iff 1 2).mpr ⟨by norm_num, by norm_num⟩
  have hprec : prec (OrbitType.mk (dihedralSubgroupO2 1)) (OrbitType.mk (dihedralSubgroupO2 2)) :=
    hext _ _ h12
  exact ⟨hprec, fun h21 ↦ irrefl _ (_root_.trans hprec h21)⟩

/-- **Non-vacuity witness for the strict-total-order hypotheses (`main.tex:38-58`)**:
there exists a strict total order `prec` on `OrbitType O2` extending strict subconjugacy
(`x < y → prec x y`), so `counterexample_burnside_product_recurrence_strictOrder` and
`no_order_preserving_enum_closedFiniteWeylOrbitTypes` are non-vacuous under the standing
hypotheses of `main.tex:38-58`. -/
theorem exists_strictTotalOrder_extending_subconjugacy_witness :
    ∃ prec : OrbitType O2 → OrbitType O2 → Prop,
      IsStrictTotalOrder (OrbitType O2) prec ∧
        ∀ x y : OrbitType O2, x < y → prec x y := by
  let r : OrbitType O2 → OrbitType O2 → Prop := fun x y ↦ x < y ∨ x = y
  have hpo : IsPartialOrder (OrbitType O2) r :=
    { refl := fun _ ↦ Or.inr rfl
      trans := fun _ _ _ hxy hyz ↦ by
        rcases hxy with hxy | rfl
        · rcases hyz with hyz | rfl
          · exact Or.inl (lt_trans hxy hyz)
          · exact Or.inl hxy
        · exact hyz
      antisymm := fun _ _ hxy hyx ↦ by
        rcases hxy with hxy | rfl
        · rcases hyx with hyx | rfl
          · exact False.elim (lt_asymm hxy hyx)
          · rfl
        · rfl }
  obtain ⟨s, hs, hle⟩ := @extend_partialOrder (OrbitType O2) r hpo
  refine ⟨fun x y ↦ s x y ∧ x ≠ y, ?_, fun x y hxy ↦ ⟨hle x y (Or.inl hxy), hxy.ne⟩⟩
  exact
    { irrefl := fun _ h ↦ h.2 rfl
      trans := fun x y z hxy hyz ↦
        ⟨hs.toIsPartialOrder.toIsPreorder.toIsTrans.trans x y z hxy.1 hyz.1,
          fun hxz ↦ hxy.2 (hs.toIsPartialOrder.toAntisymm.antisymm x y hxy.1 (hxz ▸ hyz.1))⟩
      trichotomous := fun x y hxy hyx ↦ by
        by_contra hne
        rcases hs.toTotal.total x y with h1 | h2
        · exact hxy ⟨h1, hne⟩
        · exact hyx ⟨h2, Ne.symm hne⟩ }

/-- **Counterexample to `main.tex:56` for any strict total order extending subconjugacy**:
for any strict total order `prec` on `OrbitType O2` extending `<` and any finite support `S`,
restricting the Burnside product recurrence sum for $(D_2) \cdot (D_2)$ at $(L) = (D_1)$ to
$(\tilde{L}) \prec (D_1)$ omits the sole nonzero term $(\tilde{L}) = (D_2)$ (`subSum = 0`),
evaluating to `2 ≠ 0`. -/
theorem counterexample_burnside_product_recurrence_strictOrder
    (prec : OrbitType O2 → OrbitType O2 → Prop)
    [IsStrictTotalOrder (OrbitType O2) prec]
    (hext : ∀ x y : OrbitType O2, x < y → prec x y)
    (S : Finset (OrbitType O2)) :
    let L := OrbitType.mk (dihedralSubgroupO2 1)
    let H := OrbitType.mk (dihedralSubgroupO2 2)
    let subSum : ℤ := by
      classical
      exact ∑ o ∈ S.filter (fun o ↦ prec o L),
        coeffO2 (basisDihedral 2 * basisDihedral 2) o *
          (OrbitType.subconjugateCount L o : ℤ) * (o.weylCard : ℤ)
    ((OrbitType.subconjugateCount L H : ℤ) * (H.weylCard : ℤ) *
        (OrbitType.subconjugateCount L H : ℤ) * (H.weylCard : ℤ) - subSum) /
      (L.weylCard : ℤ) ≠
    coeffO2 (basisDihedral 2 * basisDihedral 2) L := by
  classical
  dsimp only
  have hnot21 :
      ¬ prec (OrbitType.mk (dihedralSubgroupO2 2)) (OrbitType.mk (dihedralSubgroupO2 1)) :=
    (strictOrder_dihedral_one_two prec hext).2
  have hg22 : pnatGcd 2 2 = 2 := Subtype.ext (Nat.gcd_self 2)
  have hsubSum :
      (∑ o ∈ S.filter (fun o ↦ prec o (OrbitType.mk (dihedralSubgroupO2 1))),
        coeffO2 (basisDihedral 2 * basisDihedral 2) o *
          (OrbitType.subconjugateCount (OrbitType.mk (dihedralSubgroupO2 1)) o : ℤ) *
          (o.weylCard : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun o ho ↦ ?_
    rw [Finset.mem_filter] at ho
    have hne : o ≠ OrbitType.mk (dihedralSubgroupO2 2) := fun heq ↦ hnot21 (heq ▸ ho.2)
    have hcoeff0 : coeffO2 (basisDihedral 2 * basisDihedral 2) o = 0 := by
      rw [basisDihedral_mul_basisDihedral, hg22, coeffO2_zsmul]
      by_cases hclosed : o ∈ closedFiniteWeylOrbitTypes
      · rcases mem_closedFiniteWeylOrbitTypes_iff.mp hclosed with rfl | rfl | ⟨m, rfl⟩
        · simp
        · simp
        · have hm2 : (2 : ℕ+) ≠ m := fun hm ↦ hne (hm ▸ rfl)
          simp [hm2]
      · rw [coeffO2_def, (basisDihedral 2).2 o hclosed, mul_zero]
    rw [hcoeff0, zero_mul, zero_mul]
  rw [hsubSum]
  have hdvd12 : ((1 : ℕ+) : ℕ) ∣ ((2 : ℕ+) : ℕ) := by norm_num
  rw [subconjugateCount_dihedral_dihedral 1 2,
    weylCard_dihedralSubgroupO2 2, weylCard_dihedralSubgroupO2 1,
    basisDihedral_mul_basisDihedral, hg22, coeffO2_zsmul, coeffO2_basisDihedral_dihedral]
  simp only [hdvd12, ↓reduceIte]
  norm_num

/-- Concrete arithmetic witness for `main.tex:56` at $(L) = (D_1)$ in $(D_2) \cdot (D_2)$. -/
theorem counterexample_burnside_product_recurrence_order :
    ((OrbitType.subconjugateCount
          (OrbitType.mk (dihedralSubgroupO2 1)) (OrbitType.mk (dihedralSubgroupO2 2)) : ℤ) *
        (OrbitType.weylCard (OrbitType.mk (dihedralSubgroupO2 2)) : ℤ) *
        (OrbitType.subconjugateCount
          (OrbitType.mk (dihedralSubgroupO2 1)) (OrbitType.mk (dihedralSubgroupO2 2)) : ℤ) *
        (OrbitType.weylCard (OrbitType.mk (dihedralSubgroupO2 2)) : ℤ) - 0) /
      (OrbitType.weylCard (OrbitType.mk (dihedralSubgroupO2 1)) : ℤ) ≠
    coeffO2 (basisDihedral 2 * basisDihedral 2) (OrbitType.mk (dihedralSubgroupO2 1)) := by
  have hdvd12 : ((1 : ℕ+) : ℕ) ∣ ((2 : ℕ+) : ℕ) := by norm_num
  rw [subconjugateCount_dihedral_dihedral 1 2,
    weylCard_dihedralSubgroupO2 2, weylCard_dihedralSubgroupO2 1,
    basisDihedral_mul_basisDihedral]
  have hg22 : pnatGcd 2 2 = 2 := Subtype.ext (Nat.gcd_self 2)
  rw [hg22, coeffO2_zsmul, coeffO2_basisDihedral_dihedral]
  simp only [hdvd12, ↓reduceIte]
  norm_num

/-- **Counterexample to order-preserving $\mathbb{N}$-enumeration of
$\Phi_0^{\mathrm{closed}}(O(2))$ (`main.tex:38-40`)**:
for any strict order `prec` on `OrbitType O2` extending strict subconjugacy (`x < y → prec x y`),
there is no enumeration `e : ℕ → OrbitType O2` covering `closedFiniteWeylOrbitTypes` such that
`i < j → prec (e i) (e j)`, because infinitely many dihedral orbit types `(D_k)` lie strictly below
`(O(2))`. -/
theorem no_order_preserving_enum_closedFiniteWeylOrbitTypes
    (prec : OrbitType O2 → OrbitType O2 → Prop)
    [IsStrictOrder (OrbitType O2) prec]
    (hext : ∀ x y : OrbitType O2, x < y → prec x y) :
    ¬ ∃ e : ℕ → OrbitType O2,
      (∀ o ∈ closedFiniteWeylOrbitTypes, ∃ i : ℕ, e i = o) ∧
      (∀ i j : ℕ, i < j → prec (e i) (e j)) := by
  classical
  rintro ⟨e, hcov, hmono⟩
  obtain ⟨i₀, hi₀⟩ :=
    hcov (OrbitType.mk ⊤) (mem_closedFiniteWeylOrbitTypes_iff.mpr (Or.inl rfl))
  let d : ℕ → OrbitType O2 := fun k ↦ OrbitType.mk (dihedralSubgroupO2 ⟨k + 1, Nat.succ_pos k⟩)
  have hd_mem : ∀ k : ℕ, d k ∈ closedFiniteWeylOrbitTypes := fun k ↦
    mem_closedFiniteWeylOrbitTypes_iff.mpr (Or.inr (Or.inr ⟨⟨k + 1, Nat.succ_pos k⟩, rfl⟩))
  choose idx hidx using fun k : ℕ ↦ hcov (d k) (hd_mem k)
  have hmaps : Set.MapsTo idx (Finset.range (i₀ + 1)) (Finset.range i₀) := by
    intro k _
    rw [Finset.coe_range, Set.mem_Iio]
    have hprec : prec (e (idx k)) (e i₀) := by
      rw [hidx k, hi₀]
      exact hext _ _ (orbitType_dihedral_lt_top _)
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
    · rw [heq] at hprec
      exact irrefl (e (idx k)) hprec
    · exact irrefl (e i₀) (_root_.trans (hmono i₀ (idx k) hlt) hprec)
  have hinj : Set.InjOn idx (Finset.range (i₀ + 1)) := by
    intro k₁ _ k₂ _ heq
    have hd_eq : d k₁ = d k₂ := by rw [← hidx k₁, ← hidx k₂, heq]
    have hp_eq := orbitType_dihedral_inj.mp hd_eq
    have hval := congrArg PNat.val hp_eq
    dsimp [d] at hval
    omega
  have hcard := Finset.card_le_card_of_injOn idx hmaps hinj
  simp only [Finset.card_range] at hcard
  omega

/-- **Counterexample to subconjugacy-monotone $\mathbb{N}$-enumeration of
$\Phi_0^{\mathrm{closed}}(O(2))$ (`main.tex:38-40`)**:
there is no enumeration `e : ℕ → OrbitType O2` covering `closedFiniteWeylOrbitTypes` such that
`i < j → e i ≤ e j` in subconjugacy order (e.g. `(D_2)` and `(D_3)` are incomparable). -/
theorem no_subconjugacy_monotone_enum_closedFiniteWeylOrbitTypes :
    ¬ ∃ e : ℕ → OrbitType O2,
      (∀ o ∈ closedFiniteWeylOrbitTypes, ∃ i : ℕ, e i = o) ∧
      (∀ i j : ℕ, i < j → e i ≤ e j) := by
  rintro ⟨e, hcov, hmono⟩
  obtain ⟨i₂, hi₂⟩ := hcov (OrbitType.mk (dihedralSubgroupO2 2))
    (mem_closedFiniteWeylOrbitTypes_iff.mpr (Or.inr (Or.inr ⟨2, rfl⟩)))
  obtain ⟨i₃, hi₃⟩ := hcov (OrbitType.mk (dihedralSubgroupO2 3))
    (mem_closedFiniteWeylOrbitTypes_iff.mpr (Or.inr (Or.inr ⟨3, rfl⟩)))
  have hne : i₂ ≠ i₃ := fun heq ↦ by
    have hd : OrbitType.mk (dihedralSubgroupO2 2) = OrbitType.mk (dihedralSubgroupO2 3) := by
      rw [← hi₂, ← hi₃, heq]
    exact absurd (orbitType_dihedral_inj.mp hd) (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : OrbitType.mk (dihedralSubgroupO2 2) ≤ OrbitType.mk (dihedralSubgroupO2 3) := by
      rw [← hi₂, ← hi₃]
      exact hmono i₂ i₃ hlt
    rw [orbitType_dihedral_le_iff] at hle
    norm_num at hle
  · have hle : OrbitType.mk (dihedralSubgroupO2 3) ≤ OrbitType.mk (dihedralSubgroupO2 2) := by
      rw [← hi₂, ← hi₃]
      exact hmono i₃ i₂ hlt
    rw [orbitType_dihedral_le_iff] at hle
    norm_num at hle

/-! ### 5. Trivial representation basic degree `main.tex:78` vs `eq:RF-1` (`main.tex:418`) -/

/-- **Counterexample comparing `main.tex:78` with `eq:RF-1` (`main.tex:418`)**:
any $d \in A(O(2))$ whose closed marks equal $(-1)^{\dim_{\mathbb{R}} \mathcal{V}_0^H} = (-1)^1$
satisfies $d = -(O(2)) \neq (O(2))$. -/
theorem counterexample_trivial_rep_basic_degree_rf1 (d : BurnsideRingO2)
    (htop : markO2 (OrbitType.mk ⊤) d = (-1 : ℤ) ^ (1 : ℕ))
    (hSO2 : markO2 (OrbitType.mk SO2) d = (-1 : ℤ) ^ (1 : ℕ))
    (hD : ∀ k : ℕ+, markO2 (OrbitType.mk (dihedralSubgroupO2 k)) d = (-1 : ℤ) ^ (1 : ℕ)) :
    d ≠ basisO2 := by
  rw [neg_basisO2_eq_of_mark_trivial_dim d htop hSO2 hD, basicDegreeO2_zero]
  intro heq
  have hcoeff := congrArg (fun x ↦ coeffO2 x (OrbitType.mk ⊤)) heq
  simp only [coeffO2_neg, coeffO2_basisO2_top] at hcoeff
  norm_num at hcoeff

/-! ### 6. Omitted determinant representation $\mathcal{V}_-$ (`main.tex:72, 385`) -/

/-- **Omitted irreducible $O(2)$-representation (`main.tex:72, 385`)**:
`DetRepSpace` ($\mathcal{V}_- \simeq \mathbb{R}$, with $g \cdot v = \det(g)v$) is not
$O(2)$-equivariantly $\mathbb{R}$-linearly isomorphic to `TrivialRepSpace` ($\mathcal{V}_0$)
or to any `FoldedRepSpace m` ($\mathcal{V}_m$, $m \in \mathbb{N}_+$). -/
theorem detRepSpace_not_equiv_trivial_or_folded :
    (¬ ∃ Φ : DetRepSpace ≃ₗ[ℝ] TrivialRepSpace, MulAction.IsEquivariant O2 Φ) ∧
    (∀ m : ℕ+, ¬ ∃ Φ : DetRepSpace ≃ₗ[ℝ] FoldedRepSpace m, MulAction.IsEquivariant O2 Φ) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have hkap : Φ (kappa • DetRepSpace.ofReal 1) = kappa • Φ (DetRepSpace.ofReal 1) :=
      MulAction.isEquivariant_iff.mp hΦ kappa (DetRepSpace.ofReal 1)
    rw [detRepSpace_kappa_smul, map_neg] at hkap
    have htriv : kappa • Φ (DetRepSpace.ofReal 1) = Φ (DetRepSpace.ofReal 1) := rfl
    rw [htriv] at hkap
    have h0 : Φ (DetRepSpace.ofReal 1) = 0 := by
      have hsum : Φ (DetRepSpace.ofReal 1) + Φ (DetRepSpace.ofReal 1) = 0 := by
        nth_rw 1 [← hkap]
        exact neg_add_cancel _
      have htwo : (2 : ℝ) • Φ (DetRepSpace.ofReal 1) = 0 := by
        rwa [two_smul]
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    have h1 : DetRepSpace.ofReal 1 = 0 := Φ.injective (h0.trans (map_zero Φ).symm)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg DetRepSpace.toReal h1)
  · intro m ⟨Φ, _⟩
    have hfin := Φ.finrank_eq
    have hdet : Module.finrank ℝ DetRepSpace = 1 := Module.finrank_self ℝ
    have hfold : Module.finrank ℝ (FoldedRepSpace m) = 2 := by
      change Module.finrank ℝ ℂ = 2
      rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    omega

/-- **`DetRepSpace` ($\mathcal{V}_-$) is an irreducible orthogonal $O(2)$-representation whose
antipodal degree `degO2 (-id) B(DetRepSpace) = basisO2 - basisSO2` lies outside the subring
generated by `basicDegreeO2 k` (`main.tex:72, 385`)**:
its `(SO(2))`-coefficient is `-1`, whereas every finite product of `basicDegreeO2 k` has
`(SO(2))`-mark `1` (while `basisO2 - basisSO2` has `(SO(2))`-mark `-1`). -/
theorem detRepSpace_irreducible_and_degO2_neg_ball :
    IsOrthogonalO2Rep DetRepSpace ∧
    Nontrivial DetRepSpace ∧
    (∀ W : Submodule ℝ DetRepSpace, (∀ g : O2, ∀ v ∈ W, g • v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    degO2 (fun v : DetRepSpace ↦ -v) (Metric.ball 0 1) = basisO2 - basisSO2 ∧
    coeffO2 (degO2 (fun v : DetRepSpace ↦ -v) (Metric.ball 0 1)) (OrbitType.mk SO2) = -1 ∧
    ∀ (ι : Type) (J : Finset ι) (k : ι → ℕ),
      degO2 (fun v : DetRepSpace ↦ -v) (Metric.ball 0 1) ≠ ∏ j ∈ J, basicDegreeO2 (k j) := by
  have horth : IsOrthogonalO2Rep DetRepSpace := detRepSpace_orthogonal
  have hadm := isAdmissibleGPair_neg_id_ball horth
  have hfixed (H : Subgroup O2) :
      fixedBrouwerDegreeO2 hadm.isEquivariant (Metric.ball 0 1) H =
        (-1 : ℤ) ^ Module.finrank ℝ (Dynamics.fixedSubmodule ℝ H DetRepSpace) := by
    have hrest :
        fixedRestrictionO2 hadm.isEquivariant H =
          fun y : Dynamics.fixedSubmodule ℝ H DetRepSpace ↦ -y :=
      rfl
    have hslice :
        fixedSliceO2 (Metric.ball (0 : DetRepSpace) 1) H =
          Metric.ball (0 : Dynamics.fixedSubmodule ℝ H DetRepSpace) 1 := by
      ext y
      change ((y : DetRepSpace) ∈ Metric.ball 0 1) ↔
        y ∈ Metric.ball (0 : Dynamics.fixedSubmodule ℝ H DetRepSpace) 1
      simp only [Metric.mem_ball, dist_zero_right]
      rfl
    rw [fixedBrouwerDegreeO2_def, hrest, hslice]
    exact brouwerDegree_neg_unit_ball_eq_neg_one_pow_finrank
  have hdeg : degO2 (fun v : DetRepSpace ↦ -v) (Metric.ball 0 1) = basisO2 - basisSO2 := by
    refine markO2_injective fun oH hoH ↦ ?_
    rcases mem_closedFiniteWeylOrbitTypes_iff.mp hoH with rfl | rfl | ⟨k, rfl⟩
    · rw [markO2_degO2_top hadm, hfixed ⊤, finrank_fixedSubmodule_detRepSpace_top, pow_zero,
        map_sub, markO2_basisO2, markO2_top_basisSO2, sub_zero]
    · rw [markO2_degO2_SO2 hadm, hfixed SO2, finrank_fixedSubmodule_detRepSpace_SO2,
        map_sub, markO2_basisO2, markO2_SO2_basisSO2]
      norm_num
    · rw [markO2_degO2_dihedral hadm k, hfixed (dihedralSubgroupO2 k),
        finrank_fixedSubmodule_detRepSpace_dihedral, pow_zero,
        map_sub, markO2_basisO2, markO2_dihedral_basisSO2, sub_zero]
  have hirr : ∀ W : Submodule ℝ DetRepSpace,
      (∀ g : O2, ∀ v ∈ W, g • v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W _ ↦ by
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
      rw [eq_top_iff]
      intro w _
      have hv_ne : v.toReal ≠ 0 := fun h ↦ hv0 h
      have hsmul : (w.toReal / v.toReal) • v = w := by
        change (w.toReal / v.toReal) * v.toReal = w.toReal
        field_simp
      rw [← hsmul]
      exact W.smul_mem _ hvW
  have hcoeff : coeffO2 (basisO2 - basisSO2) (OrbitType.mk SO2) = -1 := by
    simp only [coeffO2_sub, coeffO2_basisO2_SO2, coeffO2_basisSO2_SO2]
    norm_num
  have hmark_basic : ∀ n : ℕ, markO2 (OrbitType.mk SO2) (basicDegreeO2 n) = 1 := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      let p : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      have hp : basicDegreeO2 (m + 1) = basisO2 - basisDihedral p := basicDegreeO2_pnat p
      rw [hp, map_sub, markO2_basisO2, markO2_SO2_basisDihedral, sub_zero]
  have hSO2_mem : OrbitType.mk SO2 ∈ closedFiniteWeylOrbitTypes :=
    mem_closedFiniteWeylOrbitTypes_iff.mpr (Or.inr (Or.inl rfl))
  have hprod_mark : ∀ (ι : Type) (J : Finset ι) (k : ι → ℕ),
      markO2 (OrbitType.mk SO2) (∏ j ∈ J, basicDegreeO2 (k j)) = 1 := by
    intro ι J k
    classical
    induction J using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, one_burnsideRingO2_def, markO2_basisO2]
    | @insert a J ha ih =>
      rw [Finset.prod_insert ha, markO2_mul hSO2_mem, hmark_basic (k a), ih, one_mul]
  refine ⟨horth, ⟨⟨DetRepSpace.ofReal 1, DetRepSpace.ofReal 0,
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg DetRepSpace.toReal h)⟩⟩,
    hirr, hdeg, hdeg ▸ hcoeff, fun ι J k heq ↦ ?_⟩
  rw [hdeg] at heq
  have hmark := congrArg (markO2 (OrbitType.mk SO2)) heq
  rw [hprod_mark ι J k, map_sub, markO2_basisO2, markO2_SO2_basisSO2] at hmark
  norm_num at hmark

end Papers.arxiv_2510_10901
