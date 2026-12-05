module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Carey, Marina Maciel Ansanelli, Elie
   Wolfe, Robin J. Evans, "Distinguishability of causal structures under latent confounding and
   selection", arXiv:2509.20433, https://arxiv.org/abs/2509.20433, DOI:
   https://doi.org/10.1515/jci-2025-0067. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20433.Defs
import Mathlib.Data.Fintype.Pi

/-!
# Selected-Marginal Interventional (Observe&Do and Observe-Or-Do) Models

This module formalizes the soft-interventional probing schemes for partitioned causal DAGs on top
of `Papers.«arxiv-2509.20433».Defs`:

- `smiFullJoint`, `smiJointWeight`, `smiSelProb`, `smiDist`, `smiPairs`, `smiModel`,
  `smiFullSupportPairs`, `smiFullSupportModel`, `ObsAndDoDominates`, and `ObsAndDoEquiv`:
  Observe&Do soft-interventional distributions, SMI pair sets, SMI models (unrestricted and
  full-support, excluding vacuous parameterizations where selection `X_S = 0` has probability `0`
  under every intervention), and interventional dominance and equivalence.
- `ObsAndDoDominates.obsDominates` and `ObsAndDoEquiv.obsEquiv`: Observe&Do dominance/equivalence
  implies passive observational dominance/equivalence.
- `obsAndDoDominates_of_isSubgraph` (`le:subgraph`), `obsAndDoEquiv_of_nonVisIso`,
  `obsDominates_of_isSubgraph`, and `obsEquiv_of_nonVisIso`: subgraph dominance and
  non-visible-renaming invariance.
- `smiObsOrDoJointWeight`, `smiObsOrDoSelProb`, `smiObsOrDoDist`, `ObsOrDoPair`,
  `smiObsOrDoPairs`, `smiObsOrDoModel`, and `smiObsOrDoPosModel`: the weaker Observe-Or-Do probing
  scheme on subsets `Z ⊆ V`.

## Main declarations

- `Papers.«arxiv-2509.20433».smiPairs`
- `Papers.«arxiv-2509.20433».smiModel`
- `Papers.«arxiv-2509.20433».smiFullSupportModel`
- `Papers.«arxiv-2509.20433».ObsAndDoDominates`
- `Papers.«arxiv-2509.20433».ObsAndDoEquiv`
- `Papers.«arxiv-2509.20433».ObsAndDoDominates.obsDominates`
- `Papers.«arxiv-2509.20433».obsAndDoDominates_of_isSubgraph`
- `Papers.«arxiv-2509.20433».smiObsOrDoModel`
- `Papers.«arxiv-2509.20433».smiObsOrDoPosModel`

## Source correspondence

- `arXiv:2509.20433`, `smdag_arXiv.tex`, Section `sec_interv_eq`: `def_smi_pair`
  (`eq_Markov_interventional`), `def_smi_model` (`eq_abc`, `eq_abcd`), and `def_interv_equiv`.
- `arXiv:2509.20433`, `supp_arXiv.tex`, Lemma `le:subgraph` and Section `app_obs_or_do`
  (SMI-Observe-Or-Do model).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_20433

open ProbabilityTheory

universe u v

/-! ### Selected-Marginal Interventional (SMI / Observe&Do) distributions and models -/

/-- Interventional joint probability `P_Q(X_{V^♯} = xSharp, X_{V^♭} = xFlat, X_M = xM, X_S = xS)`
under soft intervention `Q(X_{V^♯})`, where visible parents of all `V^♭ ∪ M ∪ S` vertices read from
`xSharp` (`pa^♯(y)`). -/
def smiFullJoint {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xSharp xFlat : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) : ℝ :=
  Q xSharp * ∏ w : G.Vertex,
    P.K w (fun u ↦ P.mkAssign xSharp xM xS u.1) (P.mkAssign xFlat xM xS w)

lemma smiFullJoint_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xSharp xFlat : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) :
    smiFullJoint P Q xSharp xFlat xM xS =
      Q xSharp * ∏ w : G.Vertex,
        P.K w (fun u ↦ P.mkAssign xSharp xM xS u.1) (P.mkAssign xFlat xM xS w) := by rfl

/-- On the diagonal `xSharp = xFlat = xV`, `smiFullJoint` equals `Q xV` times the observational
`bayesianJointDist`. -/
lemma smiFullJoint_diag {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xV : ∀ a, α a) (xM : ∀ m, P.αM m) (xS : ∀ s, P.αS s) :
    smiFullJoint P Q xV xV xM xS =
      Q xV * bayesianJointDist G.graph P.K (P.mkAssign xV xM xS) := by rfl

/-- Unnormalized SMI weight `P_Q(X_{V^♯} = xSharp, X_{V^♭} = xFlat, X_S = 0)` obtained by
marginalizing `X_M`. -/
noncomputable def smiJointWeight {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xSharp xFlat : ∀ a, α a) : ℝ :=
  ∑' xM : ∀ m, P.αM m, smiFullJoint P Q xSharp xFlat xM P.zeroS

lemma smiJointWeight_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (xSharp xFlat : ∀ a, α a) :
    smiJointWeight P Q xSharp xFlat =
      ∑' xM : ∀ m, P.αM m, smiFullJoint P Q xSharp xFlat xM P.zeroS := by rfl

/-- Nonnegativity of `smiJointWeight` whenever `Q` is a valid probability distribution. -/
lemma smiJointWeight_nonneg {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) {Q : (∀ a, α a) → ℝ} (hQ : IsProbMass Q)
    (xSharp xFlat : ∀ a, α a) :
    0 ≤ smiJointWeight P Q xSharp xFlat := by
  classical
  rw [smiJointWeight_def, tsum_fintype]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (hQ.nonneg xSharp)
      (Finset.prod_nonneg fun w _ ↦ P.isCPT.nonneg w _ _)

/-- On the diagonal `xSharp = xFlat = xV`, `smiJointWeight` equals `Q xV * smoJointWeight P xV`. -/
lemma smiJointWeight_diag {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ) (xV : ∀ a, α a) :
    smiJointWeight P Q xV xV = Q xV * smoJointWeight P xV := by
  classical
  simp only [smiJointWeight_def, smiFullJoint_diag, smoJointWeight_def, tsum_fintype,
    Finset.mul_sum]

/-- Interventional selection probability `P_Q(X_S = 0)`. -/
noncomputable def smiSelProb {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ) : ℝ :=
  ∑' x : (∀ a, α a) × (∀ a, α a), smiJointWeight P Q x.1 x.2

lemma smiSelProb_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ) :
    smiSelProb P Q = ∑' x : (∀ a, α a) × (∀ a, α a), smiJointWeight P Q x.1 x.2 := by rfl

/-- Selected-marginal interventional (SMI) distribution `P_Q(X_{V^♯}, X_{V^♭} | X_S = 0)`. -/
noncomputable def smiDist {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (x : (∀ a, α a) × (∀ a, α a)) : ℝ :=
  smiJointWeight P Q x.1 x.2 / smiSelProb P Q

lemma smiDist_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ) :
    smiDist P Q = fun x ↦ smiJointWeight P Q x.1 x.2 / smiSelProb P Q := by rfl

@[simp]
lemma smiDist_apply {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Q : (∀ a, α a) → ℝ)
    (x : (∀ a, α a) × (∀ a, α a)) :
    smiDist P Q x = smiJointWeight P Q x.1 x.2 / smiSelProb P Q := by rfl

/-- Set `P_*` of selected-marginal interventional (SMI) pairs `(Q, smiDist P Q)` generated by a
single parameterization `P` over all soft interventions `Q` with `0 < smiSelProb P Q`. -/
def smiPairs {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) :
    Set (((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ)) :=
  {pair | IsProbMass pair.1 ∧ 0 < smiSelProb P pair.1 ∧ pair.2 = smiDist P pair.1}

lemma smiPairs_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) :
    smiPairs P =
      {pair | IsProbMass pair.1 ∧ 0 < smiSelProb P pair.1 ∧ pair.2 = smiDist P pair.1} := by rfl

@[simp]
lemma mem_smiPairs_iff {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {P : CausalParam G α}
    {pair : ((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ)} :
    pair ∈ smiPairs P ↔
      IsProbMass pair.1 ∧ 0 < smiSelProb P pair.1 ∧ pair.2 = smiDist P pair.1 := by rfl

/-- Proportionality of `smiJointWeight` by a positive constant `c > 0` implies equality of
`smiPairs`. -/
lemma smiPairs_eq_of_smiJointWeight_smul {V : Type u} [Fintype V] {G₁ G₂ : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)]
    (P₁ : CausalParam G₁ α) (P₂ : CausalParam G₂ α) {c : ℝ} (hc : 0 < c)
    (h : ∀ Q, IsProbMass Q → ∀ xSharp xFlat,
      smiJointWeight P₁ Q xSharp xFlat = c * smiJointWeight P₂ Q xSharp xFlat) :
    smiPairs P₁ = smiPairs P₂ := by
  classical
  ext ⟨Q, R⟩
  simp only [mem_smiPairs_iff]
  refine ⟨fun ⟨hQ, hpos, hR⟩ ↦ ?_, fun ⟨hQ, hpos, hR⟩ ↦ ?_⟩
  · have hsel : smiSelProb P₁ Q = c * smiSelProb P₂ Q := by
      simp only [smiSelProb_def, tsum_fintype, h Q hQ, ← Finset.mul_sum]
    refine ⟨hQ, (mul_pos_iff_of_pos_left hc).mp (hsel ▸ hpos), ?_⟩
    rw [hR]
    ext ⟨xSharp, xFlat⟩
    simp only [smiDist_apply, h Q hQ xSharp xFlat, hsel, mul_div_mul_left _ _ hc.ne']
  · have hsel : smiSelProb P₁ Q = c * smiSelProb P₂ Q := by
      simp only [smiSelProb_def, tsum_fintype, h Q hQ, ← Finset.mul_sum]
    refine ⟨hQ, hsel ▸ mul_pos hc hpos, ?_⟩
    rw [hR]
    ext ⟨xSharp, xFlat⟩
    simp only [smiDist_apply, h Q hQ xSharp xFlat, hsel, mul_div_mul_left _ _ hc.ne']

/-- The selected-marginal interventional (SMI) model `C(D, V | S)` of a causal DAG `D`: the
collection of nonempty SMI pair sets `smiPairs P` (excluding parameterizations where selection
`X_S = 0` has probability `0` under every intervention, matching `def_smo_model`). -/
def smiModel {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    Set (Set (((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ))) :=
  {Pstar | ∃ P : CausalParam D.toCausalGraph α, (smiPairs P).Nonempty ∧ Pstar = smiPairs P}

lemma smiModel_def {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    smiModel D α =
      {Pstar | ∃ P : CausalParam D.toCausalGraph α,
        (smiPairs P).Nonempty ∧ Pstar = smiPairs P} := by rfl

@[simp]
lemma mem_smiModel_iff {V : Type u} [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)]
    {Pstar : Set (((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ))} :
    Pstar ∈ smiModel D α ↔
      ∃ P : CausalParam D.toCausalGraph α, (smiPairs P).Nonempty ∧ Pstar = smiPairs P := by rfl

/-- Full-support SMI pair set restricting soft interventions `Q` to strictly positive probability
distributions (`∀ x, 0 < Q x`). -/
def smiFullSupportPairs {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) :
    Set (((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ)) :=
  {pair | IsProbMass pair.1 ∧ (∀ x, 0 < pair.1 x) ∧
    0 < smiSelProb P pair.1 ∧ pair.2 = smiDist P pair.1}

/-- Full-support SMI model corresponding to equation (`eq_abcd`). -/
def smiFullSupportModel {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    Set (Set (((∀ a, α a) → ℝ) × (((∀ a, α a) × (∀ a, α a)) → ℝ))) :=
  {Pstar | ∃ P : CausalParam D.toCausalGraph α,
    (smiFullSupportPairs P).Nonempty ∧ Pstar = smiFullSupportPairs P}

/-- Observe&Do interventional dominance: `D'` Observe&Do dominates `D` if
`smiModel D α ⊆ smiModel D' α`. -/
def ObsAndDoDominates {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Prop :=
  smiModel D α ⊆ smiModel D' α

lemma obsAndDoDominates_def {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsAndDoDominates D D' α = (smiModel D α ⊆ smiModel D' α) := by rfl

@[simp]
lemma obsAndDoDominates_iff {V : Type u} [Fintype V] {D D' : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] :
    ObsAndDoDominates D D' α ↔ smiModel D α ⊆ smiModel D' α := by rfl

/-- Observe&Do interventional equivalence: `D` and `D'` have identical SMI models
`smiModel D α = smiModel D' α`. -/
def ObsAndDoEquiv {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Prop :=
  smiModel D α = smiModel D' α

lemma obsAndDoEquiv_def {V : Type u} [Fintype V] (D D' : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D D' α = (smiModel D α = smiModel D' α) := by rfl

@[simp]
lemma obsAndDoEquiv_iff {V : Type u} [Fintype V] {D D' : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D D' α ↔ smiModel D α = smiModel D' α := by rfl

/-- Helper transferring `smiModel` inclusion from a parameter-level `smiPairs` match. -/
lemma obsAndDoDominates_of_forall_param {V : Type u} [Fintype V] {D D' : CausalDAG V}
    {α : V → Type v} [∀ a, Fintype (α a)]
    (h : ∀ P : CausalParam D.toCausalGraph α, (smiPairs P).Nonempty →
      ∃ P' : CausalParam D'.toCausalGraph α, smiPairs P = smiPairs P') :
    ObsAndDoDominates D D' α := by
  rw [obsAndDoDominates_iff]
  rintro _ ⟨P, hne, rfl⟩
  obtain ⟨P', hEq⟩ := h P hne
  exact ⟨P', hEq ▸ hne, hEq⟩

/-- Observe&Do dominance implies observational dominance: passive observational distributions are
recovered from uniform soft intervention `Q = unifDist` by conditioning on the diagonal
`xSharp = xFlat`. -/
theorem ObsAndDoDominates.obsDominates {V : Type u} [Fintype V] {D D' : CausalDAG V}
    {α : V → Type v} [∀ a, Fintype (α a)] (h : ObsAndDoDominates D D' α) :
    ObsDominates D D' α := by
  classical
  rw [obsDominates_iff]
  rw [obsAndDoDominates_iff] at h
  intro p hp
  rw [mem_smoModel_iff] at hp
  rcases hp with ⟨P, hsel, rfl⟩
  have hselSum : smoSelProb P = ∑ xV, smoJointWeight P xV := by rw [smoSelProb_def, tsum_fintype]
  have hne : ∀ a, Nonempty (α a) := by
    obtain ⟨xV, _, hxV⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hselSum ▸ hsel.ne')
    exact fun a ↦ ⟨xV a⟩
  let _ : Nonempty (∀ a, α a) := ⟨fun a ↦ (hne a).some⟩
  let Q₀ : (∀ a, α a) → ℝ := unifDist (∀ a, α a)
  have hQ₀ : IsProbMass Q₀ := isProbMass_iff_isProbDist.mpr (isProbDist_unifDist (∀ a, α a))
  have hcPos : (0 : ℝ) < Fintype.card (∀ a, α a) := Nat.cast_pos.mpr Fintype.card_pos
  have hcV : 0 < (Fintype.card (∀ a, α a) : ℝ)⁻¹ := inv_pos.mpr hcPos
  have hselQ₀ : 0 < smiSelProb P Q₀ := by
    have hdiag : (Fintype.card (∀ a, α a) : ℝ)⁻¹ * smoSelProb P ≤ smiSelProb P Q₀ := by
      let emb : (∀ a, α a) ↪ (∀ a, α a) × (∀ a, α a) :=
        ⟨fun xV ↦ (xV, xV), fun x y hxy ↦ (Prod.mk.inj hxy).1⟩
      have hle : ∑ xV : ∀ a, α a, smiJointWeight P Q₀ xV xV ≤
          ∑ x : (∀ a, α a) × (∀ a, α a), smiJointWeight P Q₀ x.1 x.2 :=
        calc ∑ xV : ∀ a, α a, smiJointWeight P Q₀ xV xV
            = ∑ z ∈ Finset.univ.map emb, smiJointWeight P Q₀ z.1 z.2 := by
                rw [Finset.sum_map]; rfl
          _ ≤ ∑ z : (∀ a, α a) × (∀ a, α a), smiJointWeight P Q₀ z.1 z.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun z _ _ ↦ smiJointWeight_nonneg P hQ₀ z.1 z.2
      simpa only [smiJointWeight_diag, Q₀, unifDist_apply, ← Finset.mul_sum, ← hselSum,
        smiSelProb_def, tsum_fintype] using hle
    exact lt_of_lt_of_le (mul_pos hcV hsel) hdiag
  have hmemP : (Q₀, smiDist P Q₀) ∈ smiPairs P := ⟨hQ₀, hselQ₀, rfl⟩
  obtain ⟨P', _, hPairs⟩ := h ⟨P, ⟨_, hmemP⟩, rfl⟩
  have hmem : (Q₀, smiDist P Q₀) ∈ smiPairs P' := hPairs ▸ hmemP
  rw [mem_smiPairs_iff] at hmem
  rcases hmem with ⟨_, hselQ₀', hDistEq⟩
  dsimp only at hselQ₀' hDistEq
  have hselSum' : smoSelProb P' = ∑ xV, smoJointWeight P' xV := by
    rw [smoSelProb_def, tsum_fintype]
  have hDiagSum :
      (∑ xV : ∀ a, α a, smiDist P Q₀ (xV, xV)) =
        (Fintype.card (∀ a, α a) : ℝ)⁻¹ * smoSelProb P / smiSelProb P Q₀ := by
    simp only [smiDist_apply, smiJointWeight_diag, Q₀, unifDist_apply, ← Finset.sum_div,
      ← Finset.mul_sum, ← hselSum]
  have hDiagSum' :
      (∑ xV : ∀ a, α a, smiDist P' Q₀ (xV, xV)) =
        (Fintype.card (∀ a, α a) : ℝ)⁻¹ * smoSelProb P' / smiSelProb P' Q₀ := by
    simp only [smiDist_apply, smiJointWeight_diag, Q₀, unifDist_apply, ← Finset.sum_div,
      ← Finset.mul_sum, ← hselSum']
  have hDiagPos' : 0 < (Fintype.card (∀ a, α a) : ℝ)⁻¹ * smoSelProb P' / smiSelProb P' Q₀ := by
    rw [← hDiagSum', ← hDistEq, hDiagSum]
    exact div_pos (mul_pos hcV hsel) hselQ₀
  have hsel' : 0 < smoSelProb P' := by
    have hnum : 0 < (Fintype.card (∀ a, α a) : ℝ)⁻¹ * smoSelProb P' :=
      (div_pos_iff_of_pos_right hselQ₀').mp hDiagPos'
    exact (mul_pos_iff_of_pos_left hcV).mp hnum
  rw [mem_smoModel_iff]
  refine ⟨P', hsel', ?_⟩
  ext xV
  have hpt : smiDist P Q₀ (xV, xV) = smiDist P' Q₀ (xV, xV) :=
    congr_fun hDistEq (xV, xV)
  have hsumEq : ∑ yV, smiDist P Q₀ (yV, yV) = ∑ yV, smiDist P' Q₀ (yV, yV) := by
    rw [hDistEq]
  have hratio : ∀ {G : CausalGraph V} (QP : CausalParam G α),
      0 < smoSelProb QP → 0 < smiSelProb QP Q₀ →
      smiDist QP Q₀ (xV, xV) / (∑ yV, smiDist QP Q₀ (yV, yV)) = smoDist QP xV := by
    intro G QP _ hqs
    have hsSum : smoSelProb QP = ∑ yV, smoJointWeight QP yV := by
      rw [smoSelProb_def, tsum_fintype]
    simp only [smiDist_apply, smiJointWeight_diag, Q₀, unifDist_apply, ← Finset.sum_div,
      ← Finset.mul_sum, ← hsSum, smoDist_apply]
    rw [div_div_div_cancel_right₀ hqs.ne', mul_div_mul_left _ _ hcV.ne']
  rw [← hratio P hsel hselQ₀, ← hratio P' hsel' hselQ₀', hpt, hsumEq]

/-- Observe&Do equivalence implies observational equivalence. -/
theorem ObsAndDoEquiv.obsEquiv {V : Type u} [Fintype V] {D D' : CausalDAG V}
    {α : V → Type v} [∀ a, Fintype (α a)] (h : ObsAndDoEquiv D D' α) :
    ObsEquiv D D' α := by
  rw [obsEquiv_iff]
  rw [obsAndDoEquiv_iff] at h
  exact Set.Subset.antisymm
    (obsDominates_iff.mp (ObsAndDoDominates.obsDominates (obsAndDoDominates_iff.mpr h.le)))
    (obsDominates_iff.mp (ObsAndDoDominates.obsDominates (obsAndDoDominates_iff.mpr h.ge)))

/-- Fiberwise transport of CPTs along an injective map `f : I → J` whose image fibers have size at
most `1`. -/
private lemma isProbDist_fiber_transport {I J : Type u} [DecidableEq I] [DecidableEq J]
    [Fintype I] {β : I → Type (max u v)} [∀ i, Fintype (β i)]
    (f : I ↪ J) (j : J)
    (k : ∀ i : I, f i = j → β i → ℝ)
    (hk : ∀ i h, IsProbDist (k i h)) :
    IsProbDist (fun (x : ∀ u : {i : I // f i = j}, β u.1) ↦
      if h : ∃ i, f i = j then k h.choose h.choose_spec (x ⟨h.choose, h.choose_spec⟩) else 1) := by
  split_ifs with h
  · obtain ⟨i₀, rfl⟩ := h
    have hi₀ : (∃ i, f i = f i₀) := ⟨i₀, rfl⟩
    let eqv : (∀ u : {i : I // f i = f i₀}, β u.1) ≃ β hi₀.choose :=
      { toFun := fun x ↦ x ⟨hi₀.choose, hi₀.choose_spec⟩
        invFun := fun b ⟨i, hi⟩ ↦ f.injective (hi.trans hi₀.choose_spec.symm) ▸ b
        left_inv := fun x ↦ by
          funext ⟨i, hi⟩
          have hsub : (⟨i, hi⟩ : {i : I // f i = f i₀}) = ⟨hi₀.choose, hi₀.choose_spec⟩ :=
            Subtype.ext (f.injective (hi.trans hi₀.choose_spec.symm))
          cases hsub
          rfl
        right_inv := fun _ ↦ rfl }
    exact (hk hi₀.choose hi₀.choose_spec).comp_equiv eqv
  · have _ : Unique (∀ u : {i : I // f i = j}, β u.1) :=
      { default := fun u ↦ (h ⟨u.1, u.2⟩).elim
        uniq := fun _ ↦ funext fun u ↦ (h ⟨u.1, u.2⟩).elim }
    exact isProbDist_const_one

private lemma dite_exists_emb_eq {I J : Type u} (f : I ↪ J) (i : I)
    [Decidable (∃ i₀, f i₀ = f i)] (g : ∀ i₀ : I, f i₀ = f i → ℝ) (d : ℝ) :
    (if h : ∃ i₀, f i₀ = f i then g h.choose h.choose_spec else d) = g i rfl := by
  split_ifs with h
  · have hi : h.choose = i := f.injective h.choose_spec
    have hprf : ∀ (i₀ : I) (_ : i₀ = i) (h₁ : f i₀ = f i), g i₀ h₁ = g i rfl := by
      rintro _ rfl _; rfl
    exact hprf h.choose hi h.choose_spec
  · exact (h ⟨i, rfl⟩).elim

/-- Interventional dominance of subgraphs (`supp_arXiv.tex`, Lemma `le:subgraph`): if `D` embeds as
a subgraph of `D'` preserving the `(V, M, S)` partition, then `D'` Observe&Do dominates `D`. -/
theorem obsAndDoDominates_of_isSubgraph {V : Type u} [Fintype V] {D D' : CausalDAG V}
    (ι : D.toCausalGraph.SubgraphEmbedding D'.toCausalGraph) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsAndDoDominates D D' α := by
  classical
  refine obsAndDoDominates_of_forall_param fun P _ ↦ ?_
  let αM' : D'.M → Type (max u v) := fun m' ↦ ∀ u : {m : D.M // ι.embM m = m'}, P.αM u.1
  let αS' : D'.S → Type (max u v) := fun s' ↦ ∀ u : {s : D.S // ι.embS s = s'}, P.αS u.1
  let zeroS' : ∀ s', αS' s' := fun _ u ↦ P.zeroS u.1
  let castVert : ∀ (u : D.Vertex),
      causalSpaceFamily α αM' αS' (CausalVertex.mapNonVis ι.embM ι.embS u) → P.vertexSpace u
    | .vis _, x => x
    | .marg m, x => x ⟨m, rfl⟩
    | .sel s, x => x ⟨s, rfl⟩
  have map_vis : ∀ (a : V) (u : D.graph.inNeighborSet (.vis a)),
      CausalVertex.mapNonVis ι.embM ι.embS u.1 ∈ D'.graph.inNeighborSet (.vis a) := fun _ u ↦
    Digraph.mem_inNeighborSet_iff.mpr (ι.map_adj (Digraph.mem_inNeighborSet_iff.mp u.2))
  have map_marg : ∀ {m : D.M} {m' : D'.M} (hm : ι.embM m = m')
      (u : D.graph.inNeighborSet (.marg m)),
      CausalVertex.mapNonVis ι.embM ι.embS u.1 ∈ D'.graph.inNeighborSet (.marg m') := by
    rintro m _ rfl u
    exact Digraph.mem_inNeighborSet_iff.mpr (ι.map_adj (Digraph.mem_inNeighborSet_iff.mp u.2))
  have map_sel : ∀ {s : D.S} {s' : D'.S} (hs : ι.embS s = s')
      (u : D.graph.inNeighborSet (.sel s)),
      CausalVertex.mapNonVis ι.embM ι.embS u.1 ∈ D'.graph.inNeighborSet (.sel s') := by
    rintro s _ rfl u
    exact Digraph.mem_inNeighborSet_iff.mpr (ι.map_adj (Digraph.mem_inNeighborSet_iff.mp u.2))
  let P' : CausalParam D'.toCausalGraph α :=
    CausalParam.ofKernels αM' αS' zeroS'
      (fun a pa ↦ P.visFun a
        (fun u ↦ castVert u.1 (pa ⟨CausalVertex.mapNonVis ι.embM ι.embS u.1, map_vis a u⟩)))
      (fun m' pa x ↦
        if hm : ∃ m, ι.embM m = m' then
          P.K (.marg hm.choose)
            (fun u ↦ castVert u.1
              (pa ⟨CausalVertex.mapNonVis ι.embM ι.embS u.1, map_marg hm.choose_spec u⟩))
            (x ⟨hm.choose, hm.choose_spec⟩)
        else 1)
      (fun s' pa x ↦
        if hs : ∃ s, ι.embS s = s' then
          P.K (.sel hs.choose)
            (fun u ↦ castVert u.1
              (pa ⟨CausalVertex.mapNonVis ι.embM ι.embS u.1, map_sel hs.choose_spec u⟩))
            (x ⟨hs.choose, hs.choose_spec⟩)
        else 1)
      (fun m' pa ↦ isProbDist_fiber_transport ι.embM m'
        (fun m hm b ↦ P.K (.marg m)
          (fun u ↦ castVert u.1 (pa ⟨CausalVertex.mapNonVis ι.embM ι.embS u.1, map_marg hm u⟩)) b)
        (fun m _ ↦ P.isCPT (.marg m) _))
      (fun s' pa ↦ isProbDist_fiber_transport ι.embS s'
        (fun s hs b ↦ P.K (.sel s)
          (fun u ↦ castVert u.1 (pa ⟨CausalVertex.mapNonVis ι.embM ι.embS u.1, map_sel hs u⟩)) b)
        (fun s _ ↦ P.isCPT (.sel s) _))
  refine ⟨P', smiPairs_eq_of_smiJointWeight_smul P P' zero_lt_one ?_⟩
  intro Q _ xSharp xFlat
  rw [one_mul]
  simp only [smiJointWeight_def, tsum_fintype, smiFullJoint_def]
  let eM : (∀ m', αM' m') ≃ ∀ m, P.αM m :=
    { toFun := fun y m ↦ y (ι.embM m) ⟨m, rfl⟩
      invFun := fun x _ u ↦ x u.1
      left_inv := fun y ↦ by
        funext m' ⟨m, hm⟩
        cases hm
        rfl
      right_inv := fun _ ↦ rfl }
  change (∑ xM : ∀ m, P.αM m, _) = ∑ yM : ∀ m', αM' m', _
  rw [← eM.sum_comp]
  refine Finset.sum_congr rfl fun yM _ ↦ ?_
  congr 1
  have hprod :
      (∏ w' : D'.Vertex,
        P'.K w' (fun u ↦ P'.mkAssign xSharp yM P'.zeroS u.1)
          (P'.mkAssign xFlat yM P'.zeroS w')) =
      ∏ w ∈ Finset.univ.map ι.vertexEmb,
        P'.K w (fun u ↦ P'.mkAssign xSharp yM P'.zeroS u.1)
          (P'.mkAssign xFlat yM P'.zeroS w) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun w' _ hw' ↦ ?_
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hw'
    cases w' with
    | vis a => exact (hw' ⟨.vis a, ι.vertexEmb_apply _⟩).elim
    | marg m' =>
      have hm : ¬ ∃ m, ι.embM m = m' := fun ⟨m, h⟩ ↦
        hw' ⟨.marg m, (ι.vertexEmb_apply _).trans (congrArg CausalVertex.marg h)⟩
      dsimp only [P']
      simp [hm]
    | sel s' =>
      have hs : ¬ ∃ s, ι.embS s = s' := fun ⟨s, h⟩ ↦
        hw' ⟨.sel s, (ι.vertexEmb_apply _).trans (congrArg CausalVertex.sel h)⟩
      dsimp only [P']
      simp [hs]
  rw [hprod, Finset.prod_map]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hcast : ∀ (u : D.Vertex) (zV : ∀ a, α a),
      castVert u (P'.mkAssign zV yM P'.zeroS (CausalVertex.mapNonVis ι.embM ι.embS u)) =
        P.mkAssign zV (eM yM) P.zeroS u := by
    intro u zV
    cases u with
    | vis _ =>
      dsimp only [castVert]
      rw [CausalParam.mkAssign_vis, CausalParam.mkAssign_vis]
    | marg _ =>
      dsimp only [castVert, eM]
      rw [CausalParam.mkAssign_marg, CausalParam.mkAssign_marg]
      rfl
    | sel _ =>
      dsimp only [castVert, P']
      rw [CausalParam.mkAssign_sel, CausalParam.mkAssign_sel]
  cases w with
  | vis a =>
    rw [CausalGraph.SubgraphEmbedding.vertexEmb_apply, CausalVertex.mapNonVis_vis,
      CausalParam.mkAssign_vis, P.K_vis_apply]
    dsimp only [P']
    simp only [CausalParam.ofKernelsK_vis, CausalParam.mkAssign_vis]
    congr 2
    funext u
    exact (hcast u.1 xSharp).symm
  | marg m =>
    rw [CausalGraph.SubgraphEmbedding.vertexEmb_apply, CausalVertex.mapNonVis_marg,
      CausalParam.mkAssign_marg]
    dsimp only [P']
    simp only [CausalParam.ofKernelsK_marg, CausalParam.mkAssign_marg]
    refine Eq.trans ?_ (dite_exists_emb_eq ι.embM m
      (fun m₀ hm ↦ P.K (.marg m₀)
        (fun u ↦ castVert u.1
          (P'.mkAssign xSharp yM P'.zeroS (CausalVertex.mapNonVis ι.embM ι.embS u.1)))
        (yM (ι.embM m) ⟨m₀, hm⟩)) 1).symm
    congr 1
    funext u
    exact (hcast u.1 xSharp).symm
  | sel s =>
    rw [CausalGraph.SubgraphEmbedding.vertexEmb_apply, CausalVertex.mapNonVis_sel,
      CausalParam.mkAssign_sel]
    dsimp only [P', zeroS']
    simp only [CausalParam.ofKernelsK_sel, CausalParam.mkAssign_sel]
    refine Eq.trans ?_ (dite_exists_emb_eq ι.embS s
      (fun s₀ _ ↦ P.K (.sel s₀)
        (fun u ↦ castVert u.1
          (P'.mkAssign xSharp yM P'.zeroS (CausalVertex.mapNonVis ι.embM ι.embS u.1)))
        (P.zeroS s₀)) 1).symm
    congr 1
    funext u
    exact (hcast u.1 xSharp).symm

/-- Observational dominance of subgraphs. -/
theorem obsDominates_of_isSubgraph {V : Type u} [Fintype V] {D D' : CausalDAG V}
    (ι : D.toCausalGraph.SubgraphEmbedding D'.toCausalGraph) (α : V → Type v)
    [∀ a, Fintype (α a)] :
    ObsDominates D D' α :=
  (obsAndDoDominates_of_isSubgraph ι α).obsDominates

/-- Isomorphic causal DAGs (up to renaming non-visible vertices) are Observe&Do equivalent. -/
theorem obsAndDoEquiv_of_nonVisIso {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V}
    (e : D₁.toCausalGraph.NonVisIso D₂.toCausalGraph) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsAndDoEquiv D₁ D₂ α := by
  have toSub : ∀ {A B : CausalDAG V} (f : A.toCausalGraph.NonVisIso B.toCausalGraph),
      A.toCausalGraph.SubgraphEmbedding B.toCausalGraph := fun f ↦
    { embM := f.equivM.toEmbedding
      embS := f.equivS.toEmbedding
      map_adj := fun h ↦ (f.adj_iff _ _).mpr h }
  rw [obsAndDoEquiv_iff]
  exact Set.Subset.antisymm
    (obsAndDoDominates_of_isSubgraph (toSub e) α)
    (obsAndDoDominates_of_isSubgraph (toSub e.symm) α)

/-- Isomorphic causal DAGs (up to renaming non-visible vertices) are observationally equivalent. -/
theorem obsEquiv_of_nonVisIso {V : Type u} [Fintype V] {D₁ D₂ : CausalDAG V}
    (e : D₁.toCausalGraph.NonVisIso D₂.toCausalGraph) (α : V → Type v) [∀ a, Fintype (α a)] :
    ObsEquiv D₁ D₂ α :=
  (obsAndDoEquiv_of_nonVisIso e α).obsEquiv

/-! ### Observe-Or-Do probing scheme (`supp_arXiv.tex`, Section `app_obs_or_do`) -/

/-- Unnormalized Observe-Or-Do weight `P_{Q(X_Z)}(X_V = xV, X_S = 0)` for an intervened subset
`Z : Set V` and soft intervention `Q : (∀ a : Z, α a.1) → ℝ`. -/
noncomputable def smiObsOrDoJointWeight {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) : ℝ := by
  classical
  exact Q (fun a ↦ xV a.1) * ∑' xM : ∀ m, P.αM m,
    (∏ w : G.Vertex,
      match w with
      | .vis a =>
        if a ∈ Z then 1
        else P.K (.vis a) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (ULift.up (xV a))
      | .marg m => P.K (.marg m) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (xM m)
      | .sel s => P.K (.sel s) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (P.zeroS s))

/-- Observe-Or-Do selection probability `P_{Q(X_Z)}(X_S = 0)`. -/
noncomputable def smiObsOrDoSelProb {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    (Q : (∀ a : Z, α a.1) → ℝ) : ℝ :=
  ∑' xV : ∀ a, α a, smiObsOrDoJointWeight P Z Q xV

/-- Observe-Or-Do conditional distribution `P_{Q(X_Z)}(X_V = xV | X_S = 0)`. -/
noncomputable def smiObsOrDoDist {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) : ℝ :=
  smiObsOrDoJointWeight P Z Q xV / smiObsOrDoSelProb P Z Q

/-- Dependent record representing an Observe-Or-Do experiment
`(Z, Q, P_{Q(X_Z)}(X_V | X_S = 0))`. -/
structure ObsOrDoPair (V : Type u) (α : V → Type v) : Type (max u v) where
  /-- Subset of visible vertices intervened upon. -/
  Z : Set V
  /-- Soft intervention distribution on `X_Z`. -/
  Q : (∀ a : Z, α a.1) → ℝ
  /-- Resulting conditional distribution over `X_V` given `X_S = 0`. -/
  dist : (∀ a, α a) → ℝ

/-- Set of Observe-Or-Do pairs generated by a parameterization `P`. -/
def smiObsOrDoPairs {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) : Set (ObsOrDoPair V α) :=
  {pair | IsProbMass pair.Q ∧ 0 < smiObsOrDoSelProb P pair.Z pair.Q ∧
    pair.dist = smiObsOrDoDist P pair.Z pair.Q}

/-- The SMI-Observe-Or-Do model of a causal DAG `D` (over all parameterizations `P`). -/
def smiObsOrDoModel {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Set (Set (ObsOrDoPair V α)) :=
  {Pstar | ∃ P : CausalParam D.toCausalGraph α, Pstar = smiObsOrDoPairs P}

/-- The positive-passive-selection SMI-Observe-Or-Do model of `D`, requiring the passive
selection event `0 < smoSelProb P` to have positive probability. -/
def smiObsOrDoPosModel {V : Type u} [Fintype V] (D : CausalDAG V) (α : V → Type v)
    [∀ a, Fintype (α a)] : Set (Set (ObsOrDoPair V α)) :=
  {Pstar | ∃ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P ∧ Pstar = smiObsOrDoPairs P}

lemma smiObsOrDoJointWeight_def {V : Type u} [Fintype V] {G : CausalGraph V}
    {α : V → Type v} [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    [DecidablePred (· ∈ Z)] (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) :
    smiObsOrDoJointWeight P Z Q xV = Q (fun a ↦ xV a.1) * ∑' xM : ∀ m, P.αM m,
      (∏ w : G.Vertex,
        match w with
        | .vis a =>
          if a ∈ Z then 1
          else P.K (.vis a) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (ULift.up (xV a))
        | .marg m => P.K (.marg m) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (xM m)
        | .sel s => P.K (.sel s) (fun u ↦ P.mkAssign xV xM P.zeroS u.1) (P.zeroS s)) := by
  unfold smiObsOrDoJointWeight
  congr 1
  congr 1
  ext xM
  congr 1
  ext w
  cases w with
  | vis a =>
    by_cases ha : a ∈ Z <;> simp [ha]
  | marg _ => rfl
  | sel _ => rfl

lemma smiObsOrDoSelProb_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    (Q : (∀ a : Z, α a.1) → ℝ) :
    smiObsOrDoSelProb P Z Q = ∑' xV : ∀ a, α a, smiObsOrDoJointWeight P Z Q xV := by
  rfl

lemma smiObsOrDoDist_def {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] (P : CausalParam G α) (Z : Set V)
    (Q : (∀ a : Z, α a.1) → ℝ) (xV : ∀ a, α a) :
    smiObsOrDoDist P Z Q xV = smiObsOrDoJointWeight P Z Q xV / smiObsOrDoSelProb P Z Q := by
  rfl

@[simp]
lemma mem_smiObsOrDoPairs_iff {V : Type u} [Fintype V] {G : CausalGraph V} {α : V → Type v}
    [∀ a, Fintype (α a)] {P : CausalParam G α} {pair : ObsOrDoPair V α} :
    pair ∈ smiObsOrDoPairs P ↔
      IsProbMass pair.Q ∧ 0 < smiObsOrDoSelProb P pair.Z pair.Q ∧
        pair.dist = smiObsOrDoDist P pair.Z pair.Q := by
  rfl

@[simp]
lemma mem_smiObsOrDoModel_iff {V : Type u} [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] {Pstar : Set (ObsOrDoPair V α)} :
    Pstar ∈ smiObsOrDoModel D α ↔
      ∃ P : CausalParam D.toCausalGraph α, Pstar = smiObsOrDoPairs P := by
  rfl

@[simp]
lemma mem_smiObsOrDoPosModel_iff {V : Type u} [Fintype V] {D : CausalDAG V} {α : V → Type v}
    [∀ a, Fintype (α a)] {Pstar : Set (ObsOrDoPair V α)} :
    Pstar ∈ smiObsOrDoPosModel D α ↔
      ∃ P : CausalParam D.toCausalGraph α, 0 < smoSelProb P ∧ Pstar = smiObsOrDoPairs P := by
  rfl

end Papers.arxiv_2509_20433
