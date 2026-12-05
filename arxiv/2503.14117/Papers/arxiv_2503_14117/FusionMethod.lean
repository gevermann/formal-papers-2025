module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14117.PropagationEngine
public import CslibFrontier.Computability.Circuit.Fusion.Cyclic.Compiler
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Set-Theoretic Fusion, Cover Complexity, and Fusion Lower Bound

This module formalizes Sections 3.1–3.2 (`ss:fusion_defin_notat` and `ss:fusion_lower`) of
Bruno P. Cavalar and Igor C. Oliveira, *"Boolean Circuit Complexity and Two-Dimensional Cover
Problems"* (`arXiv:2503.14117`), together with exact bridges to
`Cslib.Circuits.Fusion.pairCoverComplexity`.

## Main definitions

* `Papers.arxiv_2503_14117.IsSemiFilter`, `IsAbove`, `PreservesPair`, `Preserves`,
  `principalSemiFilter`: semi-filters over `U = Aᶜ` (Definitions 18–20).
* `Papers.arxiv_2503_14117.IsRestrictedCover`, `restrictedCoverComp`, `IsCover`,
  `coverComp`: `ℕ∞`-valued cover complexity `ρ(A, B)` (Definition 21) and restricted
  variants (for semi-ultra-filters and canonical semi-filters).
* `Papers.arxiv_2503_14117.coverGraphPairs`, `coverGraphFilters`, `coverGraphAdj`:
  the bipartite cover graph `Φ_{A,B}` (`main.tex:832`).

## Main results

* Exact `CslibFrontier` bridge: `restrictedCoverComp_eq_cslib_pairCoverComplexity` and
  `coverComp_eq_cslib_pairCoverComplexity`.
* General bijective cover transference: `restrictedCoverComp_le_of_bijective_union_pullback`.
* Claim 23 (`c:majorize`) & Theorem 22 (`t:fusion_lower`): `majorize_of_preserves` and
  `coverComp_le_interComp`.
* Rectangle example (`main.tex:856`): `coverGraphFilters_combRectGens_empty` and
  `coverComp_combRectGens_eq_zero`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Definitions 18–21, Cover Graph, and Exact `CslibFrontier` Bridge -/

/-- **Definition 18 (`main.tex:757`, Semi-filter)**: a non-empty family `F ⊆ P(U)` that is
upward-closed inside `U` and does not contain `∅`. -/
def IsSemiFilter {Γ : Type*}
    (U : Finset Γ) (F : Finset (Finset Γ)) : Prop :=
  (∀ X ∈ F, X ⊆ U) ∧
  F.Nonempty ∧
  (∀ ⦃X Y : Finset Γ⦄, X ∈ F → X ⊆ Y → Y ⊆ U → Y ∈ F) ∧
  ∅ ∉ F

/-- Unfolding characterization of `IsSemiFilter`. -/
theorem isSemiFilter_iff {Γ : Type*}
    (U : Finset Γ) (F : Finset (Finset Γ)) :
    IsSemiFilter U F ↔
      (∀ X ∈ F, X ⊆ U) ∧
      F.Nonempty ∧
      (∀ ⦃X Y : Finset Γ⦄, X ∈ F → X ⊆ Y → Y ⊆ U → Y ∈ F) ∧
      ∅ ∉ F := by rfl

/-- Every member of a semi-filter over `U` is a subset of `U`. -/
theorem IsSemiFilter.subset_univ {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) {X : Finset Γ}
    (hX : X ∈ F) : X ⊆ U := hF.1 X hX

/-- Every semi-filter is non-empty. -/
theorem IsSemiFilter.nonempty {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) : F.Nonempty := hF.2.1

/-- Upward closure of a semi-filter inside `U`. -/
theorem IsSemiFilter.upward {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) {X Y : Finset Γ}
    (hX : X ∈ F) (hXY : X ⊆ Y) (hYU : Y ⊆ U) : Y ∈ F := hF.2.2.1 hX hXY hYU

/-- A semi-filter never contains `∅`. -/
theorem IsSemiFilter.empty_notMem {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) : ∅ ∉ F := hF.2.2.2

/-- Every semi-filter over `U` contains `U`. -/
theorem mem_self_of_isSemiFilter {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) : U ∈ F := by
  rcases hF with ⟨hsub, ⟨X, hX⟩, hup, _⟩
  exact hup hX (hsub X hX) (Finset.Subset.refl U)

/-- A semi-filter over `U` exists only when `U` is non-empty. -/
theorem nonempty_of_isSemiFilter {Γ : Type*}
    {U : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter U F) : U.Nonempty := by
  have hU : U ∈ F := mem_self_of_isSemiFilter hF
  refine Finset.nonempty_iff_ne_empty.mpr ?_
  intro heq
  subst heq
  exact hF.2.2.2 hU

/-- **Definition 19 (`d:filter_above`, `main.tex:769`)**: `F` is above `w ∈ Γ` with respect to
`(B, U)` if `G ∩ U ∈ F` whenever `w ∈ G ∈ B`. -/
def IsAbove {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (w : Γ) (F : Finset (Finset Γ)) : Prop :=
  ∀ G ∈ B, w ∈ G → G ∩ U ∈ F

/-- Unfolding characterization of `IsAbove`. -/
theorem isAbove_iff {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (U : Finset Γ) (w : Γ) (F : Finset (Finset Γ)) :
    IsAbove B U w F ↔ ∀ G ∈ B, w ∈ G → G ∩ U ∈ F := by rfl

/-- Apply `IsAbove` to a generator containing `w`. -/
theorem IsAbove.apply {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {U : Finset Γ} {w : Γ} {F : Finset (Finset Γ)}
    (h : IsAbove B U w F) {G : Finset Γ} (hGB : G ∈ B) (hwG : w ∈ G) : G ∩ U ∈ F :=
  h G hGB hwG

/-- **Definition 20 (`main.tex:805`, single pair)**: `F` preserves `(E, H)` if
`E ∈ F` and `H ∈ F` imply `E ∩ H ∈ F`. -/
def PreservesPair {Γ : Type*} [DecidableEq Γ]
    (F : Finset (Finset Γ)) (p : Finset Γ × Finset Γ) : Prop :=
  p.1 ∈ F → p.2 ∈ F → p.1 ∩ p.2 ∈ F

/-- Unfolding characterization of `PreservesPair`. -/
theorem preservesPair_iff {Γ : Type*} [DecidableEq Γ]
    (F : Finset (Finset Γ)) (p : Finset Γ × Finset Γ) :
    PreservesPair F p ↔ (p.1 ∈ F → p.2 ∈ F → p.1 ∩ p.2 ∈ F) := by rfl

/-- **Definition 20 (`main.tex:805`, family)**: `F` preserves every pair in `Λ`. -/
def Preserves {Γ : Type*} [DecidableEq Γ]
    (F : Finset (Finset Γ)) (Λ : Finset (Finset Γ × Finset Γ)) : Prop :=
  ∀ p ∈ Λ, PreservesPair F p

/-- Unfolding characterization of `Preserves`. -/
theorem preserves_iff {Γ : Type*} [DecidableEq Γ]
    (F : Finset (Finset Γ)) (Λ : Finset (Finset Γ × Finset Γ)) :
    Preserves F Λ ↔ ∀ p ∈ Λ, PreservesPair F p := by rfl

/-- Apply `Preserves` to a pair in `Λ`. -/
theorem Preserves.apply {Γ : Type*} [DecidableEq Γ]
    {F : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)} (h : Preserves F Λ)
    {p : Finset Γ × Finset Γ} (hp : p ∈ Λ) (h1 : p.1 ∈ F) (h2 : p.2 ∈ F) :
    p.1 ∩ p.2 ∈ F := h p hp h1 h2

/-- Principal filter `{X ⊆ U | u ∈ X}` at an element `u ∈ U`. -/
def principalSemiFilter {Γ : Type*} [DecidableEq Γ] (U : Finset Γ) (u : Γ) :
    Finset (Finset Γ) :=
  U.powerset.filter fun X ↦ u ∈ X

/-- Membership characterization of `principalSemiFilter`. -/
theorem mem_principalSemiFilter {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (u : Γ) (X : Finset Γ) :
    X ∈ principalSemiFilter U u ↔ X ⊆ U ∧ u ∈ X := by
  simp [principalSemiFilter]

/-- For every `u ∈ U`, `principalSemiFilter U u` is a semi-filter over `U`. -/
theorem isSemiFilter_principal {Γ : Type*} [DecidableEq Γ]
    {U : Finset Γ} {u : Γ} (hu : u ∈ U) :
    IsSemiFilter U (principalSemiFilter U u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX; exact (mem_principalSemiFilter U u X).mp hX |>.1
  · exact ⟨U, (mem_principalSemiFilter U u U).mpr ⟨Finset.Subset.refl U, hu⟩⟩
  · intro X Y hX hXY hYU
    exact (mem_principalSemiFilter U u Y).mpr ⟨hYU, hXY ((mem_principalSemiFilter U u X).mp hX).2⟩
  · simp [mem_principalSemiFilter]

/-- Every principal semi-filter preserves every collection of pairs `Λ`. -/
theorem preserves_principal {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (u : Γ) (Λ : Finset (Finset Γ × Finset Γ)) :
    Preserves (principalSemiFilter U u) Λ := by
  intro p _ hp1 hp2
  rcases (mem_principalSemiFilter U u p.1).mp hp1 with ⟨hsub1, hu1⟩
  rcases (mem_principalSemiFilter U u p.2).mp hp2 with ⟨_, hu2⟩
  exact (mem_principalSemiFilter U u (p.1 ∩ p.2)).mpr
    ⟨Finset.Subset.trans Finset.inter_subset_left hsub1, Finset.mem_inter.mpr ⟨hu1, hu2⟩⟩

/-- A restricted pair cover `Λ ⊆ P(U) × P(U)` (`U = Aᶜ`) defeating all semi-filters
satisfying admissibility predicate `P` that are above some `a ∈ A`. -/
def IsRestrictedCover {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (P : Finset (Finset Γ) → Prop)
    (Λ : Finset (Finset Γ × Finset Γ)) : Prop :=
  let U := Finset.univ \ A
  Λ ⊆ U.powerset ×ˢ U.powerset ∧
  ∀ F : Finset (Finset Γ), IsSemiFilter U F → P F → Preserves F Λ →
    ∀ a ∈ A, ¬ IsAbove B U a F

/-- Unfolding characterization of `IsRestrictedCover`. -/
theorem isRestrictedCover_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (P : Finset (Finset Γ) → Prop)
    (Λ : Finset (Finset Γ × Finset Γ)) :
    IsRestrictedCover A B P Λ ↔
      let U := Finset.univ \ A
      Λ ⊆ U.powerset ×ˢ U.powerset ∧
      ∀ F : Finset (Finset Γ), IsSemiFilter U F → P F → Preserves F Λ →
        ∀ a ∈ A, ¬ IsAbove B U a F := by rfl

/-- Minimum cardinality in `ℕ∞` of a `P`-restricted cover for `(A, B)`, or `⊤` if none exists. -/
noncomputable def restrictedCoverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (P : Finset (Finset Γ) → Prop) : ℕ∞ :=
  ⨅ Λ : {Λ : Finset (Finset Γ × Finset Γ) // IsRestrictedCover A B P Λ}, (Λ.1.card : ℕ∞)

/-- Any restricted cover bounds `restrictedCoverComp`. -/
theorem restrictedCoverComp_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : Finset (Finset Γ) → Prop}
    {Λ : Finset (Finset Γ × Finset Γ)} (hΛ : IsRestrictedCover A B P Λ) :
    restrictedCoverComp A B P ≤ Λ.card :=
  iInf_le (fun c : {Λ // IsRestrictedCover A B P Λ} ↦ (c.1.card : ℕ∞)) ⟨Λ, hΛ⟩

/-- Lower bound characterization of `restrictedCoverComp`. -/
theorem le_restrictedCoverComp_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : Finset (Finset Γ) → Prop} {m : ℕ∞} :
    m ≤ restrictedCoverComp A B P ↔
      ∀ Λ : Finset (Finset Γ × Finset Γ), IsRestrictedCover A B P Λ → m ≤ Λ.card := by
  simp only [restrictedCoverComp, le_iInf_iff, Subtype.forall]

/-- Finiteness characterization of `restrictedCoverComp`. -/
theorem restrictedCoverComp_ne_top_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : Finset (Finset Γ) → Prop} :
    restrictedCoverComp A B P ≠ ⊤ ↔ ∃ Λ, IsRestrictedCover A B P Λ := by
  rw [restrictedCoverComp, ENat.iInf_natCast_ne_top, nonempty_subtype]

/-- Every finite `restrictedCoverComp` is attained by an optimal cover `Λ`. -/
theorem exists_isRestrictedCover_card_eq {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : Finset (Finset Γ) → Prop}
    (h : restrictedCoverComp A B P ≠ ⊤) :
    ∃ Λ : Finset (Finset Γ × Finset Γ),
      IsRestrictedCover A B P Λ ∧ (Λ.card : ℕ∞) = restrictedCoverComp A B P := by
  have : Nonempty {Λ // IsRestrictedCover A B P Λ} :=
    nonempty_subtype.mpr (restrictedCoverComp_ne_top_iff.mp h)
  obtain ⟨⟨Λ, hΛ⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun c : {Λ // IsRestrictedCover A B P Λ} ↦ (c.1.card : ℕ∞))
  exact ⟨Λ, hΛ, hmin⟩

/-- Monotonicity of `restrictedCoverComp` in the admissibility predicate `P`. -/
theorem restrictedCoverComp_mono_pred {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) {P₁ P₂ : Finset (Finset Γ) → Prop}
    (hP : ∀ F, P₁ F → P₂ F) :
    restrictedCoverComp A B P₁ ≤ restrictedCoverComp A B P₂ :=
  le_restrictedCoverComp_iff.mpr fun _ hΛ ↦
    restrictedCoverComp_le ⟨hΛ.1, fun F hF h1 hpr a ha ↦ hΛ.2 F hF (hP F h1) hpr a ha⟩

/-- **Definition 21 (`main.tex:813`, Valid Cover)**: `Λ ⊆ P(U) × P(U)` covers all semi-filters
above any `a ∈ A`. -/
def IsCover {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (Λ : Finset (Finset Γ × Finset Γ)) : Prop :=
  IsRestrictedCover A B (fun _ ↦ True) Λ

/-- Unfolding characterization of `IsCover`. -/
theorem isCover_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (Λ : Finset (Finset Γ × Finset Γ)) :
    IsCover A B Λ ↔
      let U := Finset.univ \ A
      Λ ⊆ U.powerset ×ˢ U.powerset ∧
      ∀ F : Finset (Finset Γ), IsSemiFilter U F → Preserves F Λ →
        ∀ a ∈ A, ¬ IsAbove B U a F := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun F hF hpr a ha ↦ h2 F hF trivial hpr a ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun F hF _ hpr a ha ↦ h2 F hF hpr a ha⟩

/-- Every valid cover lies in `P(U) × P(U)`. -/
theorem IsCover.subset_pairs {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)}
    (hΛ : IsCover A B Λ) : Λ ⊆ (Finset.univ \ A).powerset ×ˢ (Finset.univ \ A).powerset :=
  hΛ.1

/-- **Definition 21 (`main.tex:813`, Cover Complexity `ρ(A, B)`)**: minimum size in `ℕ∞` of a
valid cover `Λ` for `(A, B)`, or `⊤` if no cover exists. -/
noncomputable def coverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  restrictedCoverComp A B (fun _ ↦ True)

/-- Unfolding equality for `coverComp`. -/
theorem coverComp_eq_restrictedCoverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    coverComp A B = restrictedCoverComp A B (fun _ ↦ True) := by rfl

/-- Any valid cover gives an upper bound on `coverComp`. -/
theorem coverComp_le {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {Λ : Finset (Finset Γ × Finset Γ)}
    (hΛ : IsCover A B Λ) : coverComp A B ≤ Λ.card :=
  restrictedCoverComp_le hΛ

/-- Lower bound characterization of `coverComp`. -/
theorem le_coverComp_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ coverComp A B ↔
      ∀ Λ : Finset (Finset Γ × Finset Γ), IsCover A B Λ → m ≤ Λ.card :=
  le_restrictedCoverComp_iff

/-- Finiteness characterization of `coverComp`. -/
theorem coverComp_ne_top_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} :
    coverComp A B ≠ ⊤ ↔ ∃ Λ, IsCover A B Λ :=
  restrictedCoverComp_ne_top_iff

/-- Every finite `coverComp` is attained by a valid cover `Λ`. -/
theorem exists_isCover_card_eq_coverComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : coverComp A B ≠ ⊤) :
    ∃ Λ : Finset (Finset Γ × Finset Γ), IsCover A B Λ ∧ (Λ.card : ℕ∞) = coverComp A B :=
  exists_isRestrictedCover_card_eq h

/-- **Cover Graph `Φ_{A, B}` (`main.tex:832`)**: left vertex set `V_pairs = P(U) × P(U)`. -/
def coverGraphPairs {Γ : Type*} (U : Finset Γ) :
    Finset (Finset Γ × Finset Γ) :=
  U.powerset ×ˢ U.powerset

/-- **Cover Graph `Φ_{A, B}` (`main.tex:832`)**: right vertex set `V_filters` of semi-filters
over `U = Aᶜ` that are above some `a ∈ A`. -/
noncomputable def coverGraphFilters {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : Finset (Finset (Finset Γ)) := by
  classical
  let U := Finset.univ \ A
  exact U.powerset.powerset.filter fun F ↦ IsSemiFilter U F ∧ ∃ a ∈ A, IsAbove B U a F

/-- **Cover Graph `Φ_{A, B}` (`main.tex:832`)**: edge relation between a pair `p` and a
semi-filter `F`: adjacent iff `F` does not preserve `p`. -/
def coverGraphAdj {Γ : Type*} [DecidableEq Γ]
    (p : Finset Γ × Finset Γ) (F : Finset (Finset Γ)) : Prop :=
  ¬ PreservesPair F p

/-- `Λ` is a valid cover of `(A, B)` iff `Λ ⊆ V_pairs` dominates every vertex of `V_filters`
in the cover graph `Φ_{A, B}` (`main.tex:837`). -/
theorem isCover_iff_dominating_coverGraph {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) (Λ : Finset (Finset Γ × Finset Γ)) :
    IsCover A B Λ ↔
      Λ ⊆ coverGraphPairs (Finset.univ \ A) ∧
      ∀ F ∈ coverGraphFilters A B, ∃ p ∈ Λ, coverGraphAdj p F := by
  classical
  rw [isCover_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hcov F hF
    rcases (Finset.mem_filter.mp hF).2 with ⟨hSF, a, ha, habove⟩
    by_contra hno
    push Not at hno
    exact hcov F hSF (fun p hp ↦ not_not.mp (hno p hp)) a ha habove
  · intro hdom F hSF hpres a ha habove
    have hFsub : F ⊆ (Finset.univ \ A).powerset := fun X hX ↦
      Finset.mem_powerset.mpr (hSF.1 X hX)
    have hFmem : F ∈ coverGraphFilters A B :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub, hSF, a, ha, habove⟩
    obtain ⟨p, hpΛ, hadj⟩ := hdom F hFmem
    exact hadj (hpres p hpΛ)

/-! ### Exact Bridge Between `restrictedCoverComp` and `Cslib.Circuits.Fusion` -/

/-- Convert a subset `s : Set ↥((A : Set Γ)ᶜ)` to the corresponding `Finset Γ` inside
`Finset.univ \ A`. -/
noncomputable def cslibSetToFinset {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (s : Set ↥((A : Set Γ)ᶜ)) : Finset Γ := by
  classical
  exact (Finset.univ \ A).filter fun x ↦ ∃ hx : x ∈ (A : Set Γ)ᶜ, ⟨x, hx⟩ ∈ s

/-- `cslibSetToFinset A s` is always a subset of `Finset.univ \ A`. -/
theorem cslibSetToFinset_subset {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (s : Set ↥((A : Set Γ)ᶜ)) :
    cslibSetToFinset A s ⊆ Finset.univ \ A := by
  classical
  exact Finset.filter_subset _ _

/-- Membership characterization of `cslibSetToFinset`. -/
theorem mem_cslibSetToFinset {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (s : Set ↥((A : Set Γ)ᶜ)) (x : Γ) :
    x ∈ cslibSetToFinset A s ↔ ∃ hx : x ∈ (A : Set Γ)ᶜ, ⟨x, hx⟩ ∈ s := by
  classical
  simp only [cslibSetToFinset, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Set.mem_compl_iff, Finset.mem_coe]
  exact ⟨fun h ↦ h.2, fun ⟨hx, hxs⟩ ↦ ⟨hx, hx, hxs⟩⟩

private theorem cslibSetToFinset_inter {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (s t : Set ↥((A : Set Γ)ᶜ)) :
    cslibSetToFinset A (s ∩ t) = cslibSetToFinset A s ∩ cslibSetToFinset A t := by
  ext x
  simp only [mem_cslibSetToFinset, Set.mem_inter_iff, Finset.mem_inter]
  exact ⟨fun ⟨hx, hs, ht⟩ ↦ ⟨⟨hx, hs⟩, ⟨hx, ht⟩⟩, fun ⟨⟨hx, hs⟩, ⟨_, ht⟩⟩ ↦ ⟨hx, hs, ht⟩⟩

/-- Convert a finset `X ⊆ Finset.univ \ A` to `Set ↥((A : Set Γ)ᶜ)`. -/
def finsetToCslibSet {Γ : Type*} (A : Finset Γ) (X : Finset Γ) : Set ↥((A : Set Γ)ᶜ) :=
  {u | u.1 ∈ X}

/-- Membership characterization of `finsetToCslibSet`. -/
theorem mem_finsetToCslibSet {Γ : Type*} (A : Finset Γ) (X : Finset Γ) (u : ↥((A : Set Γ)ᶜ)) :
    u ∈ finsetToCslibSet A X ↔ u.1 ∈ X := by rfl

private theorem cslibSetToFinset_finsetToCslibSet {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A X : Finset Γ} (hX : X ⊆ Finset.univ \ A) :
    cslibSetToFinset A (finsetToCslibSet A X) = X := by
  ext x
  rw [mem_cslibSetToFinset]
  constructor
  · rintro ⟨_, hx⟩; exact hx
  · intro hx
    have hxU : x ∈ Finset.univ \ A := hX hx
    exact ⟨by simpa using (Finset.mem_sdiff.mp hxU).2, hx⟩

private theorem finsetToCslibSet_inter {Γ : Type*} [DecidableEq Γ]
    (A X Y : Finset Γ) :
    finsetToCslibSet A (X ∩ Y) = finsetToCslibSet A X ∩ finsetToCslibSet A Y := by
  ext ⟨x, hx⟩; simp [finsetToCslibSet]

/-- Convert a `Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ)` to a `Finset (Finset Γ)`
semi-filter over `U = Finset.univ \ A`. -/
noncomputable def cslibToFinsetSemifilter {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (F : Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ)) :
    Finset (Finset Γ) := by
  classical
  exact (Finset.univ \ A).powerset.filter fun X ↦ F (finsetToCslibSet A X)

/-- Membership characterization of `cslibToFinsetSemifilter`. -/
theorem mem_cslibToFinsetSemifilter {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (F : Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ)) (X : Finset Γ) :
    X ∈ cslibToFinsetSemifilter A F ↔ X ⊆ Finset.univ \ A ∧ F (finsetToCslibSet A X) := by
  classical
  simp [cslibToFinsetSemifilter]

/-- Convert a `Finset (Finset Γ)` semi-filter over `U = Finset.univ \ A` to a
`Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ)`. -/
noncomputable def finsetToCslibSemifilter {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (F : Finset (Finset Γ)) (hF : IsSemiFilter (Finset.univ \ A) F) :
    Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ) where
  toFun s := cslibSetToFinset A s ∈ F
  monotone' s t hst hs := by
    refine hF.2.2.1 hs ?_ (cslibSetToFinset_subset A t)
    intro x hx
    rcases (mem_cslibSetToFinset A s x).mp hx with ⟨hxA, hxs⟩
    exact (mem_cslibSetToFinset A t x).mpr ⟨hxA, hst hxs⟩
  map_top' := by
    have huniv : cslibSetToFinset A ⊤ = Finset.univ \ A := by
      ext x; simp [mem_cslibSetToFinset]
    rw [huniv]
    exact propext (iff_of_true (mem_self_of_isSemiFilter hF) trivial)
  map_bot' := by
    have hemp : cslibSetToFinset A ⊥ = ∅ := by
      ext x; simp [mem_cslibSetToFinset]
    rw [hemp]
    exact propext (iff_of_false hF.2.2.2 id)

/-- `cslibToFinsetSemifilter A F` is always a `Finset`-level semi-filter over `Finset.univ \ A`. -/
theorem isSemiFilter_cslibToFinset {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (F : Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ)) :
    IsSemiFilter (Finset.univ \ A) (cslibToFinsetSemifilter A F) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hX).1
  · refine ⟨Finset.univ \ A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    have huniv : finsetToCslibSet A (Finset.univ \ A) = Set.univ := by
      ext ⟨x, hx⟩; simp [finsetToCslibSet, show x ∉ A from hx]
    rw [huniv]; exact F.apply_univ
  · intro X Y hX hXY hYU
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYU, ?_⟩
    exact F.monotone (fun u hu ↦ hXY hu) (Finset.mem_filter.mp hX).2
  · intro hemp
    have hbot : finsetToCslibSet A ∅ = ∅ := by ext ⟨x, _⟩; simp [finsetToCslibSet]
    have hFbot := (Finset.mem_filter.mp hemp).2
    rw [hbot] at hFbot
    exact F.not_apply_empty hFbot

/-- Round-trip identity `cslibToFinsetSemifilter A (finsetToCslibSemifilter A F hF) = F`. -/
theorem cslibToFinset_finsetToCslib {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {F : Finset (Finset Γ)} (hF : IsSemiFilter (Finset.univ \ A) F) :
    cslibToFinsetSemifilter A (finsetToCslibSemifilter A F hF) = F := by
  classical
  ext X
  simp only [cslibToFinsetSemifilter, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hXU, hmem⟩
    have : cslibSetToFinset A (finsetToCslibSet A X) ∈ F := hmem
    rwa [cslibSetToFinset_finsetToCslibSet hXU] at this
  · intro hXF
    have hXU := hF.1 X hXF
    refine ⟨hXU, ?_⟩
    change cslibSetToFinset A (finsetToCslibSet A X) ∈ F
    rwa [cslibSetToFinset_finsetToCslibSet hXU]

/-- **Exact bridge to `Cslib.Circuits.Fusion.pairCoverComplexity`**: for any finite ground
set `Γ`, target `A ⊆ Γ`, generator family `B` enumerated by `input : Fin m → Set Γ`, and
compatible admissibility predicates `P` and `admissible`, `restrictedCoverComp A B P` equals
`Cslib.Circuits.Fusion.pairCoverComplexity (A : Set Γ) input admissible`. -/
theorem restrictedCoverComp_eq_cslib_pairCoverComplexity {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {m : ℕ} (A : Finset Γ) (B : Finset (Finset Γ)) (input : Fin m → Set Γ)
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i)
    (P : Finset (Finset Γ) → Prop)
    (admissible : Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ) → Prop)
    (hcompat : ∀ F : Cslib.Circuits.Fusion.Semifilter ↥((A : Set Γ)ᶜ),
      admissible F ↔ P (cslibToFinsetSemifilter A F)) :
    restrictedCoverComp A B P =
      Cslib.Circuits.Fusion.pairCoverComplexity (A : Set Γ) input admissible := by
  classical
  apply le_antisymm
  · rw [Cslib.Circuits.Fusion.le_pairCoverComplexity_iff]
    intro c
    let Λ : Finset (Finset Γ × Finset Γ) :=
      (c.pairs.map fun p ↦ (cslibSetToFinset A p.1, cslibSetToFinset A p.2)).toFinset
    have hΛ : IsRestrictedCover A B P Λ := by
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨p, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (cslibSetToFinset_subset A p.1),
          Finset.mem_powerset.mpr (cslibSetToFinset_subset A p.2)⟩
      · intro F hF hPF hpres a ha habove
        let Fc := finsetToCslibSemifilter A F hF
        have hadm : admissible Fc := by
          rw [hcompat Fc, cslibToFinset_finsetToCslib hF]; exact hPF
        let w : Cslib.Circuits.Fusion.SemifilterWitness (A : Set Γ) input admissible :=
          { point := ⟨a, ha⟩
            filter := Fc
            admissible_filter := hadm
            above := fun i hi ↦ by
              obtain ⟨G, hGB, hGeq⟩ := hin i
              have haG : a ∈ G := by
                have : a ∈ (G : Set Γ) := hGeq ▸ hi
                exact Finset.mem_coe.mp this
              have hGU : G ∩ (Finset.univ \ A) ∈ F := habove G hGB haG
              have heq : cslibSetToFinset A (Subtype.val ⁻¹' input i) = G ∩ (Finset.univ \ A) := by
                ext x
                simp only [mem_cslibSetToFinset, Set.mem_preimage, Set.mem_compl_iff,
                  Finset.mem_coe, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  ← hGeq]
                exact ⟨fun ⟨hxA, hxi⟩ ↦ ⟨hxi, hxA⟩, fun ⟨hxi, hxA⟩ ↦ ⟨hxA, hxi⟩⟩
              change cslibSetToFinset A (Subtype.val ⁻¹' input i) ∈ F
              rwa [heq] }
        refine c.isCover w fun p hp h1 h2 ↦ ?_
        have hpmem : (cslibSetToFinset A p.1, cslibSetToFinset A p.2) ∈ Λ :=
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hint := hpres _ hpmem h1 h2
        change cslibSetToFinset A (p.1 ∩ p.2) ∈ F
        rwa [cslibSetToFinset_inter]
    calc restrictedCoverComp A B P ≤ (Λ.card : ℕ∞) := restrictedCoverComp_le hΛ
      _ ≤ ((c.pairs.map fun p ↦ (cslibSetToFinset A p.1, cslibSetToFinset A p.2)).length : ℕ∞) :=
          by exact_mod_cast List.toFinset_card_le _
      _ = (c.pairs.length : ℕ∞) := by simp
  · rw [le_restrictedCoverComp_iff]
    intro Λ hΛ
    let pairs : List (Set ↥((A : Set Γ)ᶜ) × Set ↥((A : Set Γ)ᶜ)) :=
      Λ.toList.map fun p ↦ (finsetToCslibSet A p.1, finsetToCslibSet A p.2)
    let c : Cslib.Circuits.Fusion.PairCover (A : Set Γ) input admissible :=
      { pairs := pairs
        isCover := fun w hpres ↦ by
          let F := cslibToFinsetSemifilter A w.filter
          have hF : IsSemiFilter (Finset.univ \ A) F := isSemiFilter_cslibToFinset A w.filter
          have hPF : P F := (hcompat w.filter).mp w.admissible_filter
          have hprF : Preserves F Λ := by
            intro p hp h1 h2
            have hpmem : (finsetToCslibSet A p.1, finsetToCslibSet A p.2) ∈ pairs :=
              List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
            have hw1 : w.filter (finsetToCslibSet A p.1) := (Finset.mem_filter.mp h1).2
            have hw2 : w.filter (finsetToCslibSet A p.2) := (Finset.mem_filter.mp h2).2
            have hwi := hpres _ hpmem hw1 hw2
            rw [← finsetToCslibSet_inter] at hwi
            have hp1sub : p.1 ⊆ Finset.univ \ A :=
              Finset.mem_powerset.mp (Finset.mem_product.mp (hΛ.1 hp)).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              (Finset.Subset.trans Finset.inter_subset_left hp1sub), hwi⟩
          have habove : IsAbove B (Finset.univ \ A) w.point.1 F := by
            intro G hGB haG
            obtain ⟨i, hi⟩ := hB G hGB
            have hwi : w.point.1 ∈ input i := hi ▸ Finset.mem_coe.mpr haG
            have hFi := w.above i hwi
            have heq : finsetToCslibSet A (G ∩ (Finset.univ \ A)) = Subtype.val ⁻¹' input i := by
              ext ⟨x, hx⟩
              simp [finsetToCslibSet, hi, show x ∉ A from hx]
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            rwa [heq]
          exact hΛ.2 F hF hPF hprF w.point.1 w.point.2 habove }
    calc Cslib.Circuits.Fusion.pairCoverComplexity (A : Set Γ) input admissible
        ≤ (c.pairs.length : ℕ∞) := Cslib.Circuits.Fusion.pairCoverComplexity_le c
      _ = (Λ.card : ℕ∞) := by simp [c, pairs]

/-- Exact bridge for unrestricted cover complexity `coverComp A B`. -/
theorem coverComp_eq_cslib_pairCoverComplexity {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (A : Finset Γ) (B : Finset (Finset Γ)) (input : Fin m → Set Γ)
    (hB : ∀ G ∈ B, ∃ i : Fin m, input i = (G : Set Γ))
    (hin : ∀ i : Fin m, ∃ G ∈ B, (G : Set Γ) = input i) :
    coverComp A B = Cslib.Circuits.Fusion.pairCoverComplexity (A : Set Γ) input :=
  restrictedCoverComp_eq_cslib_pairCoverComplexity A B input hB hin (fun _ ↦ True) (fun _ ↦ True)
    (fun _ ↦ Iff.rfl)

/-- General bijective cover transference for restricted covers (yields both Lemma 39 and
Lemma 48): if `φ : Γ₁ ≃ Γ₂`, every generator in `B₂` pulls back to a union of generators
in `B₁`, and pushing forward a `P₁`-semi-filter yields a `P₂`-semi-filter, then
`restrictedCoverComp A₁ B₁ P₁ ≤ restrictedCoverComp (A₁.image φ) B₂ P₂`. -/
theorem restrictedCoverComp_le_of_bijective_union_pullback
    {Γ₁ Γ₂ : Type*} [Fintype Γ₁] [DecidableEq Γ₁] [Fintype Γ₂] [DecidableEq Γ₂]
    (φ : Γ₁ ≃ Γ₂) (A₁ : Finset Γ₁)
    (B₁ : Finset (Finset Γ₁)) (B₂ : Finset (Finset Γ₂))
    (P₁ : Finset (Finset Γ₁) → Prop) (P₂ : Finset (Finset Γ₂) → Prop)
    (hpush : ∀ F : Finset (Finset Γ₁), IsSemiFilter (Finset.univ \ A₁) F → P₁ F →
      P₂ (F.image (Finset.image φ)))
    (hpull : ∀ L ∈ B₂, ∃ S : Finset (Finset Γ₁),
      S ⊆ B₁ ∧ (Finset.univ.filter fun x ↦ φ x ∈ L) = S.biUnion id) :
    restrictedCoverComp A₁ B₁ P₁ ≤ restrictedCoverComp (A₁.image φ) B₂ P₂ := by
  rw [le_restrictedCoverComp_iff]
  intro Λ₂ hΛ₂
  let U₁ := Finset.univ \ A₁
  let A₂ := A₁.image φ
  let U₂ := Finset.univ \ A₂
  let pre : Finset Γ₂ → Finset Γ₁ := fun Y ↦ Finset.univ.filter fun x ↦ φ x ∈ Y
  have hU_pre : ∀ Y : Finset Γ₂, Y ⊆ U₂ → pre Y ⊆ U₁ := by
    intro Y hY x hx
    have hφx : φ x ∈ U₂ := hY (Finset.mem_filter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxA₁ ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hφx).2 (Finset.mem_image_of_mem φ hxA₁)
  have himg_pre : ∀ Y : Finset Γ₂, (pre Y).image φ = Y := by
    intro Y
    ext z
    simp only [Finset.mem_image, pre, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx,
      fun hz ↦ ⟨φ.symm z, by simpa using hz, φ.apply_symm_apply z⟩⟩
  have hpre_img : ∀ X : Finset Γ₁, pre (X.image φ) = X := by
    intro X
    ext x
    simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ φ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  let Λ₁ := Λ₂.image fun p ↦ (pre p.1, pre p.2)
  have hcov₁ : IsRestrictedCover A₁ B₁ P₁ Λ₁ := by
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_product.mp (hΛ₂.1 hp) with ⟨hp1, hp2⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (hU_pre p.1 (Finset.mem_powerset.mp hp1)),
         Finset.mem_powerset.mpr (hU_pre p.2 (Finset.mem_powerset.mp hp2))⟩
    · intro F hF hPF hpres₁ a ha habove₁
      let F₂ : Finset (Finset Γ₂) := F.image (Finset.image φ)
      have hSF₂ : IsSemiFilter U₂ F₂ := by
        refine ⟨?_, hF.2.1.image _, ?_, ?_⟩
        · intro Y hY
          rcases Finset.mem_image.mp hY with ⟨X, hXF, rfl⟩
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨x, hxX, rfl⟩
          have hxU₁ := hF.1 X hXF hxX
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
          rcases Finset.mem_image.mp hmem with ⟨x', hx'A₁, heq⟩
          exact (Finset.mem_sdiff.mp hxU₁).2 (φ.injective heq ▸ hx'A₁)
        · intro Y₁ Y₂ hY₁ hY₁₂ hY₂U₂
          rcases Finset.mem_image.mp hY₁ with ⟨X₁, hX₁F, rfl⟩
          have hsub : X₁ ⊆ pre Y₂ := fun x hx ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hY₁₂ (Finset.mem_image_of_mem φ hx)⟩
          have hX₂F : pre Y₂ ∈ F := hF.2.2.1 hX₁F hsub (hU_pre Y₂ hY₂U₂)
          exact Finset.mem_image.mpr ⟨pre Y₂, hX₂F, himg_pre Y₂⟩
        · intro hemp
          rcases Finset.mem_image.mp hemp with ⟨X, hXF, hXemp⟩
          have : X = ∅ := Finset.image_eq_empty.mp hXemp
          subst this
          exact hF.2.2.2 hXF
      have hpres₂ : Preserves F₂ Λ₂ := by
        intro p hp h1 h2
        rcases Finset.mem_image.mp h1 with ⟨X₁, hX₁F, hX₁eq⟩
        rcases Finset.mem_image.mp h2 with ⟨X₂, hX₂F, hX₂eq⟩
        have hpre1 : pre p.1 = X₁ := by rw [← hX₁eq, hpre_img]
        have hpre2 : pre p.2 = X₂ := by rw [← hX₂eq, hpre_img]
        have hint : pre p.1 ∩ pre p.2 ∈ F :=
          hpres₁ (pre p.1, pre p.2) (Finset.mem_image_of_mem _ hp)
            (hpre1.symm ▸ hX₁F) (hpre2.symm ▸ hX₂F)
        refine Finset.mem_image.mpr ⟨pre p.1 ∩ pre p.2, hint, ?_⟩
        rw [Finset.image_inter _ _ φ.injective, himg_pre, himg_pre]
      have habove₂ : IsAbove B₂ U₂ (φ a) F₂ := by
        intro L hLB₂ hφaL
        obtain ⟨S, hSB₁, hpreL⟩ := hpull L hLB₂
        have ha_pre : a ∈ pre L := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hφaL⟩
        dsimp only [pre] at ha_pre
        rw [hpreL] at ha_pre
        rcases Finset.mem_biUnion.mp ha_pre with ⟨G, hGS, haG⟩
        have hGU₁ : G ∩ U₁ ∈ F := habove₁ G (hSB₁ hGS) haG
        have hsub : G ∩ U₁ ⊆ pre (L ∩ U₂) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxG, hxU₁⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · have hxpre : x ∈ pre L := by
              dsimp only [pre]; rw [hpreL]; exact Finset.mem_biUnion.mpr ⟨G, hGS, hxG⟩
            exact (Finset.mem_filter.mp hxpre).2
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
            rcases Finset.mem_image.mp hmem with ⟨x', hx'A₁, heq⟩
            exact (Finset.mem_sdiff.mp hxU₁).2 (φ.injective heq ▸ hx'A₁)
        have hmemF : pre (L ∩ U₂) ∈ F := hF.2.2.1 hGU₁ hsub (hU_pre _ Finset.inter_subset_right)
        exact Finset.mem_image.mpr ⟨pre (L ∩ U₂), hmemF, himg_pre (L ∩ U₂)⟩
      exact hΛ₂.2 F₂ hSF₂ (hpush F hF hPF) hpres₂ (φ a) (Finset.mem_image_of_mem φ ha) habove₂
  calc restrictedCoverComp A₁ B₁ P₁ ≤ (Λ₁.card : ℕ∞) := restrictedCoverComp_le hcov₁
    _ ≤ (Λ₂.card : ℕ∞) := by exact_mod_cast Finset.card_image_le

/-! ## 2. Section 3.2: Claim 23, Theorem 22 (`t:fusion_lower`), and Rectangle Example -/

/-- **Claim 23 (`c:majorize`, `main.tex:884`)**: if `F` is a semi-filter over `U = Aᶜ` above
`a ∈ A` that preserves every relativized intersection pair `(s.lhs ∩ U, s.rhs ∩ U)` of a
valid sequence `P`, then `a ∈ X → X ∩ U ∈ F` for every `X ∈ endPool B P`. -/
theorem majorize_of_preserves {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {F : Finset (Finset Γ)}
    {Λ : Finset (Finset Γ × Finset Γ)} {a : Γ}
    (hF : IsSemiFilter (Finset.univ \ A) F) (hpres : Preserves F Λ)
    (habove : IsAbove B (Finset.univ \ A) a F)
    {P : List (GenStep Γ)} (hv : ValidSteps B P)
    (hPΛ : ∀ s ∈ P, s.op = .inter →
      (s.lhs ∩ (Finset.univ \ A), s.rhs ∩ (Finset.univ \ A)) ∈ Λ) :
    ∀ X ∈ endPool B P, a ∈ X → X ∩ (Finset.univ \ A) ∈ F := by
  let U := Finset.univ \ A
  have hind : ∀ (avail : Finset (Finset Γ)) (Q : List (GenStep Γ)),
      ValidSteps avail Q →
      (∀ X ∈ avail, a ∈ X → X ∩ U ∈ F) →
      (∀ s ∈ Q, s.op = .inter → (s.lhs ∩ U, s.rhs ∩ U) ∈ Λ) →
      ∀ X ∈ endPool avail Q, a ∈ X → X ∩ U ∈ F := by
    intro avail Q hvQ hinit hQΛ
    induction Q generalizing avail with
    | nil => simpa using hinit
    | cons s rest ih =>
      rw [validSteps_cons] at hvQ
      rcases hvQ with ⟨hl, hr, hrest⟩
      rw [endPool_cons]
      refine ih (insert s.eval avail) hrest ?_
        (fun s' hs' hop' ↦ hQΛ s' (List.mem_cons_of_mem s hs') hop')
      intro X hX haX
      rcases Finset.mem_insert.mp hX with rfl | hXa
      · rcases s with ⟨op, sl, sr⟩
        cases op with
        | union =>
          rw [GenStep.eval_union] at haX ⊢
          rcases Finset.mem_union.mp haX with hal | har
          · exact hF.2.2.1 (hinit sl hl hal)
              (Finset.inter_subset_inter_right Finset.subset_union_left) Finset.inter_subset_right
          · exact hF.2.2.1 (hinit sr hr har)
              (Finset.inter_subset_inter_right Finset.subset_union_right) Finset.inter_subset_right
        | inter =>
          rw [GenStep.eval_inter] at haX ⊢
          rcases Finset.mem_inter.mp haX with ⟨hal, har⟩
          have hp_mem : (sl ∩ U, sr ∩ U) ∈ Λ := hQΛ ⟨.inter, sl, sr⟩ List.mem_cons_self rfl
          have hint := hpres _ hp_mem (hinit sl hl hal) (hinit sr hr har)
          have heq : (sl ∩ U) ∩ (sr ∩ U) = (sl ∩ sr) ∩ U := by ext x; simp
          rwa [heq] at hint
      · exact hinit X hXa haX
  exact hind B P hv habove hPΛ

/-- **Theorem 22 (`t:fusion_lower`, Fusion Lower Bound)**: for every set `A ⊆ Γ` and
generator family `B`, `ρ(A, B) ≤ D_∩(A | B)`. -/
theorem coverComp_le_interComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    coverComp A B ≤ interComp A B := by
  rw [le_interComp_iff]
  intro P hP
  let U := Finset.univ \ A
  let interSteps := P.filter fun s ↦ s.op == .inter
  let Λ : Finset (Finset Γ × Finset Γ) :=
    (interSteps.map fun s ↦ (s.lhs ∩ U, s.rhs ∩ U)).toFinset
  have hcov : IsCover A B Λ := by
    rw [isCover_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨s, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro F hF hpres a ha habove
      have hPΛ : ∀ s ∈ P, s.op = .inter → (s.lhs ∩ U, s.rhs ∩ U) ∈ Λ := fun s hs hop ↦
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simp [hop]⟩, rfl⟩)
      have hAU : A ∩ U ∈ F :=
        majorize_of_preserves hF hpres habove hP.validSteps hPΛ A
          (mem_endPool_of_generatesFrom hP) ha
      have hemp : A ∩ U = ∅ := by ext x; simp [U]
      rw [hemp] at hAU
      exact hF.2.2.2 hAU
  calc coverComp A B ≤ (Λ.card : ℕ∞) := coverComp_le hcov
    _ ≤ ((interSteps.map fun s ↦ (s.lhs ∩ U, s.rhs ∩ U)).length : ℕ∞) :=
        by exact_mod_cast List.toFinset_card_le _
    _ = (interCount P : ℕ∞) := by
        simp only [interSteps, List.length_map]
        have hlen : ∀ Q : List (GenStep Γ),
            (Q.filter fun s ↦ s.op == .inter).length = interCount Q := by
          intro Q
          induction Q with
          | nil => simp
          | cons s rest ih => cases hop : s.op <;> simp [hop, ih, Nat.add_comm]
        rw [hlen P]

/-- **Section 3.2 example (`main.tex:856`)**: in the cover graph `Φ_{G, R_N}` for combinatorial
rectangles, the filter vertex set `V_filters` is empty, and hence `ρ(G, R_N) = 0`. -/
theorem coverGraphFilters_combRectGens_empty (N : ℕ) (G : Finset (Fin N × Fin N)) :
    coverGraphFilters G (combRectGens N) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F hF
  rcases (Finset.mem_filter.mp hF).2 with ⟨hSF, a, ha, habove⟩
  have hrect : ({a.1} : Finset (Fin N)) ×ˢ ({a.2} : Finset (Fin N)) ∈ combRectGens N :=
    prod_mem_combRectGens {a.1} {a.2}
  have ha_mem : a ∈ ({a.1} : Finset (Fin N)) ×ˢ ({a.2} : Finset (Fin N)) := by simp
  have hmem := habove _ hrect ha_mem
  have hemp : (({a.1} : Finset (Fin N)) ×ˢ ({a.2} : Finset (Fin N))) ∩ (Finset.univ \ G) = ∅ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨rfl, rfl⟩ hnot
    exact hnot ha
  rw [hemp] at hmem
  exact hSF.2.2.2 hmem

/-- **Section 3.2 example (`main.tex:856`)**: `ρ(G, R_N) = 0` for every bipartite graph `G`. -/
theorem coverComp_combRectGens_eq_zero (N : ℕ) (G : Finset (Fin N × Fin N)) :
    coverComp G (combRectGens N) = 0 := by
  have hcov : IsCover G (combRectGens N) ∅ := by
    rw [isCover_iff_dominating_coverGraph, coverGraphFilters_combRectGens_empty]
    exact ⟨Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  exact nonpos_iff_eq_zero.mp (by simpa using coverComp_le hcov)

end Papers.arxiv_2503_14117
