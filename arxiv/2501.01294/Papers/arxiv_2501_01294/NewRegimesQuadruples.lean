module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2501_01294.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadruple Intersections in the Degree-Eleven Mountain Regime

Formalization of Section 6, Part 1 of Reiher and Schülke (*Minimum degree in
simplicial complexes*, `arXiv:2501.01294v1`): the multi-weight mountain extremal problem for
`d_⋆(x) ≥ 11`, lexicographic minimality, maximal-edge degree-eleven vertices, and quadruple
intersections.

## Main declarations

- `Papers.arxiv_2501_01294.beyondObjective`, `Papers.arxiv_2501_01294.beyondStarDeg`,
  `Papers.arxiv_2501_01294.beyondVertexWeight`,
  `Papers.arxiv_2501_01294.sum_beyondVertexWeight_eq_beyondObjective`: objective `Ω`, combined
  degree `d_⋆(x)`, vertex weight `k(x)`, and `∑_{x ∈ V} k(x) = Ω`.
- `Papers.arxiv_2501_01294.IsBeyondValid`, `Papers.arxiv_2501_01294.IsBeyondMinimal`: validity
  and lexicographic minimality on `(#(𝔅 0).edges, ∑ τ, #(𝔅 τ).edges, ∑ x ∈ V, (f x + g x + h x))`.
- `Papers.arxiv_2501_01294.three_le_filter_beyondStarDeg_eq_eleven`,
  `Papers.arxiv_2501_01294.card_le_four_of_mem_first`, `Papers.arxiv_2501_01294.IsQuadruple`,
  `Papers.arxiv_2501_01294.card_inter_le_one_of_isQuadruple`: maximal-edge `d_⋆ = 11` count,
  `#F ≤ 4` in `𝔅 0`, `4`-edges, and `#(Q₁ ∩ Q₂) ≤ 1` for distinct quadruples.

## Source correspondence

- `main.tex`, Section 6 (`\label{sec:newreg}`, lines 2329–2492):
  Theorem 6.1 setup, property `(\star)` (`\eqref{eq:fmax}`), and
  Claim 6.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01294

open Finset

/-- Total objective `Ω = (∑ τ, |𝔅_τ|) + ∑_{x ∈ V} (1 + f(x)/2 + 51 g(x)/20 + 19 h(x)/5)`. -/
noncomputable def beyondObjective {α : Type*} {t : ℕ} (V : Finset α) (𝔅 : Fin t → Mountain α)
    (f g h : α → ℕ) : ℝ :=
  (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) +
    ∑ x ∈ V, (1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5)

/-- Definitional unfolding of `beyondObjective`. -/
theorem beyondObjective_def {α : Type*} {t : ℕ} (V : Finset α) (𝔅 : Fin t → Mountain α)
    (f g h : α → ℕ) : beyondObjective V 𝔅 f g h = (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) +
      ∑ x ∈ V, (1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5) := by rfl

/-- A quadruple in a mountain `𝔅₁` is an edge `Q ∈ 𝔅₁.edges` of cardinality `4`. -/
def IsQuadruple {α : Type*} (𝔅₁ : Mountain α) (Q : Finset α) : Prop := Q ∈ 𝔅₁.edges ∧ #Q = 4

/-- Definitional unfolding of `IsQuadruple`. -/
theorem isQuadruple_def {α : Type*} (𝔅₁ : Mountain α) (Q : Finset α) :
    IsQuadruple 𝔅₁ Q ↔ Q ∈ 𝔅₁.edges ∧ #Q = 4 := by rfl

/-- Characterization of `IsQuadruple` via `SetLike` membership and cardinality `4`. -/
@[simp]
theorem isQuadruple_iff {α : Type*} {𝔅₁ : Mountain α} {Q : Finset α} :
    IsQuadruple 𝔅₁ Q ↔ Q ∈ 𝔅₁ ∧ #Q = 4 := by rfl

section BeyondWeightsSection

variable {α : Type*} [DecidableEq α] {t : ℕ}

/-- Combined vertex degree `d_⋆(x) = f(x) + 7 * g(x) + 10 * h(x) + ∑ τ, (𝔅 τ).degree x`. -/
def beyondStarDeg (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) (x : α) : ℕ :=
  f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x

/-- Definitional unfolding of `beyondStarDeg`. -/
theorem beyondStarDeg_def (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) (x : α) :
    beyondStarDeg 𝔅 f g h x = f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x := by rfl

/-- Vertex weight `k(x) = 1 + f(x)/2 + 51 g(x)/20 + 19 h(x)/5 + ∑ τ, (𝔅 τ).weight x`. -/
noncomputable def beyondVertexWeight (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) (x : α) : ℝ :=
  1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5 + ∑ τ : Fin t, (𝔅 τ).weight x

/-- Definitional unfolding of `beyondVertexWeight`. -/
theorem beyondVertexWeight_def (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) (x : α) :
    beyondVertexWeight 𝔅 f g h x = 1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5 +
      ∑ τ : Fin t, (𝔅 τ).weight x := by rfl

/-- Double-counting identity `∑_{x ∈ V} k(x) = Ω` when all mountain edges lie inside `V`. -/
theorem sum_beyondVertexWeight_eq_beyondObjective {V : Finset α} {𝔅 : Fin t → Mountain α}
    {f g h : α → ℕ} (hV : ∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) :
    ∑ x ∈ V, beyondVertexWeight 𝔅 f g h x = beyondObjective V 𝔅 f g h := by
  simp only [beyondVertexWeight_def, beyondObjective_def, Finset.sum_add_distrib]
  have hw : ∑ x ∈ V, ∑ τ : Fin t, (𝔅 τ).weight x = ∑ τ : Fin t, (#(𝔅 τ).edges : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ ↦ (𝔅 τ).sum_weight_eq_card_edges (hV τ)
  linarith

end BeyondWeightsSection

section BeyondValiditySection

variable {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t]

/-- Validity of `(V, 𝔅, f, g, h)`: every mountain edge lies in `V`, every edge of `𝔅 τ` for
`τ ≠ 0` has cardinality at most `3`, and every vertex `x ∈ V` has combined degree at least `11`. -/
def IsBeyondValid (V : Finset α) (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) : Prop :=
  (∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) ∧ (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F ≤ 3) ∧
    (∀ x ∈ V, 11 ≤ f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x)

/-- Definitional unfolding of `IsBeyondValid`. -/
theorem isBeyondValid_def (V : Finset α) (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) :
    IsBeyondValid V 𝔅 f g h ↔ (∀ τ : Fin t, ∀ F ∈ (𝔅 τ).edges, F ⊆ V) ∧
      (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, #F ≤ 3) ∧
      (∀ x ∈ V, 11 ≤ f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x) := by rfl

/-- Characterization of `IsBeyondValid` via `SetLike` mountain membership. -/
@[simp]
theorem isBeyondValid_iff {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ} :
    IsBeyondValid V 𝔅 f g h ↔ (∀ τ : Fin t, ∀ F ∈ 𝔅 τ, F ⊆ V) ∧
      (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ 𝔅 τ, #F ≤ 3) ∧
      (∀ x ∈ V, 11 ≤ f x + 7 * g x + 10 * h x + ∑ τ : Fin t, (𝔅 τ).degree x) := by rfl

/-- Every edge of every mountain in a valid configuration is contained in `V`. -/
theorem IsBeyondValid.subset_of_mem {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ}
    (hvalid : IsBeyondValid V 𝔅 f g h) (τ : Fin t) {F : Finset α} (hF : F ∈ (𝔅 τ).edges) :
    F ⊆ V := hvalid.1 τ F hF

/-- Every edge in a secondary mountain `𝔅 τ` (`τ ≠ 0`) has cardinality at most `3`. -/
theorem IsBeyondValid.card_le_three {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ}
    (hvalid : IsBeyondValid V 𝔅 f g h) {τ : Fin t} (hτ : τ ≠ 0) {F : Finset α}
    (hF : F ∈ (𝔅 τ).edges) : #F ≤ 3 := hvalid.2.1 τ hτ F hF

/-- Every vertex `x ∈ V` in a valid configuration satisfies `11 ≤ beyondStarDeg 𝔅 f g h x`. -/
theorem IsBeyondValid.eleven_le_starDeg {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ}
    (hvalid : IsBeyondValid V 𝔅 f g h) {x : α} (hx : x ∈ V) :
    11 ≤ beyondStarDeg 𝔅 f g h x := hvalid.2.2 x hx

/-- Lexicographic induction hypothesis at `(V, 𝔅, f, g, h)`: every valid configuration on `α` with
strictly smaller triple `(#(𝔅' 0).edges, ∑ τ, #(𝔅' τ).edges, ∑ x ∈ V', (f' x + g' x + h' x))`
satisfies `(53 / 10) * #V' ≤ beyondObjective V' 𝔅' f' g' h'`. -/
def IsBeyondMinimal (V : Finset α) (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) : Prop :=
  ∀ {t' : ℕ} [NeZero t'] (V' : Finset α) (𝔅' : Fin t' → Mountain α) (f' g' h' : α → ℕ),
    IsBeyondValid V' 𝔅' f' g' h' →
    (#(𝔅' 0).edges < #(𝔅 0).edges ∨ (#(𝔅' 0).edges = #(𝔅 0).edges ∧
      ((∑ τ : Fin t', #(𝔅' τ).edges) < (∑ τ : Fin t, #(𝔅 τ).edges) ∨
        ((∑ τ : Fin t', #(𝔅' τ).edges) = (∑ τ : Fin t, #(𝔅 τ).edges) ∧
          (∑ x ∈ V', (f' x + g' x + h' x)) < (∑ x ∈ V, (f x + g x + h x)))))) →
    (53 : ℝ) / 10 * (#V' : ℝ) ≤ beyondObjective V' 𝔅' f' g' h'

/-- Definitional unfolding of `IsBeyondMinimal`. -/
theorem isBeyondMinimal_def (V : Finset α) (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) :
    IsBeyondMinimal V 𝔅 f g h ↔
      ∀ {t' : ℕ} [NeZero t'] (V' : Finset α) (𝔅' : Fin t' → Mountain α) (f' g' h' : α → ℕ),
        IsBeyondValid V' 𝔅' f' g' h' →
        (#(𝔅' 0).edges < #(𝔅 0).edges ∨ (#(𝔅' 0).edges = #(𝔅 0).edges ∧
          ((∑ τ : Fin t', #(𝔅' τ).edges) < (∑ τ : Fin t, #(𝔅 τ).edges) ∨
            ((∑ τ : Fin t', #(𝔅' τ).edges) = (∑ τ : Fin t, #(𝔅 τ).edges) ∧
              (∑ x ∈ V', (f' x + g' x + h' x)) < (∑ x ∈ V, (f x + g x + h x)))))) →
        (53 : ℝ) / 10 * (#V' : ℝ) ≤ beyondObjective V' 𝔅' f' g' h' := by rfl

end BeyondValiditySection

private lemma IsQuadruple.maximal {α : Type*} {𝔅₁ : Mountain α} {Q : Finset α}
    (hQ : IsQuadruple 𝔅₁ Q) (hcard4 : ∀ ⦃F : Finset α⦄, F ∈ 𝔅₁.edges → #F ≤ 4) :
    ∀ G ∈ 𝔅₁.edges, Q ⊆ G → G = Q := fun _ hG hQG ↦
  (Finset.eq_of_subset_of_card_le hQG ((hcard4 hG).trans_eq hQ.2.symm)).symm

private noncomputable def vertexBase {α : Type*} (f g h : α → ℕ) (x : α) : ℝ :=
  1 + (f x : ℝ) / 2 + 51 * (g x : ℝ) / 20 + 19 * (h x : ℝ) / 5

private lemma beyondObjective_eq_vertexBase {α : Type*} {t : ℕ} (V : Finset α)
    (𝔅 : Fin t → Mountain α) (f g h : α → ℕ) : beyondObjective V 𝔅 f g h =
      (∑ τ : Fin t, (#(𝔅 τ).edges : ℝ)) + ∑ x ∈ V, vertexBase f g h x := rfl

private lemma sum_map_ite {α : Type*} {t : ℕ} (φ : Mountain α → ℕ) (𝔅 : Fin t → Mountain α)
    (τ : Fin t) (B : Mountain α) :
    (∑ σ : Fin t, φ (if σ = τ then B else 𝔅 σ)) + φ (𝔅 τ) = φ B + ∑ σ : Fin t, φ (𝔅 σ) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
    ← Finset.add_sum_erase _ (fun σ ↦ φ (𝔅 σ)) (Finset.mem_univ τ),
    show ∑ σ ∈ Finset.univ.erase τ, φ (if σ = τ then B else 𝔅 σ) =
      ∑ σ ∈ Finset.univ.erase τ, φ (𝔅 σ) from
      Finset.sum_congr rfl fun σ hσ ↦ by simp [(Finset.mem_erase.mp hσ).1]]
  simp only [↓reduceIte]; omega

private lemma sum_edges_ite_real {α : Type*} {t : ℕ} (𝔅 : Fin t → Mountain α) (τ : Fin t)
    (B : Mountain α) : (∑ σ : Fin t, (#(if σ = τ then B else 𝔅 σ).edges : ℝ)) + (#(𝔅 τ).edges : ℝ) =
      (#B.edges : ℝ) + ∑ σ : Fin t, (#(𝔅 σ).edges : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (sum_map_ite (fun M ↦ #M.edges) 𝔅 τ B)
  push_cast at h; exact h

private lemma sum_fin_lastCases {α : Type*} {t : ℕ} [NeZero t] (φ : Mountain α → ℕ)
    (𝔅 : Fin t → Mountain α) (B₁ B_new : Mountain α) :
    (∑ σ : Fin (t + 1), φ (Fin.lastCases B_new (fun τ ↦ if τ = 0 then B₁ else 𝔅 τ) σ)) +
      φ (𝔅 0) = φ B₁ + φ B_new + ∑ τ : Fin t, φ (𝔅 τ) := by
  rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have hup := sum_map_ite φ 𝔅 0 B₁; omega

private lemma exists_maximal_superset {α : Type*} {𝔅 : Mountain α} {F₀ : Finset α}
    (hF₀ : F₀ ∈ 𝔅.edges) : ∃ M ∈ 𝔅.edges, F₀ ⊆ M ∧ ∀ G ∈ 𝔅.edges, M ⊆ G → G = M := by
  classical
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image (𝔅.edges.filter (F₀ ⊆ ·)) (#·)
    ⟨F₀, Finset.mem_filter.mpr ⟨hF₀, Finset.Subset.rfl⟩⟩
  obtain ⟨hM, hsub⟩ := Finset.mem_filter.mp hM_mem
  exact ⟨M, hM, hsub, fun G hG hMG ↦ (Finset.eq_of_subset_of_card_le hMG
    (hM_max G (Finset.mem_filter.mpr ⟨hG, hsub.trans hMG⟩))).symm⟩

private lemma two_le_card_of_mem_of_ne_singleton {α : Type*} {L : Finset α} {x : α} (hx : x ∈ L)
    (hne : L ≠ {x}) : 2 ≤ #L := by
  by_contra hlt2
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr ⟨x, hx⟩; omega : #L = 1)
  exact hne (congrArg (fun z ↦ ({z} : Finset α)) (Finset.mem_singleton.mp hx).symm)

private lemma card_powerset_two_le {α : Type*} (S : Finset α) :
    #(S.powerset.filter (fun F ↦ 2 ≤ #F)) + (#S + 1) = 2 ^ #S := by
  classical
  have hp := Finset.card_filter_add_card_filter_not (s := S.powerset) (p := fun F ↦ 2 ≤ #F)
  have hn : S.powerset.filter (fun F ↦ ¬ 2 ≤ #F) = S.powersetCard 0 ∪ S.powersetCard 1 := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_powersetCard, show ∀ n : ℕ, ¬ 2 ≤ n ↔ n = 0 ∨ n = 1 by omega]; tauto
  have hd : Disjoint (S.powersetCard 0) (S.powersetCard 1) := Finset.disjoint_left.mpr
    fun _ h0 h1 ↦ by rw [Finset.mem_powersetCard] at h0 h1; omega
  rwa [hn, Finset.card_union_of_disjoint hd, Finset.card_powersetCard, Finset.card_powersetCard,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.add_comm 1, Finset.card_powerset] at hp

section DecidableHelpers

variable {α : Type*} [DecidableEq α]

private lemma degree_le_sum {t : ℕ} (𝔅 : Fin t → Mountain α) (τ : Fin t) (x : α) :
    (𝔅 τ).degree x ≤ ∑ σ : Fin t, (𝔅 σ).degree x :=
  Finset.single_le_sum (fun σ _ ↦ Nat.zero_le ((𝔅 σ).degree x)) (Finset.mem_univ τ)

private lemma sum_ite_mem_of_subset {V S : Finset α} (hSV : S ⊆ V) (c : ℝ) :
    (∑ x ∈ V, if x ∈ S then c else 0) = (#S : ℝ) * c := by
  rw [← Finset.sum_filter, show V.filter (· ∈ S) = S by
    ext x; exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hSV h, h⟩⟩,
    Finset.sum_const, nsmul_eq_mul]

private lemma card_powerset_filter_mem {S : Finset α} {x : α} (hx : x ∈ S) :
    #(S.powerset.filter (x ∈ ·)) = 2 ^ (#S - 1) := by
  have himg : S.powerset.filter (x ∈ ·) = (S.erase x).powerset.image (insert x) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    exact ⟨fun ⟨hA, hxA⟩ ↦ ⟨A.erase x, Finset.erase_subset_erase x hA, Finset.insert_erase hxA⟩,
      fun ⟨T, hT, hEq⟩ ↦ hEq ▸ ⟨Finset.insert_subset hx (hT.trans (Finset.erase_subset x S)),
        Finset.mem_insert_self x T⟩⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem hx]
  intro T₁ hT₁ T₂ hT₂ hEq; rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  have hEr := congrArg (·.erase x) hEq
  rwa [Finset.erase_insert (fun h ↦ Finset.notMem_erase x S (hT₁ h)),
    Finset.erase_insert (fun h ↦ Finset.notMem_erase x S (hT₂ h))] at hEr

private lemma degree_eraseMaximal (𝔅 : Mountain α) {F : Finset α} (hF : F ∈ 𝔅.edges)
    (hmax : ∀ ⦃G : Finset α⦄, G ∈ 𝔅.edges → F ⊆ G → G = F) (x : α) :
    (𝔅.eraseMaximal F hmax).degree x + (if x ∈ F then 1 else 0) = 𝔅.degree x := by
  rw [Mountain.degree_def, Mountain.degree_def, Mountain.edges_eraseMaximal,
    show (𝔅.edges.erase F).filter (x ∈ ·) = (𝔅.edges.filter (x ∈ ·)).erase F by
      ext G; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
  split_ifs with hx
  · exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hF, hx⟩)
  · rw [Nat.add_zero, Finset.erase_eq_of_notMem (by simp [hx])]

private def subEdgesThrough (S : Finset α) (w : α) : Finset (Finset α) :=
  (S.powerset.filter (w ∈ ·)).erase {w}

private lemma mem_subEdgesThrough {S F : Finset α} {w : α} :
    F ∈ subEdgesThrough S w ↔ F ⊆ S ∧ w ∈ F ∧ 2 ≤ #F := by
  simp only [subEdgesThrough, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨hne, hFS, hwF⟩ ↦ ⟨hFS, hwF, two_le_card_of_mem_of_ne_singleton hwF hne⟩, ?_⟩
  rintro ⟨hFS, hwF, h2⟩; exact ⟨by rintro rfl; simp at h2, hFS, hwF⟩

private lemma card_subEdgesThrough {S : Finset α} {w : α} (hw : w ∈ S) :
    #(subEdgesThrough S w) = 2 ^ (#S - 1) - 1 := by
  rw [subEdgesThrough, Finset.card_erase_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hw), Finset.mem_singleton_self w⟩),
    card_powerset_filter_mem hw]

private lemma subEdgesThrough_subset_filter {𝔅₁ : Mountain α} {Q : Finset α} (hQ : Q ∈ 𝔅₁.edges)
    (w : α) : subEdgesThrough Q w ⊆ 𝔅₁.edges.filter (w ∈ ·) := fun _ hF ↦
  let ⟨hFQ, hwF, h2⟩ := mem_subEdgesThrough.mp hF
  Finset.mem_filter.mpr ⟨𝔅₁.down_closed hQ hFQ h2, hwF⟩

private lemma card_subEdgesThrough_union {Q₁ Q₂ : Finset α} (hQ₁ : #Q₁ = 4) (hQ₂ : #Q₂ = 4)
    {w : α} (hw : w ∈ Q₁ ∩ Q₂) :
    #(subEdgesThrough Q₁ w ∪ subEdgesThrough Q₂ w) + (2 ^ (#(Q₁ ∩ Q₂) - 1) - 1) = 14 := by
  have hint : subEdgesThrough Q₁ w ∩ subEdgesThrough Q₂ w = subEdgesThrough (Q₁ ∩ Q₂) w := by
    ext F; simp only [Finset.mem_inter, mem_subEdgesThrough, Finset.subset_inter_iff]; tauto
  have hcu := Finset.card_union_add_card_inter (subEdgesThrough Q₁ w) (subEdgesThrough Q₂ w)
  rw [hint, card_subEdgesThrough hw, card_subEdgesThrough (Finset.mem_inter.mp hw).1,
    card_subEdgesThrough (Finset.mem_inter.mp hw).2, hQ₁, hQ₂] at hcu; omega

private lemma degree_ge_eleven_of_mem_inter_three {𝔅₁ : Mountain α} {Q₁ Q₂ : Finset α}
    (hQ₁ : IsQuadruple 𝔅₁ Q₁) (hQ₂ : IsQuadruple 𝔅₁ Q₂) (hinter : #(Q₁ ∩ Q₂) = 3) {w : α}
    (hw : w ∈ Q₁ ∩ Q₂) : 11 ≤ 𝔅₁.degree w := by
  have hc := Finset.card_le_card (Finset.union_subset (subEdgesThrough_subset_filter hQ₁.1 w)
    (subEdgesThrough_subset_filter hQ₂.1 w))
  have hu := card_subEdgesThrough_union hQ₁.2 hQ₂.2 hw
  rw [hinter] at hu; rw [Mountain.degree_def]; omega

private lemma card_le_two_of_sdiff_singleton {Q T F : Finset α} {u x y z : α} (hu : Q \ T = {u})
    (hT : T = {x, y, z}) (hFQ : F ⊆ Q) (hx : x ∉ F) (hy : y ∉ F) : #F ≤ 2 := by
  refine (Finset.card_le_card (t := {u, z}) fun w hwF ↦ ?_).trans Finset.card_le_two
  by_cases hwT : w ∈ T
  · rcases Finset.mem_insert.mp (hT ▸ hwT) with rfl | hwT
    · exact absurd hwF hx
    · exact (Finset.mem_insert.mp hwT).elim (fun h ↦ absurd (h ▸ hwF) hy) Finset.mem_insert_of_mem
  · exact Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨hFQ hwF, hwT⟩) ▸
      Finset.mem_insert_self u {z}

end DecidableHelpers

section CounterexampleAnalysis

variable {α : Type*} [DecidableEq α] {t : ℕ} [NeZero t]
  {V : Finset α} {𝔅 : Fin t → Mountain α} {f g h : α → ℕ}

/-- In any minimal counterexample `(V, 𝔅, f, g, h)` violating `(53 / 10) * #V ≤ Ω`, every
inclusion-maximal edge `F` of any mountain `𝔅 τ` contains at least three vertices `x ∈ F` with
`beyondStarDeg 𝔅 f g h x = 11`. -/
theorem three_le_filter_beyondStarDeg_eq_eleven
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ)) (τ : Fin t) {F : Finset α}
    (hF : F ∈ (𝔅 τ).edges) (hmax : ∀ G ∈ (𝔅 τ).edges, F ⊆ G → G = F) :
    3 ≤ #(F.filter (fun x ↦ beyondStarDeg 𝔅 f g h x = 11)) := by
  by_contra hlt
  set F' : Finset α := F.filter (fun x ↦ beyondStarDeg 𝔅 f g h x = 11)
  have hF'_le : #F' ≤ 2 := by omega
  have hF'_sub : F' ⊆ V := (Finset.filter_subset _ F).trans (hvalid.subset_of_mem τ hF)
  have hmax' : ∀ ⦃G : Finset α⦄, G ∈ (𝔅 τ).edges → F ⊆ G → G = F := fun _ hG hs ↦ hmax _ hG hs
  set B₀ : Mountain α := (𝔅 τ).eraseMaximal F hmax'
  let 𝔅' : Fin t → Mountain α := fun σ ↦ if σ = τ then B₀ else 𝔅 σ
  let f' : α → ℕ := fun x ↦ if x ∈ F' then f x + 1 else f x
  have hvalid' : IsBeyondValid V 𝔅' f' g h := by
    rw [isBeyondValid_def]; refine ⟨fun σ G hG ↦ ?_, fun σ hσ0 G hG ↦ ?_, fun x hxV ↦ ?_⟩
    · dsimp only [𝔅'] at hG; split_ifs at hG with hστ
      · subst hστ; exact hvalid.subset_of_mem σ (Finset.erase_subset _ _ hG)
      · exact hvalid.subset_of_mem σ hG
    · dsimp only [𝔅'] at hG; split_ifs at hG with hστ
      · subst hστ; exact hvalid.card_le_three hσ0 (Finset.erase_subset _ _ hG)
      · exact hvalid.card_le_three hσ0 hG
    · have h11 := hvalid.2.2 x hxV
      have hup := sum_map_ite (fun M ↦ M.degree x) 𝔅 τ B₀
      have hd := degree_eraseMaximal (𝔅 τ) hF hmax' x
      change (∑ σ : Fin t, (𝔅' σ).degree x) + _ = _ at hup
      change B₀.degree x + _ = _ at hd
      by_cases hxF' : x ∈ F'
      · have hxF : x ∈ F := Finset.filter_subset _ F hxF'
        simp only [hxF', hxF, ↓reduceIte, f'] at hd ⊢; omega
      · by_cases hxF : x ∈ F
        · have hne11 : beyondStarDeg 𝔅 f g h x ≠ 11 :=
            fun h11' ↦ hxF' (Finset.mem_filter.mpr ⟨hxF, h11'⟩)
          rw [beyondStarDeg_def] at hne11; simp only [hxF', hxF, ↓reduceIte, f'] at hd ⊢; omega
        · simp only [hxF', hxF, ↓reduceIte, f'] at hd ⊢; omega
  have hc0 : #B₀.edges + 1 = #(𝔅 τ).edges := Finset.card_erase_add_one hF
  have hobj_ge := hmin V 𝔅' f' g h hvalid' (by
    have hup := sum_map_ite (fun M ↦ #M.edges) 𝔅 τ B₀
    change (∑ σ : Fin t, #(𝔅' σ).edges) + _ = _ at hup
    by_cases hτ0 : τ = 0
    · subst hτ0; exact Or.inl (by change #B₀.edges < #(𝔅 0).edges; omega)
    · exact Or.inr ⟨by simp [𝔅', Ne.symm hτ0], Or.inl (by omega)⟩)
  have hsum_e := sum_edges_ite_real 𝔅 τ B₀
  change (∑ σ : Fin t, (#(𝔅' σ).edges : ℝ)) + _ = _ at hsum_e
  have hc0_r : (#B₀.edges : ℝ) + 1 = (#(𝔅 τ).edges : ℝ) := by exact_mod_cast hc0
  have hsum_f' : ∑ x ∈ V, vertexBase f' g h x =
      (∑ x ∈ V, vertexBase f g h x) + (#F' : ℝ) * (1 / 2) := by
    have hpt : ∀ x ∈ V, vertexBase f' g h x =
        vertexBase f g h x + if x ∈ F' then (1 : ℝ) / 2 else 0 := fun x _ ↦ by
      by_cases hx : x ∈ F'
      · simp only [vertexBase, f', hx, ↓reduceIte]; push_cast; ring
      · simp only [vertexBase, f', hx, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_ite_mem_of_subset hF'_sub]
  rw [beyondObjective_eq_vertexBase] at hobj_ge hcontra
  have hF'_r : (#F' : ℝ) ≤ 2 := by exact_mod_cast hF'_le
  linarith

/-- In a minimal counterexample `(V, 𝔅, f, g, h)`, every edge of the primary mountain `𝔅 0` has
cardinality at most `4`. -/
theorem card_le_four_of_mem_first
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {F : Finset α} (hF : F ∈ (𝔅 0).edges) : #F ≤ 4 := by
  by_contra hgt
  obtain ⟨M, hM, hFM, hmax⟩ := exists_maximal_superset hF
  have h3 := three_le_filter_beyondStarDeg_eq_eleven hvalid hmin hcontra 0 hM hmax
  obtain ⟨x, hx⟩ :=
    Finset.card_pos.mp (by omega : 0 < #(M.filter (fun x ↦ beyondStarDeg 𝔅 f g h x = 11)))
  rw [Finset.mem_filter] at hx
  have hM5 : 5 ≤ #M := (by omega : 5 ≤ #F).trans (Finset.card_le_card hFM)
  have hcard := Finset.card_le_card (subEdgesThrough_subset_filter hM x)
  rw [card_subEdgesThrough hx.1, ← Mountain.degree_def] at hcard
  have hpow : 16 ≤ 2 ^ (#M - 1) :=
    (by norm_num : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hd0_le := degree_le_sum 𝔅 0 x
  have hx11 := hx.2; rw [beyondStarDeg_def] at hx11; omega

private lemma starDeg_eq_eleven_of_mem_inter_three {Q₁ Q₂ : Finset α}
    (hQ₁ : IsQuadruple (𝔅 0) Q₁) (hQ₂ : IsQuadruple (𝔅 0) Q₂) (hinter : #(Q₁ ∩ Q₂) = 3) {w : α}
    (hw : w ∈ Q₁ ∩ Q₂) (h11 : beyondStarDeg 𝔅 f g h w = 11) :
    (f w = 0 ∧ g w = 0 ∧ h w = 0) ∧ (∀ τ : Fin t, τ ≠ 0 → ∀ F ∈ (𝔅 τ).edges, w ∉ F) ∧
      (∀ F ∈ (𝔅 0).edges, w ∈ F → F ⊆ Q₁ ∨ F ⊆ Q₂) := by
  have hd0_ge := degree_ge_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hw
  have hsp := (Finset.add_sum_erase _ (fun τ : Fin t ↦ (𝔅 τ).degree w) (Finset.mem_univ 0)).symm
  rw [beyondStarDeg_def, hsp] at h11
  have hd0_eq : (𝔅 0).degree w = 11 := by omega
  have hrest_zero : ∑ τ ∈ Finset.univ.erase 0, (𝔅 τ).degree w = 0 := by omega
  refine ⟨⟨by omega, by omega, by omega⟩, fun τ hτ F hF hwF ↦ ?_, fun F hF hwF ↦ ?_⟩
  · have hdeg_zero : (𝔅 τ).degree w = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hrest_zero τ
        (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ τ⟩)
    rw [Mountain.degree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdeg_zero
    exact hdeg_zero hF hwF
  · have hsub := Finset.union_subset (subEdgesThrough_subset_filter hQ₁.1 w)
      (subEdgesThrough_subset_filter hQ₂.1 w)
    have hu := card_subEdgesThrough_union hQ₁.2 hQ₂.2 hw; rw [hinter] at hu
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [← Mountain.degree_def, hd0_eq]; omega)
    exact (Finset.mem_union.mp (hEq ▸ Finset.mem_filter.mpr ⟨hF, hwF⟩)).imp
      (fun h1 ↦ (mem_subEdgesThrough.mp h1).1) (fun h2 ↦ (mem_subEdgesThrough.mp h2).1)

private lemma not_card_inter_eq_two
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {Q₁ Q₂ : Finset α} (hQ₁ : IsQuadruple (𝔅 0) Q₁) (hQ₂ : IsQuadruple (𝔅 0) Q₂) :
    #(Q₁ ∩ Q₂) ≠ 2 := by
  intro hinter2
  have h3 := three_le_filter_beyondStarDeg_eq_eleven hvalid hmin hcontra 0 hQ₁.1
    (hQ₁.maximal fun _ hF ↦ card_le_four_of_mem_first hvalid hmin hcontra hF)
  have hsub : Q₁.filter (fun w ↦ beyondStarDeg 𝔅 f g h w = 11) ⊆ Q₁ \ (Q₁ ∩ Q₂) := fun w hw ↦ by
    rw [Finset.mem_filter] at hw; refine Finset.mem_sdiff.mpr ⟨hw.1, fun hw_int ↦ ?_⟩
    have hc := Finset.card_le_card (Finset.union_subset (subEdgesThrough_subset_filter hQ₁.1 w)
      (subEdgesThrough_subset_filter hQ₂.1 w))
    have hcu := card_subEdgesThrough_union hQ₁.2 hQ₂.2 hw_int; rw [hinter2] at hcu
    rw [← Mountain.degree_def] at hc; have hd0_le := degree_le_sum 𝔅 0 w
    have hw11 := hw.2; rw [beyondStarDeg_def] at hw11; omega
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Q₁ ∩ Q₂ ⊆ Q₁)
  have hle := Finset.card_le_card hsub; rw [hinter2, hQ₁.2] at hsd; omega

private lemma case_one_contra
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {Q₁ Q₂ : Finset α} (hQ₁ : IsQuadruple (𝔅 0) Q₁) (hQ₂ : IsQuadruple (𝔅 0) Q₂)
    (hinter : #(Q₁ ∩ Q₂) = 3) {u v : α} (hu : Q₁ \ (Q₁ ∩ Q₂) = {u})
    (hv : Q₂ \ (Q₁ ∩ Q₂) = {v})
    (hall11 : ∀ w ∈ Q₁ ∩ Q₂, beyondStarDeg 𝔅 f g h w = 11) : False := by
  set T : Finset α := Q₁ ∩ Q₂
  have hT_sub_V : T ⊆ V := Finset.inter_subset_left.trans (hvalid.subset_of_mem 0 hQ₁.1)
  obtain ⟨hu_Q₁, hu_not_T⟩ := Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)
  obtain ⟨hv_Q₂, hv_not_T⟩ := Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)
  have huv : u ≠ v := fun hEq ↦ hv_not_T (Finset.mem_inter.mpr ⟨hEq ▸ hu_Q₁, hv_Q₂⟩)
  set S₁ : Finset (Finset α) := Q₁.powerset.filter (fun F ↦ 2 ≤ #F)
  set S₂ : Finset (Finset α) := Q₂.powerset.filter (fun F ↦ 2 ≤ #F)
  set ℰ : Finset (Finset α) := (𝔅 0).edges.filter (fun F ↦ ¬ Disjoint F T)
  have hℰ_eq : ℰ = S₁ ∪ S₂ := by
    have hmem_E : ∀ {Q : Finset α} {q : α}, Q ∈ (𝔅 0).edges → Q \ T = {q} →
        ∀ {F : Finset α}, F ⊆ Q → 2 ≤ #F → F ∈ (𝔅 0).edges ∧ ¬ Disjoint F T :=
      fun hQ hq _ hFQ h2 ↦ ⟨(𝔅 0).down_closed hQ hFQ h2, fun hd ↦ by
        have := (Finset.card_le_card (Finset.subset_sdiff.mpr ⟨hFQ, hd⟩)).trans_eq
          (by rw [hq, Finset.card_singleton])
        omega⟩
    ext F; simp only [ℰ, S₁, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_powerset]
    refine ⟨fun ⟨hF, hnd⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hmem_E hQ₁.1 hu h1 h2)
      (fun ⟨h1, h2⟩ ↦ hmem_E hQ₂.1 hv h1 h2)⟩
    obtain ⟨w, hwF, hwT⟩ := Finset.not_disjoint_iff.mp hnd
    exact ((starDeg_eq_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hwT (hall11 w hwT)).2.2
      F hF hwF).imp (fun h1 ↦ ⟨h1, (𝔅 0).two_le_card hF⟩) (fun h2 ↦ ⟨h2, (𝔅 0).two_le_card hF⟩)
  have hℰ_card : #ℰ = 18 := by
    have hS_inter : S₁ ∩ S₂ = T.powerset.filter (fun F ↦ 2 ≤ #F) := by
      ext F; simp only [S₁, S₂, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_inter_iff]; tauto
    have hcu := Finset.card_union_add_card_inter S₁ S₂
    have hc1 := card_powerset_two_le Q₁; change #S₁ + _ = _ at hc1; rw [hQ₁.2] at hc1
    have hc2 := card_powerset_two_le Q₂; change #S₂ + _ = _ at hc2; rw [hQ₂.2] at hc2
    have hcT := card_powerset_two_le T; rw [hinter] at hcT
    norm_num at hc1 hc2 hcT; rw [← hℰ_eq, hS_inter] at hcu; omega
  let B₁' : Mountain α :=
    { edges := (𝔅 0).edges.filter (fun F ↦ Disjoint F T)
      two_le_card := fun _ hF ↦ (𝔅 0).two_le_card (Finset.mem_filter.mp hF).1
      down_closed := fun _ _ hF hsub h2 ↦ Finset.mem_filter.mpr
        ⟨(𝔅 0).down_closed (Finset.mem_filter.mp hF).1 hsub h2,
          (Finset.mem_filter.mp hF).2.mono_left hsub⟩ }
  have hB₁'_card : #B₁'.edges + 18 = #(𝔅 0).edges := by
    have hp := Finset.card_filter_add_card_filter_not (s := (𝔅 0).edges) (p := (Disjoint · T))
    change #B₁'.edges + #ℰ = #(𝔅 0).edges at hp; rwa [hℰ_card] at hp
  set V' : Finset α := V \ T
  let 𝔅' : Fin t → Mountain α := fun τ ↦ if τ = 0 then B₁' else 𝔅 τ
  let g' : α → ℕ := fun w ↦ if w = u ∨ w = v then g w + 1 else g w
  have hS_deg : ∀ {Q : Finset α} {q w : α}, #Q = 4 → Q \ T = {q} → q ∈ Q → w ∉ T →
      #((Q.powerset.filter (fun F ↦ 2 ≤ #F)).filter (w ∈ ·)) ≤ if w = q then 7 else 0 := by
    intro Q q w hQ4 hq hqQ hwT
    have heq : (Q.powerset.filter (fun F ↦ 2 ≤ #F)).filter (w ∈ ·) = subEdgesThrough Q w := by
      ext F; simp only [Finset.mem_filter, Finset.mem_powerset, mem_subEdgesThrough]; tauto
    rw [heq]; split_ifs with hwq
    · subst hwq; rw [card_subEdgesThrough hqQ, hQ4]; decide
    · simp only [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
        mem_subEdgesThrough]
      exact fun F ⟨hFQ, hwF, _⟩ ↦
        hwq (Finset.mem_singleton.mp (hq ▸ Finset.mem_sdiff.mpr ⟨hFQ hwF, hwT⟩))
  have hvalid' : IsBeyondValid V' 𝔅' f g' h := by
    rw [isBeyondValid_def]; refine ⟨fun τ F hF ↦ ?_, fun τ hτ0 F hF ↦ ?_, fun w hwV' ↦ ?_⟩
    · dsimp only [𝔅'] at hF; split_ifs at hF with hτ0
      · obtain ⟨hF0, hdisj⟩ := Finset.mem_filter.mp hF
        exact Finset.subset_sdiff.mpr ⟨hvalid.subset_of_mem 0 hF0, hdisj⟩
      · refine Finset.subset_sdiff.mpr ⟨hvalid.subset_of_mem τ hF, Finset.disjoint_left.mpr ?_⟩
        exact fun w hwF hwT ↦ (starDeg_eq_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hwT
          (hall11 w hwT)).2.1 τ hτ0 F hF hwF
    · simp only [hτ0, ↓reduceIte, 𝔅'] at hF; exact hvalid.card_le_three hτ0 hF
    · obtain ⟨hwV, hw_not_T⟩ := Finset.mem_sdiff.mp hwV'
      have h11 := hvalid.2.2 w hwV
      have hdeg_split : B₁'.degree w + #(ℰ.filter (w ∈ ·)) = (𝔅 0).degree w := by
        rw [Mountain.degree_def, Mountain.degree_def]
        simpa only [B₁', ℰ, Finset.filter_comm] using Finset.card_filter_add_card_filter_not
          (s := (𝔅 0).edges.filter (w ∈ ·)) (p := fun F ↦ Disjoint F T)
      have hup := sum_map_ite (fun M ↦ M.degree w) 𝔅 0 B₁'
      change (∑ τ : Fin t, (𝔅' τ).degree w) + _ = _ at hup
      have hE_le : #(ℰ.filter (w ∈ ·)) ≤ (if w = u then 7 else 0) + (if w = v then 7 else 0) := by
        rw [hℰ_eq, Finset.filter_union]; exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (hS_deg hQ₁.2 hu hu_Q₁ hw_not_T) (hS_deg hQ₂.2 hv hv_Q₂ hw_not_T))
      rcases eq_or_ne w u with rfl | hwu
      · simp only [↓reduceIte, huv, true_or, g'] at hE_le ⊢; omega
      · rcases eq_or_ne w v with rfl | hwv
        · simp only [hwu, ↓reduceIte, or_true, g'] at hE_le ⊢; omega
        · simp only [hwu, hwv, ↓reduceIte, or_self, g'] at hE_le ⊢; omega
  have hobj_ge := hmin V' 𝔅' f g' h hvalid' (Or.inl (by change #B₁'.edges < #(𝔅 0).edges; omega))
  have hsum_e := sum_edges_ite_real 𝔅 0 B₁'
  change (∑ τ : Fin t, (#(𝔅' τ).edges : ℝ)) + _ = _ at hsum_e
  have hB₁'_r : (#B₁'.edges : ℝ) + 18 = (#(𝔅 0).edges : ℝ) := by exact_mod_cast hB₁'_card
  have huv_V' : {u, v} ⊆ V' := fun w hw ↦ (Finset.mem_insert.mp hw).elim
    (fun h ↦ h ▸ Finset.mem_sdiff.mpr ⟨hvalid.subset_of_mem 0 hQ₁.1 hu_Q₁, hu_not_T⟩)
    (fun h ↦ Finset.mem_singleton.mp h ▸
      Finset.mem_sdiff.mpr ⟨hvalid.subset_of_mem 0 hQ₂.1 hv_Q₂, hv_not_T⟩)
  have hsum_g' : ∑ w ∈ V', vertexBase f g' h w =
      (∑ w ∈ V', vertexBase f g h w) + 2 * (51 / 20) := by
    have hpt : ∀ w ∈ V', vertexBase f g' h w =
        vertexBase f g h w + if w ∈ ({u, v} : Finset α) then (51 : ℝ) / 20 else 0 := fun w _ ↦ by
      by_cases hw : w = u ∨ w = v
      · simp [vertexBase, g', hw]; ring
      · simp [vertexBase, g', hw]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_ite_mem_of_subset huv_V',
      Finset.card_pair huv]; norm_num
  have hsum_T : ∑ w ∈ T, vertexBase f g h w = 3 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun w hwT ↦ by
      obtain ⟨a, b, c⟩ := (starDeg_eq_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hwT (hall11 w hwT)).1
      simp [vertexBase, a, b, c], Finset.sum_const, hinter, nsmul_eq_mul]
    norm_num
  have hV_split : ∑ w ∈ V, vertexBase f g h w =
      (∑ w ∈ V', vertexBase f g h w) + ∑ w ∈ T, vertexBase f g h w := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hT_sub_V]
  have hV'_card_r : (#V' : ℝ) + 3 = (#V : ℝ) := by
    have hsd := Finset.card_sdiff_add_card_eq_card hT_sub_V; rw [hinter] at hsd; exact_mod_cast hsd
  rw [beyondObjective_eq_vertexBase] at hobj_ge hcontra; linarith

private lemma zero_fgh_of_degree_ge_eleven
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {z : α} (hzV : z ∈ V) (hd0 : 11 ≤ (𝔅 0).degree z) : f z = 0 ∧ g z = 0 ∧ h z = 0 := by
  by_contra hnz
  let z0 : (α → ℕ) → α → ℕ := fun φ w ↦ if w = z then 0 else φ w
  have hvalid' : IsBeyondValid V 𝔅 (z0 f) (z0 g) (z0 h) := by
    rw [isBeyondValid_def]; refine ⟨hvalid.1, hvalid.2.1, fun w hwV ↦ ?_⟩
    rcases eq_or_ne w z with rfl | hwz
    · have := degree_le_sum 𝔅 0 w; simp only [↓reduceIte, z0]; omega
    · simp only [hwz, ↓reduceIte, z0]; exact hvalid.2.2 w hwV
  have hsum_lt : (∑ w ∈ V, (z0 f w + z0 g w + z0 h w)) < ∑ w ∈ V, (f w + g w + h w) := by
    rw [← Finset.add_sum_erase _ _ hzV, ← Finset.add_sum_erase _ (fun w ↦ f w + g w + h w) hzV,
      show ∑ w ∈ V.erase z, (z0 f w + z0 g w + z0 h w) = ∑ w ∈ V.erase z, (f w + g w + h w) from
        Finset.sum_congr rfl fun w hw ↦ by simp [z0, (Finset.mem_erase.mp hw).1]]
    simp only [↓reduceIte, z0]; omega
  have hobj_ge := hmin V 𝔅 (z0 f) (z0 g) (z0 h) hvalid' (Or.inr ⟨rfl, Or.inr ⟨rfl, hsum_lt⟩⟩)
  have hobj_le : beyondObjective V 𝔅 (z0 f) (z0 g) (z0 h) ≤ beyondObjective V 𝔅 f g h := by
    rw [beyondObjective_def, beyondObjective_def]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ ↦ ?_)
    by_cases hw : w = z
    · simp only [hw, ↓reduceIte, z0, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) (f z), Nat.cast_nonneg (α := ℝ) (g z),
        Nat.cast_nonneg (α := ℝ) (h z)]
    · simp only [hw, ↓reduceIte, z0]; exact le_rfl
  linarith

private lemma case_two_contra
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {Q₁ Q₂ : Finset α} (hQ₁ : IsQuadruple (𝔅 0) Q₁) (hQ₂ : IsQuadruple (𝔅 0) Q₂)
    (hinter : #(Q₁ ∩ Q₂) = 3) {u v x y z : α} (hu : Q₁ \ (Q₁ ∩ Q₂) = {u})
    (hv : Q₂ \ (Q₁ ∩ Q₂) = {v}) (hT_eq : Q₁ ∩ Q₂ = {x, y, z})
    (hx11 : beyondStarDeg 𝔅 f g h x = 11) (hy11 : beyondStarDeg 𝔅 f g h y = 11)
    (hz12 : 12 ≤ beyondStarDeg 𝔅 f g h z) : False := by
  have hcard4 : ∀ ⦃F : Finset α⦄, F ∈ (𝔅 0).edges → #F ≤ 4 := fun _ hF ↦
    card_le_four_of_mem_first hvalid hmin hcontra hF
  have hx_int : x ∈ Q₁ ∩ Q₂ := by simp [hT_eq]
  have hy_int : y ∈ Q₁ ∩ Q₂ := by simp [hT_eq]
  have hz_int : z ∈ Q₁ ∩ Q₂ := by simp [hT_eq]
  obtain ⟨hfz, hgz, hhz⟩ := zero_fgh_of_degree_ge_eleven hvalid hmin hcontra
    (hvalid.subset_of_mem 0 hQ₁.1 (Finset.mem_inter.mp hz_int).1)
    (degree_ge_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hz_int)
  have hex_edge : ∃ (τ : Fin t) (F₀ : Finset α),
      F₀ ∈ (𝔅 τ).edges ∧ z ∈ F₀ ∧ (τ ≠ 0 ∨ (¬ F₀ ⊆ Q₁ ∧ ¬ F₀ ⊆ Q₂)) := by
    by_contra hno; push Not at hno
    have hrest0 : ∑ τ ∈ Finset.univ.erase 0, (𝔅 τ).degree z = 0 :=
      Finset.sum_eq_zero fun τ hτ ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun F hF hzF ↦ absurd (hno τ F hF hzF).1 (Finset.mem_erase.mp hτ).1)
    have hc := Finset.card_le_card (s := (𝔅 0).edges.filter (z ∈ ·))
      (t := subEdgesThrough Q₁ z ∪ subEdgesThrough Q₂ z) fun F hF ↦ by
        obtain ⟨hF0, hzF⟩ := Finset.mem_filter.mp hF
        exact (em (F ⊆ Q₁)).elim
          (fun h1 ↦ Finset.mem_union_left _ (mem_subEdgesThrough.mpr
            ⟨h1, hzF, (𝔅 0).two_le_card hF0⟩))
          (fun h1 ↦ Finset.mem_union_right _ (mem_subEdgesThrough.mpr
            ⟨(hno 0 F hF0 hzF).2 h1, hzF, (𝔅 0).two_le_card hF0⟩))
    rw [← Mountain.degree_def] at hc
    have hu' := card_subEdgesThrough_union hQ₁.2 hQ₂.2 hz_int; rw [hinter] at hu'
    have hsp := (Finset.add_sum_erase _ (fun τ : Fin t ↦ (𝔅 τ).degree z) (Finset.mem_univ 0)).symm
    rw [beyondStarDeg_def, hfz, hgz, hhz] at hz12; omega
  obtain ⟨τ₀, F₀, hF₀, hzF₀, hF₀_not⟩ := hex_edge
  obtain ⟨M, hM, hF₀M, hmaxM⟩ := exists_maximal_superset hF₀
  have hzM : z ∈ M := hF₀M hzF₀
  have h3M := three_le_filter_beyondStarDeg_eq_eleven hvalid hmin hcontra τ₀ hM hmaxM
  have hM4 : 4 ≤ #M := by
    have := Finset.card_le_card (s := M.filter (fun w ↦ beyondStarDeg 𝔅 f g h w = 11))
      (t := M.erase z) fun w hw ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ by subst hEq; have := (Finset.mem_filter.mp hw).2; omega,
          (Finset.mem_filter.mp hw).1⟩
    have := Finset.card_erase_add_one hzM; omega
  have hτ₀ : τ₀ = 0 := by by_contra hne0; have := hvalid.card_le_three hne0 hM; omega
  subst hτ₀
  obtain ⟨hF₀_n1, hF₀_n2⟩ := hF₀_not.resolve_left (by simp)
  have hx_char := (starDeg_eq_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hx_int hx11).2.2
  have hy_char := (starDeg_eq_eleven_of_mem_inter_three hQ₁ hQ₂ hinter hy_int hy11).2.2
  have hnot_M : ∀ {w : α}, (∀ F ∈ (𝔅 0).edges, w ∈ F → F ⊆ Q₁ ∨ F ⊆ Q₂) → w ∉ M := fun hch hwM ↦
    (hch M hM hwM).elim (fun h1 ↦ hF₀_n1 (hF₀M.trans h1)) (fun h2 ↦ hF₀_n2 (hF₀M.trans h2))
  have hle2_of_avoid : ∀ {F : Finset α}, (F ⊆ Q₁ ∨ F ⊆ Q₂) → x ∉ F → y ∉ F → #F ≤ 2 :=
    fun hsubF hxF hyF ↦ hsubF.elim (fun h1 ↦ card_le_two_of_sdiff_singleton hu hT_eq h1 hxF hyF)
      (fun h2 ↦ card_le_two_of_sdiff_singleton hv hT_eq h2 hxF hyF)
  set ℬ_rem : Finset (Finset α) :=
    (𝔅 0).edges.filter (fun F ↦ z ∈ F ∧ 3 ≤ #F ∧ x ∉ F ∧ y ∉ F)
  have hM_rem : M ∈ ℬ_rem :=
    Finset.mem_filter.mpr ⟨hM, hzM, by omega, hnot_M hx_char, hnot_M hy_char⟩
  have hinj_rem : Set.InjOn (fun F : Finset α ↦ F.erase z) ↑ℬ_rem := fun F₁ h1 F₂ h2 hEq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2; dsimp only at hEq
    rw [← Finset.insert_erase h1.2.1, hEq, Finset.insert_erase h2.2.1]
  let B_new : Mountain α :=
    { edges := ℬ_rem.image (·.erase z)
      two_le_card := fun G hG ↦ by
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
        have := Finset.card_erase_add_one (Finset.mem_filter.mp hF).2.1
        have := (Finset.mem_filter.mp hF).2.2.1; omega
      down_closed := fun G G' hG hsubG h2G' ↦ by
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
        obtain ⟨hF0, hzF, _, hxF, hyF⟩ := Finset.mem_filter.mp hF
        have hzG' : z ∉ G' := fun hz ↦ Finset.notMem_erase z F (hsubG hz)
        have hins : insert z G' ⊆ F :=
          Finset.insert_subset hzF (hsubG.trans (Finset.erase_subset z F))
        have h3_ins : 3 ≤ #(insert z G') := by rw [Finset.card_insert_of_notMem hzG']; omega
        exact Finset.mem_image.mpr ⟨insert z G', Finset.mem_filter.mpr
          ⟨(𝔅 0).down_closed hF0 hins (by omega), Finset.mem_insert_self z G', h3_ins,
            fun hx ↦ hxF (hins hx), fun hy ↦ hyF (hins hy)⟩, Finset.erase_insert hzG'⟩ }
  let B₁' : Mountain α :=
    { edges := (𝔅 0).edges \ ℬ_rem
      two_le_card := fun _ hF ↦ (𝔅 0).two_le_card (Finset.sdiff_subset hF)
      down_closed := fun F' F hF' hsub h2F ↦ by
        obtain ⟨hF'0, hF'_nrem⟩ := Finset.mem_sdiff.mp hF'
        refine Finset.mem_sdiff.mpr ⟨(𝔅 0).down_closed hF'0 hsub h2F, fun hF_rem ↦ ?_⟩
        obtain ⟨_, hzF, h3F, hxF, hyF⟩ := Finset.mem_filter.mp hF_rem
        have hxyF' : x ∈ F' ∨ y ∈ F' := by
          by_contra hno_xy; push Not at hno_xy
          exact hF'_nrem (Finset.mem_filter.mpr
            ⟨hF'0, hsub hzF, h3F.trans (Finset.card_le_card hsub), hno_xy.1, hno_xy.2⟩)
        have := hle2_of_avoid (hxyF'.elim
          (fun hxF' ↦ (hx_char F' hF'0 hxF').imp hsub.trans hsub.trans)
          (fun hyF' ↦ (hy_char F' hF'0 hyF').imp hsub.trans hsub.trans)) hxF hyF
        omega }
  have hB_new_card : #B_new.edges = #ℬ_rem := Finset.card_image_of_injOn hinj_rem
  have hB₁'_add_new : #B₁'.edges + #B_new.edges = #(𝔅 0).edges :=
    hB_new_card ▸ Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  let 𝔅' : Fin (t + 1) → Mountain α :=
    Fin.lastCases B_new (fun τ : Fin t ↦ if τ = 0 then B₁' else 𝔅 τ)
  have h0_cast : (0 : Fin t).castSucc = (0 : Fin (t + 1)) := Fin.ext (by simp)
  have h𝔅'_zero : 𝔅' 0 = B₁' := by
    change Fin.lastCases B_new _ 0 = B₁'; rw [← h0_cast, Fin.lastCases_castSucc]; simp
  have hvalid' : IsBeyondValid V 𝔅' f g h := by
    rw [isBeyondValid_def]; refine ⟨fun σ F hF ↦ ?_, fun σ hσ0 F hF ↦ ?_, fun w hwV ↦ ?_⟩
    · refine σ.lastCases (fun hFB ↦ ?_) (fun τ hFB ↦ ?_) hF
      · simp only [Fin.lastCases_last, 𝔅'] at hFB; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hFB
        exact (Finset.erase_subset z G).trans (hvalid.subset_of_mem 0 (Finset.mem_filter.mp hG).1)
      · simp only [Fin.lastCases_castSucc, 𝔅'] at hFB; split_ifs at hFB with hτ0
        · exact hvalid.subset_of_mem 0 (Finset.sdiff_subset hFB)
        · exact hvalid.subset_of_mem τ hFB
    · refine σ.lastCases (fun _ hFB ↦ ?_) (fun τ hne0 hFB ↦ ?_) hσ0 hF
      · simp only [Fin.lastCases_last, 𝔅'] at hFB; obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hFB
        obtain ⟨hG0, hzG, _⟩ := Finset.mem_filter.mp hG
        have := Finset.card_erase_add_one hzG; have := hcard4 hG0; omega
      · have hτ0 : τ ≠ 0 := fun hEq ↦ hne0 (hEq ▸ h0_cast)
        simp only [Fin.lastCases_castSucc, hτ0, ↓reduceIte, 𝔅'] at hFB
        exact hvalid.card_le_three hτ0 hFB
    · rcases eq_or_ne w z with rfl | hwz
      · have hc := Finset.card_le_card (s := subEdgesThrough Q₁ w ∪ subEdgesThrough Q₂ w)
          (t := B₁'.edges.filter (w ∈ ·)) fun F hF ↦ by
            have hFQ := (Finset.mem_union.mp hF).imp
              (fun h1 ↦ (mem_subEdgesThrough.mp h1).1) (fun h2 ↦ (mem_subEdgesThrough.mp h2).1)
            obtain ⟨hF0, hwF⟩ := Finset.mem_filter.mp (Finset.union_subset
              (subEdgesThrough_subset_filter hQ₁.1 w) (subEdgesThrough_subset_filter hQ₂.1 w) hF)
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hF0, fun hrem ↦ ?_⟩, hwF⟩
            obtain ⟨_, _, h3F, hxF, hyF⟩ := Finset.mem_filter.mp hrem
            have := hle2_of_avoid hFQ hxF hyF; omega
        have hu' := card_subEdgesThrough_union hQ₁.2 hQ₂.2 hz_int; rw [hinter] at hu'
        rw [← Mountain.degree_def] at hc
        have hd0_le := degree_le_sum 𝔅' 0 w; rw [h𝔅'_zero] at hd0_le; omega
      · have hnew_eq : B_new.degree w = #(ℬ_rem.filter (w ∈ ·)) := by
          rw [Mountain.degree_def, Finset.filter_image,
            show ℬ_rem.filter (fun F ↦ w ∈ F.erase z) = ℬ_rem.filter (w ∈ ·) from
              Finset.filter_congr fun _ _ ↦ Finset.mem_erase.trans (and_iff_right hwz)]
          exact Finset.card_image_of_injOn
            (hinj_rem.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        have hdeg_pres : B₁'.degree w + B_new.degree w = (𝔅 0).degree w := by
          rw [hnew_eq, Mountain.degree_def, Mountain.degree_def, show B₁'.edges.filter (w ∈ ·) =
              ((𝔅 0).edges.filter (w ∈ ·)) \ (ℬ_rem.filter (w ∈ ·)) by
            ext F; simp only [B₁', Finset.mem_filter, Finset.mem_sdiff]; tauto]
          exact Finset.card_sdiff_add_card_eq_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have hup := sum_fin_lastCases (fun M ↦ M.degree w) 𝔅 B₁' B_new
        change (∑ σ : Fin (t + 1), (𝔅' σ).degree w) + _ = _ at hup
        have h11 := hvalid.2.2 w hwV; omega
  have hlt0 : #(𝔅' 0).edges < #(𝔅 0).edges := by
    rw [h𝔅'_zero]; have : 1 ≤ #B_new.edges := hB_new_card ▸ Finset.card_pos.mpr ⟨M, hM_rem⟩; omega
  have hobj_ge := hmin V 𝔅' f g h hvalid' (Or.inl hlt0)
  have hsum_edges_r : ∑ σ : Fin (t + 1), (#(𝔅' σ).edges : ℝ) = ∑ τ : Fin t, (#(𝔅 τ).edges : ℝ) := by
    have hup := sum_fin_lastCases (fun M ↦ #M.edges) 𝔅 B₁' B_new
    change (∑ σ : Fin (t + 1), #(𝔅' σ).edges) + _ = _ at hup
    exact_mod_cast (by omega : ∑ σ : Fin (t + 1), #(𝔅' σ).edges = ∑ τ : Fin t, #(𝔅 τ).edges)
  rw [beyondObjective_def] at hobj_ge hcontra; linarith

/-- In any minimal counterexample `(V, 𝔅, f, g, h)` violating `(53 / 10) * #V ≤ Ω`, any two
distinct quadruples in the primary mountain `𝔅 0` intersect in at most one vertex. -/
theorem card_inter_le_one_of_isQuadruple
    (hvalid : IsBeyondValid V 𝔅 f g h) (hmin : IsBeyondMinimal V 𝔅 f g h)
    (hcontra : beyondObjective V 𝔅 f g h < (53 : ℝ) / 10 * (#V : ℝ))
    {Q₁ Q₂ : Finset α} (hQ₁ : IsQuadruple (𝔅 0) Q₁) (hQ₂ : IsQuadruple (𝔅 0) Q₂)
    (hne : Q₁ ≠ Q₂) : #(Q₁ ∩ Q₂) ≤ 1 := by
  by_contra hgt1
  have hle4 : #(Q₁ ∩ Q₂) ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hQ₁.2
  have hne4 : #(Q₁ ∩ Q₂) ≠ 4 := fun h4 ↦ hne <|
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hQ₁.2, h4])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hQ₂.2, h4]))
  have hne2 := not_card_inter_eq_two hvalid hmin hcontra hQ₁ hQ₂
  have hinter : #(Q₁ ∩ Q₂) = 3 := by omega
  have hex1 : ∀ (A B : Finset α), B ⊆ A → #A = #B + 1 → ∃ q, A \ B = {q} := fun _ _ hAB _ ↦
    Finset.card_eq_one.mp (by have := Finset.card_sdiff_add_card_eq_card hAB; omega)
  obtain ⟨u, hu⟩ := hex1 Q₁ (Q₁ ∩ Q₂) Finset.inter_subset_left (by rw [hQ₁.2, hinter])
  obtain ⟨v, hv⟩ := hex1 Q₂ (Q₁ ∩ Q₂) Finset.inter_subset_right (by rw [hQ₂.2, hinter])
  have h3_Q₁ := three_le_filter_beyondStarDeg_eq_eleven hvalid hmin hcontra 0 hQ₁.1
    (hQ₁.maximal fun _ hF ↦ card_le_four_of_mem_first hvalid hmin hcontra hF)
  let S₁₁ : Finset α := (Q₁ ∩ Q₂).filter (fun w ↦ beyondStarDeg 𝔅 f g h w = 11)
  have hQ₁_filt_sub : Q₁.filter (fun w ↦ beyondStarDeg 𝔅 f g h w = 11) ⊆ insert u S₁₁ :=
    fun w hw ↦ (em (w ∈ Q₁ ∩ Q₂)).elim
      (fun hi ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hw).2⟩))
      fun hi ↦ Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hi⟩)
        ▸ Finset.mem_insert_self u S₁₁
  have h2_S₁₁ : 2 ≤ #S₁₁ := by
    have := (Finset.card_le_card hQ₁_filt_sub).trans (Finset.card_insert_le u S₁₁); omega
  obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq h2_S₁₁
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP₂_card
  have hxy_int : {x, y} ⊆ Q₁ ∩ Q₂ := hP₂_sub.trans (Finset.filter_subset _ _)
  have hx11 := (Finset.mem_filter.mp (hP₂_sub (Finset.mem_insert_self x {y}))).2
  have hy11 :=
    (Finset.mem_filter.mp (hP₂_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
  obtain ⟨z, hz⟩ := hex1 (Q₁ ∩ Q₂) {x, y} hxy_int (by rw [Finset.card_pair hxy, hinter])
  have hT_eq : Q₁ ∩ Q₂ = {x, y, z} := by
    rw [← Finset.sdiff_union_of_subset hxy_int, hz]
    ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hz_int : z ∈ Q₁ ∩ Q₂ := by simp [hT_eq]
  have hz11_le := hvalid.eleven_le_starDeg
    (hvalid.subset_of_mem 0 hQ₁.1 (Finset.mem_inter.mp hz_int).1)
  by_cases hz11 : beyondStarDeg 𝔅 f g h z = 11
  · refine case_one_contra hvalid hmin hcontra hQ₁ hQ₂ hinter hu hv fun w hw ↦ ?_
    rcases Finset.mem_insert.mp (hT_eq ▸ hw) with rfl | hw
    · exact hx11
    · exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hy11)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hz11)
  · exact case_two_contra hvalid hmin hcontra hQ₁ hQ₂ hinter hu hv hT_eq hx11 hy11 (by omega)

end CounterexampleAnalysis

end Papers.arxiv_2501_01294
