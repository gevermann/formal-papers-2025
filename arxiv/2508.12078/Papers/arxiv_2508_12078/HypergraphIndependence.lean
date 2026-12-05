module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.EdgeCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2508_12078.DobrushinZeroFreeness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Application to Hypergraph Independence Polynomials

Formalization of Section 5 (lines 612–667) of Jan Philipp Neumann, *A Multi-Body
Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): pure hard-core interactions and
hypergraphs, the hypergraph independence polynomial, minimal-edge invariance, Galvin et al.'s
criterion, and the optimality of $r = (\Delta + 1)^{-1}$.

## Main declarations

- `IsHardCoreInteraction`, `interactionToHypergraph`, `hardCoreInteraction`, `hypergraphIndepPoly`,
  `partitionFunction_hardCoreInteraction_eq_indepPoly`, `minimalNonemptySubhypergraph`,
  `hypergraphIndepPoly_eq_of_minimalNonempty_subset`, `hypergraphIndepPoly_minimal_edges`.
- `dobrushinFactor_hardCore_of_notMem`, `dobrushinFactor_hardCore_const`, `galvin_et_al_criterion`,
  `r_mul_one_sub_r_pow_antitone`, `r_mul_one_sub_r_pow_le_optimal`, `sSup_r_mul_one_sub_r_pow`,
  `galvin_et_al_uniform_criterion`.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  Section 5 (lines 612–667), covering `\label{cor:galvin-et-al}` and the optimality remark.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Hard-core interactions, associated hypergraphs, and independence polynomials -/

section HardCoreHypergraph

variable {𝕏 : Type*}

/-- A multi-body interaction $W : \mathrm{Finset}\,\mathbb{X} \to \mathbb{C}$ is a *pure hard-core
interaction* if it takes only the values $0$ and $1$. -/
def IsHardCoreInteraction (W : Finset 𝕏 → ℂ) : Prop :=
  ∀ X : Finset 𝕏, W X = 0 ∨ W X = 1

/-- Definitional unfolding of `IsHardCoreInteraction`. -/
lemma isHardCoreInteraction_def (W : Finset 𝕏 → ℂ) :
    IsHardCoreInteraction W ↔ ∀ X : Finset 𝕏, W X = 0 ∨ W X = 1 := Iff.rfl

/-- For a pure hard-core interaction, $W(X) = 0 \iff W(X) \neq 1$. -/
theorem IsHardCoreInteraction.eq_zero_iff_ne_one {W : Finset 𝕏 → ℂ}
    (hW : IsHardCoreInteraction W) {X : Finset 𝕏} : W X = 0 ↔ W X ≠ 1 := by
  rcases hW X with h | h <;> simp [h]

/-- Hypergraph $\mathfrak{h} := \{e \Subset \mathbb{X} \mid W(e) \neq 1\}$ associated with a
multi-body interaction $W$, viewed as a spanning `Hypergraph 𝕏`. -/
def interactionToHypergraph (W : Finset 𝕏 → ℂ) : Hypergraph 𝕏 where
  vertexSet := Set.univ
  edgeSet := {s : Set 𝕏 | ∃ e : Finset 𝕏, (e : Set 𝕏) = s ∧ W e ≠ 1}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `interactionToHypergraph W` is `Set.univ`. -/
@[simp]
theorem interactionToHypergraph_vertexSet (W : Finset 𝕏 → ℂ) :
    (interactionToHypergraph W).vertexSet = Set.univ := by rfl

/-- Membership characterization for edges of `interactionToHypergraph W`. -/
@[simp]
theorem mem_interactionToHypergraph_edgeSet_iff {W : Finset 𝕏 → ℂ} {s : Set 𝕏} :
    s ∈ (interactionToHypergraph W).edgeSet ↔ ∃ e : Finset 𝕏, (e : Set 𝕏) = s ∧ W e ≠ 1 := by rfl

/-- Membership of a finite subset `e : Finset 𝕏` as a hyperedge of `interactionToHypergraph W`. -/
theorem coe_mem_interactionToHypergraph_edgeSet_iff {W : Finset 𝕏 → ℂ} {e : Finset 𝕏} :
    (e : Set 𝕏) ∈ (interactionToHypergraph W).edgeSet ↔ W e ≠ 1 := by
  refine ⟨?_, fun hW ↦ ⟨e, rfl, hW⟩⟩
  rintro ⟨f, hf, hW⟩; rwa [← Finset.coe_injective hf]

/-- Membership characterization for incident edges of `interactionToHypergraph W`. -/
theorem mem_interactionToHypergraph_incEdges_iff {W : Finset 𝕏 → ℂ} {x : 𝕏} {s : Set 𝕏} :
    s ∈ (interactionToHypergraph W).incEdges x ↔
      ∃ e : Finset 𝕏, (e : Set 𝕏) = s ∧ x ∈ e ∧ W e ≠ 1 := by
  simp only [Hypergraph.mem_incEdges_iff, mem_interactionToHypergraph_edgeSet_iff]
  constructor
  · rintro ⟨⟨e, rfl, hW⟩, hx⟩; exact ⟨e, rfl, hx, hW⟩
  · rintro ⟨e, rfl, hx, hW⟩; exact ⟨⟨e, rfl, hW⟩, hx⟩

/-- Every hyperedge of `interactionToHypergraph W` is finite. -/
theorem interactionToHypergraph_hasFiniteEdges (W : Finset 𝕏 → ℂ) :
    (interactionToHypergraph W).HasFiniteEdges := by
  rw [Hypergraph.hasFiniteEdges_iff]; rintro s ⟨e, rfl, -⟩; exact e.finite_toSet

/-- For a pure hard-core interaction, edges of `interactionToHypergraph W` are characterized by
$W(e) = 0$. -/
theorem IsHardCoreInteraction.mem_interactionToHypergraph_edgeSet_iff {W : Finset 𝕏 → ℂ}
    (hW : IsHardCoreInteraction W) {s : Set 𝕏} :
    s ∈ (interactionToHypergraph W).edgeSet ↔ ∃ e : Finset 𝕏, (e : Set 𝕏) = s ∧ W e = 0 := by
  simp [hW.eq_zero_iff_ne_one]

/-- Pure hard-core interaction associated with a hypergraph `H : Hypergraph 𝕏`: assigns `0` to
finite hyperedges `e ∈ E(H)` and `1` to all other finite subsets of `𝕏`. -/
noncomputable def hardCoreInteraction (H : Hypergraph 𝕏) (e : Finset 𝕏) : ℂ := by
  classical exact if (e : Set 𝕏) ∈ H.edgeSet then 0 else 1

/-- Definitional unfolding of `hardCoreInteraction`. -/
lemma hardCoreInteraction_def (H : Hypergraph 𝕏) (e : Finset 𝕏) :
    hardCoreInteraction H e = by classical exact if (e : Set 𝕏) ∈ H.edgeSet then 0 else 1 := by rfl

/-- `hardCoreInteraction H e = 0` if and only if `(e : Set 𝕏) ∈ H.edgeSet`. -/
@[simp]
theorem hardCoreInteraction_eq_zero_iff {H : Hypergraph 𝕏} {e : Finset 𝕏} :
    hardCoreInteraction H e = 0 ↔ (e : Set 𝕏) ∈ H.edgeSet := by
  classical rw [hardCoreInteraction_def]; split_ifs with he <;> simp [he]

/-- `hardCoreInteraction H e = 1` if and only if `(e : Set 𝕏) ∉ H.edgeSet`. -/
@[simp]
theorem hardCoreInteraction_eq_one_iff {H : Hypergraph 𝕏} {e : Finset 𝕏} :
    hardCoreInteraction H e = 1 ↔ (e : Set 𝕏) ∉ H.edgeSet := by
  classical rw [hardCoreInteraction_def]; split_ifs with he <;> simp [he]

/-- `hardCoreInteraction H` is a pure hard-core interaction. -/
theorem isHardCoreInteraction_hardCoreInteraction (H : Hypergraph 𝕏) :
    IsHardCoreInteraction (hardCoreInteraction H) := fun e ↦ by
  by_cases he : (e : Set 𝕏) ∈ H.edgeSet
  · exact Or.inl (hardCoreInteraction_eq_zero_iff.mpr he)
  · exact Or.inr (hardCoreInteraction_eq_one_iff.mpr he)

/-- Round-trip identity: `interactionToHypergraph (hardCoreInteraction H) = H` for every spanning
hypergraph `H` with finite hyperedges. -/
theorem interactionToHypergraph_hardCoreInteraction {H : Hypergraph 𝕏}
    (hV : H.vertexSet = Set.univ) (hfin : H.HasFiniteEdges) :
    interactionToHypergraph (hardCoreInteraction H) = H := by
  cases H with
  | mk V E hsub =>
    simp only [interactionToHypergraph, Hypergraph.mk.injEq]
    refine ⟨hV.symm, ?_⟩
    ext s; simp only [Set.mem_ofPred_eq, ne_eq, hardCoreInteraction_eq_one_iff, not_not]
    refine ⟨fun ⟨_, hEq, he⟩ ↦ hEq ▸ he, fun hs ↦ ?_⟩
    have hsf : s.Finite := hfin.finite_of_mem hs
    exact ⟨hsf.toFinset, hsf.coe_toFinset, by rwa [hsf.coe_toFinset]⟩

/-- Round-trip identity: `hardCoreInteraction (interactionToHypergraph W) = W` for every pure
hard-core interaction `W`. -/
theorem hardCoreInteraction_interactionToHypergraph {W : Finset 𝕏 → ℂ}
    (hW : IsHardCoreInteraction W) :
    hardCoreInteraction (interactionToHypergraph W) = W := by
  funext e
  rcases hW e with h0 | h1
  · rw [h0, hardCoreInteraction_eq_zero_iff, coe_mem_interactionToHypergraph_edgeSet_iff, h0]
    exact zero_ne_one
  · rw [h1, hardCoreInteraction_eq_one_iff, coe_mem_interactionToHypergraph_edgeSet_iff, h1]; simp

/-- Hypergraph independence polynomial over a finite reference volume $\Lambda \Subset \mathbb{X}$:
$$Z(\Lambda) = \sum_{X \subseteq \Lambda} z^X \mathbf{1}_{\{\forall e \in \mathfrak{h} \setminus
\{\varnothing\} : e \not\subseteq X\}}.$$ -/
noncomputable def hypergraphIndepPoly (z : 𝕏 → ℂ) (H : Hypergraph 𝕏) (Λ : Finset 𝕏) : ℂ := by
  classical
  exact ∑ X ∈ Λ.powerset,
    if ∀ e ∈ H.edgeSet, e ≠ ∅ → ¬ e ⊆ (X : Set 𝕏) then monomialWeight z X else 0

/-- Definitional unfolding of `hypergraphIndepPoly`. -/
lemma hypergraphIndepPoly_def (z : 𝕏 → ℂ) (H : Hypergraph 𝕏) (Λ : Finset 𝕏) :
    hypergraphIndepPoly z H Λ = by
      classical
      exact ∑ X ∈ Λ.powerset,
        if ∀ e ∈ H.edgeSet, e ≠ ∅ → ¬ e ⊆ (X : Set 𝕏) then monomialWeight z X else 0 := by rfl

/-- The grand partition function of `hardCoreInteraction H` equals the hypergraph independence
polynomial `hypergraphIndepPoly z H Λ` (valid for all `H : Hypergraph 𝕏`). -/
theorem partitionFunction_hardCoreInteraction_eq_indepPoly (z : 𝕏 → ℂ) (H : Hypergraph 𝕏)
    (Λ : Finset 𝕏) :
    partitionFunction z (hardCoreInteraction H) Λ = hypergraphIndepPoly z H Λ := by
  classical
  rw [partitionFunction_def, hypergraphIndepPoly_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  split_ifs with hind
  · have hbf : boltzmannFactor (hardCoreInteraction H) X = 1 := by
      rw [boltzmannFactor_def]
      refine Finset.prod_eq_one fun S hS ↦ ?_
      have hmem := Finset.mem_filter.mp hS
      exact hardCoreInteraction_eq_one_iff.mpr fun he ↦
        hind (S : Set 𝕏) he (Finset.coe_nonempty.mpr hmem.2).ne_empty
          (Finset.coe_subset.mpr (Finset.mem_powerset.mp hmem.1))
    rw [hbf, mul_one]
  · push Not at hind
    obtain ⟨e, he, hne, heX⟩ := hind
    have hbf : boltzmannFactor (hardCoreInteraction H) X = 0 := by
      rw [boltzmannFactor_def]
      have hef : e.Finite := X.finite_toSet.subset heX
      obtain ⟨y, hy⟩ := hne
      refine Finset.prod_eq_zero (i := hef.toFinset) ?_ ?_
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr fun u hu ↦ Finset.mem_coe.mp (heX (hef.mem_toFinset.mp hu)),
            ⟨y, hef.mem_toFinset.mpr hy⟩⟩
      · rwa [hardCoreInteraction_eq_zero_iff, hef.coe_toFinset]
    rw [hbf, mul_zero]

/-- Subhypergraph retaining only the inclusion-minimal edges of $E(H) \setminus \{\varnothing\}$. -/
def minimalNonemptySubhypergraph (H : Hypergraph 𝕏) : Hypergraph 𝕏 where
  vertexSet := H.vertexSet
  edgeSet := {e ∈ H.edgeSet | Minimal (fun s : Set 𝕏 ↦ s ∈ H.edgeSet ∧ s ≠ ∅) e}
  subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ H.subset_vertexSet_of_mem_edgeSet he.1

/-- Edge set of `minimalNonemptySubhypergraph H`. -/
theorem minimalNonemptySubhypergraph_edgeSet (H : Hypergraph 𝕏) :
    (minimalNonemptySubhypergraph H).edgeSet =
      {e ∈ H.edgeSet | Minimal (fun s : Set 𝕏 ↦ s ∈ H.edgeSet ∧ s ≠ ∅) e} := by
  rfl

/-- Remark (Section 5, lines 626–628): removing any collection of empty or non-minimal nonempty
edges from `H` leaves the hypergraph independence polynomial unchanged. -/
theorem hypergraphIndepPoly_eq_of_minimalNonempty_subset (z : 𝕏 → ℂ) {H H' : Hypergraph 𝕏}
    (hmin : (minimalNonemptySubhypergraph H).edgeSet ⊆ H'.edgeSet)
    (hsub : H'.edgeSet ⊆ H.edgeSet) (Λ : Finset 𝕏) :
    hypergraphIndepPoly z H' Λ = hypergraphIndepPoly z H Λ := by
  classical
  rw [hypergraphIndepPoly_def, hypergraphIndepPoly_def]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hiff : (∀ e ∈ H'.edgeSet, e ≠ ∅ → ¬ e ⊆ (X : Set 𝕏)) ↔
      (∀ e ∈ H.edgeSet, e ≠ ∅ → ¬ e ⊆ (X : Set 𝕏)) := by
    refine ⟨fun h' e he hne heX ↦ ?_, fun h e he hne heX ↦ h e (hsub he) hne heX⟩
    let S : Finset (Finset 𝕏) :=
      X.powerset.filter fun F ↦ (F : Set 𝕏) ∈ H.edgeSet ∧ F.Nonempty
    have hSne : S.Nonempty := by
      have hef : e.Finite := X.finite_toSet.subset heX
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact ⟨hef.toFinset, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr fun u hu ↦ Finset.mem_coe.mp (heX (hef.mem_toFinset.mp hu)),
          by rwa [hef.coe_toFinset], ⟨y, hef.mem_toFinset.mpr hy⟩⟩⟩
    obtain ⟨F₀, hF₀S, hF₀min⟩ := Finset.exists_min_image S Finset.card hSne
    have hF₀mem := Finset.mem_filter.mp hF₀S
    have hF₀E : (F₀ : Set 𝕏) ∈ H.edgeSet := hF₀mem.2.1
    have hF₀ne : (F₀ : Set 𝕏) ≠ ∅ := (Finset.coe_nonempty.mpr hF₀mem.2.2).ne_empty
    have hF₀X : (F₀ : Set 𝕏) ⊆ (X : Set 𝕏) :=
      Finset.coe_subset.mpr (Finset.mem_powerset.mp hF₀mem.1)
    have hF₀minimal : Minimal (fun s : Set 𝕏 ↦ s ∈ H.edgeSet ∧ s ≠ ∅) (F₀ : Set 𝕏) := by
      refine ⟨⟨hF₀E, hF₀ne⟩, fun f ⟨hfE, hfne⟩ hfle ↦ ?_⟩
      have hff : f.Finite := F₀.finite_toSet.subset hfle
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hfne
      have hsub_fin : hff.toFinset ⊆ F₀ := fun u hu ↦
        Finset.mem_coe.mp (hfle (hff.mem_toFinset.mp hu))
      have hfS : hff.toFinset ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hsub_fin.trans (Finset.mem_powerset.mp hF₀mem.1)),
          by rwa [hff.coe_toFinset], ⟨y, hff.mem_toFinset.mpr hy⟩⟩
      have hEq : hff.toFinset = F₀ :=
        Finset.eq_of_subset_of_card_le hsub_fin (hF₀min hff.toFinset hfS)
      rw [← hff.coe_toFinset, hEq]
    have hF₀min_mem : (F₀ : Set 𝕏) ∈ (minimalNonemptySubhypergraph H).edgeSet := by
      rw [minimalNonemptySubhypergraph_edgeSet]; exact ⟨hF₀E, hF₀minimal⟩
    exact h' (F₀ : Set 𝕏) (hmin hF₀min_mem) hF₀ne hF₀X
  simp [hiff]

/-- In particular, restricting `H` to `minimalNonemptySubhypergraph H` preserves the independence
polynomial. -/
theorem hypergraphIndepPoly_minimal_edges (z : 𝕏 → ℂ) (H : Hypergraph 𝕏) (Λ : Finset 𝕏) :
    hypergraphIndepPoly z (minimalNonemptySubhypergraph H) Λ = hypergraphIndepPoly z H Λ :=
  hypergraphIndepPoly_eq_of_minimalNonempty_subset z Set.Subset.rfl
    (by rw [minimalNonemptySubhypergraph_edgeSet]; exact fun _ he ↦ he.1) Λ

end HardCoreHypergraph

/-! ### Corollary `cor:galvin-et-al` (Galvin et al., Theorem 10) and optimality remark -/

section GalvinEtAl

variable {𝕏 : Type*}

/-- For a non-edge `X ∉ E(H)`, the Dobrushin--Sokal factor of `hardCoreInteraction H` equals `1`. -/
theorem dobrushinFactor_hardCore_of_notMem {H : Hypergraph 𝕏} {X : Finset 𝕏}
    (hX : (X : Set 𝕏) ∉ H.edgeSet) (α : 𝕏 → ℝ) (x : 𝕏) :
    dobrushinFactor (hardCoreInteraction H) α x X = 1 := by
  rw [dobrushinFactor_def]
  exact dobrushinFactorOn_of_eq_one (hardCoreInteraction_eq_one_iff.mpr hX) α _

/-- For a non-singleton edge `X ∈ E(H)` containing `x` and constant parameter `α ≡ a ∈ [0, 1]`,
the Dobrushin--Sokal factor of `hardCoreInteraction H` equals `1 + a`. -/
theorem dobrushinFactor_hardCore_const {H : Hypergraph 𝕏} {x : 𝕏} {X : Finset 𝕏}
    (hX : (X : Set 𝕏) ∈ H.edgeSet) (hxX : x ∈ X) (hne : X ≠ {x})
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    dobrushinFactor (hardCoreInteraction H) (fun _ ↦ a) x X = 1 + a := by
  classical
  have hW0 : hardCoreInteraction H X = 0 := hardCoreInteraction_eq_zero_iff.mpr hX
  have hX'ne : (@Finset.erase 𝕏 (Classical.decEq 𝕏) X x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hins := @Finset.insert_erase 𝕏 (Classical.decEq 𝕏) X x hxX
    rw [hemp] at hins; exact hne hins.symm
  refine le_antisymm ?_ ?_
  · rw [dobrushinFactor_le_iff]
    refine ⟨by simp [hW0]; linarith, fun S _ hSne ↦ ?_⟩
    rw [hW0, zero_sub, norm_neg, norm_one, one_mul, monomialWeight_const]
    have hpow : a ^ #S ≤ a := by
      simpa using pow_le_pow_of_le_one ha0 ha1 (Finset.one_le_card.mpr hSne)
    linarith
  · obtain ⟨y, hy⟩ := hX'ne
    have h1 := one_add_norm_sub_one_mul_le_dobrushinFactorOn (hardCoreInteraction H) (fun _ ↦ a)
      X (@Finset.erase 𝕏 (Classical.decEq 𝕏) X x) (Finset.singleton_subset_iff.mpr hy)
      (Finset.singleton_nonempty y)
    rwa [← dobrushinFactor_def, hW0, zero_sub, norm_neg, norm_one, one_mul,
      monomialWeight_singleton] at h1

/-- Upper bound on `dobrushinProd` for a hard-core interaction with constant radius `r ∈ [0, 1/2]`:
if `{x} ∉ E(H)` and `H.incEdges x` is finite, then
$\prod_{X \in \mathbf{F}(x)} \mathrm{factor}(W, \alpha, x, X) \le (1 - r)^{-\deg_H(x)}$. -/
theorem dobrushinProd_hardCore_const_le {H : Hypergraph 𝕏} {x : 𝕏}
    (hx_not : ({x} : Set 𝕏) ∉ H.edgeSet) (hfin : (H.incEdges x).Finite)
    {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    dobrushinProd (hardCoreInteraction H) (alphaOfRadius fun _ ↦ r) x ≤
      ENNReal.ofReal ((1 - r)⁻¹ ^ H.degree x) := by
  classical
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hα_eq : alphaOfRadius (fun _ : 𝕏 ↦ r) = fun _ ↦ r / (1 - r) :=
    funext fun y ↦ alphaOfRadius_def (fun _ ↦ r) y
  have ha0 : 0 ≤ r / (1 - r) := div_nonneg hr0 h1r_pos.le
  have ha1 : r / (1 - r) ≤ 1 := (div_le_one h1r_pos).mpr (by linarith)
  have h1add : 1 + r / (1 - r) = (1 - r)⁻¹ := by field_simp [h1r_pos.ne']; ring
  have hinv_ge1 : (1 : ℝ) ≤ (1 - r)⁻¹ := by rw [← h1add]; linarith
  have hf1 : ∀ X : {S : Finset 𝕏 // x ∈ S},
      1 ≤ ENNReal.ofReal (dobrushinFactor (hardCoreInteraction H) (alphaOfRadius fun _ ↦ r)
        x X.1) := fun X ↦ by
    by_cases hsing : X.1 = {x}
    · rw [hsing, dobrushinFactor_singleton,
        hardCoreInteraction_eq_one_iff.mpr (by simpa using hx_not)]; simp
    · simpa using ENNReal.ofReal_le_ofReal
        (one_le_dobrushinFactor_of_ne_singleton (hardCoreInteraction H)
          (fun _ ↦ alphaOfRadius_nonneg hr0 hr1) hsing)
  rw [dobrushinProd_def, ennreal_tprod_eq_iSup_of_one_le hf1]
  refine iSup_le fun s ↦ ?_
  let sE : Finset {S : Finset 𝕏 // x ∈ S} := s.filter fun X ↦ (X.1 : Set 𝕏) ∈ H.edgeSet
  have hprod_eq :
      ∏ X ∈ s, ENNReal.ofReal
          (dobrushinFactor (hardCoreInteraction H) (alphaOfRadius fun _ ↦ r) x X.1) =
        ∏ X ∈ sE, ENNReal.ofReal (1 - r)⁻¹ := by
    have hnot :
        ∏ X ∈ s with (X.1 : Set 𝕏) ∉ H.edgeSet, ENNReal.ofReal
          (dobrushinFactor (hardCoreInteraction H) (alphaOfRadius fun _ ↦ r) x X.1) = 1 :=
      Finset.prod_eq_one fun X hX ↦ by
        rw [dobrushinFactor_hardCore_of_notMem (Finset.mem_filter.mp hX).2]; simp
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun X ↦ (X.1 : Set 𝕏) ∈ H.edgeSet),
      hnot, mul_one]
    refine Finset.prod_congr rfl fun X hX ↦ ?_
    have hmemE : (X.1 : Set 𝕏) ∈ H.edgeSet := (Finset.mem_filter.mp hX).2
    have hne : X.1 ≠ {x} := fun hEq ↦ hx_not (by simpa [hEq] using hmemE)
    rw [hα_eq, dobrushinFactor_hardCore_const hmemE X.2 hne ha0 ha1, h1add]
  rw [hprod_eq, Finset.prod_const, ← ENNReal.ofReal_pow (by positivity)]
  have hcard_le : #sE ≤ H.degree x := by
    let g : {S : Finset 𝕏 // x ∈ S} → Set 𝕏 := fun X ↦ (X.1 : Set 𝕏)
    have hsub : g '' (sE : Set {S : Finset 𝕏 // x ∈ S}) ⊆ H.incEdges x := by
      rintro e ⟨X, hX, rfl⟩; exact ⟨(Finset.mem_filter.mp hX).2, X.2⟩
    have hnc : (g '' (sE : Set {S : Finset 𝕏 // x ∈ S})).ncard = #sE := by
      rw [Set.ncard_image_of_injective _ fun _ _ h ↦ Subtype.ext (Finset.coe_injective h),
        Set.ncard_coe_finset]
    rw [Hypergraph.degree_def, ← hnc]; exact Set.ncard_le_ncard hsub hfin
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hinv_ge1 hcard_le)

/-- **Corollary `cor:galvin-et-al` (Galvin et al., Theorem 10)**: let $\Delta \in [1, \infty)$ and
suppose that for every $x \in \mathbb{X}$ with $\{x\} \notin E(H)$, $H.\mathrm{incEdges}\,x$ is
finite, $\deg_H(x) \le \Delta$, and
$\|z(x)\| \le \Delta^{\deg_H(x)} / (\Delta + 1)^{\deg_H(x) + 1}$.
Then `DobrushinSokalCriterion z (hardCoreInteraction H) (fun _ ↦ (Δ + 1)⁻¹)` holds, and for every
finite volume $\Lambda \Subset \mathbb{X}$,
$$0 < \left(\frac{\Delta}{\Delta + 1}\right)^{|\Lambda|} \le \|Z(\Lambda)\|.$$ -/
theorem galvin_et_al_criterion {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hhyp : ∀ x : 𝕏, ({x} : Set 𝕏) ∉ H.edgeSet →
      (H.incEdges x).Finite ∧ (H.degree x : ℝ) ≤ Δ ∧
        ‖z x‖ ≤ Δ ^ (H.degree x) / (Δ + 1) ^ (H.degree x + 1)) :
    DobrushinSokalCriterion z (hardCoreInteraction H) (fun _ ↦ (Δ + 1)⁻¹) ∧
      ∀ Λ : Finset 𝕏,
        0 < (Δ / (Δ + 1)) ^ #Λ ∧ (Δ / (Δ + 1)) ^ #Λ ≤ ‖hypergraphIndepPoly z H Λ‖ := by
  have hΔ1_pos : 0 < Δ + 1 := by linarith
  have hr0 : 0 ≤ (Δ + 1)⁻¹ := inv_nonneg.mpr hΔ1_pos.le
  have hrhalf : (Δ + 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have h1sub : 1 - (Δ + 1)⁻¹ = Δ / (Δ + 1) := by field_simp [hΔ1_pos.ne']; ring
  have hcrit : DobrushinSokalCriterion z (hardCoreInteraction H) (fun _ ↦ (Δ + 1)⁻¹) := by
    rw [dobrushinSokalCriterion_def]
    refine ⟨fun _ ↦ ⟨hr0, by linarith⟩, fun x ↦ ?_⟩
    by_cases hxsing : ({x} : Set 𝕏) ∈ H.edgeSet
    · have hprod0 : dobrushinProd (hardCoreInteraction H)
          (alphaOfRadius fun _ ↦ (Δ + 1)⁻¹) x = 0 := by
        rw [dobrushinProd_def]
        refine tprod_of_exists_eq_zero ⟨⟨{x}, Finset.mem_singleton_self x⟩, ?_⟩
        rw [dobrushinFactor_singleton, hardCoreInteraction_eq_zero_iff.mpr (by simpa using hxsing)]
        simp
      simp [hprod0]
    · obtain ⟨hfin, -, hz⟩ := hhyp x hxsing
      calc ENNReal.ofReal ‖z x‖ *
              dobrushinProd (hardCoreInteraction H) (alphaOfRadius fun _ ↦ (Δ + 1)⁻¹) x
          ≤ ENNReal.ofReal ‖z x‖ * ENNReal.ofReal ((1 - (Δ + 1)⁻¹)⁻¹ ^ H.degree x) :=
            mul_le_mul_right (dobrushinProd_hardCore_const_le hxsing hfin hr0 hrhalf) _
        _ = ENNReal.ofReal (‖z x‖ * ((1 - (Δ + 1)⁻¹)⁻¹ ^ H.degree x)) :=
            (ENNReal.ofReal_mul (norm_nonneg _)).symm
        _ ≤ ENNReal.ofReal (Δ + 1)⁻¹ := ENNReal.ofReal_le_ofReal <| by
            have hrhs : (Δ ^ H.degree x / (Δ + 1) ^ (H.degree x + 1)) *
                ((1 - (Δ + 1)⁻¹)⁻¹ ^ H.degree x) = (Δ + 1)⁻¹ := by
              rw [h1sub, inv_div, div_pow, pow_succ]
              have hΔpos : (0 : ℝ) < Δ := by linarith
              field_simp [hΔpos.ne', hΔ1_pos.ne']
            exact (mul_le_mul_of_nonneg_right hz (by rw [h1sub]; positivity)).trans hrhs.le
  refine ⟨hcrit, fun Λ ↦ ?_⟩
  have hlow := partitionFunction_lower_bound hcrit Λ
  rw [partitionFunction_hardCoreInteraction_eq_indepPoly] at hlow
  simpa [monomialWeight_const, h1sub] using hlow

/-- Monotonicity remark (Section 5, line 663): for every $r \in [0, 1)$, the function
$\Delta \mapsto r (1 - r)^\Delta$ is antitone on $[0, \infty)$. -/
theorem r_mul_one_sub_r_pow_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AntitoneOn (fun Δ : ℝ ↦ r * (1 - r) ^ Δ) (Set.Ici (0 : ℝ)) := fun _ _ _ _ hle ↦
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hr1) (by linarith) hle) hr0

/-- Optimality upper bound (Section 5, lines 664–666): for $\Delta \ge 1$ and $r \in [0, 1/2]$,
$$r (1 - r)^\Delta \le \frac{\Delta^\Delta}{(\Delta + 1)^{\Delta + 1}}.$$ -/
theorem r_mul_one_sub_r_pow_le_optimal {Δ r : ℝ} (hΔ : 1 ≤ Δ) (hr0 : 0 ≤ r) (hrhalf : r ≤ 1 / 2) :
    r * (1 - r) ^ Δ ≤ Δ ^ Δ / (Δ + 1) ^ (Δ + 1) := by
  have hΔpos : 0 < Δ := by linarith
  have hΔ1pos : 0 < Δ + 1 := by linarith
  have ha : 0 ≤ Δ * r := mul_nonneg hΔpos.le hr0
  have hb : 0 ≤ 1 - r := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hΔ1pos.le)
    (div_nonneg hΔpos.le hΔ1pos.le) ha hb (by field_simp [hΔ1pos.ne']; ring)
  rw [show (Δ + 1)⁻¹ * (Δ * r) + Δ / (Δ + 1) * (1 - r) = Δ / (Δ + 1) by
    field_simp [hΔ1pos.ne']; ring] at hamgm
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hamgm hΔ1pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, inv_mul_cancel₀ hΔ1pos.ne', Real.rpow_one,
    div_mul_cancel₀ _ hΔ1pos.ne', Real.div_rpow hΔpos.le hΔ1pos.le,
    Real.rpow_add_one hΔpos.ne'] at hpow
  exact le_of_mul_le_mul_left (by
    calc Δ * (r * (1 - r) ^ Δ) = Δ * r * (1 - r) ^ Δ := by ring
      _ ≤ Δ ^ Δ * Δ / (Δ + 1) ^ (Δ + 1) := hpow
      _ = Δ * (Δ ^ Δ / (Δ + 1) ^ (Δ + 1)) := by ring) hΔpos

/-- Value at $r = (\Delta + 1)^{-1}$ (Section 5, line 665):
$$(\Delta + 1)^{-1} \bigl(1 - (\Delta + 1)^{-1}\bigr)^\Delta =
\frac{\Delta^\Delta}{(\Delta + 1)^{\Delta + 1}}.$$ -/
theorem r_mul_one_sub_r_pow_at_optimal {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    (Δ + 1)⁻¹ * (1 - (Δ + 1)⁻¹) ^ Δ = Δ ^ Δ / (Δ + 1) ^ (Δ + 1) := by
  have hΔpos : 0 < Δ := by linarith
  have hΔ1pos : 0 < Δ + 1 := by linarith
  rw [show 1 - (Δ + 1)⁻¹ = Δ / (Δ + 1) by field_simp [hΔ1pos.ne']; ring,
    Real.div_rpow hΔpos.le hΔ1pos.le, Real.rpow_add_one hΔ1pos.ne']
  field_simp [hΔ1pos.ne']

/-- Exact supremum identity (Section 5, line 665): for every $\Delta \ge 1$,
$$\sup\{r(1 - r)^\Delta \mid r \in [0, 1/2]\} = \frac{\Delta^\Delta}{(\Delta + 1)^{\Delta + 1}}.$$
-/
theorem sSup_r_mul_one_sub_r_pow {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    sSup ((fun r : ℝ ↦ r * (1 - r) ^ Δ) '' Set.Icc (0 : ℝ) (1 / 2)) =
      Δ ^ Δ / (Δ + 1) ^ (Δ + 1) := by
  have hΔ1pos : 0 < Δ + 1 := by linarith
  have hopt_mem : (Δ + 1)⁻¹ ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨inv_nonneg.mpr hΔ1pos.le, by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)⟩
  have hub : ∀ y ∈ (fun r : ℝ ↦ r * (1 - r) ^ Δ) '' Set.Icc (0 : ℝ) (1 / 2),
      y ≤ Δ ^ Δ / (Δ + 1) ^ (Δ + 1) := by
    rintro y ⟨r, ⟨hr0, hrhalf⟩, rfl⟩; exact r_mul_one_sub_r_pow_le_optimal hΔ hr0 hrhalf
  refine le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem _ hopt_mem⟩ hub) ?_
  rw [← r_mul_one_sub_r_pow_at_optimal hΔ]
  exact le_csSup ⟨_, hub⟩ (Set.mem_image_of_mem _ hopt_mem)

/-- Uniform-bound form of Corollary `cor:galvin-et-al` (Galvin et al., Theorem 1): under
$\deg_H(x) \le \Delta$ and the uniform activity bound
$\|z(x)\| \le \Delta^\Delta / (\Delta + 1)^{\Delta + 1}$ for all $x$ with $\{x\} \notin E(H)$,
the same Dobrushin--Sokal criterion and lower bound hold. -/
theorem galvin_et_al_uniform_criterion {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hhyp : ∀ x : 𝕏, ({x} : Set 𝕏) ∉ H.edgeSet →
      (H.incEdges x).Finite ∧ (H.degree x : ℝ) ≤ Δ ∧
        ‖z x‖ ≤ Δ ^ Δ / (Δ + 1) ^ (Δ + 1)) :
    DobrushinSokalCriterion z (hardCoreInteraction H) (fun _ ↦ (Δ + 1)⁻¹) ∧
      ∀ Λ : Finset 𝕏,
        0 < (Δ / (Δ + 1)) ^ #Λ ∧ (Δ / (Δ + 1)) ^ #Λ ≤ ‖hypergraphIndepPoly z H Λ‖ := by
  have hΔ1pos : 0 < Δ + 1 := by linarith
  refine galvin_et_al_criterion hΔ fun x hx ↦ ?_
  obtain ⟨hfin, hdeg, hz⟩ := hhyp x hx
  refine ⟨hfin, hdeg, hz.trans ?_⟩
  rw [← r_mul_one_sub_r_pow_at_optimal hΔ]
  have hanti : (Δ + 1)⁻¹ * (1 - (Δ + 1)⁻¹) ^ Δ ≤ (Δ + 1)⁻¹ * (1 - (Δ + 1)⁻¹) ^ (H.degree x : ℝ) :=
    r_mul_one_sub_r_pow_antitone (inv_nonneg.mpr hΔ1pos.le)
      (by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith))
      (Set.mem_Ici.mpr (Nat.cast_nonneg _)) (Set.mem_Ici.mpr (by linarith)) hdeg
  refine hanti.trans_eq ?_
  rw [Real.rpow_natCast, show 1 - (Δ + 1)⁻¹ = Δ / (Δ + 1) by field_simp [hΔ1pos.ne']; ring,
    div_pow, pow_succ]
  field_simp [hΔ1pos.ne']

end GalvinEtAl

end Papers.arxiv_2508_12078
