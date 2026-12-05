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

public import Papers.arxiv_2508_12078.HypergraphIndependence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card

/-!
# Bencs--Buys Zero-Free Region Refinement for Hypergraph Independence Polynomials

Formalization of Subsection 5.1 (lines 669–810) of Jan Philipp Neumann, *A Multi-Body
Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): the hard-core effective-activity
recursion, hypergraph contraction and interpolation
stability, the Bencs--Buys zero-free polydisc theorem, and a 3-uniform non-vacuity witness on
`Fin 4`.

## Main declarations

- `effectiveActivity_recursion_hardCore`, `isHardCoreInteraction_condInteraction`,
  `hypergraphContract`, `hypergraphContract_edgeSet`, `hypergraphContract_incEdges`,
  `hypergraphContract_degree_le`.
- `hypergraphInterp`, `hypergraphInterp_edgeSet`, `hypergraphInterp_degree_le`,
  `bencs_buys_recursion_stability`,
  `hypergraphContract_interp_edge_not_subset`.
- `BencsBuysCriterion`, `effectiveActivity_norm_lt_of_bencsBuys`, `bencs_buys_theorem`,
  `witnessHypergraphFin4`, `bencs_buys_nonvacuous`.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  Section 5.1 (lines 669–810), covering `\label{eq:zhat-recursion-hard-core}`,
  and `\label{thm:bencs-buys}`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Section 5.1: Hard-core recursion, contraction, interpolation, and Bencs--Buys theorem -/

section HardCoreRecursionAndStability

variable {𝕏 : Type*}

/-- **Hard-core effective-activity recursion**: for a
hypergraph `H` and $x \notin \Lambda$, under the recursion non-vanishing assumptions,
$$\widehat{z}(x, \Lambda) = z(x)\,\mathbf{1}_{\{\{x\} \notin E(H)\}}
\prod_{e \in \mathbf{E}(x, \Lambda)} \left(1 - \prod_{x' \in e'}
\frac{\widehat{z}_e(x', \Lambda \setminus \{x'\} \mid e'_{\prec x'})}
{1 + \widehat{z}_e(x', \Lambda \setminus \{x'\} \mid e'_{\prec x'})}\right).$$ -/
theorem effectiveActivity_recursion_hardCore [DecidableEq 𝕏] (z : 𝕏 → ℂ) (H : Hypergraph 𝕏)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S})
    (ordX : ∀ X : {S : Finset 𝕏 // x ∈ S}, LinearOrder {y : 𝕏 // y ∈ X.1.erase x})
    {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (hZ : partitionFunction z (hardCoreInteraction H) Λ ≠ 0)
    (hcond : z x ≠ 0 → ({x} : Set 𝕏) ∉ H.edgeSet →
      ∀ X ∈ relevantBonds (hardCoreInteraction H) x Λ, ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
        condPartitionFunction z (interpInteraction (hardCoreInteraction H) x ord X) (Λ.erase x'.1)
            (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
          effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
            (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x') ≠ -1) :
    effectiveActivity z (hardCoreInteraction H) x Λ ∅ =
      z x * hardCoreInteraction H {x} *
        ∏ X ∈ relevantBonds (hardCoreInteraction H) x Λ,
          (1 - ∏ x' ∈ (X.1.erase x).attach,
            (effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
                (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x') /
              (1 + effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
                (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x')))) := by
  by_cases hxsing : ({x} : Set 𝕏) ∈ H.edgeSet
  · have hW0 : hardCoreInteraction H {x} = 0 :=
      hardCoreInteraction_eq_zero_iff.mpr (by simpa using hxsing)
    rw [effectiveActivity_eq_mul_div, condInteraction_empty, hW0, mul_zero, zero_mul, zero_mul]
  · rw [effectiveActivity_recursion z (hardCoreInteraction H) ord ordX hx hZ
      (fun h0 ↦ hcond (left_ne_zero_of_mul h0) hxsing)]
    let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
    let ζ : ∀ X : {S : Finset 𝕏 // x ∈ S}, {y : 𝕏 // y ∈ X.1.erase x} → ℂ := fun X x' ↦
      effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
        (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x')
    rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ (singleton_mem_volumeBonds x Λ), ← mul_assoc]
    have hx0_term :
        1 + (hardCoreInteraction H x0.1 - 1) *
            ∏ x' ∈ (x0.1.erase x).attach, (ζ x0 x' / (1 + ζ x0 x')) =
          hardCoreInteraction H {x} := by
      have hemp : x0.1.erase x = ∅ := by simp [x0]
      have hprod1 : ∏ x' ∈ (x0.1.erase x).attach, (ζ x0 x' / (1 + ζ x0 x')) = 1 :=
        Finset.prod_eq_one fun x' _ ↦ by
          have hx' : x'.1 ∈ (∅ : Finset 𝕏) := hemp ▸ x'.2
          exact (Finset.notMem_empty _ hx').elim
      rw [hprod1]; simp [x0]
    change z x * (1 + (hardCoreInteraction H x0.1 - 1) *
        ∏ x' ∈ (x0.1.erase x).attach, (ζ x0 x' / (1 + ζ x0 x'))) * _ = _
    rw [hx0_term]
    congr 1
    have hsub : relevantBonds (hardCoreInteraction H) x Λ ⊆ (volumeBonds x Λ).erase x0 := by
      intro X hX
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, relevantBonds_subset_volumeBonds _ x Λ hX⟩
      have hne1 : hardCoreInteraction H X.1 ≠ 1 := (mem_relevantBonds.mp hX).1
      rw [hEq] at hne1
      exact hne1 (hardCoreInteraction_eq_one_iff.mpr (by simpa [x0] using hxsing))
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun X hX ↦ ?_
      have hW0 : hardCoreInteraction H X.1 = 0 :=
        (isHardCoreInteraction_hardCoreInteraction H).eq_zero_iff_ne_one.mpr
          (mem_relevantBonds.mp hX).1
      rw [hW0]; ring
    · intro X hXv hXnot
      have hW1 : hardCoreInteraction H X.1 = 1 := by
        by_contra hne1
        exact hXnot (mem_relevantBonds.mpr ⟨hne1, mem_volumeBonds.mp (Finset.mem_of_mem_erase hXv)⟩)
      simp [hW1]

/-- Conditioning preserves pure hard-core interactions. -/
theorem isHardCoreInteraction_condInteraction {W : Finset 𝕏 → ℂ}
    (hW : IsHardCoreInteraction W) (B : Finset 𝕏) :
    IsHardCoreInteraction (condInteraction W B) := by
  classical
  rw [isHardCoreInteraction_def] at hW ⊢
  intro X
  by_cases hdisj : Disjoint X B
  · rw [condInteraction_of_disjoint W hdisj]
    by_cases hex : ∃ C ∈ B.powerset, W (X ∪ C) = 0
    · obtain ⟨C, hC, h0⟩ := hex; exact Or.inl (Finset.prod_eq_zero hC h0)
    · push Not at hex
      exact Or.inr (Finset.prod_eq_one fun C hC ↦ (hW (X ∪ C)).resolve_left (hex C hC))
  · by_cases hcard : #X = 1
    · rw [condInteraction_def]; simp [hdisj, hcard]
    · exact Or.inr (condInteraction_of_not_disjoint_of_card_ne_one W hdisj hcard)

/-- Contraction $\mathfrak{h} / B := \{e \Subset \mathbb{X} \mid W(e \mid B) \neq 1\}$ of a
hypergraph `H` by a finite vertex subset `B` (Section 5.1, lines 692–699). -/
noncomputable def hypergraphContract (H : Hypergraph 𝕏) (B : Finset 𝕏) : Hypergraph 𝕏 :=
  interactionToHypergraph (condInteraction (hardCoreInteraction H) B)

/-- The vertex set of `hypergraphContract H B` is `Set.univ`. -/
@[simp]
theorem hypergraphContract_vertexSet (H : Hypergraph 𝕏) (B : Finset 𝕏) :
    (hypergraphContract H B).vertexSet = Set.univ :=
  interactionToHypergraph_vertexSet _

/-- Every hyperedge of `hypergraphContract H B` is finite. -/
theorem hypergraphContract_hasFiniteEdges (H : Hypergraph 𝕏) (B : Finset 𝕏) :
    (hypergraphContract H B).HasFiniteEdges :=
  interactionToHypergraph_hasFiniteEdges _

/-- The conditioned hard-core interaction equals the hard-core interaction of `hypergraphContract`.
-/
theorem condInteraction_hardCoreInteraction (H : Hypergraph 𝕏) (B : Finset 𝕏) :
    condInteraction (hardCoreInteraction H) B = hardCoreInteraction (hypergraphContract H B) :=
  (hardCoreInteraction_interactionToHypergraph
    (isHardCoreInteraction_condInteraction (isHardCoreInteraction_hardCoreInteraction H) B)).symm

/-- Membership characterization for edges of `hypergraphContract H B` (for arbitrary `H`). -/
theorem mem_hypergraphContract_edgeSet_iff {H : Hypergraph 𝕏} {B : Finset 𝕏} {s : Set 𝕏} :
    s ∈ (hypergraphContract H B).edgeSet ↔
      (∃ e : Finset 𝕏, (e : Set 𝕏) ∈ H.edgeSet ∧ (e : Set 𝕏) \ (B : Set 𝕏) = s) ∨
        (∃ y ∈ B, s = {y}) := by
  classical
  have hhc := isHardCoreInteraction_condInteraction (isHardCoreInteraction_hardCoreInteraction H) B
  rw [hypergraphContract, hhc.mem_interactionToHypergraph_edgeSet_iff]
  constructor
  · rintro ⟨f, rfl, hf0⟩
    by_cases hdisj : Disjoint f B
    · rw [condInteraction_of_disjoint _ hdisj, Finset.prod_eq_zero_iff] at hf0
      obtain ⟨C, hC, h0⟩ := hf0
      have hCB : C ⊆ B := Finset.mem_powerset.mp hC
      refine Or.inl ⟨f ∪ C, hardCoreInteraction_eq_zero_iff.mp h0, ?_⟩
      ext u
      simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
      exact ⟨fun ⟨hu, huB⟩ ↦ hu.resolve_right fun hC' ↦ huB (hCB hC'),
        fun huf ↦ ⟨Or.inl huf, Finset.disjoint_left.mp hdisj huf⟩⟩
    · by_cases hcard : #f = 1
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
        have hyB : y ∈ B := by
          by_contra hnot; exact hdisj (Finset.disjoint_singleton_left.mpr hnot)
        exact Or.inr ⟨y, hyB, by simp⟩
      · rw [condInteraction_of_not_disjoint_of_card_ne_one _ hdisj hcard] at hf0
        exact (one_ne_zero hf0).elim
  · rintro (⟨e, he, rfl⟩ | ⟨y, hyB, rfl⟩)
    · refine ⟨e \ B, by simp, ?_⟩
      rw [condInteraction_of_disjoint _ Finset.sdiff_disjoint, Finset.prod_eq_zero_iff]
      exact ⟨e ∩ B, Finset.mem_powerset.mpr Finset.inter_subset_right,
        by rw [Finset.sdiff_union_inter, hardCoreInteraction_eq_zero_iff]; exact he⟩
    · exact ⟨{y}, by simp, condInteraction_singleton_of_mem _ hyB⟩

/-- Explicit edge-set formula for contraction (Section 5.1, line 697): for a hypergraph `H` with
finite edges, $\mathfrak{h} / B = \{e \setminus B \mid e \in \mathfrak{h}\} \cup
\{\{y\} \mid y \in B\}$. -/
theorem hypergraphContract_edgeSet {H : Hypergraph 𝕏} (hfin : H.HasFiniteEdges) (B : Finset 𝕏) :
    (hypergraphContract H B).edgeSet =
      ((· \ (B : Set 𝕏)) '' H.edgeSet) ∪ {s : Set 𝕏 | ∃ y ∈ B, s = {y}} := by
  ext s
  simp only [mem_hypergraphContract_edgeSet_iff, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (⟨e, he, rfl⟩ | h)
    · exact Or.inl ⟨(e : Set 𝕏), he, rfl⟩
    · exact Or.inr h
  · rintro (⟨e, he, rfl⟩ | h)
    · have hef : e.Finite := hfin.finite_of_mem he
      exact Or.inl ⟨hef.toFinset, by rwa [hef.coe_toFinset], by rw [hef.coe_toFinset]⟩
    · exact Or.inr h

/-- **Lemma `lem:bencs-buys-conditional-stability` (incident-edge formula)**: for a hypergraph `H`
with finite edges and $B \Subset \mathbb{X}$,
$$(\mathfrak{h} / B)(x) = \begin{cases} \{e \setminus B \mid e \in \mathfrak{h}(x)\} & x \notin B,
\\ \{\{x\}\} & x \in B. \end{cases}$$ -/
theorem hypergraphContract_incEdges {H : Hypergraph 𝕏} (hfin : H.HasFiniteEdges) (B : Finset 𝕏)
    (x : 𝕏) :
    (hypergraphContract H B).incEdges x =
      by classical exact if x ∈ B then {{x}} else (· \ (B : Set 𝕏)) '' H.incEdges x := by
  classical
  ext s
  simp only [Hypergraph.mem_incEdges_iff, hypergraphContract_edgeSet hfin B, Set.mem_union,
    Set.mem_image, Set.mem_ofPred_eq]
  by_cases hxB : x ∈ B
  · simp only [hxB, ↓reduceIte, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr ⟨x, hxB, rfl⟩, Set.mem_singleton x⟩⟩
    rintro ⟨⟨e, -, rfl⟩ | ⟨y, -, rfl⟩, hxs⟩
    · exact (hxs.2 hxB).elim
    · exact Set.mem_singleton_iff.mp hxs ▸ rfl
  · simp only [hxB, ↓reduceIte, Set.mem_image, Hypergraph.mem_incEdges_iff]
    refine ⟨?_, fun ⟨e, ⟨he, hxe⟩, hEq⟩ ↦ hEq ▸ ⟨Or.inl ⟨e, he, rfl⟩, ⟨hxe, hxB⟩⟩⟩
    rintro ⟨⟨e, he, rfl⟩ | ⟨y, hyB, rfl⟩, hxs⟩
    · exact ⟨e, ⟨he, hxs.1⟩, rfl⟩
    · exact (hxB (Set.mem_singleton_iff.mp hxs ▸ hyB)).elim

/-- **Lemma `lem:bencs-buys-conditional-stability` ("In particular")**: if
$\{x\} \notin E(\mathfrak{h} / B)$, then $x \notin B$, $\{x\} \notin E(\mathfrak{h})$, and
whenever $\mathfrak{h}(x)$ is finite, $(\mathfrak{h} / B)(x)$ is finite with
$\deg_{\mathfrak{h} / B}(x) \le \deg_{\mathfrak{h}}(x)$. -/
theorem hypergraphContract_degree_le (H : Hypergraph 𝕏) (B : Finset 𝕏) {x : 𝕏}
    (hx : ({x} : Set 𝕏) ∉ (hypergraphContract H B).edgeSet) :
    x ∉ B ∧ ({x} : Set 𝕏) ∉ H.edgeSet ∧
      ((H.incEdges x).Finite →
        ((hypergraphContract H B).incEdges x).Finite ∧
          (hypergraphContract H B).degree x ≤ H.degree x) := by
  have hxB : x ∉ B := fun hmem ↦ hx (mem_hypergraphContract_edgeSet_iff.mpr (Or.inr ⟨x, hmem, rfl⟩))
  have hxH : ({x} : Set 𝕏) ∉ H.edgeSet := fun hmem ↦ hx <| mem_hypergraphContract_edgeSet_iff.mpr <|
    Or.inl ⟨{x}, by simpa using hmem, by
      ext u; simp only [Finset.coe_singleton, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hxB⟩⟩⟩
  refine ⟨hxB, hxH, fun hfin ↦ ?_⟩
  have hsub : (hypergraphContract H B).incEdges x ⊆ (· \ (B : Set 𝕏)) '' H.incEdges x := by
    intro s hs
    obtain ⟨hsE, hxs⟩ := Hypergraph.mem_incEdges_iff.mp hs
    rcases mem_hypergraphContract_edgeSet_iff.mp hsE with ⟨e, he, rfl⟩ | ⟨y, hyB, rfl⟩
    · exact ⟨(e : Set 𝕏), ⟨he, hxs.1⟩, rfl⟩
    · exact (hxB (Set.mem_singleton_iff.mp hxs ▸ hyB)).elim
  have hfin_img : ((· \ (B : Set 𝕏)) '' H.incEdges x).Finite := hfin.image _
  exact ⟨hfin_img.subset hsub, (Set.ncard_le_ncard hsub hfin_img).trans (Set.ncard_image_le hfin)⟩

/-- Interpolation preserves pure hard-core interactions. -/
theorem isHardCoreInteraction_interpInteraction {W : Finset 𝕏 → ℂ}
    (hW : IsHardCoreInteraction W) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S}) :
    IsHardCoreInteraction (interpInteraction W x ord e) := by
  classical
  rw [isHardCoreInteraction_def] at hW ⊢
  intro Y
  by_cases hxY : x ∈ Y
  · rw [interpInteraction_of_mem W ord e hxY]
    split_ifs
    · exact hW Y
    · exact Or.inr rfl
  · by_cases hlt : ord.lt ⟨insert x Y, Finset.mem_insert_self x Y⟩ e
    · rw [interpInteraction_of_notMem_lt W ord e hxY hlt]
      rcases hW Y with h0 | h1
      · simp [h0]
      · rcases hW (insert x Y) with h' | h' <;> simp [h1, h']
    · rw [interpInteraction_of_notMem_ge W ord e hxY hlt]
      exact hW Y

/-- Interpolated hypergraph $\mathfrak{h}_e := \{b \Subset \mathbb{X} \mid W_e(b) \neq 1\}$
associated with a root site `x`, a total order `ord` on $\mathbf{F}(x)$, and an edge
$e \in \mathbf{F}(x)$ (Section 5.1, lines 712–719). -/
noncomputable def hypergraphInterp (H : Hypergraph 𝕏) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S}) :
    Hypergraph 𝕏 :=
  interactionToHypergraph (interpInteraction (hardCoreInteraction H) x ord e)

/-- The vertex set of `hypergraphInterp H x ord e` is `Set.univ`. -/
@[simp]
theorem hypergraphInterp_vertexSet (H : Hypergraph 𝕏) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S}) :
    (hypergraphInterp H x ord e).vertexSet = Set.univ :=
  interactionToHypergraph_vertexSet _

/-- Every hyperedge of `hypergraphInterp H x ord e` is finite. -/
theorem hypergraphInterp_hasFiniteEdges (H : Hypergraph 𝕏) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S}) :
    (hypergraphInterp H x ord e).HasFiniteEdges :=
  interactionToHypergraph_hasFiniteEdges _

/-- The interpolated hard-core interaction equals the hard-core interaction of `hypergraphInterp`.
-/
theorem interpInteraction_hardCoreInteraction (H : Hypergraph 𝕏) (x : 𝕏)
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S}) :
    interpInteraction (hardCoreInteraction H) x ord e =
      hardCoreInteraction (hypergraphInterp H x ord e) :=
  (hardCoreInteraction_interactionToHypergraph
    (isHardCoreInteraction_interpInteraction (isHardCoreInteraction_hardCoreInteraction H)
      x ord e)).symm

/-- Finite-edge membership characterization for `hypergraphInterp H x ord e` when $e \in E(H)$. -/
private theorem coe_mem_hypergraphInterp_edgeSet_iff [DecidableEq 𝕏] {H : Hypergraph 𝕏} {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S})
    (he : (e.1 : Set 𝕏) ∈ H.edgeSet) {b : Finset 𝕏} :
    (b : Set 𝕏) ∈ (hypergraphInterp H x ord e).edgeSet ↔
      (x ∈ b ∧ b = e.1) ∨
        (x ∉ b ∧ ((b : Set 𝕏) ∈ H.edgeSet ∨
          (ord.lt ⟨insert x b, Finset.mem_insert_self x b⟩ e ∧
            (↑(insert x b) : Set 𝕏) ∈ H.edgeSet))) := by
  have hhc := isHardCoreInteraction_interpInteraction (isHardCoreInteraction_hardCoreInteraction H)
    x ord e
  rw [hypergraphInterp, coe_mem_interactionToHypergraph_edgeSet_iff, ← hhc.eq_zero_iff_ne_one]
  by_cases hxb : x ∈ b
  · rw [interpInteraction_of_mem _ ord e hxb]
    by_cases hbe : b = e.1
    · subst hbe; simp [hxb, he]
    · simp [hxb, hbe]
  · by_cases hlt : ord.lt ⟨insert x b, Finset.mem_insert_self x b⟩ e
    · rw [interpInteraction_of_notMem_lt _ ord e hxb hlt]
      simp [hxb, hlt, mul_eq_zero]
    · rw [interpInteraction_of_notMem_ge _ ord e hxb hlt]
      simp [hxb, hlt]

/-- Explicit edge-set formula for `hypergraphInterp` (Section 5.1, line 718): for `H` with finite
edges and $e \in \mathfrak{h}(x)$,
$$\mathfrak{h}_e = \{b \setminus \{x\} \mid b \in \mathfrak{h}(x),\, b \prec e\} \cup
\bigl(\mathfrak{h} \setminus (\mathfrak{h}(x) \setminus \{e\})\bigr).$$ -/
theorem hypergraphInterp_edgeSet {H : Hypergraph 𝕏} (hfin : H.HasFiniteEdges) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S})
    (he : (e.1 : Set 𝕏) ∈ H.edgeSet) :
    (hypergraphInterp H x ord e).edgeSet =
      {s : Set 𝕏 | ∃ b : {S : Finset 𝕏 // x ∈ S},
          (b.1 : Set 𝕏) ∈ H.edgeSet ∧ ord.lt b e ∧ (b.1 : Set 𝕏) \ {x} = s} ∪
        (H.edgeSet \ (H.incEdges x \ {(e.1 : Set 𝕏)})) := by
  classical
  ext s
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Hypergraph.mem_incEdges_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hs
    obtain ⟨b, rfl, -⟩ := mem_interactionToHypergraph_edgeSet_iff.mp hs
    rcases (coe_mem_hypergraphInterp_edgeSet_iff ord e he).mp hs with
      ⟨-, rfl⟩ | ⟨hxb, hbE | ⟨hlt, hinsE⟩⟩
    · exact Or.inr ⟨he, fun h ↦ h.2 rfl⟩
    · exact Or.inr ⟨hbE, fun h ↦ hxb h.1.2⟩
    · refine Or.inl ⟨⟨insert x b, Finset.mem_insert_self x b⟩, hinsE, hlt, ?_⟩
      ext u
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hu ↦ ⟨Or.inr hu, fun hux ↦ hxb (hux ▸ hu)⟩⟩
  · rintro (⟨b, hbE, hlt, rfl⟩ | ⟨hsE, hsnot⟩)
    · have hcoe : ((b.1.erase x : Finset 𝕏) : Set 𝕏) = (b.1 : Set 𝕏) \ {x} := by simp
      rw [← hcoe, coe_mem_hypergraphInterp_edgeSet_iff ord e he]
      have hins : insert x (b.1.erase x) = b.1 := Finset.insert_erase b.2
      refine Or.inr ⟨Finset.notMem_erase x b.1, Or.inr ⟨?_, by rwa [hins]⟩⟩
      convert hlt using 1; exact Subtype.ext hins
    · have hsf : s.Finite := hfin.finite_of_mem hsE
      rw [← hsf.coe_toFinset, coe_mem_hypergraphInterp_edgeSet_iff ord e he]
      by_cases hxmem : x ∈ hsf.toFinset
      · have hEqs : s = (e.1 : Set 𝕏) := by
          by_contra hne; exact hsnot ⟨⟨hsE, hsf.mem_toFinset.mp hxmem⟩, hne⟩
        exact Or.inl ⟨hxmem, Finset.coe_injective (by rw [hsf.coe_toFinset, hEqs])⟩
      · exact Or.inr ⟨hxmem, Or.inl (by rwa [hsf.coe_toFinset])⟩

/-- Degree monotonicity under hypergraph interpolation: for $e \in \mathfrak{h}(x)$ and any vertex
$y \in \mathbb{X}$ with finite $\mathfrak{h}(y)$, $\mathfrak{h}_e(y)$ is finite and
$\deg_{\mathfrak{h}_e}(y) \le \deg_{\mathfrak{h}}(y)$. -/
theorem hypergraphInterp_degree_le (H : Hypergraph 𝕏) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S})
    (he : (e.1 : Set 𝕏) ∈ H.edgeSet) {y : 𝕏} (hfin : (H.incEdges y).Finite) :
    ((hypergraphInterp H x ord e).incEdges y).Finite ∧
      (hypergraphInterp H x ord e).degree y ≤ H.degree y := by
  classical
  by_cases hyx : y = x
  · subst hyx
    have hinc : (hypergraphInterp H y ord e).incEdges y = {(e.1 : Set 𝕏)} := by
      ext s
      simp only [Hypergraph.mem_incEdges_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hsE, hys⟩
        obtain ⟨b, rfl, -⟩ := mem_interactionToHypergraph_edgeSet_iff.mp hsE
        rcases (coe_mem_hypergraphInterp_edgeSet_iff ord e he).mp hsE with ⟨-, rfl⟩ | ⟨hnb, -⟩
        · rfl
        · exact (hnb hys).elim
      · rintro rfl
        exact ⟨(coe_mem_hypergraphInterp_edgeSet_iff ord e he).mpr (Or.inl ⟨e.2, rfl⟩), e.2⟩
    refine ⟨by rw [hinc]; exact Set.finite_singleton _, ?_⟩
    rw [Hypergraph.degree_def, Hypergraph.degree_def, hinc, Set.ncard_singleton]
    have hsub : ({(e.1 : Set 𝕏)} : Set (Set 𝕏)) ⊆ H.incEdges y :=
      Set.singleton_subset_iff.mpr ⟨he, e.2⟩
    simpa [Set.ncard_singleton] using Set.ncard_le_ncard hsub hfin
  · let P : Set 𝕏 → Prop := fun t ↦
      ∃ (b : Finset 𝕏) (hxb : x ∈ b), (b : Set 𝕏) = t ∧ ord.lt ⟨b, hxb⟩ e
    let φ : Set 𝕏 → Set 𝕏 := fun t ↦ if P t then t \ {x} else t
    have hsub : (hypergraphInterp H x ord e).incEdges y ⊆ φ '' H.incEdges y := by
      intro s hs
      obtain ⟨hsE, hys⟩ := Hypergraph.mem_incEdges_iff.mp hs
      obtain ⟨b, rfl, -⟩ := mem_interactionToHypergraph_edgeSet_iff.mp hsE
      rcases (coe_mem_hypergraphInterp_edgeSet_iff ord e he).mp hsE with
        ⟨-, rfl⟩ | ⟨hxb, hbE | ⟨hlt, hinsE⟩⟩
      · refine ⟨(e.1 : Set 𝕏), ⟨he, hys⟩, ?_⟩
        have hnot : ¬ P (e.1 : Set 𝕏) := by
          rintro ⟨b', hxb', hcoe, hlt⟩
          have hEq : (⟨b', hxb'⟩ : {S : Finset 𝕏 // x ∈ S}) = e :=
            Subtype.ext (Finset.coe_injective hcoe)
          rw [hEq] at hlt
          exact ((ord.lt_iff_le_not_ge e e).mp hlt).2 (ord.le_refl e)
        dsimp only [φ]; rw [ite_eq_right hnot]
      · refine ⟨(b : Set 𝕏), ⟨hbE, hys⟩, ?_⟩
        have hnot : ¬ P (b : Set 𝕏) :=
          fun ⟨_, hxb', hcoe, _⟩ ↦ hxb (Finset.coe_injective hcoe ▸ hxb')
        dsimp only [φ]; rw [ite_eq_right hnot]
      · refine ⟨(↑(insert x b) : Set 𝕏), ⟨hinsE, Finset.mem_insert_of_mem hys⟩, ?_⟩
        have hex : P (↑(insert x b) : Set 𝕏) := ⟨insert x b, Finset.mem_insert_self x b, rfl, hlt⟩
        dsimp only [φ]; rw [ite_eq_left hex]
        ext u
        simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Finset.mem_coe]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hu ↦ ⟨Or.inr hu, fun hux ↦ hxb (hux ▸ hu)⟩⟩
    have hfin_img : (φ '' H.incEdges y).Finite := hfin.image φ
    exact ⟨hfin_img.subset hsub, (Set.ncard_le_ncard hsub hfin_img).trans (Set.ncard_image_le hfin)⟩

/-- **Corollary `cor:bencs-buys-recursion-stability`**: for $e \in \mathfrak{h}(x)$,
$x' \in e' = e \setminus \{x\}$, and $y \in \mathbb{X}$ with
$\{y\} \notin E(\mathfrak{h}_e / e'_{\prec x'})$,
- whenever $\mathfrak{h}(y)$ is finite, $(\mathfrak{h}_e / e'_{\prec x'})(y)$ is finite and
  $\deg_{\mathfrak{h}_e / e'_{\prec x'}}(y) \le \deg_{\mathfrak{h}}(y)$;
- if additionally $x \neq y$ or $\{x\} \notin E(\mathfrak{h})$, then $\{y\} \notin E(\mathfrak{h})$.
-/
theorem bencs_buys_recursion_stability [DecidableEq 𝕏] (H : Hypergraph 𝕏) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S})
    (he : (e.1 : Set 𝕏) ∈ H.edgeSet)
    (ordX : LinearOrder {y : 𝕏 // y ∈ e.1.erase x})
    (x' : {y : 𝕏 // y ∈ e.1.erase x}) {y : 𝕏}
    (hy : ({y} : Set 𝕏) ∉
      (hypergraphContract (hypergraphInterp H x ord e)
        (strictPrefix (e.1.erase x) ordX x')).edgeSet) :
    ((H.incEdges y).Finite →
      ((hypergraphContract (hypergraphInterp H x ord e)
          (strictPrefix (e.1.erase x) ordX x')).incEdges y).Finite ∧
        (hypergraphContract (hypergraphInterp H x ord e)
          (strictPrefix (e.1.erase x) ordX x')).degree y ≤ H.degree y) ∧
      ((x ≠ y ∨ ({x} : Set 𝕏) ∉ H.edgeSet) → ({y} : Set 𝕏) ∉ H.edgeSet) := by
  obtain ⟨-, hyHe, hdeg1⟩ := hypergraphContract_degree_le
    (hypergraphInterp H x ord e) (strictPrefix (e.1.erase x) ordX x') hy
  refine ⟨fun hfin ↦ ?_, fun hcond ↦ ?_⟩
  · obtain ⟨hfin2, hdeg2⟩ := hypergraphInterp_degree_le H ord e he hfin
    obtain ⟨hfin1, hdeg1'⟩ := hdeg1 hfin2
    exact ⟨hfin1, hdeg1'.trans hdeg2⟩
  · by_cases hxy : x = y
    · exact hxy ▸ hcond.resolve_left (not_not.mpr hxy)
    · intro hyH
      apply hyHe
      have hcoe : (({y} : Finset 𝕏) : Set 𝕏) = {y} := Finset.coe_singleton y
      rw [← hcoe, coe_mem_hypergraphInterp_edgeSet_iff ord e he]
      exact Or.inr ⟨by simp [hxy], Or.inl (by rwa [hcoe])⟩

/-- Missing-edge observation (Section 5.1, lines 774–777 and Remark, lines 808–810): for
$e \in \mathfrak{h}(x)$ and $x' \in e \setminus \{x\}$, the contracted edge
$e \setminus e'_{\prec x'}$ belongs to $(\mathfrak{h}_e / e'_{\prec x'})(x')$ and contains $x$;
hence whenever $x \notin \Lambda$, $(e \setminus e'_{\prec x'}) \setminus \{x'\} \not\subseteq
\Lambda$. -/
theorem hypergraphContract_interp_edge_not_subset [DecidableEq 𝕏] (H : Hypergraph 𝕏) {x : 𝕏}
    (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (e : {S : Finset 𝕏 // x ∈ S})
    (he : (e.1 : Set 𝕏) ∈ H.edgeSet)
    (ordX : LinearOrder {y : 𝕏 // y ∈ e.1.erase x})
    (x' : {y : 𝕏 // y ∈ e.1.erase x}) {Λ : Finset 𝕏} (hx : x ∉ Λ) :
    ∃ f ∈ (hypergraphContract (hypergraphInterp H x ord e)
        (strictPrefix (e.1.erase x) ordX x')).incEdges x'.1,
      ¬ (f \ {x'.1} ⊆ (Λ : Set 𝕏)) := by
  let B := strictPrefix (e.1.erase x) ordX x'
  refine ⟨(e.1 : Set 𝕏) \ (B : Set 𝕏), ?_, ?_⟩
  · refine ⟨mem_hypergraphContract_edgeSet_iff.mpr (Or.inl ⟨e.1, ?_, rfl⟩),
      Finset.mem_of_mem_erase x'.2, notMem_strictPrefix_self ordX x'⟩
    exact (coe_mem_hypergraphInterp_edgeSet_iff ord e he).mpr (Or.inl ⟨e.2, rfl⟩)
  · intro hsub
    have hxB : x ∉ B := fun hmem ↦ (Finset.notMem_erase x e.1) (strictPrefix_subset ordX x' hmem)
    have hxx' : x ≠ x'.1 := Ne.symm (Finset.mem_erase.mp x'.2).1
    exact hx (Finset.mem_coe.mp (hsub ⟨⟨e.2, hxB⟩, by simp [hxx']⟩))

end HardCoreRecursionAndStability

/-! ### Theorem `thm:bencs-buys` (Bencs--Buys zero-freeness refinement) -/

section BencsBuys

variable {𝕏 : Type*}

/-- **Bencs--Buys degree-dependent activity criterion**: $\Delta \ge 2$
and for every $x \in \mathbb{X}$ with $\{x\} \notin E(H)$, $H.\mathrm{incEdges}\,x$ is finite,
$\deg_H(x) \le \Delta$, and
$$\|z(x)\| \begin{cases}
< 1 & \text{if } \deg_H(x) = 0, \\
< \Delta^{-1} & \text{if } \deg_H(x) = 1, \\
\le (\Delta - 1)^{\deg_H(x) - 1} / \Delta^{\deg_H(x)} & \text{if } \deg_H(x) \ge 2.
\end{cases}$$ -/
def BencsBuysCriterion (z : 𝕏 → ℂ) (H : Hypergraph 𝕏) (Δ : ℝ) : Prop :=
  2 ≤ Δ ∧
    ∀ x : 𝕏, ({x} : Set 𝕏) ∉ H.edgeSet →
      (H.incEdges x).Finite ∧ (H.degree x : ℝ) ≤ Δ ∧
        (H.degree x = 0 → ‖z x‖ < 1) ∧
        (H.degree x = 1 → ‖z x‖ < Δ⁻¹) ∧
        (2 ≤ H.degree x → ‖z x‖ ≤ (Δ - 1) ^ (H.degree x - 1) / Δ ^ (H.degree x))

/-- Definitional unfolding of `BencsBuysCriterion`. -/
lemma bencsBuysCriterion_def (z : 𝕏 → ℂ) (H : Hypergraph 𝕏) (Δ : ℝ) :
    BencsBuysCriterion z H Δ ↔
      2 ≤ Δ ∧
        ∀ x : 𝕏, ({x} : Set 𝕏) ∉ H.edgeSet →
          (H.incEdges x).Finite ∧ (H.degree x : ℝ) ≤ Δ ∧
            (H.degree x = 0 → ‖z x‖ < 1) ∧
            (H.degree x = 1 → ‖z x‖ < Δ⁻¹) ∧
            (2 ≤ H.degree x → ‖z x‖ ≤ (Δ - 1) ^ (H.degree x - 1) / Δ ^ (H.degree x)) :=
  Iff.rfl

/-- Algebraic rewrite $(\Delta - 1)^{d - 1} / \Delta^d = ((\Delta - 1)/\Delta)^{d - 1} \Delta^{-1}$
for $d \ge 1$ and $\Delta \neq 0$. -/
private lemma bencs_buys_bound_eq {Δ : ℝ} (hΔ : Δ ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    (Δ - 1) ^ (d - 1) / Δ ^ d = ((Δ - 1) / Δ) ^ (d - 1) * Δ⁻¹ := by
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, pow_succ, div_pow]
    field_simp [hΔ]

/-- For $\Delta \ge 2$ and $d \ge 2$, $(\Delta - 1)^{d - 1} / \Delta^d < \Delta^{-1}$. -/
private lemma bencs_buys_bound_lt_inv {Δ : ℝ} (hΔ : 2 ≤ Δ) {d : ℕ} (hd : 2 ≤ d) :
    (Δ - 1) ^ (d - 1) / Δ ^ d < Δ⁻¹ := by
  have hΔpos : 0 < Δ := by linarith
  have hq0 : 0 ≤ (Δ - 1) / Δ := div_nonneg (by linarith) hΔpos.le
  have hq1 : (Δ - 1) / Δ < 1 := (div_lt_one hΔpos).mpr (by linarith)
  rw [bencs_buys_bound_eq hΔpos.ne' (by omega)]
  have hpow_lt : ((Δ - 1) / Δ) ^ (d - 1) < 1 :=
    (pow_le_pow_of_le_one hq0 hq1.le (by omega : 1 ≤ d - 1)).trans_lt (by simpa using hq1)
  simpa using mul_lt_mul_of_pos_right hpow_lt (inv_pos.mpr hΔpos)

/-- Degree monotonicity of the Bencs--Buys activity bound. -/
private lemma bencs_buys_bound_mono {Δ v : ℝ} (hΔ : 2 ≤ Δ) {d' d : ℕ} (hle : d' ≤ d)
    (h0 : d = 0 → v < 1) (h1 : d = 1 → v < Δ⁻¹)
    (h2 : 2 ≤ d → v ≤ (Δ - 1) ^ (d - 1) / Δ ^ d) :
    (d' = 0 → v < 1) ∧ (d' = 1 → v < Δ⁻¹) ∧ (2 ≤ d' → v ≤ (Δ - 1) ^ (d' - 1) / Δ ^ d') := by
  have hΔpos : 0 < Δ := by linarith
  have hinv_lt1 : Δ⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
  have hq0 : 0 ≤ (Δ - 1) / Δ := div_nonneg (by linarith) hΔpos.le
  have hq1 : (Δ - 1) / Δ ≤ 1 := (div_le_one hΔpos).mpr (by linarith)
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun hd'2 ↦ ?_⟩
  · rcases eq_or_ne d 0 with rfl | hne0
    · exact h0 rfl
    · rcases eq_or_ne d 1 with rfl | hne1
      · exact (h1 rfl).trans hinv_lt1
      · exact ((h2 (by omega)).trans_lt (bencs_buys_bound_lt_inv hΔ (by omega))).trans hinv_lt1
  · rcases eq_or_ne d 1 with rfl | hne1
    · exact h1 rfl
    · exact (h2 (by omega)).trans_lt (bencs_buys_bound_lt_inv hΔ (by omega))
  · refine (h2 (le_trans hd'2 hle)).trans ?_
    rw [bencs_buys_bound_eq hΔpos.ne' (by omega), bencs_buys_bound_eq hΔpos.ne' (by omega)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le_sub_right hle 1)) (inv_nonneg.mpr hΔpos.le)

/-- Monotonicity of `BencsBuysCriterion` under hypergraph operations that do not create new
non-singleton vertices and do not increase vertex degrees. -/
theorem BencsBuysCriterion.mono {z : 𝕏 → ℂ} {H H' : Hypergraph 𝕏} {Δ : ℝ}
    (hcrit : BencsBuysCriterion z H Δ)
    (hmono : ∀ y : 𝕏, ({y} : Set 𝕏) ∉ H'.edgeSet →
      ({y} : Set 𝕏) ∉ H.edgeSet ∧
        ((H.incEdges y).Finite → (H'.incEdges y).Finite ∧ H'.degree y ≤ H.degree y)) :
    BencsBuysCriterion z H' Δ := by
  rw [bencsBuysCriterion_def] at hcrit ⊢
  refine ⟨hcrit.1, fun y hy' ↦ ?_⟩
  obtain ⟨hyH, hdeg_step⟩ := hmono y hy'
  obtain ⟨hfinH, hdegH, h0, h1, h2⟩ := hcrit.2 y hyH
  obtain ⟨hfinH', hle⟩ := hdeg_step hfinH
  exact ⟨hfinH', (Nat.cast_le.mpr hle).trans hdegH, bencs_buys_bound_mono hcrit.1 hle h0 h1 h2⟩

/-- Strict product inequality on a nonempty `Finset` with nonnegative factors. -/
private lemma finset_prod_lt_prod_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa := hf a (Finset.mem_cons_self a t)
    have hlt_a := hfg a (Finset.mem_cons_self a t)
    have hft := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hlt_t := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
    exact (mul_le_mul_of_nonneg_right hlt_a.le hft).trans_lt
      (mul_lt_mul_of_pos_left hlt_t (hfa.trans_lt hlt_a))

/-- Direct degree-based bound when no edges contribute (`Λ = ∅` or `relevantBonds = ∅`). -/
private lemma bencs_buys_direct_bound {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ}
    (hcrit : BencsBuysCriterion z H Δ) {x : 𝕏} (hxsing : ({x} : Set 𝕏) ∉ H.edgeSet)
    (Λ : Finset 𝕏) :
    ‖z x‖ < by classical exact if ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) then 1 else Δ⁻¹ := by
  classical
  have hΔ : 2 ≤ Δ := (bencsBuysCriterion_def z H Δ).mp hcrit |>.1
  have hinv_lt1 : Δ⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
  obtain ⟨hfin, -, h0, h1, h2⟩ := ((bencsBuysCriterion_def z H Δ).mp hcrit).2 x hxsing
  rcases eq_or_ne (H.degree x) 0 with hd0 | hdne0
  · have hinc0 : H.incEdges x = ∅ := (Set.ncard_eq_zero hfin).mp hd0
    have hall : ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) := by simp [hinc0]
    rw [ite_eq_left hall]
    exact h0 hd0
  · have hlt_inv : ‖z x‖ < Δ⁻¹ := by
      rcases eq_or_ne (H.degree x) 1 with hd1 | hdne1
      · exact h1 hd1
      · exact (h2 (by omega)).trans_lt (bencs_buys_bound_lt_inv hΔ (by omega))
    split_ifs
    · exact hlt_inv.trans hinv_lt1
    · exact hlt_inv

/-- Strict Möbius-factor bound: `‖ζ‖ < Δ⁻¹` with `2 ≤ Δ` implies `‖ζ / (1 + ζ)‖ < (Δ - 1)⁻¹`. -/
private lemma norm_div_one_add_lt_inv_sub_one {Δ : ℝ} (hΔ : 2 ≤ Δ) {ζ : ℂ} (hζ : ‖ζ‖ < Δ⁻¹) :
    ‖ζ / (1 + ζ)‖ < (Δ - 1)⁻¹ := by
  have hΔpos : 0 < Δ := by linarith
  have hΔ1pos : 0 < Δ - 1 := by linarith
  have hden_pos : 0 < 1 - Δ⁻¹ := sub_pos.mpr (by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith))
  have hden_lt : 1 - Δ⁻¹ < ‖1 + ζ‖ := by
    have htri : (1 : ℝ) - ‖ζ‖ ≤ ‖(1 : ℂ) + ζ‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (1 : ℂ) (-ζ)
    linarith
  have hdiv_lt : ‖ζ‖ / ‖1 + ζ‖ < Δ⁻¹ / (1 - Δ⁻¹) :=
    (div_lt_div_iff₀ (hden_pos.trans hden_lt) hden_pos).mpr <|
      (mul_lt_mul_of_pos_right hζ hden_pos).trans_le
        (mul_le_mul_of_nonneg_left hden_lt.le (inv_nonneg.mpr hΔpos.le))
  rw [norm_div, ← show Δ⁻¹ / (1 - Δ⁻¹) = (Δ - 1)⁻¹ by field_simp [hΔpos.ne', hΔ1pos.ne']]
  exact hdiv_lt

/-- Final arithmetic step of the Bencs--Buys induction: for `1 ≤ k ≤ d` and `2 ≤ Δ`, multiplying
the activity bound at degree `d` by `(Δ / (Δ - 1)) ^ k` yields `≤ 1` if `k = d` and `≤ Δ⁻¹` if
`k < d`. -/
private lemma bencs_buys_final_mul_le {Δ v : ℝ} (hΔ : 2 ≤ Δ) {k d : ℕ}
    (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (h1 : d = 1 → v < Δ⁻¹) (h2 : 2 ≤ d → v ≤ (Δ - 1) ^ (d - 1) / Δ ^ d) :
    v * (Δ / (Δ - 1)) ^ k ≤ if k = d then 1 else Δ⁻¹ := by
  have hΔpos : 0 < Δ := by linarith
  have hΔ1pos : 0 < Δ - 1 := by linarith
  have hinv1_le : (Δ - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr (by linarith)
  by_cases hkd_eq : k = d
  · rw [ite_eq_left hkd_eq, hkd_eq]
    rcases eq_or_ne d 1 with rfl | hdne1
    · have hmul : Δ⁻¹ * (Δ / (Δ - 1)) ^ 1 = (Δ - 1)⁻¹ := by
        rw [pow_one]; field_simp [hΔpos.ne', hΔ1pos.ne']
      exact (mul_le_mul_of_nonneg_right (h1 rfl).le (by positivity)).trans (hmul.le.trans hinv1_le)
    · have hprod : ((Δ - 1) ^ (d - 1) / Δ ^ d) * (Δ / (Δ - 1)) ^ d = (Δ - 1)⁻¹ := by
        cases d with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, div_pow, pow_succ]
          field_simp [hΔpos.ne', hΔ1pos.ne']
      exact (mul_le_mul_of_nonneg_right (h2 (by omega)) (by positivity)).trans
        (hprod.le.trans hinv1_le)
  · rw [ite_eq_right hkd_eq]
    have hq0 : 0 ≤ (Δ - 1) / Δ := div_nonneg hΔ1pos.le hΔpos.le
    have hq1 : (Δ - 1) / Δ ≤ 1 := (div_le_one hΔpos).mpr (by linarith)
    have hprod : ((Δ - 1) ^ (d - 1) / Δ ^ d) * (Δ / (Δ - 1)) ^ k =
        ((Δ - 1) / Δ) ^ (d - 1 - k) * Δ⁻¹ := by
      rw [bencs_buys_bound_eq hΔpos.ne' (by omega)]
      conv_lhs => rw [show d - 1 = (d - 1 - k) + k from (Nat.sub_add_cancel (by omega)).symm,
        pow_add]
      have hcancel : ((Δ - 1) / Δ) ^ k * (Δ / (Δ - 1)) ^ k = 1 := by
        rw [← mul_pow, show (Δ - 1) / Δ * (Δ / (Δ - 1)) = 1 by field_simp [hΔpos.ne', hΔ1pos.ne'],
          one_pow]
      linear_combination ((Δ - 1) / Δ) ^ (d - 1 - k) * Δ⁻¹ * hcancel
    calc v * (Δ / (Δ - 1)) ^ k
        ≤ ((Δ - 1) ^ (d - 1) / Δ ^ d) * (Δ / (Δ - 1)) ^ k :=
          mul_le_mul_of_nonneg_right (h2 (by omega)) (by positivity)
      _ = ((Δ - 1) / Δ) ^ (d - 1 - k) * Δ⁻¹ := hprod
      _ ≤ 1 * Δ⁻¹ := mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) (inv_nonneg.mpr hΔpos.le)
      _ = Δ⁻¹ := one_mul _

/-- Simultaneous inductive proof of zero-freeness and the sharp effective-activity bound for
`\label{thm:bencs-buys}` (Section 5.1, lines 744–806). -/
private theorem bencs_buys_induction :
    ∀ (n : ℕ) {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ},
      H.HasFiniteEdges →
      BencsBuysCriterion z H Δ →
      (∀ (Λ : Finset 𝕏), #Λ ≤ n → partitionFunction z (hardCoreInteraction H) Λ ≠ 0) ∧
      (∀ (x : 𝕏) (Λ : Finset 𝕏), x ∉ Λ → #Λ ≤ n →
        ‖effectiveActivity z (hardCoreInteraction H) x Λ ∅‖ <
          by classical exact
            if ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) then 1 else Δ⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro z H Δ _ hcrit
    have hΔ : 2 ≤ Δ := (bencsBuysCriterion_def z H Δ).mp hcrit |>.1
    have hinv_pos : 0 < Δ⁻¹ := inv_pos.mpr (by linarith)
    refine ⟨fun Λ hΛ ↦ ?_, fun x Λ _ hΛ ↦ ?_⟩
    · have hemp : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
      subst hemp; simp
    · classical
      have hemp : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
      subst hemp
      rw [effectiveActivity_empty, condInteraction_empty]
      by_cases hxsing : ({x} : Set 𝕏) ∈ H.edgeSet
      · rw [hardCoreInteraction_eq_zero_iff.mpr (by simpa using hxsing), mul_zero, norm_zero]
        split_ifs <;> linarith
      · rw [hardCoreInteraction_eq_one_iff.mpr (by simpa using hxsing), mul_one]
        exact bencs_buys_direct_bound hcrit hxsing ∅
  | succ n ih =>
    intro z H Δ hHfin hcrit
    have hΔ : 2 ≤ Δ := (bencsBuysCriterion_def z H Δ).mp hcrit |>.1
    have hΔ1pos : 0 < Δ - 1 := by linarith
    have hinv_pos : 0 < Δ⁻¹ := inv_pos.mpr (by linarith)
    have hinv_lt1 : Δ⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
    have hZ_succ : ∀ (Λ : Finset 𝕏), #Λ ≤ n + 1 →
        partitionFunction z (hardCoreInteraction H) Λ ≠ 0 := by
      intro Λ hΛ
      by_cases hemp : Λ = ∅
      · subst hemp; simp
      · classical
        obtain ⟨x, hxΛ⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let Λ' := Λ.erase x
        have hxΛ' : x ∉ Λ' := Finset.notMem_erase x Λ
        have hcard' : #Λ' ≤ n := by have hc : #Λ' + 1 = #Λ := Finset.card_erase_add_one hxΛ; omega
        have hZ' := (ih hHfin hcrit).1 Λ' hcard'
        have hzhat_lt : ‖effectiveActivity z (hardCoreInteraction H) x Λ' ∅‖ < 1 := by
          have hlt := (ih hHfin hcrit).2 x Λ' hxΛ' hcard'
          split_ifs at hlt
          · exact hlt
          · exact hlt.trans hinv_lt1
        have h1ne : 1 + effectiveActivity z (hardCoreInteraction H) x Λ' ∅ ≠ 0 := fun h0 ↦ by
          have htri : (1 : ℝ) - ‖effectiveActivity z (hardCoreInteraction H) x Λ' ∅‖ ≤
              ‖(1 : ℂ) + effectiveActivity z (hardCoreInteraction H) x Λ' ∅‖ := by
            simpa [sub_neg_eq_add] using
              norm_sub_norm_le (1 : ℂ) (-effectiveActivity z (hardCoreInteraction H) x Λ' ∅)
          rw [h0, norm_zero] at htri; linarith
        rw [← Finset.insert_erase hxΛ,
          partitionFunction_insert_eq_mul_one_add z (hardCoreInteraction H) hxΛ' hZ']
        exact mul_ne_zero hZ' h1ne
    refine ⟨hZ_succ, fun x Λ hx hΛ ↦ ?_⟩
    classical
    by_cases h0 : z x = 0 ∨ ({x} : Set 𝕏) ∈ H.edgeSet
    · have hzero : effectiveActivity z (hardCoreInteraction H) x Λ ∅ = 0 := by
        rw [effectiveActivity_eq_mul_div, condInteraction_empty]
        rcases h0 with hzx | hxsing
        · simp [hzx]
        · rw [hardCoreInteraction_eq_zero_iff.mpr (by simpa using hxsing), mul_zero, zero_mul]
      rw [hzero, norm_zero]; split_ifs <;> linarith
    · push Not at h0
      obtain ⟨hzx0, hxsing⟩ := h0
      have hZΛ : partitionFunction z (hardCoreInteraction H) Λ ≠ 0 := hZ_succ Λ hΛ
      obtain ⟨hfin_x, -, -, hdeg1, hdeg2⟩ := ((bencsBuysCriterion_def z H Δ).mp hcrit).2 x hxsing
      let ord : LinearOrder {S : Finset 𝕏 // x ∈ S} := by
        have : IsWellOrder {S : Finset 𝕏 // x ∈ S} WellOrderingRel := WellOrderingRel.isWellOrder
        exact linearOrderOfSTO WellOrderingRel
      let ordX : ∀ X : {S : Finset 𝕏 // x ∈ S}, LinearOrder {y : 𝕏 // y ∈ X.1.erase x} :=
        fun X ↦ by
          have : IsWellOrder {y : 𝕏 // y ∈ X.1.erase x} WellOrderingRel :=
            WellOrderingRel.isWellOrder
          exact linearOrderOfSTO WellOrderingRel
      by_cases hrel_emp : relevantBonds (hardCoreInteraction H) x Λ = ∅
      · rw [effectiveActivity_recursion_hardCore z H ord ordX hx hZΛ
            (fun _ _ X hX ↦ (Finset.notMem_empty X (hrel_emp ▸ hX)).elim),
          hrel_emp, Finset.prod_empty, mul_one,
          hardCoreInteraction_eq_one_iff.mpr (by simpa using hxsing), mul_one]
        exact bencs_buys_direct_bound hcrit hxsing Λ
      · have hrel_ne : (relevantBonds (hardCoreInteraction H) x Λ).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hrel_emp
        let ζ : ∀ X : {S : Finset 𝕏 // x ∈ S}, {y : 𝕏 // y ∈ X.1.erase x} → ℂ := fun X x' ↦
          effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
            (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x')
        have hrec_bound :
            ∀ X ∈ relevantBonds (hardCoreInteraction H) x Λ, ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
              condPartitionFunction z (interpInteraction (hardCoreInteraction H) x ord X)
                  (Λ.erase x'.1) (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
                ‖ζ X x'‖ < Δ⁻¹ := by
          intro X hX x'
          let B := strictPrefix (X.1.erase x) (ordX X) x'
          let H' := hypergraphContract (hypergraphInterp H x ord X) B
          let Λ' := Λ \ insert x'.1 B
          have hXE : (X.1 : Set 𝕏) ∈ H.edgeSet := by
            simpa [hardCoreInteraction_eq_one_iff] using (mem_relevantBonds.mp hX).1
          have hcardΛ' : #Λ' ≤ n := by
            have hsub : Λ' ⊆ Λ.erase x'.1 := fun y hy ↦ by
              simp only [Λ', Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase] at hy ⊢
              exact ⟨hy.2.1, hy.1⟩
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.card_erase_add_one ((mem_relevantBonds.mp hX).2 x'.2)
            omega
          have hcrit' : BencsBuysCriterion z H' Δ := hcrit.mono fun y hy' ↦
            have hstab := bencs_buys_recursion_stability H ord X hXE (ordX X) x' hy'
            ⟨hstab.2 (Or.inr hxsing), hstab.1⟩
          have hW'_eq : condInteraction (interpInteraction (hardCoreInteraction H) x ord X) B =
              hardCoreInteraction H' := by
            rw [interpInteraction_hardCoreInteraction, condInteraction_hardCoreInteraction]
          have hdom : (Λ.erase x'.1) \ B = Λ' := by
            ext y; simp only [Λ', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
            tauto
          refine ⟨?_, ?_⟩
          · rw [condPartitionFunction_sdiff_boundary,
              condPartitionFunction_eq_partitionFunction_condInteraction, hdom, hW'_eq]
            exact (ih (hypergraphContract_hasFiniteEdges _ _) hcrit').1 Λ' hcardΛ'
          · change ‖effectiveActivity z (interpInteraction (hardCoreInteraction H) x ord X) x'.1
                (Λ.erase x'.1) B‖ < Δ⁻¹
            rw [effectiveActivity_interp_excised z (hardCoreInteraction H) ord X (ordX X) Λ x',
              hW'_eq]
            have hlt :=
              (ih (hypergraphContract_hasFiniteEdges _ _) hcrit').2 x'.1 Λ' (by simp [Λ']) hcardΛ'
            obtain ⟨f, hfinc, hfnot⟩ := hypergraphContract_interp_edge_not_subset H ord X hXE
              (ordX X) x' (fun hmem ↦ hx (Finset.sdiff_subset hmem))
            rw [ite_eq_right (fun hall ↦ hfnot (hall f hfinc))] at hlt
            exact hlt
        rw [effectiveActivity_recursion_hardCore z H ord ordX hx hZΛ
            (fun _ _ X hX x' ↦ ⟨(hrec_bound X hX x').1, fun hneg1 ↦ by
              have h := (hrec_bound X hX x').2
              change ζ X x' = -1 at hneg1; rw [hneg1, norm_neg, norm_one] at h; linarith⟩),
          hardCoreInteraction_eq_one_iff.mpr (by simpa using hxsing), mul_one, norm_mul, norm_prod]
        have hfac_lt : ∀ X ∈ relevantBonds (hardCoreInteraction H) x Λ,
            ‖1 - ∏ x' ∈ (X.1.erase x).attach, (ζ X x' / (1 + ζ X x'))‖ < Δ / (Δ - 1) := by
          intro X hX
          have hXE : (X.1 : Set 𝕏) ∈ H.edgeSet := by
            simpa [hardCoreInteraction_eq_one_iff] using (mem_relevantBonds.mp hX).1
          have hX'ne : (X.1.erase x).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hins := Finset.insert_erase X.2; rw [hemp] at hins
            exact hxsing (by simpa [← hins] using hXE)
          have hinner_lt :
              ‖∏ x' ∈ (X.1.erase x).attach, (ζ X x' / (1 + ζ X x'))‖ <
                (Δ - 1)⁻¹ ^ #(X.1.erase x) := by
            rw [norm_prod]
            have hlt := finset_prod_lt_prod_of_nonneg
              (f := fun x' : {y : 𝕏 // y ∈ X.1.erase x} ↦ ‖ζ X x' / (1 + ζ X x')‖)
              (g := fun _ ↦ (Δ - 1)⁻¹) (Finset.attach_nonempty_iff.mpr hX'ne)
              (fun _ _ ↦ norm_nonneg _)
              (fun x' _ ↦ norm_div_one_add_lt_inv_sub_one hΔ (hrec_bound X hX x').2)
            rwa [Finset.prod_const, Finset.card_attach] at hlt
          have hinv1_le : (Δ - 1)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr (by linarith)
          have hpow_le : (Δ - 1)⁻¹ ^ #(X.1.erase x) ≤ (Δ - 1)⁻¹ := by
            simpa using pow_le_pow_of_le_one (inv_nonneg.mpr hΔ1pos.le) hinv1_le
              (Finset.one_le_card.mpr hX'ne)
          have hsum_eq : 1 + (Δ - 1)⁻¹ = Δ / (Δ - 1) := by field_simp [hΔ1pos.ne']; ring
          have htri := norm_sub_le (1 : ℂ) (∏ x' ∈ (X.1.erase x).attach, (ζ X x' / (1 + ζ X x')))
          rw [norm_one] at htri; linarith
        have hstep_lt :
            ‖z x‖ *
              ∏ X ∈ relevantBonds (hardCoreInteraction H) x Λ,
                ‖1 - ∏ x' ∈ (X.1.erase x).attach, (ζ X x' / (1 + ζ X x'))‖ <
              ‖z x‖ * (Δ / (Δ - 1)) ^ #(relevantBonds (hardCoreInteraction H) x Λ) := by
          have hprod_lt := finset_prod_lt_prod_of_nonneg
            (g := fun _ ↦ Δ / (Δ - 1)) hrel_ne (fun _ _ ↦ norm_nonneg _) hfac_lt
          rw [Finset.prod_const] at hprod_lt
          exact mul_lt_mul_of_pos_left hprod_lt (norm_pos_iff.mpr hzx0)
        let k := #(relevantBonds (hardCoreInteraction H) x Λ)
        let d := H.degree x
        let g : {S : Finset 𝕏 // x ∈ S} → Set 𝕏 := fun X ↦ (X.1 : Set 𝕏)
        have himg_eq :
            g '' (relevantBonds (hardCoreInteraction H) x Λ : Set {S : Finset 𝕏 // x ∈ S}) =
              {e ∈ H.incEdges x | e \ {x} ⊆ (Λ : Set 𝕏)} := by
          ext e
          simp only [Set.mem_image, Finset.mem_coe, mem_relevantBonds, ne_eq,
            hardCoreInteraction_eq_one_iff, not_not, Set.mem_ofPred_eq, Hypergraph.mem_incEdges_iff,
            g]
          refine ⟨fun ⟨X, ⟨hXE, hXΛ⟩, hEq⟩ ↦ hEq ▸ ⟨⟨hXE, X.2⟩,
              fun u hu ↦ hXΛ (Finset.mem_erase.mpr ⟨hu.2, hu.1⟩)⟩, fun ⟨⟨heE, hxe⟩, heΛ⟩ ↦ ?_⟩
          have hef : e.Finite := hHfin.finite_of_mem heE
          refine ⟨⟨hef.toFinset, hef.mem_toFinset.mpr hxe⟩,
            ⟨by rwa [hef.coe_toFinset], fun u hu ↦ ?_⟩, hef.coe_toFinset⟩
          have hu' := Finset.mem_erase.mp hu
          exact Finset.mem_coe.mp (heΛ ⟨hef.mem_toFinset.mp hu'.2, hu'.1⟩)
        have hsub_inc :
            g '' (relevantBonds (hardCoreInteraction H) x Λ : Set {S : Finset 𝕏 // x ∈ S}) ⊆
              H.incEdges x := by rw [himg_eq]; exact fun _ h ↦ h.1
        have hnc_k :
            (g '' (relevantBonds (hardCoreInteraction H) x Λ : Set {S : Finset 𝕏 // x ∈ S})).ncard =
              k := by
          rw [Set.ncard_image_of_injective _ fun _ _ h ↦ Subtype.ext (Finset.coe_injective h),
            Set.ncard_coe_finset]
        have hkd : k ≤ d := by rw [← hnc_k]; exact Set.ncard_le_ncard hsub_inc hfin_x
        have hk_eq_iff : k = d ↔ ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) := by
          refine ⟨fun hkd_eq e heinc ↦ ?_, fun hall ↦ ?_⟩
          · have hEq := Set.eq_of_subset_of_ncard_le hsub_inc (by rw [hnc_k, hkd_eq]; rfl) hfin_x
            rw [← hEq, himg_eq] at heinc; exact heinc.2
          · have hEq : g '' (relevantBonds (hardCoreInteraction H) x Λ :
                Set {S : Finset 𝕏 // x ∈ S}) = H.incEdges x := by
              rw [himg_eq]; ext e; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall e h⟩⟩
            rw [← hnc_k, hEq]; rfl
        have hfin_le := bencs_buys_final_mul_le hΔ (Finset.one_le_card.mpr hrel_ne) hkd hdeg1 hdeg2
        have hite_eq : (if k = d then (1 : ℝ) else Δ⁻¹) =
            (if ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) then 1 else Δ⁻¹) := by
          by_cases hkd_eq : k = d
          · rw [ite_eq_left hkd_eq, ite_eq_left (hk_eq_iff.mp hkd_eq)]
          · rw [ite_eq_right hkd_eq, ite_eq_right (fun hall ↦ hkd_eq (hk_eq_iff.mpr hall))]
        exact hstep_lt.trans_le (hite_eq ▸ hfin_le)

/-- Sharp effective-activity bound established in the proof of `\label{thm:bencs-buys}`
(Section 5.1, lines 747–750): under `H.HasFiniteEdges` and `BencsBuysCriterion z H Δ`, for every
$x \notin \Lambda$, $|\widehat{z}(x, \Lambda)| < 1$ if $e \setminus \{x\} \subseteq \Lambda$ for
all $e \in \mathfrak{h}(x)$, and $|\widehat{z}(x, \Lambda)| < \Delta^{-1}$ otherwise. -/
theorem effectiveActivity_norm_lt_of_bencsBuys {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ}
    (hHfin : H.HasFiniteEdges) (hcrit : BencsBuysCriterion z H Δ) {x : 𝕏} {Λ : Finset 𝕏}
    (hx : x ∉ Λ) :
    ‖effectiveActivity z (hardCoreInteraction H) x Λ ∅‖ <
      by classical exact
        if ∀ e ∈ H.incEdges x, e \ {x} ⊆ (Λ : Set 𝕏) then 1 else Δ⁻¹ :=
  (bencs_buys_induction #Λ hHfin hcrit).2 x Λ hx le_rfl

/-- **Theorem `thm:bencs-buys` (Bencs--Buys, Theorem 1.1)**: under `BencsBuysCriterion z H Δ`,
the hypergraph independence polynomial satisfies $Z(\Lambda) \neq 0$ for every finite volume
$\Lambda \Subset \mathbb{X}$. -/
theorem bencs_buys_theorem {z : 𝕏 → ℂ} {H : Hypergraph 𝕏} {Δ : ℝ}
    (hcrit : BencsBuysCriterion z H Δ) (Λ : Finset 𝕏) :
    hypergraphIndepPoly z H Λ ≠ 0 := by
  let Hfin := interactionToHypergraph (hardCoreInteraction H)
  have hcrit_fin : BencsBuysCriterion z Hfin Δ := by
    refine hcrit.mono fun y hy ↦ ?_
    have hyH : ({y} : Set 𝕏) ∉ H.edgeSet := fun hmem ↦ hy <|
      mem_interactionToHypergraph_edgeSet_iff.mpr
        ⟨{y}, by simp, by simpa [hardCoreInteraction_eq_one_iff] using hmem⟩
    refine ⟨hyH, fun hfin ↦ ?_⟩
    have hsub : Hfin.incEdges y ⊆ H.incEdges y := by
      rintro s hs
      obtain ⟨e, rfl, hye, he⟩ := mem_interactionToHypergraph_incEdges_iff.mp hs
      exact ⟨by simpa [hardCoreInteraction_eq_one_iff] using he, hye⟩
    exact ⟨hfin.subset hsub, Set.ncard_le_ncard hsub hfin⟩
  have hW_eq : hardCoreInteraction Hfin = hardCoreInteraction H :=
    hardCoreInteraction_interactionToHypergraph (isHardCoreInteraction_hardCoreInteraction H)
  rw [← partitionFunction_hardCoreInteraction_eq_indepPoly, ← hW_eq]
  exact (bencs_buys_induction #Λ (interactionToHypergraph_hasFiniteEdges _) hcrit_fin).1 Λ le_rfl

end BencsBuys

/-! ### Non-vacuity witness on a 3-uniform hypergraph over `Fin 4` -/

section NonVacuity

/-- Concrete 3-uniform hypergraph on `Fin 4` with edges `{0, 1, 2}` and `{0, 1, 3}` (vertex degrees
`2, 2, 1, 1`), witnessing both `galvin_et_al_criterion` and `bencs_buys_theorem`. -/
def witnessHypergraphFin4 : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))),
    ((({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)))}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- Non-vacuity witness for both `bencs_buys_theorem` (at the tight boundary $|z(x)| = 1/4$ for
$\Delta = 2$) and `galvin_et_al_criterion` (at $|z'(x)| = 4/27$ for $\Delta = 2$) on the genuine
3-uniform hypergraph `witnessHypergraphFin4` over `Fin 4`. -/
theorem bencs_buys_nonvacuous :
    witnessHypergraphFin4.IsUniform 3 ∧
      BencsBuysCriterion (fun _ : Fin 4 ↦ (1 / 4 : ℂ)) witnessHypergraphFin4 2 ∧
      hypergraphIndepPoly (fun _ : Fin 4 ↦ (1 / 4 : ℂ)) witnessHypergraphFin4 Finset.univ ≠ 0 ∧
      DobrushinSokalCriterion (fun _ : Fin 4 ↦ (4 / 27 : ℂ))
        (hardCoreInteraction witnessHypergraphFin4) (fun _ ↦ (3 : ℝ)⁻¹) ∧
      (2 / 3 : ℝ) ^ 4 ≤
        ‖hypergraphIndepPoly (fun _ : Fin 4 ↦ (4 / 27 : ℂ)) witnessHypergraphFin4 Finset.univ‖ := by
  let f1 : Finset (Fin 4) := {0, 1, 2}
  let f2 : Finset (Fin 4) := {0, 1, 3}
  have hf12 : (f1 : Set (Fin 4)) ≠ (f2 : Set (Fin 4)) := fun h ↦ by
    have : f1 = f2 := Finset.coe_injective h
    exact absurd this (by decide)
  have hE : witnessHypergraphFin4.edgeSet = {(f1 : Set (Fin 4)), (f2 : Set (Fin 4))} := rfl
  have hunif : witnessHypergraphFin4.IsUniform 3 := by
    rw [Hypergraph.isUniform_def, hE]
    rintro e (rfl | rfl)
    · exact ⟨f1.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
    · exact ⟨f2.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  have hdeg : ∀ x : Fin 4, witnessHypergraphFin4.degree x = if x = 0 ∨ x = 1 then 2 else 1 := by
    have h01 : ∀ x : Fin 4, x = 0 ∨ x = 1 →
        witnessHypergraphFin4.incEdges x = {(f1 : Set (Fin 4)), (f2 : Set (Fin 4))} := by
      intro x hx; ext e
      simp only [Hypergraph.mem_incEdges_iff, hE, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases hx with rfl | rfl <;> rcases h with rfl | rfl <;> exact Finset.mem_coe.mpr (by decide)
    have hinc2 : witnessHypergraphFin4.incEdges 2 = {(f1 : Set (Fin 4))} := by
      ext e
      simp only [Hypergraph.mem_incEdges_iff, hE, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · rfl
        · exact absurd (Finset.mem_coe.mp h2) (by decide)
      · rintro rfl; exact ⟨Or.inl rfl, Finset.mem_coe.mpr (by decide)⟩
    have hinc3 : witnessHypergraphFin4.incEdges 3 = {(f2 : Set (Fin 4))} := by
      ext e
      simp only [Hypergraph.mem_incEdges_iff, hE, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h3⟩
        · exact absurd (Finset.mem_coe.mp h3) (by decide)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Finset.mem_coe.mpr (by decide)⟩
    intro x
    match x with
    | 0 => simp [Hypergraph.degree_def, h01 0 (Or.inl rfl), Set.ncard_pair hf12]
    | 1 => simp [Hypergraph.degree_def, h01 1 (Or.inr rfl), Set.ncard_pair hf12]
    | 2 => simp [Hypergraph.degree_def, hinc2]
    | 3 => simp [Hypergraph.degree_def, hinc3]
  have hcrit_bb : BencsBuysCriterion (fun _ : Fin 4 ↦ (1 / 4 : ℂ)) witnessHypergraphFin4 2 := by
    rw [bencsBuysCriterion_def]
    refine ⟨le_rfl, fun x _ ↦ ?_⟩
    have hnorm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hd := hdeg x
    split_ifs at hd
    · exact ⟨Set.toFinite _, by rw [hd]; norm_num, by omega, by omega,
        fun _ ↦ by rw [hd, hnorm]; norm_num⟩
    · exact ⟨Set.toFinite _, by rw [hd]; norm_num, by omega,
        fun _ ↦ by rw [hnorm]; norm_num, by omega⟩
  have hgal := galvin_et_al_criterion (z := fun _ : Fin 4 ↦ (4 / 27 : ℂ))
    (H := witnessHypergraphFin4) (Δ := 2) (by norm_num) (fun x _ ↦ by
      have hnorm : ‖(4 / 27 : ℂ)‖ = 4 / 27 := by norm_num
      have hd := hdeg x
      split_ifs at hd <;>
        exact ⟨Set.toFinite _, by rw [hd]; norm_num, by rw [hd, hnorm]; norm_num⟩)
  refine ⟨hunif, hcrit_bb, bencs_buys_theorem hcrit_bb Finset.univ, ?_, ?_⟩
  · simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hgal.1
  · simpa [show (2 : ℝ) + 1 = 3 by norm_num] using (hgal.2 Finset.univ).2

end NonVacuity

end Papers.arxiv_2508_12078
