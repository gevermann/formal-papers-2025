module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Topology.LocallyConstant.Basic

import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Edge Colorings and Clopen Tree Sections from Strong Markers

Core applications of clopen strong marker sets on $F(2^{\mathbb{Z}^n})$ from
`main.tex` (Sections 5 and 6.4): continuous proper edge colorings of
finite-generator Schreier graphs (and `stdSchreierGraph Bool n`), and clopen complete and
co-complete tree sections in `stdSchreierGraph Bool n` ($n \ge 2$).

## Main declarations

- `edgeQuotientTopology`, `IsContinuousProperEdgeColoring`,
  `continuous_edgeLabeling_schreierGraph_of_locallyConstant`,
  `isClopen_subgraph_edgeSet_of_isClopen_adj`: quotient topology on `G.edgeSet` and continuity
  criteria on finite-generator Schreier graphs.
- `coloringSepBound`, `one_le_coloringSepBound`,
  `exists_continuous_proper_edgeColoring_of_strongMarker`,
  `exists_continuous_proper_edgeColoring_stdSchreier_of_strongMarker`: continuous proper
  $(2|S| + 1)$- and $(2n + 1)$-edge-colorings from clopen strong markers.
- `IsTreeSection`, `IsClopenSubgraph`, `IsCompleteSection`, `IsCoCompleteSection`,
  `exists_clopen_treeSection_of_strongMarker`: clopen complete and co-complete tree sections.

## Source correspondence

- `main.tex`: Section 2 (lines 194–199), `\label{thm:coloring}`
  (lines 476–492), Section 5 & `\label{thm:tree}` (lines 494–550), and Section 6.4
  (lines 886–906).

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid Descriptive Set

private abbrev FreeBool (n : ℕ) := addFreePart Bool (Fin n → ℤ)

/-! ### Section 1: Edge Quotient Topology and Continuous Proper Edge Colorings -/

section EdgeQuotientTopology

variable {X : Type*} [TopologicalSpace X]

/-- The canonical quotient topology on `G.edgeSet` coinduced by the $2$-to-$1$ map
`(x, y) ↦ s(x, y)` from the ordered adjacency subspace `{p : X × X // G.Adj p.1 p.2}`. -/
@[instance_reducible]
def edgeQuotientTopology (G : SimpleGraph X) : TopologicalSpace G.edgeSet :=
  TopologicalSpace.coinduced
    (fun p : {p : X × X // G.Adj p.1 p.2} ↦ (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet))
    inferInstance

/-- Definitional unfolding of `Arxiv250200598.edgeQuotientTopology`. -/
lemma edgeQuotientTopology_def (G : SimpleGraph X) :
    edgeQuotientTopology G = TopologicalSpace.coinduced
      (fun p : {p : X × X // G.Adj p.1 p.2} ↦ (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet))
      inferInstance := rfl

/-- Open sets in `Arxiv250200598.edgeQuotientTopology`. -/
@[simp, grind =] lemma isOpen_edgeQuotientTopology_iff (G : SimpleGraph X) (U : Set G.edgeSet) :
    @IsOpen G.edgeSet (edgeQuotientTopology G) U ↔ IsOpen
      ((fun p : {p : X × X // G.Adj p.1 p.2} ↦
        (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet)) ⁻¹' U) :=
  isOpen_coinduced

/-- Closed sets in `Arxiv250200598.edgeQuotientTopology`. -/
@[simp, grind =] lemma isClosed_edgeQuotientTopology_iff (G : SimpleGraph X) (U : Set G.edgeSet) :
    @IsClosed G.edgeSet (edgeQuotientTopology G) U ↔ IsClosed
      ((fun p : {p : X × X // G.Adj p.1 p.2} ↦
        (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet)) ⁻¹' U) :=
  isClosed_coinduced

/-- Clopen sets in `Arxiv250200598.edgeQuotientTopology`. -/
@[simp, grind =] lemma isClopen_edgeQuotientTopology_iff (G : SimpleGraph X) (U : Set G.edgeSet) :
    @IsClopen G.edgeSet (edgeQuotientTopology G) U ↔ IsClopen
      ((fun p : {p : X × X // G.Adj p.1 p.2} ↦
        (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet)) ⁻¹' U) :=
  and_congr (isClosed_edgeQuotientTopology_iff G U) (isOpen_edgeQuotientTopology_iff G U)

/-- Continuity out of `G.edgeSet` with `Arxiv250200598.edgeQuotientTopology`. -/
lemma continuous_edgeQuotientTopology_iff (G : SimpleGraph X) {Y : Type*}
    [tY : TopologicalSpace Y] {f : G.edgeSet → Y} :
    @Continuous G.edgeSet Y (edgeQuotientTopology G) tY f ↔
      @Continuous {p : X × X // G.Adj p.1 p.2} Y inferInstance tY
        (fun p ↦ f ⟨s(p.1.1, p.1.2), p.2⟩) :=
  continuous_coinduced_dom

/-- A `Fin k`-valued edge labeling `c` of `G` is a *continuous proper edge coloring* if it is
proper (`SimpleGraph.IsProperEdgeColoring`) and continuous from `edgeQuotientTopology G` to the
discrete topology `⊥` on `Fin k`. -/
def IsContinuousProperEdgeColoring (G : SimpleGraph X) {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) : Prop :=
  G.IsProperEdgeColoring c ∧ @Continuous G.edgeSet (Fin k) (edgeQuotientTopology G) ⊥ c

/-- Definitional unfolding of `Arxiv250200598.IsContinuousProperEdgeColoring`. -/
lemma isContinuousProperEdgeColoring_def (G : SimpleGraph X) {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) :
    IsContinuousProperEdgeColoring G c =
      (G.IsProperEdgeColoring c ∧
        @Continuous G.edgeSet (Fin k) (edgeQuotientTopology G) ⊥ c) := rfl

/-- Characterization of `Arxiv250200598.IsContinuousProperEdgeColoring`. -/
@[simp, grind =] lemma isContinuousProperEdgeColoring_iff (G : SimpleGraph X) {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) :
    IsContinuousProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧
        @Continuous G.edgeSet (Fin k) (edgeQuotientTopology G) ⊥ c := Iff.rfl

/-- Equivalence between `IsContinuousProperEdgeColoring` and properness plus continuity on the
ordered adjacency subspace. -/
lemma isContinuousProperEdgeColoring_iff_continuous_adj (G : SimpleGraph X) {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) :
    IsContinuousProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧
        @Continuous {p : X × X // G.Adj p.1 p.2} (Fin k) inferInstance ⊥
          (fun p ↦ c ⟨s(p.1.1, p.1.2), p.2⟩) :=
  and_congr_right fun _ ↦
    continuous_edgeQuotientTopology_iff G (tY := (⊥ : TopologicalSpace (Fin k)))
      (f := (c : G.edgeSet → Fin k))

end EdgeQuotientTopology

section SchreierContinuity

/-- An edge labeling `c` of a finite-generator Schreier graph on $F(2^{\mathbb{Z}^n})$ is
continuous with respect to `edgeQuotientTopology` whenever $x \mapsto c(\{x, g \cdot x\})$ is
locally constant for every nonzero $g \in S$. -/
theorem continuous_edgeLabeling_schreierGraph_of_locallyConstant {n k : ℕ}
    (S : Finset (Fin n → ℤ))
    (c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling (Fin k))
    (hc : ∀ g (hg : g ∈ S) (hg0 : g ≠ 0),
      IsLocallyConstant fun x : addFreePart Bool (Fin n → ℤ) ↦
        c ⟨s(x, freeShift g x), schreierGraph_adj_iff.mpr
          ⟨fun h ↦ hg0 (eq_zero_of_freeShift_eq h.symm), g, hg, Or.inl rfl⟩⟩) :
    @Continuous (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edgeSet (Fin k)
      (edgeQuotientTopology (schreierGraph (A := Bool) (S : Set (Fin n → ℤ)))) ⊥ c := by
  classical
  let G := schreierGraph (A := Bool) (S : Set (Fin n → ℤ))
  refine (continuous_edgeQuotientTopology_iff G (tY := (⊥ : TopologicalSpace (Fin k)))
    (f := (c : G.edgeSet → Fin k))).mpr (@IsLocallyConstant.continuous _ (Fin k) inferInstance ⊥
      (fun p : {p : FreeBool n × FreeBool n // G.Adj p.1 p.2} ↦ c ⟨s(p.1.1, p.1.2), p.2⟩) ?_)
  rw [IsLocallyConstant.iff_exists_open]; rintro ⟨⟨x, y⟩, hxy⟩
  rcases schreierGraph_adj_iff.mp hxy with ⟨hxy_ne, g, hgS, hdir⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hxy_ne <| by rcases hdir with h1 | h1 <;> simpa [h0] using h1
  let D_S : Finset (Fin n → ℤ) := S.erase 0 ∪ (S.erase 0).image Neg.neg
  let s : Fin n → ℤ := if freeShift g x = y then g else -g
  have hs_eq : freeShift s x = y := by
    dsimp only [s]; split_ifs with h1; exacts [h1, hdir.resolve_left h1]
  let W₁ : Set (FreeBool n × FreeBool n) := ⋂ t ∈ D_S.erase s, {p | freeShift t p.1 ≠ p.2}
  have hW₁_open : IsOpen W₁ := isOpen_biInter_finset fun t _ ↦
    isOpen_ne_fun ((continuous_freeShift t).comp continuous_fst) continuous_snd
  have hW₁_mem : (x, y) ∈ W₁ := by
    simp only [W₁, mem_iInter, Finset.mem_erase, mem_ofPred_eq]
    exact fun t ⟨hts, _⟩ ht_eq ↦ hts (freeShift_eq_iff_eq.mp (ht_eq.trans hs_eq.symm))
  have hW₁_uniq : ∀ u v, (u, v) ∈ W₁ → G.Adj u v → freeShift s u = v := fun u v huvW huv ↦ by
    rcases schreierGraph_adj_iff.mp huv with ⟨huv_ne, t, htS, hdir'⟩
    have hchk : ∀ d ∈ D_S, freeShift d u = v → freeShift s u = v := fun d hd hdu ↦ by
      by_cases hds : d = s; · exact hds ▸ hdu
      · simp only [W₁, mem_iInter, Finset.mem_erase, mem_ofPred_eq] at huvW
        exact (huvW d ⟨hds, hd⟩ hdu).elim
    rcases hdir' with h1 | h2
    · exact hchk t (Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨fun h0 ↦ huv_ne (by simpa [h0] using h1), htS⟩)) h1
    · exact hchk (-t) (Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg
        (Finset.mem_erase.mpr ⟨fun h0 ↦ huv_ne (by simpa [h0] using h2), htS⟩))) h2
  have hadjg : ∀ z, G.Adj z (freeShift g z) := fun _ ↦
    schreierGraph_adj_iff.mpr ⟨fun h ↦ hg0 (eq_zero_of_freeShift_eq h.symm), g, hgS, Or.inl rfl⟩
  have hF_eq : ∀ u v (huv : G.Adj u v), freeShift g u = v →
      c ⟨s(u, v), huv⟩ = c ⟨s(u, freeShift g u), hadjg u⟩ :=
    fun u v _ hv ↦ congr_arg c (Subtype.ext (by change s(u, v) = s(u, freeShift g u); rw [hv]))
  have hF_rev : ∀ u v (huv : G.Adj u v), freeShift (-g) u = v →
      c ⟨s(u, v), huv⟩ = c ⟨s(v, freeShift g v), hadjg v⟩ := fun u v _ hv ↦ congr_arg c <|
    Subtype.ext (by
      change s(u, v) = s(v, freeShift g v); rw [← hv, freeShift_add_neg, Sym2.eq_swap])
  by_cases h1 : freeShift g x = y
  · rcases (hc g hgS hg0).exists_open x with ⟨U, hUopen, hxU, hUeq⟩
    refine ⟨Subtype.val ⁻¹' (W₁ ∩ (U ×ˢ Set.univ)),
      (hW₁_open.inter (hUopen.prod isOpen_univ)).preimage continuous_subtype_val,
      ⟨hW₁_mem, hxU, trivial⟩, fun ⟨⟨u, v⟩, huv⟩ ⟨huvW₁, huU, _⟩ ↦ ?_⟩
    rw [hF_eq u v huv ((by simp [s, h1] : s = g) ▸ hW₁_uniq u v huvW₁ huv), hF_eq x y hxy h1]
    exact hUeq u huU
  · rcases (hc g hgS hg0).exists_open y with ⟨V, hVopen, hyV, hVeq⟩
    refine ⟨Subtype.val ⁻¹' (W₁ ∩ (Set.univ ×ˢ V)),
      (hW₁_open.inter (isOpen_univ.prod hVopen)).preimage continuous_subtype_val,
      ⟨hW₁_mem, trivial, hyV⟩, fun ⟨⟨u, v⟩, huv⟩ ⟨huvW₁, _, hvV⟩ ↦ ?_⟩
    rw [hF_rev u v huv ((by simp [s, h1] : s = -g) ▸ hW₁_uniq u v huvW₁ huv),
      hF_rev x y hxy (hdir.resolve_left h1)]
    exact hVeq v hvV

/-- The edge set of a subgraph `T` of a finite-generator Schreier graph on $F(2^{\mathbb{Z}^n})$
is clopen in `edgeQuotientTopology` whenever $\{x \mid T.\mathrm{Adj}\ x\ (g \cdot x)\}$ is
clopen for every nonzero $g \in S$. -/
theorem isClopen_subgraph_edgeSet_of_isClopen_adj {n : ℕ}
    (S : Finset (Fin n → ℤ))
    (T : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).Subgraph)
    (hT : ∀ g ∈ S, g ≠ 0 →
      IsClopen {x : addFreePart Bool (Fin n → ℤ) | T.Adj x (freeShift g x)}) :
    @IsClopen (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).edgeSet
      (edgeQuotientTopology (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))))
      {e | e.1 ∈ T.edgeSet} := by
  classical
  let G := schreierGraph (A := Bool) (S : Set (Fin n → ℤ))
  let _ : TopologicalSpace G.edgeSet := edgeQuotientTopology G
  let _ : TopologicalSpace (Fin 2) := ⊥
  let c : G.EdgeLabeling (Fin 2) := fun e ↦ if e.1 ∈ T.edgeSet then 1 else 0
  have hc : Continuous (c : G.edgeSet → Fin 2) :=
    continuous_edgeLabeling_schreierGraph_of_locallyConstant S c fun g hg hg0 ↦ by
      rw [IsLocallyConstant.iff_exists_open]; intro x
      by_cases hx : T.Adj x (freeShift g x)
      · exact ⟨_, (hT g hg hg0).isOpen, hx, fun y (hy : T.Adj y _) ↦ by
          simp only [c, SimpleGraph.Subgraph.mem_edgeSet, hx, hy, ite_true]⟩
      · exact ⟨_, (hT g hg hg0).isClosed.isOpen_compl, hx, fun y (hy : ¬ T.Adj y _) ↦ by
          simp only [c, SimpleGraph.Subgraph.mem_edgeSet, hx, hy, ite_false]⟩
  rw [show {e : G.edgeSet | e.1 ∈ T.edgeSet} = c ⁻¹' {(1 : Fin 2)} by
    ext e; by_cases h : e.1 ∈ T.edgeSet <;> simp [c, h]]
  exact ⟨IsClosed.preimage hc ⟨trivial⟩, IsOpen.preimage hc trivial⟩

private lemma isClopen_stdSchreierGraph_subgraph_edgeSet {n : ℕ}
    (T : (stdSchreierGraph Bool n).Subgraph)
    (hT : ∀ i : Fin n, IsClopen {x : FreeBool n | T.Adj x (freeShift (stdBasisVec n i) x)}) :
    @IsClopen (stdSchreierGraph Bool n).edgeSet
      (edgeQuotientTopology (stdSchreierGraph Bool n)) {e | e.1 ∈ T.edgeSet} := by
  let S : Finset (Fin n → ℤ) := Finset.univ.image (stdBasisVec n)
  exact (show ∀ (U : Set (Fin n → ℤ)) (_ : (S : Set (Fin n → ℤ)) = U)
      (T' : (schreierGraph (A := Bool) U).Subgraph),
      (∀ i, IsClopen {x | T'.Adj x (freeShift (stdBasisVec n i) x)}) →
      @IsClopen (schreierGraph (A := Bool) U).edgeSet
        (edgeQuotientTopology (schreierGraph (A := Bool) U)) {e | e.1 ∈ T'.edgeSet} by
    rintro U rfl T' hT'; exact isClopen_subgraph_edgeSet_of_isClopen_adj S T' fun g hg _ ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp hg; hi ▸ hT' i) _ (by simp [S]) T hT

end SchreierContinuity

section EdgeColoringConstruction

private lemma intVecSupNorm_zsmul_nat {n : ℕ} (k : ℕ) (g : Fin n → ℤ) :
    intVecSupNorm ((k : ℤ) • g) = k * intVecSupNorm g := by
  refine le_antisymm ((intVecSupNorm_le_iff _ _).mpr fun i ↦ by
    simpa [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] using
      Nat.mul_le_mul_left k (natAbs_le_intVecSupNorm g i)) ?_
  by_cases hn : n = 0; · subst hn; simp [intVecSupNorm_def]
  rcases Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ (fun i ↦ (g i).natAbs) with ⟨i, _, hi⟩
  rw [intVecSupNorm_def, hi]
  simpa [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] using natAbs_le_intVecSupNorm ((k : ℤ) • g) i

private lemma one_le_intVecSupNorm_of_ne_zero {n : ℕ} {g : Fin n → ℤ} (hg : g ≠ 0) :
    1 ≤ intVecSupNorm g := by
  by_contra h; apply hg; ext i; have := natAbs_le_intVecSupNorm g i
  exact Int.natAbs_eq_zero.mp (by omega)

private lemma intVecSupNorm_stdBasisVec {n : ℕ} (i : Fin n) :
    intVecSupNorm (stdBasisVec n i) = 1 :=
  le_antisymm ((intVecSupNorm_le_iff _ _).mpr fun j ↦ by
    by_cases hji : j = i; · subst hji; simp
    · simp [stdBasisVec_ne hji]) (one_le_intVecSupNorm_of_ne_zero (stdBasisVec_ne_zero i))

private lemma exists_oriented_subset {n : ℕ} (T : Finset (Fin n → ℤ))
    (h0 : (0 : Fin n → ℤ) ∉ T) :
    ∃ S₀ ⊆ T, (∀ g ∈ S₀, -g ∉ S₀) ∧ ∀ g ∈ T, g ∈ S₀ ∨ -g ∈ S₀ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert g T' _ ih =>
    have hg0 : g ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self g T')
    rcases ih (fun h ↦ h0 (Finset.mem_insert_of_mem h)) with ⟨S₀', hsub, hanti, hcov⟩
    by_cases hng : -g ∈ S₀'
    · exact ⟨S₀', hsub.trans (Finset.subset_insert g T'), hanti, fun h hh ↦
        (Finset.mem_insert.mp hh).elim (fun h1 ↦ Or.inr (h1 ▸ hng)) (hcov h)⟩
    · refine ⟨insert g S₀', Finset.insert_subset_insert g hsub, fun h hh hnh ↦ ?_, fun h hh ↦
        (Finset.mem_insert.mp hh).elim (fun h1 ↦ Or.inl (h1 ▸ Finset.mem_insert_self g S₀'))
          fun hh' ↦ (hcov h hh').imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · exact (Finset.mem_insert.mp hnh).elim (fun h1 ↦ hg0 <| funext fun i ↦ by
          have hi := congr_fun h1 i; simp at hi ⊢; omega) hng
      · exact (Finset.mem_insert.mp hnh).elim
          (fun h1 ↦ hng ((by rw [← neg_neg h, h1] : h = -g) ▸ hh')) (hanti h hh')

private lemma isLocallyConstant_natFind_freeShift {n : ℕ} (v : Fin n → ℤ)
    {M : Set (FreeBool n)} (hM : IsClopen M) (k₀ : ℕ)
    (hex : ∀ x : FreeBool n, ∃ k, k₀ ≤ k ∧ freeShift ((k : ℤ) • v) x ∈ M)
    [∀ x, DecidablePred fun k ↦ k₀ ≤ k ∧ freeShift ((k : ℤ) • v) x ∈ M] :
    IsLocallyConstant (fun x ↦ Nat.find (hex x)) := by
  rw [IsLocallyConstant.iff_exists_open]; intro x; let a := Nat.find (hex x)
  refine ⟨(freeShift ((a : ℤ) • v) ⁻¹' M) ∩
      ⋂ k ∈ Finset.Ico k₀ a, (freeShift ((k : ℤ) • v) ⁻¹' M)ᶜ,
    (hM.isOpen.preimage (continuous_freeShift _)).inter (isOpen_biInter_finset fun _ _ ↦
      hM.isClosed.isOpen_compl.preimage (continuous_freeShift _)),
    ⟨(Nat.find_spec (hex x)).2, by
      simp only [mem_iInter, Finset.mem_Ico, mem_compl_iff, mem_preimage]
      exact fun k hk hm ↦ Nat.find_min (hex x) hk.2 ⟨hk.1, hm⟩⟩,
    fun y hyU ↦ le_antisymm (Nat.find_min' (hex y) ⟨(Nat.find_spec (hex x)).1, hyU.1⟩) (by
      by_contra hlt; push Not at hlt; have hmem := hyU.2
      simp only [mem_iInter, Finset.mem_Ico, mem_compl_iff, mem_preimage] at hmem
      exact hmem _ ⟨(Nat.find_spec (hex y)).1, hlt⟩ (Nat.find_spec (hex y)).2)⟩

private def colorIdx (j N r a b : ℕ) : ℕ :=
  if Even (a + b) ∨ r < a then if Even b then 2 * j else 2 * j + 1
  else if a = r then 2 * N else if Even b then 2 * j + 1 else 2 * j

private lemma colorIdx_lt {j N r a b : ℕ} (hj : j < N) : colorIdx j N r a b < 2 * N + 1 := by
  simp only [colorIdx]; split_ifs <;> omega

private lemma colorIdx_step_ne {j N r a b : ℕ} (hj : j < N) :
    colorIdx j N r (a + 1) b ≠ colorIdx j N r a (b + 1) := by
  simp only [colorIdx, show a + 1 + b = a + (b + 1) by omega]
  by_cases hev : Even (a + (b + 1)) <;> by_cases hb : Even b <;>
    simp only [hev, hb, Nat.even_add_one, true_or, false_or, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false] <;> (try split_ifs) <;> omega

private lemma colorIdx_boundary_ne {j N r a' b : ℕ} (hr : 2 ≤ r) (ha' : r < a') :
    colorIdx j N r 1 b ≠ colorIdx j N r a' 0 := by
  have hrhs : colorIdx j N r a' 0 = 2 * j := by simp [colorIdx, ha']
  have hlhs : colorIdx j N r 1 b = 2 * j + 1 := by
    simp only [colorIdx, show ¬ r < 1 by omega, show (1 : ℕ) ≠ r by omega, or_false, ite_false]
    by_cases hb : Even b <;> simp [add_comm 1 b, Nat.even_add_one, hb]
  rw [hlhs, hrhs]; omega

private lemma colorIdx_cases (j N r a b : ℕ) :
    colorIdx j N r a b = 2 * j ∨ colorIdx j N r a b = 2 * j + 1 ∨
      (colorIdx j N r a b = 2 * N ∧ a = r) := by
  simp only [colorIdx]; split_ifs with h1 h2 h3 h4 <;> simp_all

private lemma isContinuousProperEdgeColoring_compRight {X : Type*} [TopologicalSpace X]
    {G : SimpleGraph X} {k₁ k₂ : ℕ} {c : G.EdgeLabeling (Fin k₁)}
    (hc : IsContinuousProperEdgeColoring G c) {f : Fin k₁ → Fin k₂} (hf : Function.Injective f) :
    IsContinuousProperEdgeColoring G (c.compRight f) := by
  let _ : TopologicalSpace G.edgeSet := edgeQuotientTopology G
  let _ : TopologicalSpace (Fin k₁) := ⊥; let _ : TopologicalSpace (Fin k₂) := ⊥
  exact ⟨hc.1.compRight_of_injective hf, continuous_bot.comp hc.2⟩

/-- Computable separation bound ensuring that a clopen strong marker set yields a continuous
proper $(2 |S| + 1)$-edge-coloring of `schreierGraph S`, even for collinear generators. -/
def coloringSepBound {n : ℕ} (S : Finset (Fin n → ℤ)) : ℕ :=
  let M_norm := max 1 (S.sup intVecSupNorm)
  2 * (10 * (2 * M_norm + 2) ^ S.card + 1) * M_norm + 100

/-- Definitional unfolding of `Arxiv250200598.coloringSepBound`. -/
lemma coloringSepBound_def {n : ℕ} (S : Finset (Fin n → ℤ)) :
    coloringSepBound S = 2 * (10 * (2 * max 1 (S.sup intVecSupNorm) + 2) ^ S.card + 1) *
      max 1 (S.sup intVecSupNorm) + 100 := rfl

/-- `Arxiv250200598.coloringSepBound` is always at least $100$. -/
lemma hundred_le_coloringSepBound {n : ℕ} (S : Finset (Fin n → ℤ)) :
    100 ≤ coloringSepBound S := by rw [coloringSepBound_def]; omega

/-- `Arxiv250200598.coloringSepBound` is always at least $1$. -/
lemma one_le_coloringSepBound {n : ℕ} (S : Finset (Fin n → ℤ)) : 1 ≤ coloringSepBound S :=
  le_trans (by decide : 1 ≤ 100) (hundred_le_coloringSepBound S)

private theorem exists_continuous_proper_edgeColoring_core {n D d₀ : ℕ}
    (S S₀ : Finset (Fin n → ℤ))
    (hS₀_sub : S₀ ⊆ S.erase 0) (hS₀_anti : ∀ g ∈ S₀, -g ∉ S₀)
    (hS₀_cov : ∀ g ∈ S.erase 0, g ∈ S₀ ∨ -g ∈ S₀)
    (e : Fin S₀.card ≃ S₀) (r : Fin S₀.card → ℕ)
    (hr_ge : ∀ j, 2 ≤ r j) (hr_lt : ∀ j, r j * intVecSupNorm (e j).1 < d₀)
    (hr_sep : ∀ j₁ j₂ : Fin S₀.card, j₁ ≠ j₂ → ∀ δ₁ ≤ 1, ∀ δ₂ ≤ 1,
      ((r j₁ - δ₁ : ℕ) : ℤ) • (e j₁).1 ≠ ((r j₂ - δ₂ : ℕ) : ℤ) • (e j₂).1 ∧
      intVecSupNorm (((r j₁ - δ₁ : ℕ) : ℤ) • (e j₁).1 -
        ((r j₂ - δ₂ : ℕ) : ℤ) • (e j₂).1) < d₀)
    {M : Set (FreeBool n)} (hM_clopen : IsClopen M)
    (hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (d₀ : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ g ∈ S, g ≠ 0 → ∀ x : FreeBool n,
      (∃ a : ℕ, a ≤ D ∧ freeShift ((a : ℤ) • g) x ∈ M) ∧
      (∃ b : ℕ, b ≤ D ∧ freeShift ((-(b : ℤ)) • g) x ∈ M)) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (Fin (2 * S₀.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  classical
  let G := schreierGraph (A := Bool) (S : Set (Fin n → ℤ))
  have heS : ∀ j, (e j).1 ∈ S := fun j ↦ (Finset.mem_erase.mp (hS₀_sub (e j).2)).2
  have he0 : ∀ j, (e j).1 ≠ 0 := fun j ↦ (Finset.mem_erase.mp (hS₀_sub (e j).2)).1
  have hz1 : ∀ (k : ℤ) (v : Fin n → ℤ), k • v + v = (k + 1) • v := fun _ _ ↦ by
    rw [add_smul, one_smul]
  have ha_ex : ∀ j (x : FreeBool n), ∃ a : ℕ, 1 ≤ a ∧ freeShift ((a : ℤ) • (e j).1) x ∈ M :=
    fun j x ↦ let ⟨a', _, ha'⟩ := (hM_cov _ (heS j) (he0 j) (freeShift (e j).1 x)).1
      ⟨a' + 1, Nat.succ_le_succ (Nat.zero_le _),
        by rwa [Nat.cast_add, Nat.cast_one, ← hz1, freeShift_add]⟩
  have hb_ex : ∀ j (x : FreeBool n), ∃ b : ℕ, 0 ≤ b ∧ freeShift ((b : ℤ) • (-(e j).1)) x ∈ M :=
    fun j x ↦ let ⟨b, _, hb⟩ := (hM_cov _ (heS j) (he0 j) x).2
      ⟨b, Nat.zero_le _, by rwa [smul_neg, ← neg_smul]⟩
  let aFn : Fin S₀.card → FreeBool n → ℕ := fun j x ↦ Nat.find (ha_ex j x)
  let bFn : Fin S₀.card → FreeBool n → ℕ := fun j x ↦ Nat.find (hb_ex j x)
  have ha_pos : ∀ j x, 1 ≤ aFn j x := fun j x ↦ (Nat.find_spec (ha_ex j x)).1
  have ha_mem : ∀ j x, freeShift ((aFn j x : ℤ) • (e j).1) x ∈ M :=
    fun j x ↦ (Nat.find_spec (ha_ex j x)).2
  have ha_min : ∀ j x k, 1 ≤ k → k < aFn j x → freeShift ((k : ℤ) • (e j).1) x ∉ M :=
    fun j x k hk1 hlt hm ↦ Nat.find_min (ha_ex j x) hlt ⟨hk1, hm⟩
  have hb_mem : ∀ j x, freeShift ((-(bFn j x : ℤ)) • (e j).1) x ∈ M := fun j x ↦ by
    have h := (Nat.find_spec (hb_ex j x)).2; rwa [smul_neg, ← neg_smul] at h
  have hb_min : ∀ j x k, k < bFn j x → freeShift ((-(k : ℤ)) • (e j).1) x ∉ M :=
    fun j x k hlt hm ↦ Nat.find_min (hb_ex j x) hlt ⟨Nat.zero_le _, by rwa [smul_neg, ← neg_smul]⟩
  have hab_gt_r : ∀ j x, r j < aFn j x + bFn j x := fun j x ↦ by
    let m₀ := freeShift ((-(bFn j x : ℤ)) • (e j).1) x
    let m₁ := freeShift ((aFn j x : ℤ) • (e j).1) x
    have hsh : freeShift (((aFn j x + bFn j x : ℕ) : ℤ) • (e j).1) m₀ = m₁ := by
      simp only [m₀, m₁, ← freeShift_add]; congr 1
      rw [Nat.cast_add, add_smul, add_assoc, neg_smul, add_neg_cancel, add_zero]
    have hne : m₀ ≠ m₁ := fun heq ↦ by
      have h0 : (aFn j x + bFn j x) * intVecSupNorm (e j).1 = 0 := by
        rw [← intVecSupNorm_zsmul_nat, eq_zero_of_freeShift_eq (hsh.trans heq.symm),
          intVecSupNorm_zero]
      have := ha_pos j x; have := one_le_intVecSupNorm_of_ne_zero (he0 j); nlinarith
    have hsep := hM_sep m₀ (hb_mem j x) m₁ (ha_mem j x) hne ⟨_, hsh⟩
    rw [← hsh, orbitDist_freeShift_eq, intVecSupNorm_zsmul_nat, Nat.cast_le] at hsep
    have := hr_lt j; have := one_le_intVecSupNorm_of_ne_zero (he0 j); nlinarith
  have ha_of_mem : ∀ j x, x ∈ M → bFn j x = 0 ∧ r j < aFn j x := fun j x hxM ↦ by
    have hb0 : bFn j x = 0 := by
      by_contra hne; exact hb_min j x 0 (Nat.pos_of_ne_zero hne) (by simpa using hxM)
    have := hab_gt_r j x; omega
  have ha_step : ∀ j x, freeShift (e j).1 x ∉ M →
      aFn j (freeShift (e j).1 x) + 1 = aFn j x ∧ bFn j (freeShift (e j).1 x) = bFn j x + 1 := by
    intro j x hnotM; let y := freeShift (e j).1 x
    change aFn j y + 1 = aFn j x ∧ bFn j y = bFn j x + 1
    have ha_gt1 : 1 < aFn j x := by
      have := ha_pos j x; by_contra hle; have hm := ha_mem j x
      rw [show aFn j x = 1 by omega] at hm; exact hnotM (by simpa using hm)
    have ha_eq : aFn j y = aFn j x - 1 := le_antisymm (Nat.find_min' (ha_ex j y) ⟨by omega, by
        rw [← freeShift_add, hz1, show ((aFn j x - 1 : ℕ) : ℤ) + 1 = (aFn j x : ℤ) by omega]
        exact ha_mem j x⟩) (by
      by_contra hlt; push Not at hlt; have hm := ha_mem j y
      rw [← freeShift_add, hz1, show (aFn j y : ℤ) + 1 = ((aFn j y + 1 : ℕ) : ℤ) by omega] at hm
      exact ha_min j x _ (by omega) (by omega) hm)
    refine ⟨by omega, le_antisymm (Nat.find_min' (hb_ex j y) ⟨Nat.zero_le _, by
        rw [smul_neg, ← neg_smul, ← freeShift_add, hz1,
          show (-((bFn j x + 1 : ℕ) : ℤ)) + 1 = -(bFn j x : ℤ) by omega]; exact hb_mem j x⟩) ?_⟩
    by_contra hlt; push Not at hlt; have hm := hb_mem j y
    cases hb' : bFn j y with
    | zero => rw [hb'] at hm; exact hnotM (by simpa using hm)
    | succ m =>
      rw [hb', ← freeShift_add, hz1, show (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) by omega] at hm
      exact hb_min j x m (by omega) hm
  let colDir : Fin S₀.card → FreeBool n → Fin (2 * S₀.card + 1) :=
    fun j x ↦ ⟨colorIdx j.val S₀.card (r j) (aFn j x) (bFn j x), colorIdx_lt j.isLt⟩
  have hcol_loc : ∀ j, IsLocallyConstant (colDir j) := fun j ↦ by
    rw [IsLocallyConstant.iff_exists_open]; intro x
    rcases (isLocallyConstant_natFind_freeShift (e j).1 hM_clopen 1 (ha_ex j)).exists_open x with
      ⟨Ua, hUa, hxUa, hUaeq⟩
    rcases (isLocallyConstant_natFind_freeShift (-(e j).1) hM_clopen 0 (hb_ex j)).exists_open x
      with ⟨Ub, hUb, hxUb, hUbeq⟩
    exact ⟨Ua ∩ Ub, hUa.inter hUb, ⟨hxUa, hxUb⟩, fun y ⟨hyUa, hyUb⟩ ↦
      Fin.ext (by simp only [colDir, aFn, bFn, hUaeq y hyUa, hUbeq y hyUb])⟩
  have hedge_ex : ∀ p : G.edgeSet, ∃ j u, p.1 = s(u, freeShift (e j).1 u) := by
    have hrep : ∀ {x y : FreeBool n} {g : Fin n → ℤ}, g ∈ S → g ≠ 0 → freeShift g x = y →
        ∃ j u, s(x, y) = s(u, freeShift (e j).1 u) := fun {x y g} hgS hg0 hgx ↦
      (hS₀_cov g (Finset.mem_erase.mpr ⟨hg0, hgS⟩)).elim
        (fun hgS₀ ↦ ⟨e.symm ⟨g, hgS₀⟩, x, by rw [Equiv.apply_symm_apply, hgx]⟩)
        (fun hngS₀ ↦ ⟨e.symm ⟨-g, hngS₀⟩, y, by
          have hb : freeShift (-g) y = x := by rw [← hgx, freeShift_neg_add]
          rw [Equiv.apply_symm_apply, hb, Sym2.eq_swap]⟩)
    rintro ⟨e_val, he_mem⟩; induction e_val using Sym2.ind with
    | _ x y =>
      rcases schreierGraph_adj_iff.mp he_mem with ⟨hxy_ne, g, hgS, hg1 | hg2⟩
      · exact hrep hgS (fun h0 ↦ hxy_ne (by simpa [h0] using hg1)) hg1
      · rcases hrep (x := y) (y := x) hgS (fun h0 ↦ hxy_ne (by simpa [h0] using hg2))
          (by dsimp only at hg2; rw [← hg2, freeShift_add_neg]) with ⟨j, u, hu⟩
        exact ⟨j, u, by change s(x, y) = _; rw [Sym2.eq_swap, hu]⟩
  have hedge_uniq : ∀ j₁ j₂ (u₁ u₂ : FreeBool n),
      s(u₁, freeShift (e j₁).1 u₁) = s(u₂, freeShift (e j₂).1 u₂) → j₁ = j₂ ∧ u₁ = u₂ :=
    fun j₁ j₂ u₁ u₂ hsym ↦ (Sym2.eq_iff.mp hsym).elim
      (fun ⟨hu, hsh⟩ ↦ ⟨e.injective (Subtype.ext (freeShift_eq_iff_eq.mp (hu ▸ hsh))), hu⟩)
      (fun ⟨hu₁, hu₂⟩ ↦ by
        rw [hu₁, ← freeShift_add] at hu₂
        exact (hS₀_anti (e j₁).1 (e j₁).2
          ((eq_neg_of_add_eq_zero_right (eq_zero_of_freeShift_eq hu₂)).symm ▸ (e j₂).2)).elim)
  let c : G.EdgeLabeling (Fin (2 * S₀.card + 1)) := fun p ↦
    colDir (Classical.choose (hedge_ex p)) (Classical.choose (Classical.choose_spec (hedge_ex p)))
  have hc_eval : ∀ j u (hadj : G.Adj u (freeShift (e j).1 u)),
      c ⟨s(u, freeShift (e j).1 u), hadj⟩ = colDir j u := fun j u hadj ↦ by
    let p : G.edgeSet := ⟨s(u, freeShift (e j).1 u), hadj⟩
    rcases hedge_uniq _ j _ u (Classical.choose_spec (Classical.choose_spec (hedge_ex p))).symm
      with ⟨hj, hu⟩
    change colDir (Classical.choose (hedge_ex p))
      (Classical.choose (Classical.choose_spec (hedge_ex p))) = colDir j u; rw [hu, hj]
  refine ⟨c, ?_, ?_⟩
  · rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
    rcases hedge_ex ⟨s(v, w₁), h₁⟩ with ⟨j₁, u₁, hsym₁⟩
    rcases hedge_ex ⟨s(v, w₂), h₂⟩ with ⟨j₂, u₂, hsym₂⟩; dsimp only at hsym₁ hsym₂
    have hmem_v : ∀ {w j u}, s(v, w) = s(u, freeShift (e j).1 u) →
        v = u ∨ v = freeShift (e j).1 u := fun h ↦ by
      simpa [Sym2.mem_iff] using (h ▸ Sym2.mem_mk_left v _ : v ∈ s(_, _))
    have hv₁ := hmem_v hsym₁; have hv₂ := hmem_v hsym₂
    have hce : ∀ {w} {hw : G.Adj v w} {j u}, s(v, w) = s(u, freeShift (e j).1 u) →
        c ⟨s(v, w), hw⟩ = colDir j u := fun {w hw j u} h ↦
      (congr_arg c (Subtype.ext h)).trans (hc_eval j u (show s(u, _) ∈ G.edgeSet from h ▸ hw))
    rw [hce hsym₁, hce hsym₂] at hcol
    by_cases hj : j₁ = j₂
    · subst hj; by_cases hu : u₁ = u₂
      · subst hu; exact (Sym2.eq_iff.mp (hsym₁.trans hsym₂.symm)).elim (·.2)
          fun ⟨_, hvw⟩ ↦ (G.loopless.irrefl v (hvw ▸ h₁)).elim
      · exfalso
        have hstep_ne : ∀ x, colDir j₁ x ≠ colDir j₁ (freeShift (e j₁).1 x) := fun x heq ↦ by
          have hv := congr_arg Fin.val heq; dsimp only [colDir] at hv
          by_cases hxM : freeShift (e j₁).1 x ∈ M
          · have ha1 : aFn j₁ x = 1 := le_antisymm
              (Nat.find_min' (ha_ex j₁ x) ⟨le_rfl, by simpa using hxM⟩) (ha_pos j₁ x)
            rcases ha_of_mem j₁ _ hxM with ⟨hb_next, ha_next⟩
            rw [ha1, hb_next] at hv; exact colorIdx_boundary_ne (hr_ge j₁) ha_next hv
          · rcases ha_step j₁ x hxM with ⟨ha_st, hb_st⟩
            rw [← ha_st, hb_st] at hv; exact colorIdx_step_ne j₁.isLt hv
        rcases hv₁ with rfl | hv₁' <;> rcases hv₂ with rfl | hv₂'
        exacts [hu rfl, hstep_ne u₂ (hv₂' ▸ hcol).symm, hstep_ne u₁ (hv₁' ▸ hcol),
          hu (freeShift_injective (e j₁).1 (hv₁'.symm.trans hv₂'))]
    · exfalso
      have hval := congr_arg Fin.val hcol; dsimp only [colDir] at hval
      have hstar : aFn j₁ u₁ = r j₁ ∧ aFn j₂ u₂ = r j₂ := by
        have hne_val : j₁.val ≠ j₂.val := fun h ↦ hj (Fin.ext h)
        rcases colorIdx_cases j₁.val S₀.card (r j₁) (aFn j₁ u₁) (bFn j₁ u₁) with
          h1 | h1 | ⟨h1, ha1⟩ <;>
          rcases colorIdx_cases j₂.val S₀.card (r j₂) (aFn j₂ u₂) (bFn j₂ u₂) with
            h2 | h2 | ⟨h2, ha2⟩ <;> first | exact ⟨ha1, ha2⟩ | omega
      have hmk : ∀ j u, aFn j u = r j → (v = u ∨ v = freeShift (e j).1 u) →
          ∃ δ ≤ 1, freeShift (((r j - δ : ℕ) : ℤ) • (e j).1) v ∈ M := fun j u ha_eq hv ↦ by
        have := hr_ge j; rcases hv with rfl | rfl
        · exact ⟨0, Nat.zero_le 1, by simpa [ha_eq] using ha_mem j v⟩
        · exact ⟨1, le_rfl, by
            rw [← freeShift_add, hz1, show ((r j - 1 : ℕ) : ℤ) + 1 = (r j : ℤ) by omega, ← ha_eq]
            exact ha_mem j u⟩
      rcases hmk j₁ u₁ hstar.1 hv₁ with ⟨δ₁, hδ₁, hm₁⟩
      rcases hmk j₂ u₂ hstar.2 hv₂ with ⟨δ₂, hδ₂, hm₂⟩
      rcases hr_sep j₁ j₂ hj δ₁ hδ₁ δ₂ hδ₂ with ⟨hvec_ne, hnorm_lt⟩
      have hsep := hM_sep _ hm₁ _ hm₂ (fun h ↦ hvec_ne (freeShift_eq_iff_eq.mp h)) (by simp)
      rw [orbitDist_freeShift_freeShift, intVecSupDist_def, Nat.cast_le] at hsep; omega
  · have hadj_e : ∀ j u, G.Adj u (freeShift (e j).1 u) := fun j u ↦ schreierGraph_adj_iff.mpr
      ⟨fun h ↦ he0 j (eq_zero_of_freeShift_eq h.symm), (e j).1, heS j, Or.inl rfl⟩
    refine continuous_edgeLabeling_schreierGraph_of_locallyConstant S c fun g hgS hg0 ↦ ?_
    let f : FreeBool n → Fin (2 * S₀.card + 1) := fun x ↦ c ⟨s(x, freeShift g x),
      schreierGraph_adj_iff.mpr ⟨fun h ↦ hg0 (eq_zero_of_freeShift_eq h.symm), g, hgS, Or.inl rfl⟩⟩
    change IsLocallyConstant f
    rcases hS₀_cov g (Finset.mem_erase.mpr ⟨hg0, hgS⟩) with hgS₀ | hngS₀
    · let j := e.symm ⟨g, hgS₀⟩; have hjg : (e j).1 = g := by simp [j]
      exact (show f = colDir j from funext fun x ↦ (congr_arg c (Subtype.ext (by
        change s(x, freeShift g x) = s(x, freeShift (e j).1 x); rw [hjg]))).trans
        (hc_eval j x (hadj_e j x))) ▸ hcol_loc j
    · let j := e.symm ⟨-g, hngS₀⟩; have hjg : (e j).1 = -g := by simp [j]
      exact (show f = (colDir j) ∘ (freeShift g) from funext fun x ↦ (congr_arg c (Subtype.ext (by
        change s(x, freeShift g x) = s(freeShift g x, freeShift (e j).1 (freeShift g x))
        rw [hjg, freeShift_neg_add, Sym2.eq_swap]))).trans (hc_eval j _ (hadj_e j _))) ▸
        (hcol_loc j).comp_continuous (continuous_freeShift g)

/-- Every clopen strong marker set with separation at least `Arxiv250200598.coloringSepBound S`
induces a continuous proper $(2 |S| + 1)$-edge-coloring of the Schreier graph on
$F(2^{\mathbb{Z}^n})$ generated by `S`. -/
theorem exists_continuous_proper_edgeColoring_of_strongMarker {n D : ℕ}
    (S : Finset (Fin n → ℤ))
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM_clopen : IsClopen M)
    (hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y →
      (coloringSepBound S : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ g ∈ S, g ≠ 0 → ∀ x : addFreePart Bool (Fin n → ℤ),
      (∃ a : ℕ, a ≤ D ∧ freeShift ((a : ℤ) • g) x ∈ M) ∧
      (∃ b : ℕ, b ≤ D ∧ freeShift ((-(b : ℤ)) • g) x ∈ M)) :
    ∃ c : (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).EdgeLabeling
        (Fin (2 * S.card + 1)),
      IsContinuousProperEdgeColoring (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))) c := by
  classical
  rcases exists_oriented_subset (S.erase 0) (Finset.notMem_erase 0 S) with
    ⟨S₀, hS₀_sub, hS₀_anti, hS₀_cov⟩
  let e : Fin S₀.card ≃ S₀ := S₀.equivFin.symm; let N : ℕ := max 1 (S.sup intVecSupNorm)
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hS₀_card : S₀.card ≤ S.card := (Finset.card_le_card hS₀_sub).trans Finset.card_erase_le
  have he_le : ∀ j, intVecSupNorm (e j).1 ≤ N := fun j ↦
    (Finset.le_sup (f := intVecSupNorm) (Finset.mem_erase.mp (hS₀_sub (e j).2)).2).trans
      (le_max_right 1 _)
  let r : Fin S₀.card → ℕ := fun j ↦ 10 * (2 * N + 2) ^ j.val
  have hr10 : ∀ j, 10 ≤ r j := fun j ↦ by
    have : 1 ≤ (2 * N + 2) ^ j.val := Nat.one_le_pow _ _ (by omega); dsimp [r]; nlinarith
  have hr_top : ∀ j, r j ≤ 10 * (2 * N + 2) ^ S.card := fun j ↦ Nat.mul_le_mul_left 10
    (Nat.pow_le_pow_right (by omega) (le_trans (Nat.le_of_lt j.isLt) hS₀_card))
  have hr_lt : ∀ j, r j * intVecSupNorm (e j).1 < coloringSepBound S := fun j ↦ by
    rw [coloringSepBound_def]; have := Nat.mul_le_mul (hr_top j) (he_le j)
    change r j * intVecSupNorm (e j).1 < 2 * (10 * (2 * N + 2) ^ S.card + 1) * N + 100; nlinarith
  have hr_sep : ∀ j₁ j₂ : Fin S₀.card, j₁ ≠ j₂ → ∀ δ₁ ≤ 1, ∀ δ₂ ≤ 1,
      ((r j₁ - δ₁ : ℕ) : ℤ) • (e j₁).1 ≠ ((r j₂ - δ₂ : ℕ) : ℤ) • (e j₂).1 ∧
      intVecSupNorm (((r j₁ - δ₁ : ℕ) : ℤ) • (e j₁).1 -
        ((r j₂ - δ₂ : ℕ) : ℤ) • (e j₂).1) < coloringSepBound S := fun j₁ j₂ hj δ₁ hδ₁ δ₂ hδ₂ ↦ by
    have hlt : ∀ (a b : Fin S₀.card) da db, a.val < b.val → da ≤ 1 → db ≤ 1 →
        intVecSupNorm (((r a - da : ℕ) : ℤ) • (e a).1) <
          intVecSupNorm (((r b - db : ℕ) : ℤ) • (e b).1) := fun a b da db hab hda hdb ↦ by
      rw [intVecSupNorm_zsmul_nat, intVecSupNorm_zsmul_nat]
      have h1 := Nat.mul_le_mul (Nat.sub_le (r a) da) (he_le a)
      have hb_pos : 1 ≤ intVecSupNorm (e b).1 :=
        one_le_intVecSupNorm_of_ne_zero (Finset.mem_erase.mp (hS₀_sub (e b).2)).1
      have h2 : r b - 1 ≤ (r b - db) * intVecSupNorm (e b).1 :=
        (Nat.sub_le_sub_left hdb _).trans (by simpa using Nat.mul_le_mul_left (r b - db) hb_pos)
      have hpow : (2 * N + 2) * r a ≤ r b := by
        rw [show (2 * N + 2) * r a = 10 * (2 * N + 2) ^ (a.val + 1) by dsimp [r]; ring]
        exact Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) hab)
      have := hr10 a; have := hr10 b; have : r a * N + 1 < r b := by nlinarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by omega) h2)
    refine ⟨fun heq ↦ (lt_or_gt_of_ne (fun h ↦ hj (Fin.ext h))).elim
        (fun h ↦ ne_of_lt (hlt _ _ _ _ h hδ₁ hδ₂) (congr_arg intVecSupNorm heq))
        (fun h ↦ ne_of_gt (hlt _ _ _ _ h hδ₂ hδ₁) (congr_arg intVecSupNorm heq)), ?_⟩
    have htri : intVecSupNorm (((r j₁ - δ₁ : ℕ) : ℤ) • (e j₁).1 -
          ((r j₂ - δ₂ : ℕ) : ℤ) • (e j₂).1) ≤
        (r j₁ - δ₁) * intVecSupNorm (e j₁).1 + (r j₂ - δ₂) * intVecSupNorm (e j₂).1 := by
      rw [sub_eq_add_neg, ← intVecSupNorm_zsmul_nat, ← intVecSupNorm_zsmul_nat]
      exact (intVecSupNorm_add_le _ _).trans (by rw [intVecSupNorm_neg])
    have := Nat.mul_le_mul ((Nat.sub_le (r j₁) δ₁).trans (hr_top j₁)) (he_le j₁)
    have := Nat.mul_le_mul ((Nat.sub_le (r j₂) δ₂).trans (hr_top j₂)) (he_le j₂)
    rw [coloringSepBound_def]
    change intVecSupNorm _ < 2 * (10 * (2 * N + 2) ^ S.card + 1) * N + 100; nlinarith
  rcases exists_continuous_proper_edgeColoring_core S S₀ hS₀_sub hS₀_anti hS₀_cov e r
    (fun j ↦ le_trans (by decide : 2 ≤ 10) (hr10 j)) hr_lt hr_sep
    hM_clopen hM_sep hM_cov with ⟨c₀, hc₀⟩
  exact ⟨c₀.compRight (Fin.castLE (by omega)),
    isContinuousProperEdgeColoring_compRight hc₀ (Fin.castLE_injective _)⟩

/-- Every $100$-separated clopen strong marker set for the standard basis directions on
$F(2^{\mathbb{Z}^n})$ induces a continuous proper $(2n + 1)$-edge-coloring of the standard
Schreier graph `Descriptive.stdSchreierGraph Bool n` (`thm:coloring` of `main.tex`). -/
theorem exists_continuous_proper_edgeColoring_stdSchreier_of_strongMarker {n D : ℕ}
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM_clopen : IsClopen M)
    (hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y → (100 : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ (i : Fin n) (x : addFreePart Bool (Fin n → ℤ)),
      (∃ a : ℕ, a ≤ D ∧ freeShift ((a : ℤ) • stdBasisVec n i) x ∈ M) ∧
      (∃ b : ℕ, b ≤ D ∧ freeShift ((-(b : ℤ)) • stdBasisVec n i) x ∈ M)) :
    ∃ c : (stdSchreierGraph Bool n).EdgeLabeling (Fin (2 * n + 1)),
      IsContinuousProperEdgeColoring (stdSchreierGraph Bool n) c := by
  classical
  let S : Finset (Fin n → ℤ) := Finset.univ.image (stdBasisVec n)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (stdBasisVec_injective n), Finset.card_fin]
  have hS_erase : S.erase 0 = S := Finset.erase_eq_of_notMem <| by simp [S, stdBasisVec_ne_zero]
  have hS_anti : ∀ g ∈ S, -g ∉ S := fun g hg hng ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hg hng
    rcases hg with ⟨i, rfl⟩; rcases hng with ⟨j, hj⟩; have hi := congr_fun hj i
    by_cases hij : i = j; · subst hij; simp [stdBasisVec_self] at hi
    · simp [stdBasisVec_self, stdBasisVec_ne hij] at hi
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hr_sep : ∀ j₁ j₂ : Fin S.card, j₁ ≠ j₂ → ∀ δ₁ ≤ 1, ∀ δ₂ ≤ 1,
      ((10 - δ₁ : ℕ) : ℤ) • (e j₁).1 ≠ ((10 - δ₂ : ℕ) : ℤ) • (e j₂).1 ∧
      intVecSupNorm (((10 - δ₁ : ℕ) : ℤ) • (e j₁).1 -
        ((10 - δ₂ : ℕ) : ℤ) • (e j₂).1) < 100 := fun j₁ j₂ hj δ₁ hδ₁ δ₂ hδ₂ ↦ by
    rcases Finset.mem_image.mp (e j₁).2 with ⟨i₁, _, hi₁⟩
    rcases Finset.mem_image.mp (e j₂).2 with ⟨i₂, _, hi₂⟩
    have hij : i₁ ≠ i₂ := fun h ↦ hj (e.injective (Subtype.ext (by rw [← hi₁, ← hi₂, h])))
    rw [← hi₁, ← hi₂]
    refine ⟨fun heq ↦ by
        have hc := congr_fun heq i₁; simp [stdBasisVec_self, stdBasisVec_ne hij] at hc; omega,
      lt_of_le_of_lt ((intVecSupNorm_le_iff _ _).mpr fun k ↦ by
        by_cases hk1 : k = i₁; · subst hk1; simp [stdBasisVec_self, stdBasisVec_ne hij]
        · by_cases hk2 : k = i₂; · subst hk2; simp [stdBasisVec_self, stdBasisVec_ne hij.symm]
          · simp [stdBasisVec_ne hk1, stdBasisVec_ne hk2]) (by decide : 10 < 100)⟩
  rcases exists_continuous_proper_edgeColoring_core S S (by rw [hS_erase]) hS_anti
    (fun g hg ↦ Or.inl (hS_erase ▸ hg)) e (fun _ ↦ 10) (fun _ ↦ by decide)
    (fun j ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
             by rw [← hi, intVecSupNorm_stdBasisVec]; decide)
    hr_sep hM_clopen hM_sep
    (fun g hg _ x ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hg; hi ▸ hM_cov i x) with ⟨c₀, hc₀⟩
  rw [show stdSchreierGraph Bool n = schreierGraph (A := Bool) (S : Set (Fin n → ℤ)) by
    rw [stdSchreierGraph_def]; simp [S]]
  exact ⟨c₀.compRight (Fin.cast (by omega)),
    isContinuousProperEdgeColoring_compRight hc₀ (Fin.cast_injective _)⟩

end EdgeColoringConstruction

/-! ### Section 2: Clopen Tree Sections -/

section TreeSectionDefs

/-- A subgraph `T` of `stdSchreierGraph Bool n` is a *tree section* if `T.coe` is acyclic and
every connected component of `T.coe` is infinite. -/
def IsTreeSection {n : ℕ} (T : (stdSchreierGraph Bool n).Subgraph) : Prop :=
  T.coe.IsAcyclic ∧ ∀ v : T.verts, {w : T.verts | T.coe.Reachable v w}.Infinite

/-- Definitional unfolding of `Arxiv250200598.IsTreeSection`. -/
lemma isTreeSection_def {n : ℕ} (T : (stdSchreierGraph Bool n).Subgraph) :
    IsTreeSection T =
      (T.coe.IsAcyclic ∧ ∀ v : T.verts, {w : T.verts | T.coe.Reachable v w}.Infinite) := rfl

/-- Characterization of `Arxiv250200598.IsTreeSection`. -/
@[simp, grind =] lemma isTreeSection_iff {n : ℕ} (T : (stdSchreierGraph Bool n).Subgraph) :
    IsTreeSection T ↔
      T.coe.IsAcyclic ∧ ∀ v : T.verts, {w : T.verts | T.coe.Reachable v w}.Infinite := Iff.rfl

/-- A subgraph `T` of a topological graph `G` is *clopen* if `T.verts` is clopen and its edge set
is clopen in `Arxiv250200598.edgeQuotientTopology G`. -/
def IsClopenSubgraph {X : Type*} [TopologicalSpace X] {G : SimpleGraph X}
    (T : G.Subgraph) : Prop :=
  IsClopen T.verts ∧
    @IsClopen G.edgeSet (edgeQuotientTopology G) {e : G.edgeSet | e.1 ∈ T.edgeSet}

/-- Definitional unfolding of `Arxiv250200598.IsClopenSubgraph`. -/
lemma isClopenSubgraph_def {X : Type*} [TopologicalSpace X] {G : SimpleGraph X}
    (T : G.Subgraph) :
    IsClopenSubgraph T = (IsClopen T.verts ∧
      @IsClopen G.edgeSet (edgeQuotientTopology G) {e : G.edgeSet | e.1 ∈ T.edgeSet}) := rfl

/-- Characterization of `Arxiv250200598.IsClopenSubgraph`. -/
@[simp, grind =] lemma isClopenSubgraph_iff {X : Type*} [TopologicalSpace X] {G : SimpleGraph X}
    (T : G.Subgraph) :
    IsClopenSubgraph T ↔ IsClopen T.verts ∧
      @IsClopen G.edgeSet (edgeQuotientTopology G) {e : G.edgeSet | e.1 ∈ T.edgeSet} := Iff.rfl

/-- A subset $S \subseteq F(2^{\mathbb{Z}^n})$ is a *complete section* if it meets every orbit. -/
def IsCompleteSection {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) : Prop :=
  ∀ x, ∃ y ∈ S, SameOrbit x y

/-- Definitional unfolding of `Arxiv250200598.IsCompleteSection`. -/
lemma isCompleteSection_def {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) :
    IsCompleteSection S = ∀ x, ∃ y ∈ S, SameOrbit x y := rfl

/-- Characterization of `Arxiv250200598.IsCompleteSection`. -/
@[simp, grind =]
lemma isCompleteSection_iff {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) :
    IsCompleteSection S ↔ ∀ x, ∃ y ∈ S, SameOrbit x y := Iff.rfl

/-- A subset $S \subseteq F(2^{\mathbb{Z}^n})$ is *co-complete* if its complement meets every
orbit. -/
def IsCoCompleteSection {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) : Prop :=
  ∀ x, ∃ y ∉ S, SameOrbit x y

/-- Definitional unfolding of `Arxiv250200598.IsCoCompleteSection`. -/
lemma isCoCompleteSection_def {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) :
    IsCoCompleteSection S = ∀ x, ∃ y ∉ S, SameOrbit x y := rfl

/-- Characterization of `Arxiv250200598.IsCoCompleteSection`. -/
@[simp, grind =]
lemma isCoCompleteSection_iff {n : ℕ} (S : Set (addFreePart Bool (Fin n → ℤ))) :
    IsCoCompleteSection S ↔ ∀ x, ∃ y ∉ S, SameOrbit x y := Iff.rfl

end TreeSectionDefs

section TreeSectionConstruction

private theorem isAcyclic_of_functional_aperiodic {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hG : ∀ u w, G.Adj u w ↔ f u = w ∨ f w = u)
    (haper : ∀ v : V, ∀ m : ℕ, 0 < m → f^[m] v ≠ v) : G.IsAcyclic := by
  have hbwd : ∀ {u : V} (c : G.Walk u u), c.IsCycle →
      f (c.getVert 1) = c.getVert 0 → False := fun c hc h0 ↦ by
    have hL3 := hc.three_le_length
    have hall : ∀ i < c.length, f (c.getVert (i + 1)) = c.getVert i := fun i ↦ by
      induction i with
      | zero => exact fun _ ↦ h0
      | succ k ih =>
        exact fun hk ↦ ((hG _ _).mp (c.adj_getVert_succ hk)).elim (fun hfwd ↦ False.elim <|
          (by simpa using hc.getVert_sub_one_ne_getVert_add_one (i := k + 1) (by omega) :
            c.getVert k ≠ c.getVert (k + 2)) ((ih (by omega)).symm.trans hfwd)) id
    have hiter : ∀ j ≤ c.length, f^[j] (c.getVert c.length) = c.getVert (c.length - j) := fun j ↦ by
      induction j with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [Function.iterate_succ_apply', ih (by omega)]
        simpa [show c.length - (k + 1) + 1 = c.length - k by omega] using
          hall (c.length - (k + 1)) (by omega)
    exact haper _ c.length (by omega)
      (by simpa [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using
        hiter c.length le_rfl)
  intro u c hc; have hL3 := hc.three_le_length
  rcases (hG _ _).mp (c.adj_getVert_succ (i := 0) (by omega)) with hfwd | h0
  · refine hbwd c.reverse hc.reverse ?_
    rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse, Nat.sub_zero]
    have hadj : G.Adj (c.getVert (c.length - 1)) (c.getVert c.length) := by
      simpa [show c.length - 1 + 1 = c.length by omega] using
        c.adj_getVert_succ (i := c.length - 1) (by omega)
    exact ((hG _ _).mp hadj).elim id fun hlast ↦ False.elim <| hc.snd_ne_penultimate (by
      have h0' : c.getVert c.length = c.getVert 0 := by simp
      simpa [SimpleGraph.Walk.snd, SimpleGraph.Walk.penultimate] using
        (by rw [← hfwd, ← h0', hlast] : c.getVert 1 = c.getVert (c.length - 1)))
  · exact hbwd c hc h0

private def handleOffset {n : ℕ} (hn : 2 ≤ n) : Fin 5 → (Fin n → ℤ)
  | 0 => -stdBasisVec n ⟨1, by omega⟩
  | 1 => -stdBasisVec n ⟨0, by omega⟩ - stdBasisVec n ⟨1, by omega⟩
  | 2 => -stdBasisVec n ⟨0, by omega⟩
  | 3 => -stdBasisVec n ⟨0, by omega⟩ + stdBasisVec n ⟨1, by omega⟩
  | 4 => stdBasisVec n ⟨1, by omega⟩

private lemma intVecSupNorm_handleOffset {n : ℕ} (hn : 2 ≤ n) (m : Fin 5) :
    intVecSupNorm (handleOffset hn m) = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  refine le_antisymm ((intVecSupNorm_le_iff _ _).mpr fun k ↦ by
    fin_cases m <;> by_cases hk0 : k = i0 <;> by_cases hk1 : k = i1 <;>
      simp_all [handleOffset, i0, i1, stdBasisVec_self, stdBasisVec_ne])
    (one_le_intVecSupNorm_of_ne_zero fun h0 ↦ by
      have c0 := congr_fun h0 i0; have c1 := congr_fun h0 i1
      fin_cases m <;> simp [handleOffset, i0, i1, stdBasisVec_self, stdBasisVec_ne h01] at c0 c1)

private lemma handleOffset_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (handleOffset hn) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  intro a b hab; have h0 := congr_fun hab i0; have h1 := congr_fun hab i1
  fin_cases a <;> fin_cases b <;>
    simp [handleOffset, i0, i1, stdBasisVec_self, stdBasisVec_ne h01,
      stdBasisVec_ne h01.symm] at h0 h1 ⊢

private def treeHUnion {n : ℕ} (hn : 2 ≤ n) (M : Set (FreeBool n)) : Set (FreeBool n) :=
  ⋃ m : Fin 5, freeShift (-handleOffset hn m) ⁻¹' M

private def treeLInt {n : ℕ} (hn : 2 ≤ n) (D : ℕ) (M : Set (FreeBool n)) : Set (FreeBool n) :=
  {v | ∃ j ∈ Finset.Icc 2 D,
    freeShift ((-(j : ℤ)) • stdBasisVec n ⟨1, by omega⟩) v ∈ M ∧
    ∀ t ∈ Finset.Icc 2 j,
      freeShift (((t : ℤ) - (j : ℤ)) • stdBasisVec n ⟨1, by omega⟩) v ∉ treeHUnion hn M}

private def treeStepVec {n : ℕ} (hn : 2 ≤ n)
    (M : Set (FreeBool n)) [∀ x, Decidable (x ∈ M)] (v : FreeBool n) : Fin n → ℤ :=
  if freeShift (-handleOffset hn 0) v ∈ M then -stdBasisVec n ⟨0, by omega⟩
  else if freeShift (-handleOffset hn 3) v ∈ M then stdBasisVec n ⟨0, by omega⟩
  else stdBasisVec n ⟨1, by omega⟩

private lemma treeStepVec_i1_nonneg {n : ℕ} (hn : 2 ≤ n) (M : Set (FreeBool n))
    [∀ x, Decidable (x ∈ M)] (v : FreeBool n) : 0 ≤ treeStepVec hn M v ⟨1, by omega⟩ := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  dsimp only [treeStepVec]; split_ifs <;> simp [stdBasisVec_ne h01.symm, stdBasisVec_self]

private lemma treeStepVec_ne_zero {n : ℕ} (hn : 2 ≤ n) (M : Set (FreeBool n))
    [∀ x, Decidable (x ∈ M)] (v : FreeBool n) :
    treeStepVec hn M v ≠ 0 := by
  dsimp only [treeStepVec]; split_ifs <;> simp [stdBasisVec_ne_zero]

private lemma treeStepVec_eq_iff {n : ℕ} (hn : 2 ≤ n) (M : Set (FreeBool n))
    [∀ x, Decidable (x ∈ M)] (v : FreeBool n) :
    (treeStepVec hn M v = -stdBasisVec n ⟨0, by omega⟩ ↔
      freeShift (-handleOffset hn 0) v ∈ M) ∧
    (treeStepVec hn M v = stdBasisVec n ⟨0, by omega⟩ ↔
      freeShift (-handleOffset hn 0) v ∉ M ∧ freeShift (-handleOffset hn 3) v ∈ M) ∧
    (treeStepVec hn M v = stdBasisVec n ⟨1, by omega⟩ ↔
      freeShift (-handleOffset hn 0) v ∉ M ∧ freeShift (-handleOffset hn 3) v ∉ M) := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hne : ∀ {s t : Fin n → ℤ}, s i0 ≠ t i0 → s ≠ t := fun h heq ↦ h (congr_fun heq i0)
  have hne1 : -stdBasisVec n i0 ≠ stdBasisVec n i0 := hne (by simp [stdBasisVec_self])
  have hne2 : stdBasisVec n i1 ≠ -stdBasisVec n i0 :=
    hne (by simp [stdBasisVec_self, stdBasisVec_ne h01])
  have hne3 : stdBasisVec n i1 ≠ stdBasisVec n i0 :=
    hne (by simp [stdBasisVec_self, stdBasisVec_ne h01])
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [treeStepVec]; split_ifs with h0 h3)
  exacts [iff_of_true rfl h0, iff_of_false hne1.symm h0, iff_of_false hne2 h0,
    iff_of_false hne1 (·.1 h0), iff_of_true rfl ⟨h0, h3⟩, iff_of_false hne3 (fun h ↦ h3 h.2),
    iff_of_false hne2.symm (·.1 h0), iff_of_false hne3.symm (·.2 h3),
    iff_of_true rfl ⟨h0, h3⟩]

/-- For $n \ge 2$, every $10$-separated clopen strong marker set for the standard basis
directions on $F(2^{\mathbb{Z}^n})$ yields a clopen tree section in `stdSchreierGraph Bool n`
that is both complete and co-complete (`thm:tree` of `main.tex`). -/
theorem exists_clopen_treeSection_of_strongMarker {n D : ℕ} (hn : 2 ≤ n)
    {M : Set (addFreePart Bool (Fin n → ℤ))} (hM_clopen : IsClopen M)
    (hM_sep : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → SameOrbit x y →
      (10 : ℕ∞) ≤ orbitDist x y)
    (hM_cov : ∀ (i : Fin n) (x : addFreePart Bool (Fin n → ℤ)),
      (∃ a : ℕ, a ≤ D ∧ freeShift ((a : ℤ) • stdBasisVec n i) x ∈ M) ∧
      (∃ b : ℕ, b ≤ D ∧ freeShift ((-(b : ℤ)) • stdBasisVec n i) x ∈ M)) :
    ∃ T : (stdSchreierGraph Bool n).Subgraph,
      IsClopenSubgraph T ∧ IsTreeSection T ∧
      IsCompleteSection T.verts ∧ IsCoCompleteSection T.verts := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let e0 : Fin n → ℤ := stdBasisVec n i0; let e1 : Fin n → ℤ := stdBasisVec n i1
  have hadd_e1 : ∀ a : ℤ, a • e1 + e1 = (a + 1) • e1 := fun _ ↦ by rw [add_smul, one_smul]
  have hclM : ∀ v : Fin n → ℤ, IsClopen (freeShift v ⁻¹' M) := fun _ ↦
    hM_clopen.preimage (continuous_freeShift _)
  have hM_dist : ∀ {x y : FreeBool n} {g : Fin n → ℤ},
      x ∈ M → y ∈ M → x ≠ y → freeShift g x = y → 10 ≤ intVecSupNorm g := by
    intro x y g hx hy hne hsh; have hsep := hM_sep _ hx _ hy hne ⟨_, hsh⟩
    rw [← hsh, orbitDist_freeShift_eq] at hsep; exact_mod_cast hsep
  have hH_iff : ∀ v, v ∈ treeHUnion hn M ↔
      ∃ x ∈ M, ∃ m : Fin 5, freeShift (handleOffset hn m) x = v := fun v ↦ by
    simp only [treeHUnion, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨_, hm, m, freeShift_add_neg _ _⟩,
      fun ⟨x, hxM, m, hm⟩ ↦ ⟨m, by rw [← hm, freeShift_neg_add]; exact hxM⟩⟩
  have hH_clopen : IsClopen (treeHUnion hn M) := isClopen_iUnion_of_finite fun _ ↦ hclM _
  have hH_uniq : ∀ {x y : FreeBool n} {m₁ m₂ : Fin 5}, x ∈ M → y ∈ M →
      freeShift (handleOffset hn m₁) x = freeShift (handleOffset hn m₂) y →
      x = y ∧ m₁ = m₂ := fun {x y m₁ m₂} hxM hyM heq ↦ by
    have hxy : x = y := by
      by_contra hne
      have h1 := hM_dist hxM hyM hne (show freeShift (-handleOffset hn m₂ + handleOffset hn m₁) x =
        y by rw [freeShift_add, heq, freeShift_neg_add])
      have := (intVecSupNorm_add_le (-handleOffset hn m₂) (handleOffset hn m₁)).trans_eq
        (by rw [intVecSupNorm_neg, intVecSupNorm_handleOffset, intVecSupNorm_handleOffset]); omega
    subst hxy; exact ⟨rfl, handleOffset_injective hn (freeShift_eq_iff_eq.mp heq)⟩
  have hk_ex : ∀ x ∈ M, ∃ k : ℕ, 2 ≤ k ∧ k ≤ D + 1 ∧
      freeShift ((k : ℤ) • e1) x ∈ treeHUnion hn M := fun x hxM ↦ by
    rcases (hM_cov i1 (freeShift ((2 : ℤ) • e1) x)).1 with ⟨a, haD, haM⟩
    have ha_sh : freeShift (((a + 2 : ℕ) : ℤ) • e1) x ∈ M := by
      rwa [show freeShift (((a + 2 : ℕ) : ℤ) • e1) x =
        freeShift ((a : ℤ) • e1) (freeShift ((2 : ℤ) • e1) x) by
        rw [← freeShift_add, Nat.cast_add, add_smul]; rfl]
    have ha_ge8 : 8 ≤ a := by
      have := hM_dist hxM ha_sh (fun heq ↦ by
        have h1 := congr_fun (eq_zero_of_freeShift_eq heq.symm) i1
        simp [e1, stdBasisVec_self] at h1; omega) rfl
      rw [intVecSupNorm_zsmul_nat, intVecSupNorm_stdBasisVec, mul_one] at this; omega
    refine ⟨a + 1, by omega, by omega, (hH_iff _).mpr ⟨_, ha_sh, 0, ?_⟩⟩
    rw [← freeShift_add]; congr 1; simp only [handleOffset, e1, i1]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_smul, add_smul, one_smul]; abel
  have hk_ge9 : ∀ x ∈ M, ∀ k : ℕ, 2 ≤ k →
      freeShift ((k : ℤ) • e1) x ∈ treeHUnion hn M → 9 ≤ k := fun x hxM k hk2 hkH ↦ by
    rcases (hH_iff _).mp hkH with ⟨y, hyM, m, hm⟩
    have hxy : x ≠ y := by
      rintro rfl
      have hnorm : intVecSupNorm (handleOffset hn m) = k := by
        rw [freeShift_eq_iff_eq.mp hm, intVecSupNorm_zsmul_nat, intVecSupNorm_stdBasisVec, mul_one]
      rw [intVecSupNorm_handleOffset] at hnorm; omega
    have := hM_dist hxM hyM hxy (show freeShift (-handleOffset hn m + (k : ℤ) • e1) x = y by
      rw [freeShift_add, ← hm, freeShift_neg_add])
    have := (intVecSupNorm_add_le (-handleOffset hn m) ((k : ℤ) • e1)).trans_eq
      (by rw [intVecSupNorm_neg, intVecSupNorm_handleOffset, intVecSupNorm_zsmul_nat,
        intVecSupNorm_stdBasisVec, mul_one]); omega
  have hL_clopen : IsClopen (treeLInt hn D M) := by
    rw [show treeLInt hn D M = ⋃ j ∈ Finset.Icc 2 D, (freeShift ((-(j : ℤ)) • e1) ⁻¹' M) ∩
        ⋂ t ∈ Finset.Icc 2 j, (freeShift (((t : ℤ) - (j : ℤ)) • e1) ⁻¹' treeHUnion hn M)ᶜ by
      ext v; simp only [treeLInt, e1, i1, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        mem_iInter, mem_compl_iff, exists_prop]]
    exact isClopen_biUnion_finset fun j _ ↦ (hclM _).inter
      (isClopen_biInter_finset fun t _ ↦ (hH_clopen.preimage (continuous_freeShift _)).compl)
  have hL_disj_H : ∀ v ∈ treeLInt hn D M, v ∉ treeHUnion hn M := fun v ⟨j, hj, _, hnoH⟩ ↦ by
    simpa using hnoH j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_rfl⟩)
  have hL_step : ∀ v ∈ treeLInt hn D M, freeShift e1 v ∈ treeHUnion hn M ∪ treeLInt hn D M := by
    rintro v ⟨j, hj, hxM, hnoH⟩
    by_cases hH : freeShift e1 v ∈ treeHUnion hn M; · exact Or.inl hH
    refine Or.inr ⟨j + 1, ?_, ?_, ?_⟩
    · have hj1 := (Finset.mem_Icc.mp hj).1; rcases hk_ex _ hxM with ⟨k, hk2, hkD, hkH⟩
      have hjk : j + 1 < k := by
        by_contra hle; push Not at hle; rcases lt_or_eq_of_le hle with hlt | rfl
        · exact hnoH k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩) (by
            rwa [show freeShift (((k : ℤ) - (j : ℤ)) • e1) v =
              freeShift ((k : ℤ) • e1) (freeShift ((-(j : ℤ)) • e1) v) by
              rw [← freeShift_add]; congr 1; rw [sub_smul, sub_eq_add_neg, neg_smul]])
        · exact hH (by rwa [show freeShift e1 v =
            freeShift (((j + 1 : ℕ) : ℤ) • e1) (freeShift ((-(j : ℤ)) • e1) v) by
            rw [← freeShift_add]; congr 1
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, neg_smul]; abel])
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [← freeShift_add, hadd_e1, show (-((j + 1 : ℕ) : ℤ)) + 1 = -(j : ℤ) by omega]; exact hxM
    · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨ht_ge, ht_le⟩
      rw [← freeShift_add, hadd_e1,
        show ((t : ℤ) - ((j + 1 : ℕ) : ℤ)) + 1 = (t : ℤ) - (j : ℤ) by omega]
      rcases lt_or_eq_of_le ht_le with hlt | rfl
      · exact hnoH t (Finset.mem_Icc.mpr ⟨ht_ge, by omega⟩)
      · rw [show ((j + 1 : ℕ) : ℤ) - (j : ℤ) = 1 by omega, one_smul]; exact hH
  have hh4_step : ∀ x ∈ M, freeShift ((2 : ℤ) • e1) x ∈ treeLInt hn D M := fun x hxM ↦ by
    have hD2 : 2 ≤ D := by
      rcases hk_ex x hxM with ⟨k, hk2, hkD, hkH⟩; have := hk_ge9 x hxM k hk2 hkH; omega
    exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hD2⟩, by
      rw [← freeShift_add, show (-((2 : ℕ) : ℤ)) • e1 + (2 : ℤ) • e1 = 0 by simp [neg_smul],
        freeShift_zero]; exact hxM,
      fun t ht hH ↦ by
        have ht2 : t = 2 := by have := Finset.mem_Icc.mp ht; omega
        subst ht2; have := hk_ge9 x hxM 2 le_rfl (by simpa using hH); omega⟩
  let V : Set (FreeBool n) := treeHUnion hn M ∪ treeLInt hn D M
  have hstep_h : ∀ (x : FreeBool n) (_ : x ∈ M) (m : Fin 5),
      treeStepVec hn M (freeShift (handleOffset hn m) x) =
        match m with | 0 => -e0 | 1 => e1 | 2 => e1 | 3 => e0 | 4 => e1 := fun x hxM m ↦ by
    have hchk : ∀ k : Fin 5,
        freeShift (-handleOffset hn k) (freeShift (handleOffset hn m) x) ∈ M ↔ m = k :=
      fun k ↦ ⟨fun hm ↦ (hH_uniq hxM hm (by rw [freeShift_add_neg])).2,
        fun hmk ↦ by subst hmk; simpa [freeShift_neg_add] using hxM⟩
    dsimp only [treeStepVec]; simp only [hchk]; fin_cases m <;> rfl
  have hstep_L : ∀ v ∈ treeLInt hn D M, treeStepVec hn M v = e1 := fun v hvL ↦ by
    dsimp only [treeStepVec]
    rw [ite_eq_right fun hm ↦
          (hL_disj_H v hvL ((hH_iff v).mpr ⟨_, hm, 0, freeShift_add_neg _ _⟩)).elim,
        ite_eq_right fun hm ↦
          (hL_disj_H v hvL ((hH_iff v).mpr ⟨_, hm, 3, freeShift_add_neg _ _⟩)).elim]
  have hnext_mem : ∀ v ∈ V, freeShift (treeStepVec hn M v) v ∈ V := by
    rintro v (hvH | hvL)
    · rcases (hH_iff v).mp hvH with ⟨x, hxM, m, rfl⟩; rw [hstep_h x hxM m]
      have hH_go : ∀ {g : Fin n → ℤ} (k : Fin 5),
          g + handleOffset hn m = handleOffset hn k →
          freeShift g (freeShift (handleOffset hn m) x) ∈ V := fun {g} k hgk ↦
        Or.inl ((hH_iff _).mpr ⟨x, hxM, k, by rw [← freeShift_add, hgk]⟩)
      fin_cases m
      · exact hH_go 1 (by simp [handleOffset, e0, i0]; abel)
      · exact hH_go 2 (by simp [handleOffset, e1, i1])
      · exact hH_go 3 (by simp [handleOffset, e1, i1]; abel)
      · exact hH_go 4 (by simp [handleOffset, e0, i0])
      · exact Or.inr (by
          have heq : freeShift e1 (freeShift (handleOffset hn 4) x) = freeShift ((2 : ℤ) • e1) x :=
            by rw [← freeShift_add]; congr 1; ext k; simp [handleOffset, e1, i1]; ring
          exact heq ▸ hh4_step x hxM)
    · rw [hstep_L v hvL]; exact hL_step v hvL
  let next : V → V := fun v ↦ ⟨freeShift (treeStepVec hn M v.1) v.1, hnext_mem v.1 v.2⟩
  have hstep_adj : ∀ v, (stdSchreierGraph Bool n).Adj v (freeShift (treeStepVec hn M v) v) :=
    fun v ↦ by
      rw [stdSchreierGraph_adj_iff]; dsimp only [treeStepVec]
      split_ifs; exacts [⟨i0, Or.inr rfl⟩, ⟨i0, Or.inl rfl⟩, ⟨i1, Or.inl rfl⟩]
  let T : (stdSchreierGraph Bool n).Subgraph :=
    { verts := V
      Adj := fun u w ↦ ∃ hu : u ∈ V, ∃ hw : w ∈ V,
        next ⟨u, hu⟩ = ⟨w, hw⟩ ∨ next ⟨w, hw⟩ = ⟨u, hu⟩
      adj_sub := fun {u w} ⟨_, _, h⟩ ↦ h.elim
        (fun h1 ↦ by
          have h1' : freeShift (treeStepVec hn M u) u = w := congr_arg Subtype.val h1
          exact h1' ▸ hstep_adj u)
        (fun h2 ↦ by
          have h2' : freeShift (treeStepVec hn M w) w = u := congr_arg Subtype.val h2
          exact h2' ▸ (hstep_adj w).symm)
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hw, h⟩ ↦ ⟨hw, hu, h.symm⟩⟩ }
  have hT_coe_adj : ∀ u w : T.verts, T.coe.Adj u w ↔ next u = w ∨ next w = u := fun u w ↦
    ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.2, w.2, h⟩⟩
  have hstep_01 : ∀ v : V, treeStepVec hn M v.1 i1 = 0 → treeStepVec hn M (next v).1 i1 = 1 :=
    fun v hv0 ↦ by
      have hne : treeStepVec hn M v.1 ≠ e1 := fun h ↦ by
        rw [h] at hv0; simp [e1, stdBasisVec_self] at hv0
      rcases (hH_iff v.1).mp (v.2.resolve_right fun h ↦ hne (hstep_L v.1 h)) with ⟨x, hxM, m, hm⟩
      have hm_step := hstep_h x hxM m; rw [hm] at hm_step
      have hgo : ∀ (g : Fin n → ℤ) (k : Fin 5), treeStepVec hn M v.1 = g →
          g + handleOffset hn m = handleOffset hn k →
          (next v).1 = freeShift (handleOffset hn k) x := fun g k hg hgk ↦ by
        change freeShift (treeStepVec hn M v.1) v.1 = _
        rw [hg, ← hm, ← freeShift_add, hgk]
      fin_cases m
      · rw [hgo (-e0) 1 hm_step (by simp [handleOffset, e0, i0]; abel), hstep_h x hxM 1]
        simp [e1, stdBasisVec_self]
      · rw [hm_step] at hv0; simp [e1, stdBasisVec_self] at hv0
      · rw [hm_step] at hv0; simp [e1, stdBasisVec_self] at hv0
      · rw [hgo e0 4 hm_step (by simp [handleOffset, e0, i0]), hstep_h x hxM 4]
        simp [e1, stdBasisVec_self]
      · rw [hm_step] at hv0; simp [e1, stdBasisVec_self] at hv0
  have hnext_aper : ∀ v : V, ∀ m, 0 < m → next^[m] v ≠ v := fun v m hm ↦ by
    let disp : ℕ → (Fin n → ℤ) := Nat.rec 0 fun k acc ↦ treeStepVec hn M (next^[k] v).1 + acc
    have hdisp_eq : ∀ k, (next^[k] v).1 = freeShift (disp k) v.1 := fun k ↦ by
      induction k with
      | zero => simp [disp]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change freeShift (treeStepVec hn M (next^[k] v).1) (next^[k] v).1 =
          freeShift (treeStepVec hn M (next^[k] v).1 + disp k) v.1; rw [freeShift_add, ih]
    have hdisp_ge2 : ∀ k, 2 ≤ k → 1 ≤ disp k i1 := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2; change 1 ≤ (treeStepVec hn M (next v).1 + (treeStepVec hn M v.1 + 0)) i1
          simp only [Pi.add_apply, add_zero]
          have : 0 ≤ treeStepVec hn M v.1 i1 := treeStepVec_i1_nonneg hn M v.1
          have : 0 ≤ treeStepVec hn M (next v).1 i1 := treeStepVec_i1_nonneg hn M (next v).1
          by_cases hv0 : treeStepVec hn M v.1 i1 = 0
          · have := hstep_01 v hv0; omega
          · omega
        · change 1 ≤ (treeStepVec hn M (next^[k] v).1 + disp k) i1
          rw [Pi.add_apply]; have := ih (by omega)
          have : 0 ≤ treeStepVec hn M (next^[k] v).1 i1 := treeStepVec_i1_nonneg hn M _; omega
    intro heq; have hval := congr_arg Subtype.val heq; rw [hdisp_eq m] at hval
    have h0 : disp m = 0 := eq_zero_of_freeShift_eq hval
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
    · exact treeStepVec_ne_zero hn M v.1 (by simpa [disp] using h0)
    · have h1 := hdisp_ge2 m hm2; rw [h0, Pi.zero_apply] at h1; omega
  have hT_adj_iff : ∀ u g, T.Adj u (freeShift g u) ↔ (u ∈ V ∧ treeStepVec hn M u = g) ∨
      (freeShift g u ∈ V ∧ treeStepVec hn M (freeShift g u) = -g) := fun u g ↦
    ⟨fun ⟨huV, hfuV, h⟩ ↦ h.elim
      (fun hfwd ↦ Or.inl ⟨huV, freeShift_eq_iff_eq.mp (congr_arg Subtype.val hfwd)⟩)
      (fun hbwd ↦ by
        have hval : freeShift (treeStepVec hn M (freeShift g u) + g) u = u := by
          rw [freeShift_add]; exact congr_arg Subtype.val hbwd
        exact Or.inr ⟨hfuV, eq_neg_of_add_eq_zero_left (eq_zero_of_freeShift_eq hval)⟩),
     fun h ↦ h.elim
      (fun ⟨huV, hst⟩ ↦ ⟨huV, hst ▸ hnext_mem u huV, Or.inl (Subtype.ext (by
        change freeShift (treeStepVec hn M u) u = freeShift g u; rw [hst]))⟩)
      (fun ⟨hfuV, hst⟩ ↦ ⟨by
          have hm := hnext_mem (freeShift g u) hfuV; rwa [hst, freeShift_neg_add] at hm,
        hfuV, Or.inr (Subtype.ext (by
          change freeShift (treeStepVec hn M (freeShift g u)) (freeShift g u) = u
          rw [hst, freeShift_neg_add]))⟩)⟩
  have hV_clopen : IsClopen V := hH_clopen.union hL_clopen
  refine ⟨T, ⟨hV_clopen, isClopen_stdSchreierGraph_subgraph_edgeSet T fun i ↦ ?_⟩,
    ⟨isAcyclic_of_functional_aperiodic T.coe next hT_coe_adj hnext_aper, fun v ↦ ?_⟩, ?_, ?_⟩
  · by_cases hi0 : i = i0
    · subst hi0
      rw [show {x : FreeBool n | T.Adj x (freeShift e0 x)} =
          (V ∩ (freeShift (-handleOffset hn 0) ⁻¹' M)ᶜ ∩ (freeShift (-handleOffset hn 3) ⁻¹' M)) ∪
          ((freeShift e0 ⁻¹' V) ∩ (freeShift (-handleOffset hn 0 + e0) ⁻¹' M)) by
        ext x; simp only [mem_ofPred_eq, hT_adj_iff, mem_union, mem_inter_iff, mem_compl_iff,
          mem_preimage, freeShift_add]
        have h1 := (treeStepVec_eq_iff hn M x).2.1
        have h2 := (treeStepVec_eq_iff hn M (freeShift e0 x)).1
        change (x ∈ V ∧ treeStepVec hn M x = stdBasisVec n ⟨0, _⟩) ∨
          (freeShift e0 x ∈ V ∧ treeStepVec hn M (freeShift e0 x) = -stdBasisVec n ⟨0, _⟩) ↔ _
        rw [h1, h2]; tauto]
      exact ((hV_clopen.inter (hclM _).compl).inter (hclM _)).union
        ((hV_clopen.preimage (continuous_freeShift _)).inter (hclM _))
    · by_cases hi1 : i = i1
      · subst hi1
        rw [show {x : FreeBool n | T.Adj x (freeShift e1 x)} =
            V ∩ (freeShift (-handleOffset hn 0) ⁻¹' M)ᶜ ∩
              (freeShift (-handleOffset hn 3) ⁻¹' M)ᶜ by
          ext x
          have hno : treeStepVec hn M (freeShift e1 x) ≠ -e1 := fun h ↦ by
            have hc : treeStepVec hn M (freeShift e1 x) i1 = -1 := by
              rw [congr_fun h i1]; simp [e1, stdBasisVec_self]
            have : 0 ≤ treeStepVec hn M (freeShift e1 x) i1 := treeStepVec_i1_nonneg hn M _
            omega
          simp only [mem_ofPred_eq, hT_adj_iff, hno, and_false, or_false, mem_inter_iff,
            mem_compl_iff, mem_preimage]
          have h1 := (treeStepVec_eq_iff hn M x).2.2
          change x ∈ V ∧ treeStepVec hn M x = stdBasisVec n ⟨1, _⟩ ↔ _; rw [h1]; tauto]
        exact (hV_clopen.inter (hclM _).compl).inter (hclM _).compl
      · rw [show {x : FreeBool n | T.Adj x (freeShift (stdBasisVec n i) x)} = ∅ by
          ext x; simp only [mem_ofPred_eq, hT_adj_iff, mem_empty_iff_false, iff_false]
          have hi0' : i ≠ ⟨0, by omega⟩ := hi0; have hi1' : i ≠ ⟨1, by omega⟩ := hi1
          rintro (⟨_, hst⟩ | ⟨_, hst⟩) <;>
            (have hc := congr_fun hst i; dsimp only [treeStepVec] at hc
             split_ifs at hc <;> simp [stdBasisVec_self, stdBasisVec_ne hi0',
               stdBasisVec_ne hi1'] at hc)]
        exact isClopen_empty
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ next^[m] v)
      (fun a b hab ↦ by
        dsimp only at hab; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnext_aper (next^[a] v) (b - a) (by omega)
            (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hab])
        · exact hnext_aper (next^[b] v) (a - b) (by omega)
            (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hab]))
      (fun m ↦ by
        induction m with
        | zero => exact SimpleGraph.Reachable.refl v
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (SimpleGraph.Adj.reachable ((hT_coe_adj _ _).mpr (Or.inl rfl))))
  · intro z; rcases (hM_cov i0 z).1 with ⟨a, _, hxM⟩
    exact ⟨freeShift (handleOffset hn 4) (freeShift ((a : ℤ) • e0) z),
      Or.inl ((hH_iff _).mpr ⟨_, hxM, 4, rfl⟩),
      SameOrbit.trans ⟨(a : ℤ) • e0, rfl⟩ ⟨handleOffset hn 4, rfl⟩⟩
  · intro z; rcases (hM_cov i0 z).1 with ⟨a, _, hxM⟩
    let x := freeShift ((a : ℤ) • e0) z; refine ⟨x, fun hxV ↦ ?_, ⟨(a : ℤ) • e0, rfl⟩⟩
    rcases hxV with hxH | ⟨j, hj, hyM, hnoH⟩
    · rcases (hH_iff x).mp hxH with ⟨y, hyM, m, hm⟩
      by_cases hxy : y = x
      · subst hxy; have h1 := intVecSupNorm_handleOffset hn m
        rw [eq_zero_of_freeShift_eq hm, intVecSupNorm_zero] at h1; omega
      · have := hM_dist hyM hxM hxy hm; rw [intVecSupNorm_handleOffset] at this; omega
    · let y := freeShift ((-(j : ℤ)) • e1) x
      have hyx : freeShift ((j : ℤ) • e1) y = x := by
        simp only [y, ← freeShift_add, neg_smul, add_neg_cancel, freeShift_zero]
      have hj2 := (Finset.mem_Icc.mp hj).1
      have := hM_dist hyM hxM (fun heq ↦ by
        have h1 := congr_fun (eq_zero_of_freeShift_eq (hyx.trans heq.symm)) i1
        simp [e1, stdBasisVec_self] at h1; omega) hyx
      rw [intVecSupNorm_zsmul_nat, intVecSupNorm_stdBasisVec, mul_one] at this
      exact hnoH (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        rw [show (((j - 1 : ℕ) : ℤ) - (j : ℤ)) = -1 by omega, neg_one_smul]
        exact (hH_iff _).mpr ⟨x, hxM, 0, rfl⟩)

end TreeSectionConstruction

end Papers.arxiv_2502_00598
