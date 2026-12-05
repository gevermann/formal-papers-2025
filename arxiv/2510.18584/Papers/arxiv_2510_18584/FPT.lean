module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2510_18584.Blowup
public import Papers.arxiv_2510_18584.ChordalHardness
public import Papers.arxiv_2510_18584.FPTUnweighted

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Fixed-Parameter Tractability of Weighted Treedepth and Theorem 1

This module proves Theorem 1 (`thm:fpt`, `main.tex:365-373`): deciding weighted treedepth is
NP-hard even on chordal graphs (from `ChordalHardness`) and is fixed-parameter tractable when
parameterized by the target weighted treedepth `k`, via the executable clique/biclique blow-up
reduction (`weightedToUnweightedUnary`) combined with `treedepth_blowup_eq_weightedTreedepth` and
`UnweightedTreedepth_mem_FPT`.

## Main definitions

* `Papers.arxiv_2510_18584.blowupGraph`
* `Papers.arxiv_2510_18584.weightedToUnweightedUnary`

## Main results

* `Papers.arxiv_2510_18584.computableInPolyTime_weightedToUnweightedUnary`
* `Papers.arxiv_2510_18584.WeightedTreedepth_mem_FPT_unary`
* `Papers.arxiv_2510_18584.WeightedTreedepth_mem_FPT`
* `Papers.arxiv_2510_18584.WeightedTreedepthPolyBounded_mem_FPT`
* `Papers.arxiv_2510_18584.WeightedTreedepthPolyBounded_mem_FPT_unary`
* `Papers.arxiv_2510_18584.theorem_fpt`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable blow-up reduction from Weighted Treedepth (unary `k`) to Unweighted Treedepth -/

/-- Check whether `x` fails positive weights or has a vertex of weight strictly exceeding `x.k`. -/
def badWeightBool (x : WeightedGraphInstance) : Bool :=
  !(WeightedTreedepth.posWeightsBool x) ||
    x.graph.distinctVertices.any fun v => decide (x.k < colorOf x.graph x.weights v)

/-- Construct the unweighted blow-up graph of `x`, capping vertex weights at `x.k`. -/
def blowupGraph (x : WeightedGraphInstance) : Graph :=
  let V := x.graph.distinctVertices
  let n := V.length
  let M := x.k + 1
  let w : ℕ → ℕ := fun i => min x.k (colorOf x.graph x.weights (V.getD i 0))
  let verts : List ℕ :=
    (List.range n).flatMap fun i => (List.range (w i)).map fun j => i * M + j
  let cliqueEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i =>
      (List.range (w i)).flatMap fun j₁ =>
        ((List.range (w i)).filter fun j₂ => decide (j₁ < j₂)).map fun j₂ =>
          (i * M + j₁, i * M + j₂)
  let bicliqueEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i₁ =>
      ((List.range n).filter fun i₂ =>
          decide (i₁ < i₂) && x.graph.adjBool (V.getD i₁ 0) (V.getD i₂ 0)).flatMap fun i₂ =>
        (List.range (w i₁)).flatMap fun j₁ =>
          (List.range (w i₂)).map fun j₂ => (i₁ * M + j₁, i₂ * M + j₂)
  ⟨verts, cliqueEdges ++ bicliqueEdges⟩

/-- Polynomial-time blow-up reduction from `WeightedTreedepth` (with unary `k`) to
`UnweightedTreedepth`, preserving the parameter `k`. -/
def weightedToUnweightedUnary (x : WeightedGraphInstance) : TreedepthInstance :=
  if badWeightBool x then ⟨⟨[0], []⟩, 0⟩
  else ⟨blowupGraph x, x.k⟩

private theorem not_mem_WeightedTreedepth_of_badWeight {x : WeightedGraphInstance}
    (hbad : badWeightBool x = true) : x ∉ WeightedTreedepth := by
  rw [mem_WeightedTreedepth_iff]
  unfold badWeightBool at hbad
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hbad
  rintro ⟨hpos, hle⟩
  rcases hbad with hnotpos | ⟨v, hv, hlt⟩
  · have := (WeightedTreedepth.posWeightsBool_eq_true_iff x).mpr hpos
    rw [this] at hnotpos; cases hnotpos
  · have hv' : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
    obtain ⟨T, -, hdep⟩ := hasWeightedTreedepthLe_iff.mp (weightedTreedepth_le_iff.mp hle)
    have h1 : x.weightFn ⟨v, hv'⟩ ≤ pathWeight T x.weightFn ⟨v, hv'⟩ :=
      weight_le_pathWeight T x.weightFn ⟨v, hv'⟩
    have h2 : pathWeight T x.weightFn ⟨v, hv'⟩ ≤ weightedDepth T x.weightFn :=
      pathWeight_le_weightedDepth T x.weightFn ⟨v, hv'⟩
    have h3 : x.weightFn ⟨v, hv'⟩ = colorOf x.graph x.weights v := x.weightFn_apply ⟨v, hv'⟩
    omega

private theorem mem_UnweightedTreedepth_trivial_no :
    (⟨⟨[0], []⟩, 0⟩ : TreedepthInstance) ∉ UnweightedTreedepth := by
  rw [mem_UnweightedTreedepth_iff, treedepth_le_iff_exists_ranking]
  rintro ⟨c, _⟩
  exact Fin.elim0 (c ⟨0, List.mem_singleton_self 0⟩)

private theorem blowupGraph_iso (x : WeightedGraphInstance) (hgood : badWeightBool x = false) :
    Nonempty (blowup x.graph.induced x.weightFn ≃g (blowupGraph x).induced) := by
  have hpos : x.HasPositiveWeights := by
    have h1 : WeightedTreedepth.posWeightsBool x = true := by
      unfold badWeightBool at hgood
      cases h : WeightedTreedepth.posWeightsBool x <;> simp_all
    exact (WeightedTreedepth.posWeightsBool_eq_true_iff x).mp h1
  have hle_k : ∀ v ∈ x.graph.distinctVertices, colorOf x.graph x.weights v ≤ x.k := by
    unfold badWeightBool at hgood
    simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, not_lt] at hgood
    exact hgood.2
  set V := x.graph.distinctVertices
  set n := V.length
  set M := x.k + 1
  set w : ℕ → ℕ := fun i => min x.k (colorOf x.graph x.weights (V.getD i 0))
  have hw_eq : ∀ (i : Fin n), w i.1 = x.weightFn (x.graph.vertexEquiv i) := fun i => by
    have hmem : V.getD i.1 0 ∈ V := by
      have : V.getD i.1 0 = V[i.1]'i.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl
      rw [this]; exact List.getElem_mem i.2
    have hle := hle_k _ hmem
    have hval : (x.graph.vertexEquiv i).1 = V.getD i.1 0 := Graph.vertexEquiv_apply x.graph i
    simp only [w, Nat.min_eq_right hle, WeightedGraphInstance.weightFn_apply, hval]
  have hw_le_k : ∀ i < n, w i ≤ x.k := fun i _ => Nat.min_le_left _ _
  have hmem_verts : ∀ u, u ∈ (blowupGraph x).vertices ↔ ∃ i < n, ∃ j < w i, u = i * M + j := by
    intro u
    simp only [blowupGraph, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  have hinj_pair : ∀ {i₁ j₁ i₂ j₂ : ℕ}, j₁ < M → j₂ < M →
      i₁ * M + j₁ = i₂ * M + j₂ → i₁ = i₂ ∧ j₁ = j₂ := fun hj₁ hj₂ heq =>
    eq_of_mul_add_eq hj₁ hj₂ heq
  let toFun : BlowupVertex _ x.weightFn → {u // u ∈ (blowupGraph x).vertices} := fun p =>
    let i := x.graph.vertexEquiv.symm p.1
    ⟨i.1 * M + p.2.1, (hmem_verts _).mpr ⟨i.1, i.2, p.2.1, by
      rw [hw_eq i, Equiv.apply_symm_apply]; exact p.2.2, rfl⟩⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro p q heq
      have hval : (x.graph.vertexEquiv.symm p.1).1 * M + p.2.1 =
          (x.graph.vertexEquiv.symm q.1).1 * M + q.2.1 := congrArg Subtype.val heq
      have hp_lt : p.2.1 < M := by
        have h1 : p.2.1 < w (x.graph.vertexEquiv.symm p.1).1 := by
          rw [hw_eq, Equiv.apply_symm_apply]; exact p.2.2
        have h2 := hw_le_k _ (x.graph.vertexEquiv.symm p.1).2; omega
      have hq_lt : q.2.1 < M := by
        have h1 : q.2.1 < w (x.graph.vertexEquiv.symm q.1).1 := by
          rw [hw_eq, Equiv.apply_symm_apply]; exact q.2.2
        have h2 := hw_le_k _ (x.graph.vertexEquiv.symm q.1).2; omega
      obtain ⟨hi, hj⟩ := hinj_pair hp_lt hq_lt hval
      have hp1 : p.1 = q.1 := x.graph.vertexEquiv.symm.injective (Fin.ext hi)
      cases p; cases q; dsimp only at hp1 hj; subst hp1
      exact congrArg (Sigma.mk _) (Fin.ext hj)
    · rintro ⟨u, hu⟩
      obtain ⟨i, hi, j, hj, rfl⟩ := (hmem_verts u).mp hu
      have hj' : j < x.weightFn (x.graph.vertexEquiv ⟨i, hi⟩) := by
        rw [← hw_eq ⟨i, hi⟩]; exact hj
      refine ⟨⟨x.graph.vertexEquiv ⟨i, hi⟩, ⟨j, hj'⟩⟩, ?_⟩
      ext; simp [toFun]
  let e : BlowupVertex _ x.weightFn ≃ {u // u ∈ (blowupGraph x).vertices} :=
    Equiv.ofBijective toFun hbij
  refine ⟨⟨e, ?_⟩⟩
  intro p q
  change (blowupGraph x).toSimpleGraph.Adj (toFun p).1 (toFun q).1 ↔
    (blowup x.graph.induced x.weightFn).Adj p q
  rw [blowup_adj]
  set i₁ := (x.graph.vertexEquiv.symm p.1).1
  set i₂ := (x.graph.vertexEquiv.symm q.1).1
  have hi₁ : i₁ < n := (x.graph.vertexEquiv.symm p.1).2
  have hi₂ : i₂ < n := (x.graph.vertexEquiv.symm q.1).2
  have hj₁ : p.2.1 < w i₁ := by
    have h1 := hw_eq (x.graph.vertexEquiv.symm p.1)
    rw [Equiv.apply_symm_apply] at h1
    change p.2.1 < w (x.graph.vertexEquiv.symm p.1).1
    rw [h1]; exact p.2.2
  have hj₂ : q.2.1 < w i₂ := by
    have h1 := hw_eq (x.graph.vertexEquiv.symm q.1)
    rw [Equiv.apply_symm_apply] at h1
    change q.2.1 < w (x.graph.vertexEquiv.symm q.1).1
    rw [h1]; exact q.2.2
  have hj₁M : p.2.1 < M := by have := hw_le_k i₁ hi₁; omega
  have hj₂M : q.2.1 < M := by have := hw_le_k i₂ hi₂; omega
  have hv₁ : p.1.1 = V.getD i₁ 0 := by
    have h1 : x.graph.vertexEquiv ⟨i₁, hi₁⟩ = p.1 := x.graph.vertexEquiv.apply_symm_apply p.1
    rw [← h1]; exact Graph.vertexEquiv_apply x.graph _
  have hv₂ : q.1.1 = V.getD i₂ 0 := by
    have h1 : x.graph.vertexEquiv ⟨i₂, hi₂⟩ = q.1 := x.graph.vertexEquiv.apply_symm_apply q.1
    rw [← h1]; exact Graph.vertexEquiv_apply x.graph _
  -- Unpack `(blowupGraph x).toSimpleGraph.Adj`
  have hdir : ∀ (a b c d : ℕ), a < n → b < w a → c < n → d < w c →
      (((a * M + b, c * M + d) ∈ (blowupGraph x).edges) ↔
        (a = c ∧ b < d) ∨ (a < c ∧ x.graph.toSimpleGraph.Adj (V.getD a 0) (V.getD c 0))) := by
    intro a b c d ha hb hc hd
    have hbM : b < M := by have := hw_le_k a ha; omega
    have hdM : d < M := by have := hw_le_k c hc; omega
    simp only [blowupGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨i, hi, j1, hj1, j2, ⟨hj2, hlt⟩, h1, h2⟩ |
        ⟨i1, hi1, i2, ⟨hi2, hlt, hadj⟩, j1, hj1, j2, hj2, h1, h2⟩)
      · have hj1M' : j1 < M := by have := hw_le_k i hi; omega
        have hj2M' : j2 < M := by have := hw_le_k i hi; omega
        obtain ⟨rfl, rfl⟩ := hinj_pair hj1M' hbM h1
        obtain ⟨rfl, rfl⟩ := hinj_pair hj2M' hdM h2
        exact Or.inl ⟨rfl, hlt⟩
      · have hj1M' : j1 < M := by have := hw_le_k i1 hi1; omega
        have hj2M' : j2 < M := by have := hw_le_k i2 hi2; omega
        obtain ⟨rfl, rfl⟩ := hinj_pair hj1M' hbM h1
        obtain ⟨rfl, rfl⟩ := hinj_pair hj2M' hdM h2
        exact Or.inr ⟨hlt, hadj⟩
    · rintro (⟨rfl, hlt⟩ | ⟨hlt, hadj⟩)
      · exact Or.inl ⟨a, ha, b, hb, d, ⟨hd, hlt⟩, rfl, rfl⟩
      · exact Or.inr ⟨a, ha, c, ⟨hc, hlt, hadj⟩, b, hb, d, hd, rfl, rfl⟩
  simp only [Graph.toSimpleGraph_adj, toFun]
  rw [hdir i₁ p.2.1 i₂ q.2.1 hi₁ hj₁ hi₂ hj₂, hdir i₂ q.2.1 i₁ p.2.1 hi₂ hj₂ hi₁ hj₁]
  constructor
  · rintro ⟨hne, (⟨heq, hlt⟩ | ⟨hlt, hadj⟩) | (⟨heq, hlt⟩ | ⟨hlt, hadj⟩)⟩
    · have hpq : p.1 = q.1 := x.graph.vertexEquiv.symm.injective (Fin.ext heq)
      exact ⟨fun h => hne (by subst h; rfl), Or.inl hpq⟩
    · exact ⟨fun h => hne (by subst h; rfl),
        Or.inr (by change x.graph.toSimpleGraph.Adj p.1.1 q.1.1; rw [hv₁, hv₂]; exact hadj)⟩
    · have hpq : p.1 = q.1 := x.graph.vertexEquiv.symm.injective (Fin.ext heq.symm)
      exact ⟨fun h => hne (by subst h; rfl), Or.inl hpq⟩
    · exact ⟨fun h => hne (by subst h; rfl),
        Or.inr (by change x.graph.toSimpleGraph.Adj p.1.1 q.1.1; rw [hv₁, hv₂]; exact hadj.symm)⟩
  · rintro ⟨hpq_ne, hpq | hadj⟩
    · have hieq : i₁ = i₂ := congrArg (fun v => (x.graph.vertexEquiv.symm v).1) hpq
      have hvalne : p.2.1 ≠ q.2.1 := by
        intro hval
        apply hpq_ne
        cases p; cases q; dsimp only at hpq hval; subst hpq
        exact congrArg (Sigma.mk _) (Fin.ext hval)
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨_, hj⟩ := hinj_pair hj₁M hj₂M h
        exact hvalne hj
      · rcases lt_or_gt_of_ne hvalne with hlt | hgt
        · exact Or.inl (Or.inl ⟨hieq, hlt⟩)
        · exact Or.inr (Or.inl ⟨hieq.symm, hgt⟩)
    · have hadj' : x.graph.toSimpleGraph.Adj (V.getD i₁ 0) (V.getD i₂ 0) := by
        rw [← hv₁, ← hv₂]; exact hadj
      have hine : i₁ ≠ i₂ := fun h => hadj'.ne (by rw [h])
      refine ⟨fun h => hine (hinj_pair hj₁M hj₂M h).1, ?_⟩
      rcases lt_or_gt_of_ne hine with hlt | hgt
      · exact Or.inl (Or.inr ⟨hlt, hadj'⟩)
      · exact Or.inr (Or.inr ⟨hgt, hadj'.symm⟩)

theorem mem_WeightedTreedepth_iff_blowup (x : WeightedGraphInstance) :
    x ∈ WeightedTreedepth ↔ weightedToUnweightedUnary x ∈ UnweightedTreedepth := by
  unfold weightedToUnweightedUnary
  cases hbad : badWeightBool x with
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun hx => False.elim (not_mem_WeightedTreedepth_of_badWeight hbad hx),
      fun hno => False.elim (mem_UnweightedTreedepth_trivial_no hno)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_WeightedTreedepth_iff,
      mem_UnweightedTreedepth_iff]
    have hpos : x.HasPositiveWeights := by
      have h1 : WeightedTreedepth.posWeightsBool x = true := by
        unfold badWeightBool at hbad
        cases h : WeightedTreedepth.posWeightsBool x <;> simp_all
      exact (WeightedTreedepth.posWeightsBool_eq_true_iff x).mp h1
    obtain ⟨iso⟩ := blowupGraph_iso x hbad
    rw [← treedepth_iso_eq iso, treedepth_blowup_eq_weightedTreedepth x.graph.induced x.weightFn
      (fun v => by
        rw [WeightedGraphInstance.weightFn_apply]
        exact (WeightedGraphInstance.hasPositiveWeights_iff.mp hpos) v.1 v.2)]
    exact ⟨fun h => h.2, fun h => ⟨hpos, h⟩⟩

/-! ### Polynomial-time certificate for `weightedToUnweightedUnary` -/

theorem computableInPolyTime_weightedToUnweightedUnary :
    ComputableInPolyTime weightedToUnweightedUnary
      encWeightedGraphInstanceUnary encTreedepthInstance := by
  unfold weightedToUnweightedUnary
  set encI := encWeightedGraphInstanceUnary
  have hG := encWeightedGraphInstanceUnary_graph_polyTime id'
  have hW := encWeightedGraphInstanceUnary_weights_polyTime id'
  have hkU := encWeightedGraphInstanceUnary_k_polyTime id'
  have hkBin := unary_to_binary.comp hkU
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn := (length encNat).comp hV
  have hposBool : ComputableInPolyTime WeightedTreedepth.posWeightsBool encI encBool := by
    have hcomp : ComputableInPolyTime
        (fun x : WeightedGraphInstance =>
          x.graph.distinctVertices.all fun v => decide (0 < colorOf x.graph x.weights v))
        encI encBool := by
      refine allWithInput hV ?_
      have hx := fst encI encNat; have hv := snd encI encNat
      exact binary_lt' (const 0) (computableInPolyTime_colorOf_comp (hG.comp hx) (hW.comp hx) hv)
    have hfun : WeightedTreedepth.posWeightsBool = (fun x : WeightedGraphInstance =>
        x.graph.distinctVertices.all fun v => decide (0 < colorOf x.graph x.weights v)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [WeightedTreedepth.posWeightsBool_eq_true_iff,
        WeightedGraphInstance.hasPositiveWeights_iff]
      simp only [List.all_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices]
    rw [hfun]; exact hcomp
  have hbad : ComputableInPolyTime badWeightBool encI encBool := by
    unfold badWeightBool
    have hany : ComputableInPolyTime
        (fun x : WeightedGraphInstance =>
          x.graph.distinctVertices.any fun v => decide (x.k < colorOf x.graph x.weights v))
        encI encBool := by
      refine anyWithInput hV ?_
      have hx := fst encI encNat; have hv := snd encI encNat
      exact binary_lt' (hkBin.comp hx)
        (computableInPolyTime_colorOf_comp (hG.comp hx) (hW.comp hx) hv)
    exact bool_or.comp ((bool_not.comp hposBool).prod hany)
  have hM := unary_add' hkU (const 1)
  have hwU : ∀ {γ : Type} {encIn : γ ↪ List Bool} {x : γ → WeightedGraphInstance} {i : γ → ℕ},
      ComputableInPolyTime x encIn encI → ComputableInPolyTime i encIn encUnary →
      ComputableInPolyTime (fun z =>
        min (x z).k (colorOf (x z).graph (x z).weights ((x z).graph.distinctVertices.getD (i z) 0)))
        encIn encUnary := by
    intro γ encIn x i hx hi
    have hvi := (listGetD (encA := encNat) 0).comp ((hV.comp hx).prod hi)
    exact binary_min_unary' (hkU.comp hx)
      (computableInPolyTime_colorOf_comp (hG.comp hx) (hW.comp hx) hvi)
  have hverts : ComputableInPolyTime (fun x => (blowupGraph x).vertices) encI (encList encNat) := by
    unfold blowupGraph
    refine flatMapWithInput (range.comp hn) ?_
    have hx := fst encI encUnary; have hi := snd encI encUnary
    refine mapWithInput (range.comp (hwU hx hi)) ?_
    have hq := fst (encPair encI encUnary) encUnary
    have hj := snd (encPair encI encUnary) encUnary
    exact unary_to_binary.comp (unary_add' (unary_mul' (hi.comp hq) (hM.comp (hx.comp hq))) hj)
  have hclique : ComputableInPolyTime
      (fun x : WeightedGraphInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let M := x.k + 1
        let w : ℕ → ℕ := fun i => min x.k (colorOf x.graph x.weights (V.getD i 0))
        (List.range n).flatMap fun i =>
          (List.range (w i)).flatMap fun j₁ =>
            ((List.range (w i)).filter fun j₂ => decide (j₁ < j₂)).map fun j₂ =>
              (i * M + j₁, i * M + j₂)) encI (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    have hx := fst encI encUnary; have hi := snd encI encUnary
    refine flatMapWithInput (range.comp (hwU hx hi)) ?_
    have hq := fst (encPair encI encUnary) encUnary
    have hj₁ := snd (encPair encI encUnary) encUnary
    have hx' := hx.comp hq; have hi' := hi.comp hq
    have hfilt : ComputableInPolyTime
        (fun z : (WeightedGraphInstance × ℕ) × ℕ =>
          (List.range (min z.1.1.k (colorOf z.1.1.graph z.1.1.weights
            (z.1.1.graph.distinctVertices.getD z.1.2 0)))).filter fun j₂ => decide (z.2 < j₂))
        (encPair (encPair encI encUnary) encUnary) (encList encUnary) := by
      refine filterWithInput (range.comp (hwU hx' hi')) ?_
      exact unary_lt' (hj₁.comp (fst _ _)) (snd _ _)
    refine mapWithInput hfilt ?_
    have hz := fst (encPair (encPair encI encUnary) encUnary) encUnary
    have hj₂ := snd (encPair (encPair encI encUnary) encUnary) encUnary
    have hbase := unary_mul' (hi'.comp hz) (hM.comp (hx'.comp hz))
    exact (unary_to_binary.comp (unary_add' hbase (hj₁.comp hz))).prod
      (unary_to_binary.comp (unary_add' hbase hj₂))
  have hbiclique : ComputableInPolyTime
      (fun x : WeightedGraphInstance =>
        let V := x.graph.distinctVertices
        let n := V.length
        let M := x.k + 1
        let w : ℕ → ℕ := fun i => min x.k (colorOf x.graph x.weights (V.getD i 0))
        (List.range n).flatMap fun i₁ =>
          ((List.range n).filter fun i₂ =>
              decide (i₁ < i₂) && x.graph.adjBool (V.getD i₁ 0) (V.getD i₂ 0)).flatMap fun i₂ =>
            (List.range (w i₁)).flatMap fun j₁ =>
              (List.range (w i₂)).map fun j₂ => (i₁ * M + j₁, i₂ * M + j₂))
      encI (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (range.comp hn) ?_
    have hx := fst encI encUnary; have hi₁ := snd encI encUnary
    have hfilt : ComputableInPolyTime
        (fun q : WeightedGraphInstance × ℕ =>
          (List.range q.1.graph.distinctVertices.length).filter fun i₂ =>
            decide (q.2 < i₂) && q.1.graph.adjBool (q.1.graph.distinctVertices.getD q.2 0)
              (q.1.graph.distinctVertices.getD i₂ 0))
        (encPair encI encUnary) (encList encUnary) := by
      refine filterWithInput (range.comp (hn.comp hx)) ?_
      have hq := fst (encPair encI encUnary) encUnary
      have hi₂ := snd (encPair encI encUnary) encUnary
      have hx' := hx.comp hq
      have hv1 := (listGetD (encA := encNat) 0).comp ((hV.comp hx').prod (hi₁.comp hq))
      have hv2 := (listGetD (encA := encNat) 0).comp ((hV.comp hx').prod hi₂)
      exact bool_and.comp
        ((unary_lt' (hi₁.comp hq) hi₂).prod
          (Graph.computableInPolyTime_adjBool_comp (hG.comp hx') hv1 hv2))
    refine flatMapWithInput hfilt ?_
    have hq := fst (encPair encI encUnary) encUnary
    have hi₂ := snd (encPair encI encUnary) encUnary
    have hx' := hx.comp hq; have hi₁' := hi₁.comp hq
    refine flatMapWithInput (range.comp (hwU hx' hi₁')) ?_
    have hz := fst (encPair (encPair encI encUnary) encUnary) encUnary
    have hj₁ := snd (encPair (encPair encI encUnary) encUnary) encUnary
    have hx'' := hx'.comp hz; have hi₂' := hi₂.comp hz
    refine mapWithInput (range.comp (hwU hx'' hi₂')) ?_
    have hw := fst (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary
    have hj₂ := snd (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary
    have hM' := hM.comp (hx''.comp hw)
    have hu := unary_to_binary.comp (unary_add' (unary_mul' (hi₁'.comp (hz.comp hw)) hM')
      (hj₁.comp hw))
    have hv := unary_to_binary.comp (unary_add' (unary_mul' (hi₂'.comp hw) hM') hj₂)
    exact hu.prod hv
  have hedges : ComputableInPolyTime (fun x => (blowupGraph x).edges)
      encI (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (hclique.prod hbiclique)
  have hblow : ComputableInPolyTime blowupGraph encI encGraph :=
    encGraph_mk_polyTime hverts hedges
  exact hbad.ite' (const (⟨⟨[0], []⟩, 0⟩ : TreedepthInstance))
    (encTreedepthInstance_mk_polyTime hblow hkBin)

/-! ### FPT membership for Weighted Treedepth and Theorem 1 -/

/-- **Weighted Treedepth is fixed-parameter tractable** when the parameter `k` is encoded in unary
(`main.tex:355`, `thm:fpt`, `main.tex:365-373`). -/
theorem WeightedTreedepth_mem_FPT_unary :
    WeightedTreedepth ∈ FPT encWeightedGraphInstanceUnary (·.k) :=
  (FPTReducible.of_computableInPolyTime computableInPolyTime_weightedToUnweightedUnary
    (h := id) (fun x => by
      unfold weightedToUnweightedUnary; split_ifs <;> simp)
    mem_WeightedTreedepth_iff_blowup).mem_FPT UnweightedTreedepth_mem_FPT

/-- Re-encoding `WeightedGraphInstance` from binary `k` to unary `k` is computable in FPT time
parameterized by `k`. -/
private theorem computableInFPTTime_binary_to_unary :
    ComputableInFPTTime (id : WeightedGraphInstance → WeightedGraphInstance)
      encWeightedGraphInstance encWeightedGraphInstanceUnary (·.k) := by
  have hν : ComputableInPolyTime (fun x : WeightedGraphInstance => x.k.size)
      encWeightedGraphInstance encUnary :=
    binary_size.comp (encWeightedGraphInstance_k_polyTime id')
  have hf : ComputableInPolyTime
      (fun p : WeightedGraphInstance × ℕ =>
        (⟨p.1.graph, p.1.weights, min p.2 p.1.k⟩ : WeightedGraphInstance))
      (encPair encWeightedGraphInstance encUnary) encWeightedGraphInstanceUnary := by
    have hx := fst encWeightedGraphInstance encUnary
    have hpad := snd encWeightedGraphInstance encUnary
    exact encWeightedGraphInstanceUnary_mk_polyTime
      (encWeightedGraphInstance_graph_polyTime hx)
      (encWeightedGraphInstance_weights_polyTime hx)
      (binary_min_unary' hpad (encWeightedGraphInstance_k_polyTime hx))
  obtain ⟨C, D, hO⟩ := hf.exists_computableInO_pad hν
  have heq : (fun x : WeightedGraphInstance =>
      (⟨x.graph, x.weights, min (2 ^ x.k.size) x.k⟩ : WeightedGraphInstance)) = id := by
    funext x
    have hlt : x.k < 2 ^ x.k.size := Nat.lt_size_self x.k
    simp [Nat.min_eq_right (Nat.le_of_lt hlt)]
  rw [heq] at hO
  exact ComputableInO.computableInFPTTime
    (F := fun k => C * 2 ^ (D * k.size)) (c := D) hO

/-- **Weighted Treedepth is fixed-parameter tractable** parameterized by the target weighted
treedepth `k`, even when both weights and `k` are encoded in binary (`thm:fpt`,
`main.tex:365-373`). -/
theorem WeightedTreedepth_mem_FPT :
    WeightedTreedepth ∈ FPT encWeightedGraphInstance (·.k) :=
  FPTReducible.mem_FPT
    (⟨id, ⟨computableInFPTTime_binary_to_unary, id, fun _ => le_rfl⟩, fun _ => Iff.rfl⟩ :
      FPTReducible encWeightedGraphInstance encWeightedGraphInstanceUnary
        (·.k) (·.k) WeightedTreedepth WeightedTreedepth)
    WeightedTreedepth_mem_FPT_unary

private theorem polyWeightSet_mem_P (c : ℕ) :
    {x : WeightedGraphInstance |
      ∀ v ∈ x.graph.vertices, colorOf x.graph x.weights v ≤ x.graph.vertices.toFinset.card ^ c} ∈
      Cslib.Complexity.P encWeightedGraphInstance := by
  let check : WeightedGraphInstance → Bool := fun x =>
    x.graph.distinctVertices.all fun v =>
      decide (colorOf x.graph x.weights v ≤ x.graph.distinctVertices.length ^ c)
  have hcomp : ComputableInPolyTime check encWeightedGraphInstance encBool := by
    have hG := encWeightedGraphInstance_graph_polyTime id'
    have hW := encWeightedGraphInstance_weights_polyTime id'
    have hV := Graph.computableInPolyTime_distinctVertices.comp hG
    have hn := (length encNat).comp hV
    have hpow := unary_to_binary.comp ((unary_pow c).comp hn)
    refine allWithInput hV ?_
    have hx := fst encWeightedGraphInstance encNat; have hv := snd encWeightedGraphInstance encNat
    exact binary_le' (computableInPolyTime_colorOf_comp (hG.comp hx) (hW.comp hx) hv) (hpow.comp hx)
  refine Cslib.Complexity.mem_P.mpr ⟨check, hcomp, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, check, List.all_eq_true, decide_eq_true_eq,
    Graph.mem_distinctVertices, Graph.length_distinctVertices]

/-- **Weighted Treedepth with polynomially bounded weights** (`w(v) ≤ |V(G)|^c`, `main.tex:357`) is
fixed-parameter tractable parameterized by `k` (binary encoding). -/
theorem WeightedTreedepthPolyBounded_mem_FPT (c : ℕ) :
    WeightedTreedepthPolyBounded c ∈ FPT encWeightedGraphInstance (·.k) := by
  have heq : WeightedTreedepthPolyBounded c =
      WeightedTreedepth ∩ {x : WeightedGraphInstance |
        ∀ v ∈ x.graph.vertices,
          colorOf x.graph x.weights v ≤ x.graph.vertices.toFinset.card ^ c} := by
    ext x; exact mem_WeightedTreedepthPolyBounded_iff
  rw [heq]
  exact inter_mem_FPT WeightedTreedepth_mem_FPT (P_subset_FPT (polyWeightSet_mem_P c))

/-- **Weighted Treedepth with polynomially bounded weights** is fixed-parameter tractable
parameterized by unary `k` (`main.tex:355-357`, `thm:fpt`). -/
theorem WeightedTreedepthPolyBounded_mem_FPT_unary (c : ℕ) :
    WeightedTreedepthPolyBounded c ∈ FPT encWeightedGraphInstanceUnary (·.k) := by
  have htoBin : ComputableInPolyTime (id : WeightedGraphInstance → WeightedGraphInstance)
      encWeightedGraphInstanceUnary encWeightedGraphInstance :=
    encWeightedGraphInstance_mk_polyTime
      (encWeightedGraphInstanceUnary_graph_polyTime id')
      (encWeightedGraphInstanceUnary_weights_polyTime id')
      (unary_to_binary.comp (encWeightedGraphInstanceUnary_k_polyTime id'))
  exact (FPTReducible.of_computableInPolyTime htoBin (h := id) (fun _ => le_rfl)
    (fun _ => Iff.rfl)).mem_FPT (WeightedTreedepthPolyBounded_mem_FPT c)

/-- **Theorem 1** (`thm:fpt`, `main.tex:365-373`): Deciding Weighted Treedepth is NP-hard even on
chordal graphs (including under polynomially bounded weights `w(v) ≤ |V(G)|^c`), and is
fixed-parameter tractable when parameterized by the target weighted treedepth `k` (for both unary
and binary encodings of `k`, and for both polynomially bounded and arbitrary positive weights). -/
theorem theorem_fpt (c : ℕ) :
    NPHard encWeightedGraphInstance WeightedTreedepthChordal ∧
    NPHard encWeightedGraphInstance (WeightedTreedepthChordalPolyBounded c) ∧
    WeightedTreedepth ∈ FPT encWeightedGraphInstanceUnary (·.k) ∧
    WeightedTreedepth ∈ FPT encWeightedGraphInstance (·.k) ∧
    WeightedTreedepthPolyBounded c ∈ FPT encWeightedGraphInstanceUnary (·.k) ∧
    WeightedTreedepthPolyBounded c ∈ FPT encWeightedGraphInstance (·.k) :=
  ⟨WeightedTreedepthChordal_npHard, WeightedTreedepthChordalPolyBounded_npHard c,
   WeightedTreedepth_mem_FPT_unary, WeightedTreedepth_mem_FPT,
   WeightedTreedepthPolyBounded_mem_FPT_unary c, WeightedTreedepthPolyBounded_mem_FPT c⟩

end Papers.arxiv_2510_18584
