module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2504_12196.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Upper Bounds for Ordered Loose Paths

Formalization of Section 6 of Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*,
`arXiv:2504.12196`, rev. 2026-04-02), establishing upper bounds on the longest ordered loose path
length $\ell_{\max}$ in $H^{(r)}(n, p)$ for $p = \Omega((\log n)^{r-1} / n^{r-1})$.

## Main declarations

- `Papers.arxiv_2504_12196.minSpanEdges`, `IsMinSpanChain`, `maxMinSpanChainLength`,
  `contigEdge`, `greedyMinSpanFrom`, `greedyMinSpanChain`: minimal-span edges, contiguous-edge
  chains, and the greedy maximal chain algorithm.
- `Papers.arxiv_2504_12196.orderedLoosePath_length_mul_le_add_minSpanEdges`,
  `orderedLoosePath_length_le_real`, `maxOrderedLoosePathLength_le_add_maxMinSpanChainLength_div`:
  span decomposition and Equation (3) upper bound.
- `Papers.arxiv_2504_12196.length_greedyMinSpanChain_eq_maxMinSpanChainLength`: greedy
  optimality for minimal-span chains.
- `Papers.arxiv_2504_12196.fromContigEdgeConfig`, `contigProj`,
  `integral_maxMinSpanChainLength_fromContigEdgeConfig_le`, `integral_maxMinSpanChainLength_le`:
  contiguous-edge random hypergraph model and Lemma 6.1 expectation bound.
- `Papers.arxiv_2504_12196.hasBoundedDifferences_maxMinSpanChainLength_fromContigEdgeConfig`,
  `maxMinSpanChainLength_aas_le`, `maxOrderedLoosePathLength_aas_le_const`: McDiarmid
  concentration and Theorem 1.1 upper bound.
- `Papers.arxiv_2504_12196.maxOrderedLoosePathLength_aas_le_firstMoment`: first-moment upper
  bound for `p = Ω((log n)^(r-1) / n^(r-1))`.

## Source correspondence

- Section 6.1 (`LongOrderedPaths_rev_4_1_2026.tex`, L721–729):
  `minSpanEdges`, `orderedLoosePath_length_mul_le_add_minSpanEdges`,
  `orderedLoosePath_length_le_real`.
- Section 6.1 (`L731–737`): `IsMinSpanChain`, `maxMinSpanChainLength`,
  `maxOrderedLoosePathLength_le_add_maxMinSpanChainLength_div`, `contigEdge`,
  `greedyMinSpanFrom`, `greedyMinSpanChain`, `length_greedyMinSpanChain_eq_maxMinSpanChainLength`.
- Section 6.1 (`\label{lem:x_r_1}`, L753–781): `fromContigEdgeConfig`, `contigProj`,
  `integral_maxMinSpanChainLength_fromContigEdgeConfig_le`, `integral_maxMinSpanChainLength_le`.
- Section 6.1 (`\label{xr1_ub}`, L738–752, L782): `maxMinSpanChainLength_aas_le`,
  `maxOrderedLoosePathLength_aas_le_const`.
- Section 6.2 (`\label{sec:upper_bound}`, L784–797):
  `maxOrderedLoosePathLength_aas_le_firstMoment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12196

open Finset MeasureTheory ProbabilityTheory Filter

/-! ### Span decomposition and Equation (3) -/

section SpanDecomposition

private def isMinSpanEdge (r : ℕ) {n : ℕ} (e : Finset (Fin n)) : Bool :=
  if h : e.Nonempty then decide ((e.max' h : ℕ) - (e.min' h : ℕ) = r - 1) else false

/-- Sublist of edges in `es` of minimum possible span `max(e) - min(e) = r - 1`. -/
def minSpanEdges (r : ℕ) {n : ℕ} (es : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  es.filter (isMinSpanEdge r)

/-- Definitional unfolding of `minSpanEdges`. -/
lemma minSpanEdges_def (r : ℕ) {n : ℕ} (es : List (Finset (Fin n))) :
    minSpanEdges r es =
      es.filter (fun e ↦
        if h : e.Nonempty then decide ((e.max' h : ℕ) - (e.min' h : ℕ) = r - 1) else false) := by
  rfl

/-- Membership characterization for `minSpanEdges`. -/
@[simp]
lemma mem_minSpanEdges_iff {r n : ℕ} {es : List (Finset (Fin n))} {e : Finset (Fin n)} :
    e ∈ minSpanEdges r es ↔
      e ∈ es ∧ ∃ h : e.Nonempty, (e.max' h : ℕ) - (e.min' h : ℕ) = r - 1 := by
  simp only [minSpanEdges_def, List.mem_filter]
  constructor
  · rintro ⟨hes, h⟩
    split_ifs at h with hne
    exact ⟨hes, hne, of_decide_eq_true h⟩
  · rintro ⟨hes, hne, hspan⟩
    exact ⟨hes, by simp [hne, hspan]⟩

/-- The sublist `minSpanEdges r es` has length at most `es.length`. -/
lemma length_minSpanEdges_le {r n : ℕ} (es : List (Finset (Fin n))) :
    (minSpanEdges r es).length ≤ es.length :=
  List.length_filter_le _ _

private def edgeSpan {n : ℕ} (e : Finset (Fin n)) : ℕ :=
  if h : e.Nonempty then (e.max' h : ℕ) - (e.min' h : ℕ) else 0

private lemma edgeSpan_of_nonempty {n : ℕ} {e : Finset (Fin n)} (h : e.Nonempty) :
    edgeSpan e = (e.max' h : ℕ) - (e.min' h : ℕ) := by
  simp [edgeSpan, h]

private lemma card_le_max'_sub_min'_add_one {n : ℕ} {e : Finset (Fin n)} (h : e.Nonempty) :
    #e ≤ (e.max' h : ℕ) - (e.min' h : ℕ) + 1 := by
  have hsub : e.image Fin.val ⊆ Finset.Icc (e.min' h : ℕ) (e.max' h : ℕ) := by
    intro x hx
    rcases mem_image.mp hx with ⟨v, hv, rfl⟩
    exact mem_Icc.mpr ⟨Fin.val_le_of_le (min'_le e v hv), Fin.val_le_of_le (le_max' e v hv)⟩
  have hle := card_le_card hsub
  rw [card_image_of_injective e Fin.val_injective, Nat.card_Icc] at hle
  have hmm : (e.min' h : ℕ) ≤ (e.max' h : ℕ) := Fin.val_le_of_le (min'_le _ _ (max'_mem e h))
  omega

private lemma mul_length_le_sum_edgeSpan_add_minSpanEdges {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hr : 1 ≤ r) :
    ∀ es : List (Finset (Fin n)), (∀ e ∈ es, e ∈ H.edges) →
      r * es.length ≤ (es.map edgeSpan).sum + (minSpanEdges r es).length
  | [], _ => by simp [minSpanEdges_def]
  | e :: rest, hmem => by
    have heH : e ∈ H.edges := hmem e List.mem_cons_self
    have hecard : #e = r := H.edge_card e heH
    have hene : e.Nonempty := card_pos.mp (by omega)
    have hspan_ge : r - 1 ≤ edgeSpan e := by
      rw [edgeSpan_of_nonempty hene]
      have hc := card_le_max'_sub_min'_add_one hene
      omega
    have ih := mul_length_le_sum_edgeSpan_add_minSpanEdges hr rest
      (fun f hf ↦ hmem f (List.mem_cons_of_mem e hf))
    by_cases hmin : (e.max' hene : ℕ) - (e.min' hene : ℕ) = r - 1
    · have hfilt : (minSpanEdges r (e :: rest)).length = (minSpanEdges r rest).length + 1 := by
        rw [minSpanEdges_def, List.filter_cons]
        simp only [hene, ↓reduceDIte, hmin, decide_true, ↓reduceIte, List.length_cons]
        rfl
      rw [List.length_cons, List.map_cons, List.sum_cons, hfilt, edgeSpan_of_nonempty hene, hmin,
        Nat.mul_add, mul_one]
      omega
    · have hfilt : (minSpanEdges r (e :: rest)).length = (minSpanEdges r rest).length := by
        rw [minSpanEdges_def, List.filter_cons]
        simp only [hene, ↓reduceDIte, hmin, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [List.length_cons, List.map_cons, List.sum_cons, hfilt, Nat.mul_add, mul_one]
      have hspan_gt : r ≤ edgeSpan e := by
        rw [edgeSpan_of_nonempty hene] at hspan_ge ⊢
        omega
      omega

private lemma sum_edgeSpan_add_min'_le_last_max' :
    ∀ {n : ℕ} (e : Finset (Fin n)) (rest : List (Finset (Fin n))),
      (∀ f ∈ e :: rest, f.Nonempty) →
      (e :: rest).IsChain
        (fun f₁ f₂ ↦ ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ)) →
      ∀ (he : e.Nonempty) (hl : ((e :: rest).getLast (List.cons_ne_nil e rest)).Nonempty),
        ((e :: rest).map edgeSpan).sum + (e.min' he : ℕ) ≤
          (((e :: rest).getLast (List.cons_ne_nil e rest)).max' hl : ℕ)
  | n, e, [], _, _, he, hl => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.getLast_singleton]
    rw [edgeSpan_of_nonempty he]
    have hmm : (e.min' he : ℕ) ≤ (e.max' hl : ℕ) := Fin.val_le_of_le (min'_le e _ (max'_mem e hl))
    have hmax : (e.max' he : ℕ) = (e.max' hl : ℕ) := rfl
    omega
  | n, e₁, e₂ :: tail, hne, hchain, he₁, hl => by
    have hcons := List.isChain_cons_cons.mp hchain
    obtain ⟨h₁', h₂', hle12⟩ := hcons.1
    have hne₂ : ∀ f ∈ e₂ :: tail, f.Nonempty := fun f hf ↦ hne f (List.mem_cons_of_mem e₁ hf)
    have he₂ : e₂.Nonempty := hne₂ e₂ List.mem_cons_self
    have hl' : ((e₂ :: tail).getLast (List.cons_ne_nil e₂ tail)).Nonempty :=
      hne₂ _ (List.getLast_mem (List.cons_ne_nil e₂ tail))
    have ih := sum_edgeSpan_add_min'_le_last_max' e₂ tail hne₂ hcons.2 he₂ hl'
    have hmin1 : (e₁.min' he₁ : ℕ) ≤ (e₁.max' he₁ : ℕ) :=
      Fin.val_le_of_le (min'_le e₁ _ (max'_mem e₁ he₁))
    rw [List.map_cons, List.sum_cons, edgeSpan_of_nonempty he₁]
    have hl_eq : (((e₁ :: e₂ :: tail).getLast (List.cons_ne_nil e₁ (e₂ :: tail))).max' hl : ℕ) =
        (((e₂ :: tail).getLast (List.cons_ne_nil e₂ tail)).max' hl' : ℕ) := by
      simp [List.getLast_cons (List.cons_ne_nil e₂ tail)]
    rw [hl_eq]
    have hmax1 : (e₁.max' he₁ : ℕ) = (e₁.max' h₁' : ℕ) := rfl
    have hmin2 : (e₂.min' h₂' : ℕ) = (e₂.min' he₂ : ℕ) := rfl
    omega

private lemma sum_edgeSpan_le_pred_of_chain {n : ℕ} (fs : List (Finset (Fin n)))
    (hne : ∀ f ∈ fs, f.Nonempty)
    (hchain : fs.IsChain
      (fun f₁ f₂ ↦ ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ))) :
    (fs.map edgeSpan).sum ≤ n - 1 := by
  cases fs with
  | nil => simp
  | cons e rest =>
    have he := hne e List.mem_cons_self
    have hl := hne _ (List.getLast_mem (List.cons_ne_nil e rest))
    have hle := sum_edgeSpan_add_min'_le_last_max' e rest hne hchain he hl
    have hlt : (((e :: rest).getLast (List.cons_ne_nil e rest)).max' hl : ℕ) < n := Fin.isLt _
    omega

/-- **Equation (3) (natural-number form)**: for `2 ≤ r` and any ordered loose path `es` of `H`,
`r * es.length ≤ n - 1 + (minSpanEdges r es).length`. -/
theorem orderedLoosePath_length_mul_le_add_minSpanEdges {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {es : List (Finset (Fin n))}
    (hr : 2 ≤ r) (hes : IsOrderedLoosePath H es) :
    r * es.length ≤ n - 1 + (minSpanEdges r es).length := by
  obtain ⟨hmem, hchain⟩ := (isOrderedLoosePath_iff H es).mp hes
  have hne : ∀ e ∈ es, e.Nonempty := fun e he ↦ hes.nonempty_of_mem (by omega) he
  have hchain' : es.IsChain
      (fun f₁ f₂ ↦ ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ)) :=
    hchain.imp fun _ _ ⟨h₁, h₂, heq⟩ ↦ ⟨h₁, h₂, le_of_eq (congrArg Fin.val heq)⟩
  have h1 := mul_length_le_sum_edgeSpan_add_minSpanEdges (by omega) es hmem
  have h2 := sum_edgeSpan_le_pred_of_chain es hne hchain'
  omega

/-- **Equation (3) (real form)**: for `2 ≤ r`, `1 ≤ n`, and any ordered loose path `es` of `H`,
`(es.length : ℝ) ≤ ((n : ℝ) - 1 + ((minSpanEdges r es).length : ℝ)) / (r : ℝ)`. -/
theorem orderedLoosePath_length_le_real {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {es : List (Finset (Fin n))}
    (hr : 2 ≤ r) (hn : 1 ≤ n) (hes : IsOrderedLoosePath H es) :
    (es.length : ℝ) ≤ ((n : ℝ) - 1 + ((minSpanEdges r es).length : ℝ)) / (r : ℝ) := by
  have hnat := orderedLoosePath_length_mul_le_add_minSpanEdges hr hes
  have hreal : (r : ℝ) * (es.length : ℝ) ≤ (n : ℝ) - 1 + ((minSpanEdges r es).length : ℝ) := by
    have hcast : ((r * es.length : ℕ) : ℝ) ≤ ((n - 1 + (minSpanEdges r es).length : ℕ) : ℝ) :=
      by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] at hcast
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact (le_div_iff₀ hrpos).mpr (by linarith)

end SpanDecomposition

/-! ### Minimal-span chains and greedy optimality -/

section MinSpanChains

/-- A **minimal-span chain** in `H` on `Fin n`: a list `fs` of edges of `H`, each of span
`r - 1` (contiguous `r`-interval), satisfying `last(f_i) ≤ first(f_{i+1})` for consecutive
edges. -/
def IsMinSpanChain {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n))
    (fs : List (Finset (Fin n))) : Prop :=
  (∀ f ∈ fs, f ∈ H.edges ∧ ∃ h : f.Nonempty, (f.max' h : ℕ) - (f.min' h : ℕ) = r - 1) ∧
    fs.IsChain
      (fun f₁ f₂ ↦ ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ))

/-- Definitional unfolding of `IsMinSpanChain`. -/
lemma isMinSpanChain_def {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n))
    (fs : List (Finset (Fin n))) :
    IsMinSpanChain H fs =
      ((∀ f ∈ fs, f ∈ H.edges ∧ ∃ h : f.Nonempty, (f.max' h : ℕ) - (f.min' h : ℕ) = r - 1) ∧
        fs.IsChain (fun f₁ f₂ ↦
          ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ))) := by rfl

/-- The empty list is a minimal-span chain in every hypergraph. -/
@[simp]
lemma isMinSpanChain_nil {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    IsMinSpanChain H [] := by simp [isMinSpanChain_def]

private lemma isMinSpanChain_tail {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {f : Finset (Fin n)} {fs : List (Finset (Fin n))} (h : IsMinSpanChain H (f :: fs)) :
    IsMinSpanChain H fs :=
  ⟨fun g hg ↦ h.1 g (List.mem_cons_of_mem f hg), h.2.tail⟩

/-- Filtering an ordered loose path `es` to `minSpanEdges r es` yields a minimal-span chain. -/
theorem IsOrderedLoosePath.isMinSpanChain_minSpanEdges {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {es : List (Finset (Fin n))}
    (hr : 2 ≤ r) (hes : IsOrderedLoosePath H es) :
    IsMinSpanChain H (minSpanEdges r es) := by
  have hmem := ((isOrderedLoosePath_iff H es).mp hes).1
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · rcases mem_minSpanEdges_iff.mp hf with ⟨hfes, hne, hspan⟩
    exact ⟨hmem f hfes, hne, hspan⟩
  · have hpair : es.Pairwise (fun f₁ f₂ ↦
        ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ)) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi_ne : es[i].Nonempty := hes.nonempty_of_mem (by omega) (List.getElem_mem hi)
      have hj_ne : es[j].Nonempty := hes.nonempty_of_mem (by omega) (List.getElem_mem hj)
      exact ⟨hi_ne, hj_ne, Fin.val_le_of_le (hes.max'_le_min'_of_lt hr hij hj hi_ne hj_ne)⟩
    exact (hpair.sublist (List.filter_sublist)).isChain

/-- Maximum length `Y(H)` of a minimal-span chain in `H` (bounded by `n`). -/
noncomputable def maxMinSpanChainLength {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) : ℕ :=
  sSup {ℓ : ℕ | ℓ ≤ n ∧ ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = ℓ}

/-- Definitional unfolding of `maxMinSpanChainLength`. -/
lemma maxMinSpanChainLength_def {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    maxMinSpanChainLength H =
      sSup {ℓ : ℕ | ℓ ≤ n ∧ ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = ℓ} := by
  rfl

private lemma maxMinSpanChainLength_bddAbove {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    BddAbove
      {ℓ : ℕ | ℓ ≤ n ∧ ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = ℓ} :=
  ⟨n, fun _ h ↦ h.1⟩

private lemma zero_mem_minSpanChainSet {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    0 ∈ {ℓ : ℕ | ℓ ≤ n ∧ ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = ℓ} :=
  ⟨Nat.zero_le _, [], isMinSpanChain_nil H, rfl⟩

private lemma exists_isMinSpanChain_length_eq_max {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = maxMinSpanChainLength H :=
  (Nat.sSup_mem ⟨0, zero_mem_minSpanChainSet H⟩ (maxMinSpanChainLength_bddAbove H)).2

private lemma IsMinSpanChain.max'_lt_max'_of_lt {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} {fs : List (Finset (Fin n))}
    (hr : 2 ≤ r) (hfs : IsMinSpanChain H fs) {i j : ℕ} (hij : i < j) (hj : j < fs.length)
    (hi_ne : fs[i].Nonempty := (hfs.1 fs[i] (List.getElem_mem (by omega))).2.1)
    (hj_ne : fs[j].Nonempty := (hfs.1 fs[j] (List.getElem_mem hj)).2.1) :
    (fs[i].max' hi_ne : ℕ) < (fs[j].max' hj_ne : ℕ) := by
  have hchain := List.isChain_iff_getElem.mp hfs.2
  induction j with
  | zero => omega
  | succ k ih =>
    have hk : k < fs.length := Nat.lt_of_succ_lt hj
    have hk_ne : fs[k].Nonempty := (hfs.1 fs[k] (List.getElem_mem hk)).2.1
    obtain ⟨_, _, hle⟩ := hchain k hj
    have hlt_succ : (fs[k].max' hk_ne : ℕ) < (fs[k + 1].max' hj_ne : ℕ) := by
      have hcard : #(fs[k + 1]) = r := H.edge_card _ (hfs.1 _ (List.getElem_mem hj)).1
      have hmm : (fs[k + 1].min' hj_ne : ℕ) < (fs[k + 1].max' hj_ne : ℕ) :=
        min'_lt_max'_of_card (s := fs[k + 1]) (by omega)
      exact lt_of_le_of_lt hle hmm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hik | rfl
    · exact (ih hik hk hi_ne hk_ne).trans hlt_succ
    · exact hlt_succ

/-- For `2 ≤ r`, every minimal-span chain on `Fin n` has no duplicates. -/
lemma IsMinSpanChain.nodup {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {fs : List (Finset (Fin n))} (hr : 2 ≤ r) (hfs : IsMinSpanChain H fs) : fs.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ Fin.ext ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hfs.max'_lt_max'_of_lt hr hlt j.2; simp only [hij, lt_self_iff_false] at h
  · have h := hfs.max'_lt_max'_of_lt hr hgt i.2; simp only [hij, lt_self_iff_false] at h

/-- For `2 ≤ r`, every minimal-span chain on `Fin n` has length at most `n`. -/
lemma IsMinSpanChain.length_le {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    {fs : List (Finset (Fin n))} (hr : 2 ≤ r) (hfs : IsMinSpanChain H fs) : fs.length ≤ n := by
  let g : Fin fs.length → Fin n := fun i ↦ fs[i.1].max' (hfs.1 fs[i.1] (List.getElem_mem i.2)).2.1
  have hginj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd (congrArg Fin.val hij) (ne_of_lt (hfs.max'_lt_max'_of_lt hr hlt j.2))
    · exact absurd (congrArg Fin.val hij) (ne_of_gt (hfs.max'_lt_max'_of_lt hr hgt i.2))
  simpa using Fintype.card_le_of_injective g hginj

/-- Characterization of `ℓ ≤ maxMinSpanChainLength H` for `2 ≤ r`. -/
theorem le_maxMinSpanChainLength_iff {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) {ℓ : ℕ} :
    ℓ ≤ maxMinSpanChainLength H ↔
      ∃ fs : List (Finset (Fin n)), IsMinSpanChain H fs ∧ fs.length = ℓ := by
  refine ⟨fun hle ↦ ?_, fun ⟨fs, hfs, hlen⟩ ↦ ?_⟩
  · rcases exists_isMinSpanChain_length_eq_max H with ⟨fs, hfs, hlen⟩
    exact ⟨fs.take ℓ, ⟨fun f hf ↦ hfs.1 f (List.mem_of_mem_take hf), hfs.2.take ℓ⟩,
      by simp [hlen, hle]⟩
  · subst hlen
    rw [maxMinSpanChainLength_def]
    exact le_csSup (maxMinSpanChainLength_bddAbove H) ⟨hfs.length_le hr, fs, hfs, rfl⟩

/-- Characterization of `maxMinSpanChainLength H ≤ m` for `2 ≤ r`. -/
theorem maxMinSpanChainLength_le_iff {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) {m : ℕ} :
    maxMinSpanChainLength H ≤ m ↔
      ∀ fs : List (Finset (Fin n)), IsMinSpanChain H fs → fs.length ≤ m := by
  refine ⟨fun hm fs hfs ↦ ((le_maxMinSpanChainLength_iff hr).mpr ⟨fs, hfs, rfl⟩).trans hm,
    fun h ↦ ?_⟩
  rcases exists_isMinSpanChain_length_eq_max H with ⟨fs, hfs, hlen⟩
  exact hlen ▸ h fs hfs

/-- Bounding `maxOrderedLoosePathLength H` by `(n - 1 + maxMinSpanChainLength H) / r`. -/
theorem maxOrderedLoosePathLength_le_add_maxMinSpanChainLength_div {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (maxOrderedLoosePathLength H : ℝ) ≤
      ((n : ℝ) - 1 + (maxMinSpanChainLength H : ℝ)) / (r : ℝ) := by
  rcases (le_maxOrderedLoosePathLength_iff hr).mp (le_refl (maxOrderedLoosePathLength H)) with
    ⟨es, hes, hlen⟩
  have h1 := orderedLoosePath_length_le_real hr hn hes
  have h2 : ((minSpanEdges r es).length : ℝ) ≤ (maxMinSpanChainLength H : ℝ) := by
    exact_mod_cast (le_maxMinSpanChainLength_iff hr).mpr
      ⟨minSpanEdges r es, hes.isMinSpanChain_minSpanEdges hr, rfl⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [← hlen]
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hrpos.le)

/-- Contiguous `r`-element edge `{j, j + 1, ..., j + r - 1}` in `Fin n` when `j + r ≤ n`. -/
def contigEdge (r n j : ℕ) (hj : j + r ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin r)).map
    ⟨fun t ↦ ⟨j + t.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 j) hj⟩,
     fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

/-- Definitional unfolding of `contigEdge`. -/
lemma contigEdge_def (r n j : ℕ) (hj : j + r ≤ n) :
    contigEdge r n j hj =
      (Finset.univ : Finset (Fin r)).map
        ⟨fun t ↦ ⟨j + t.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 j) hj⟩,
         fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩ := by rfl

/-- Every `contigEdge r n j hj` has cardinality `r`. -/
@[simp]
lemma card_contigEdge (r n j : ℕ) (hj : j + r ≤ n) : #(contigEdge r n j hj) = r := by
  rw [contigEdge_def, card_map, card_univ, Fintype.card_fin]

/-- Membership characterization for `contigEdge`. -/
lemma mem_contigEdge_iff (r n j : ℕ) (hj : j + r ≤ n) (x : Fin n) :
    x ∈ contigEdge r n j hj ↔ j ≤ x.1 ∧ x.1 < j + r := by
  rw [contigEdge_def, Finset.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩; exact ⟨Nat.le_add_right j t.1, Nat.add_lt_add_left t.2 j⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x.1 - j, by omega⟩, mem_univ _, Fin.ext (Nat.add_sub_cancel' h1)⟩

private lemma contigEdge_nonempty {r n j : ℕ} (hr : 1 ≤ r) (hj : j + r ≤ n) :
    (contigEdge r n j hj).Nonempty :=
  card_pos.mp (by rw [card_contigEdge]; omega)

private lemma contigEdge_min' {r n j : ℕ} (hr : 1 ≤ r) (hj : j + r ≤ n) :
    ((contigEdge r n j hj).min' (contigEdge_nonempty hr hj) : ℕ) = j := by
  have hj_lt : j < n := by omega
  have hmem : (⟨j, hj_lt⟩ : Fin n) ∈ contigEdge r n j hj :=
    (mem_contigEdge_iff r n j hj _).mpr ⟨le_rfl, by dsimp; omega⟩
  have hle : (⟨j, hj_lt⟩ : Fin n) ≤ (contigEdge r n j hj).min' (contigEdge_nonempty hr hj) :=
    le_min' _ _ _ fun x hx ↦ Fin.mk_le_mk.mpr ((mem_contigEdge_iff r n j hj x).mp hx).1
  exact le_antisymm (Fin.val_le_of_le (min'_le _ _ hmem)) (Fin.val_le_of_le hle)

private lemma contigEdge_max' {r n j : ℕ} (hr : 1 ≤ r) (hj : j + r ≤ n) :
    ((contigEdge r n j hj).max' (contigEdge_nonempty hr hj) : ℕ) = j + r - 1 := by
  have hm_lt : j + r - 1 < n := by omega
  have hmem : (⟨j + r - 1, hm_lt⟩ : Fin n) ∈ contigEdge r n j hj :=
    (mem_contigEdge_iff r n j hj _).mpr ⟨by dsimp; omega, by dsimp; omega⟩
  have hge : (contigEdge r n j hj).max' (contigEdge_nonempty hr hj) ≤ ⟨j + r - 1, hm_lt⟩ :=
    max'_le _ _ _ fun x hx ↦
      Fin.mk_le_mk.mpr (by have := ((mem_contigEdge_iff r n j hj x).mp hx).2; omega)
  exact le_antisymm (Fin.val_le_of_le hge) (Fin.val_le_of_le (le_max' _ _ hmem))

private lemma contigEdge_inj {r n j₁ j₂ : ℕ} (hr : 1 ≤ r)
    (hj₁ : j₁ + r ≤ n) (hj₂ : j₂ + r ≤ n)
    (heq : contigEdge r n j₁ hj₁ = contigEdge r n j₂ hj₂) : j₁ = j₂ := by
  rw [← contigEdge_min' hr hj₁, ← contigEdge_min' hr hj₂]
  have hf := congrArg (fun s : Finset (Fin n) ↦ if h : s.Nonempty then (s.min' h : ℕ) else 0) heq
  simpa [contigEdge_nonempty hr hj₁, contigEdge_nonempty hr hj₂] using hf

private lemma eq_contigEdge_of_span {r n : ℕ} {e : Finset (Fin n)} (hr : 1 ≤ r)
    (her : #e = r) (hne : e.Nonempty) (hspan : (e.max' hne : ℕ) - (e.min' hne : ℕ) = r - 1) :
    ∃ hj : (e.min' hne : ℕ) + r ≤ n, e = contigEdge r n (e.min' hne : ℕ) hj := by
  have hmaxlt : (e.max' hne : ℕ) < n := Fin.isLt _
  have hmm : (e.min' hne : ℕ) ≤ (e.max' hne : ℕ) := Fin.val_le_of_le (min'_le e _ (max'_mem e hne))
  have hj : (e.min' hne : ℕ) + r ≤ n := by omega
  refine ⟨hj, eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [card_contigEdge, her])⟩
  rw [mem_contigEdge_iff]
  exact ⟨Fin.val_le_of_le (min'_le e x hx),
    lt_of_le_of_lt (Fin.val_le_of_le (le_max' e x hx)) (by omega)⟩

/-- Greedy algorithm constructing a minimal-span chain of contiguous `r`-edges starting at index
`≥ start`. -/
def greedyMinSpanFrom {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) (start : ℕ) :
    List (Finset (Fin n)) :=
  if h : 2 ≤ r ∧ start + r ≤ n then
    if contigEdge r n start (by omega) ∈ H.edges then
      contigEdge r n start (by omega) :: greedyMinSpanFrom H (start + (r - 1))
    else
      greedyMinSpanFrom H (start + 1)
  else []
termination_by n - start
decreasing_by all_goals (rcases h with ⟨hr, hs⟩; omega)

/-- Greedy minimal-span chain of `H`, starting from vertex `0`. -/
def greedyMinSpanChain {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    List (Finset (Fin n)) :=
  greedyMinSpanFrom H 0

/-- Definitional unfolding of `greedyMinSpanChain`. -/
lemma greedyMinSpanChain_def {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    greedyMinSpanChain H = greedyMinSpanFrom H 0 := by rfl

private lemma greedyMinSpanFrom_min'_ge {r n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    ∀ start f, f ∈ greedyMinSpanFrom H start → ∀ hf : f.Nonempty, start ≤ (f.min' hf : ℕ)
  | start, f, hf_mem, hf => by
    rw [greedyMinSpanFrom] at hf_mem
    split_ifs at hf_mem with h hmem
    · rcases List.mem_cons.mp hf_mem with rfl | htail
      · rw [contigEdge_min' (by omega) (by omega)]
      · have ih := greedyMinSpanFrom_min'_ge H (start + (r - 1)) f htail hf
        omega
    · have ih := greedyMinSpanFrom_min'_ge H (start + 1) f hf_mem hf
      omega
    · simp at hf_mem
termination_by start => n - start
decreasing_by all_goals (rcases h with ⟨hr, hs⟩; omega)

private lemma isMinSpanChain_greedyMinSpanFrom {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    ∀ start, IsMinSpanChain H (greedyMinSpanFrom H start)
  | start => by
    rw [greedyMinSpanFrom]
    split_ifs with h hmem
    · have ih := isMinSpanChain_greedyMinSpanFrom H (start + (r - 1))
      refine ⟨fun f hf ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hf with rfl | htail
        · have hne := contigEdge_nonempty (by omega) (by omega : start + r ≤ n)
          refine ⟨hmem, hne, ?_⟩
          rw [contigEdge_min' (by omega) _, contigEdge_max' (by omega) _]
          omega
        · exact ih.1 f htail
      · cases htail : greedyMinSpanFrom H (start + (r - 1)) with
        | nil => exact List.isChain_singleton _
        | cons g gs =>
          have ih' : IsMinSpanChain H (g :: gs) := htail ▸ ih
          rw [List.isChain_cons_cons]
          refine ⟨?_, ih'.2⟩
          have hne1 := contigEdge_nonempty (by omega) (by omega : start + r ≤ n)
          have hne2 := (ih'.1 g List.mem_cons_self).2.1
          refine ⟨hne1, hne2, ?_⟩
          have hgmin := greedyMinSpanFrom_min'_ge H (start + (r - 1)) g
            (htail ▸ List.mem_cons_self) hne2
          rw [contigEdge_max' (by omega) _]
          omega
    · exact isMinSpanChain_greedyMinSpanFrom H (start + 1)
    · exact isMinSpanChain_nil H
termination_by start => n - start
decreasing_by all_goals (rcases h with ⟨hr, hs⟩; omega)

private lemma IsMinSpanChain.forall_max'_le_min' {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hr : 2 ≤ r) :
    ∀ {f₁ : Finset (Fin n)} {rest : List (Finset (Fin n))},
      IsMinSpanChain H (f₁ :: rest) →
      ∀ (h₁ : f₁.Nonempty), ∀ f ∈ rest, ∀ (hf : f.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f.min' hf : ℕ)
  | f₁, [], _, _, f, hf_mem, _ => by simp at hf_mem
  | f₁, f₂ :: tail, hfs, h₁, f, hf_mem, hf => by
    have hcons := List.isChain_cons_cons.mp hfs.2
    obtain ⟨h₁', h₂', hle12⟩ := hcons.1
    have hmax1 : (f₁.max' h₁ : ℕ) = (f₁.max' h₁' : ℕ) := rfl
    rcases List.mem_cons.mp hf_mem with rfl | htail
    · have hmin2 : (f.min' h₂' : ℕ) = (f.min' hf : ℕ) := rfl
      omega
    · have ih := IsMinSpanChain.forall_max'_le_min' hr (isMinSpanChain_tail hfs) h₂' f htail hf
      have hcard2 := H.edge_card f₂ (hfs.1 f₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hmm2 : (f₂.min' h₂' : ℕ) < (f₂.max' h₂' : ℕ) :=
        min'_lt_max'_of_card (s := f₂) (by omega)
      omega

private lemma length_le_greedyMinSpanFrom {r n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hr : 2 ≤ r) :
    ∀ start (fs : List (Finset (Fin n))), IsMinSpanChain H fs →
      (∀ f ∈ fs, ∀ hf : f.Nonempty, start ≤ (f.min' hf : ℕ)) →
      fs.length ≤ (greedyMinSpanFrom H start).length
  | start, [], _, _ => Nat.zero_le _
  | start, f₁ :: rest, hfs, hstart => by
    obtain ⟨hf1_edge, hf1_ne, hf1_span⟩ := hfs.1 f₁ List.mem_cons_self
    obtain ⟨hj1, hf1_eq⟩ := eq_contigEdge_of_span (by omega) (H.edge_card f₁ hf1_edge)
      hf1_ne hf1_span
    set j := (f₁.min' hf1_ne : ℕ)
    have hstart_j : start ≤ j := hstart f₁ List.mem_cons_self hf1_ne
    have hcond : 2 ≤ r ∧ start + r ≤ n := ⟨hr, by omega⟩
    rw [greedyMinSpanFrom]
    simp only [hcond, and_self, ↓reduceDIte]
    by_cases hmem : contigEdge r n start (by omega) ∈ H.edges
    · simp only [hmem, ↓reduceIte]
      have hrest_start : ∀ f ∈ rest, ∀ hf : f.Nonempty, start + (r - 1) ≤ (f.min' hf : ℕ) := by
        intro f hf_mem hf_ne
        have hle := IsMinSpanChain.forall_max'_le_min' hr hfs hf1_ne f hf_mem hf_ne
        have hmm1 : j ≤ (f₁.max' hf1_ne : ℕ) :=
          Fin.val_le_of_le (min'_le f₁ _ (max'_mem f₁ hf1_ne))
        omega
      have ih := length_le_greedyMinSpanFrom hr (start + (r - 1)) rest
        (isMinSpanChain_tail hfs) hrest_start
      simp only [List.length_cons]
      omega
    · simp only [hmem, ↓reduceIte]
      have hne_start : start ≠ j := by
        intro heq; subst heq; exact hmem (hf1_eq ▸ hf1_edge)
      have hstart1 : ∀ f ∈ f₁ :: rest, ∀ hf : f.Nonempty, start + 1 ≤ (f.min' hf : ℕ) := by
        intro f hf_mem hf_ne
        rcases List.mem_cons.mp hf_mem with rfl | htail
        · have hmin_eq : (f.min' hf_ne : ℕ) = j := rfl
          omega
        · have hle := IsMinSpanChain.forall_max'_le_min' hr hfs hf1_ne f htail hf_ne
          have hcard1 := H.edge_card f₁ hf1_edge
          have hmm1 : j < (f₁.max' hf1_ne : ℕ) := min'_lt_max'_of_card (s := f₁) (by omega)
          omega
      exact length_le_greedyMinSpanFrom hr (start + 1) (f₁ :: rest) hfs hstart1
termination_by start => n - start
decreasing_by all_goals (rcases hcond with ⟨_, _⟩; omega)

/-- **Greedy optimality theorem**: for `2 ≤ r`, `(greedyMinSpanChain H).length` equals
`maxMinSpanChainLength H`. -/
theorem length_greedyMinSpanChain_eq_maxMinSpanChainLength {r n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) (hr : 2 ≤ r) :
    (greedyMinSpanChain H).length = maxMinSpanChainLength H := by
  refine le_antisymm ?_ ?_
  · exact (le_maxMinSpanChainLength_iff hr).mpr
      ⟨greedyMinSpanChain H, isMinSpanChain_greedyMinSpanFrom H 0, rfl⟩
  · rw [maxMinSpanChainLength_le_iff hr]
    intro fs hfs
    exact length_le_greedyMinSpanFrom hr 0 fs hfs (fun _ _ _ ↦ Nat.zero_le _)

end MinSpanChains

/-! ### Contiguous-edge random hypergraph model and Lemma 6.1 -/

section Lemma61

/-- Random `r`-uniform hypergraph on `Fin n` containing only the contiguous `r`-edges selected
by `ω : Fin (n + 1 - r) → Bool`. -/
def fromContigEdgeConfig (r n : ℕ) (ω : Fin (n + 1 - r) → Bool) :
    TauCeti.UniformHypergraph r (Fin n) where
  edges :=
    ((Finset.univ : Finset (Fin (n + 1 - r))).filter (fun j ↦ ω j = true)).image
      (fun j ↦ contigEdge r n j.1 (by have hj := j.2; omega))
  edge_card e he := by rcases mem_image.mp he with ⟨j, _, rfl⟩; exact card_contigEdge r n j.1 _

/-- Definitional unfolding of `fromContigEdgeConfig`. -/
lemma fromContigEdgeConfig_def (r n : ℕ) (ω : Fin (n + 1 - r) → Bool) :
    fromContigEdgeConfig r n ω =
      ⟨((Finset.univ : Finset (Fin (n + 1 - r))).filter (fun j ↦ ω j = true)).image
        (fun j ↦ contigEdge r n j.1 (by have hj := j.2; omega)),
       fun e he ↦ by rcases mem_image.mp he with ⟨j, _, rfl⟩; exact card_contigEdge r n j.1 _⟩ := by
  rfl

/-- Membership characterization for `(fromContigEdgeConfig r n ω).edges`. -/
lemma mem_edges_fromContigEdgeConfig_iff (r n : ℕ) (ω : Fin (n + 1 - r) → Bool)
    (e : Finset (Fin n)) :
    e ∈ (fromContigEdgeConfig r n ω).edges ↔
      ∃ (j : Fin (n + 1 - r)) (hj : j.1 + r ≤ n), ω j = true ∧ contigEdge r n j.1 hj = e := by
  rw [fromContigEdgeConfig_def]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨j, hω, he⟩ ↦ ⟨j, by have := j.2; omega, hω, he⟩,
    fun ⟨j, _, hω, he⟩ ↦ ⟨j, hω, he⟩⟩

/-- Membership of a contiguous edge in `(fromContigEdgeConfig r n ω).edges` for `1 ≤ r`. -/
@[simp]
lemma contigEdge_mem_edges_fromContigEdgeConfig_iff {r n : ℕ} (hr : 1 ≤ r)
    (ω : Fin (n + 1 - r) → Bool) (j : Fin (n + 1 - r)) (hj : j.1 + r ≤ n) :
    contigEdge r n j.1 hj ∈ (fromContigEdgeConfig r n ω).edges ↔ ω j = true := by
  rw [mem_edges_fromContigEdgeConfig_iff]
  refine ⟨?_, fun hω ↦ ⟨j, hj, hω, rfl⟩⟩
  rintro ⟨k, hk, hω, heq⟩
  have hkj : k = j := Fin.ext (contigEdge_inj hr hk hj heq)
  exact hkj ▸ hω

/-- Canonical `EdgeIndex r (Fin n)` associated with contiguous edge starting at `j`. -/
def contigEdgeIndex {r n : ℕ} (j : Fin (n + 1 - r)) : EdgeIndex r (Fin n) :=
  ⟨contigEdge r n j.1 (by have hj := j.2; omega), card_contigEdge r n j.1 _⟩

/-- Projection restricting a full `EdgeConfig r (Fin n)` to its contiguous `r`-edges. -/
def contigProj (r n : ℕ) (ω : EdgeConfig r (Fin n)) (j : Fin (n + 1 - r)) : Bool :=
  ω (contigEdgeIndex j)

/-- Definitional unfolding of `contigProj`. -/
lemma contigProj_def (r n : ℕ) (ω : EdgeConfig r (Fin n)) (j : Fin (n + 1 - r)) :
    contigProj r n ω j = ω (contigEdgeIndex j) := by rfl

private lemma contigEdgeIndex_injective {r n : ℕ} (hr : 1 ≤ r) :
    Function.Injective (contigEdgeIndex (r := r) (n := n)) := by
  intro j₁ j₂ heq
  have hval : contigEdge r n j₁.1 (by have := j₁.2; omega) =
      contigEdge r n j₂.1 (by have := j₂.2; omega) := congrArg Subtype.val heq
  exact Fin.ext (contigEdge_inj hr _ _ hval)

private lemma measurableSet_pi_bool {ι : Type*} [Finite ι] (S : Set (ι → Bool)) :
    MeasurableSet S := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ from
    measurableSpace_pi_bool_eq_top]; trivial

private lemma measurable_pi_bool {ι : Type*} [Finite ι] {β : Type*} [MeasurableSpace β]
    (f : (ι → Bool) → β) : Measurable f := by
  rw [show (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ from
    measurableSpace_pi_bool_eq_top]; exact measurable_from_top

private lemma measurePreserving_comp_injective {α ι : Type*} (g : α → ι)
    (hg : Function.Injective g) (p : unitInterval) :
    MeasurePreserving (fun ω : ι → Bool ↦ ω ∘ g)
      (bernoulliHomMeasure ι p) (bernoulliHomMeasure α p) := by
  let S : Set ι := Set.range g
  let e : S ≃ α := (Equiv.ofInjective g hg).symm
  let φ₂ : (S → Bool) ≃ᵐ (α → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hcomp : (fun ω : ι → Bool ↦ ω ∘ g) = φ₂ ∘ S.domRestrict := by
    ext ω a
    change ω (g a) = φ₂ (S.domRestrict ω) a
    have h1 : φ₂ (S.domRestrict ω) (e (e.symm a)) = S.domRestrict ω (e.symm a) :=
      Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) e (S.domRestrict ω) (e.symm a)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  rw [hcomp]
  refine MeasurePreserving.comp (μb := bernoulliHomMeasure S p)
    ⟨φ₂.measurable, ?_⟩ ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (i : ι), ?_⟩
  · rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) e
  · rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
    exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) S

/-- Pushing `hypergraphMeasure r (Fin n) p` forward along `contigProj r n` yields
`bernoulliHomMeasure (Fin (n + 1 - r)) p` when `1 ≤ r`. -/
theorem measurePreserving_contigProj {r n : ℕ} (hr : 1 ≤ r) (p : unitInterval) :
    MeasurePreserving (contigProj r n)
      (hypergraphMeasure r (Fin n) p) (bernoulliHomMeasure (Fin (n + 1 - r)) p) := by
  have heq : contigProj r n = fun ω : EdgeConfig r (Fin n) ↦ ω ∘ contigEdgeIndex := by
    ext ω j; exact contigProj_def r n ω j
  rw [heq, hypergraphMeasure_def]
  exact measurePreserving_comp_injective contigEdgeIndex (contigEdgeIndex_injective hr) p

private lemma isMinSpanChain_fromEdgeConfig_iff {r n : ℕ} (hr : 2 ≤ r)
    (ω : EdgeConfig r (Fin n)) (fs : List (Finset (Fin n))) :
    IsMinSpanChain (fromEdgeConfig ω) fs ↔
      IsMinSpanChain (fromContigEdgeConfig r n (contigProj r n ω)) fs := by
  rw [isMinSpanChain_def, isMinSpanChain_def]
  refine and_congr_left fun _ ↦ forall₂_congr fun f _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hf_mem, hf_ne, hf_span⟩
    obtain ⟨hj, hf_eq⟩ := eq_contigEdge_of_span (by omega)
      ((fromEdgeConfig ω).edge_card f hf_mem) hf_ne hf_span
    let j : Fin (n + 1 - r) := ⟨(f.min' hf_ne : ℕ), by omega⟩
    have hω : ω ⟨contigEdge r n j.1 (by have := j.2; omega), card_contigEdge r n j.1 _⟩ = true :=
      (mem_edges_fromEdgeConfig_of_card (card_contigEdge r n j.1 _)).mp (hf_eq ▸ hf_mem)
    refine ⟨?_, hf_ne, hf_span⟩
    rw [hf_eq]
    exact (contigEdge_mem_edges_fromContigEdgeConfig_iff (by omega) (contigProj r n ω) j hj).mpr
      hω
  · rintro ⟨hf_mem, hf_ne, hf_span⟩
    rcases (mem_edges_fromContigEdgeConfig_iff r n (contigProj r n ω) f).mp hf_mem with
      ⟨j, hj, hproj, rfl⟩
    exact ⟨(mem_edges_fromEdgeConfig_of_card (card_contigEdge r n j.1 hj)).mpr hproj,
      hf_ne, hf_span⟩

/-- `maxMinSpanChainLength (fromEdgeConfig ω)` depends only on the contiguous-edge projection
`contigProj r n ω` when `2 ≤ r`. -/
theorem maxMinSpanChainLength_fromEdgeConfig_eq {r n : ℕ} (hr : 2 ≤ r)
    (ω : EdgeConfig r (Fin n)) :
    maxMinSpanChainLength (fromEdgeConfig ω) =
      maxMinSpanChainLength (fromContigEdgeConfig r n (contigProj r n ω)) :=
  le_antisymm
    ((maxMinSpanChainLength_le_iff hr).mpr fun fs hfs ↦ (le_maxMinSpanChainLength_iff hr).mpr
      ⟨fs, (isMinSpanChain_fromEdgeConfig_iff hr ω fs).mp hfs, rfl⟩)
    ((maxMinSpanChainLength_le_iff hr).mpr fun fs hfs ↦ (le_maxMinSpanChainLength_iff hr).mpr
      ⟨fs, (isMinSpanChain_fromEdgeConfig_iff hr ω fs).mpr hfs, rfl⟩)

/-- Greedy number of minimal-span contiguous `r`-edges chosen from index `start` onward in a
Boolean vector `ω : Fin N → Bool`. -/
def bitGreedyFrom (r : ℕ) {N : ℕ} (ω : Fin N → Bool) (start : ℕ) : ℕ :=
  if h : 2 ≤ r ∧ start < N then
    if ω ⟨start, h.2⟩ then 1 + bitGreedyFrom r ω (start + (r - 1))
    else bitGreedyFrom r ω (start + 1)
  else 0
termination_by N - start
decreasing_by all_goals (rcases h with ⟨hr, hs⟩; omega)

private lemma bitGreedyFrom_pos_true {r N : ℕ} (hr : 2 ≤ r) {ω : Fin N → Bool} {k : ℕ}
    (hk : k < N) (hω : ω ⟨k, hk⟩ = true) :
    bitGreedyFrom r ω k = 1 + bitGreedyFrom r ω (k + (r - 1)) := by
  rw [bitGreedyFrom, dite_eq_left ⟨hr, hk⟩, ite_eq_left hω]

private lemma bitGreedyFrom_pos_false {r N : ℕ} (hr : 2 ≤ r) {ω : Fin N → Bool} {k : ℕ}
    (hk : k < N) (hω : ω ⟨k, hk⟩ = false) :
    bitGreedyFrom r ω k = bitGreedyFrom r ω (k + 1) := by
  rw [bitGreedyFrom, dite_eq_left ⟨hr, hk⟩, ite_eq_right (Bool.eq_false_iff.mp hω)]

private lemma bitGreedyFrom_of_not {r N : ℕ} {ω : Fin N → Bool} {k : ℕ}
    (h : ¬ (2 ≤ r ∧ k < N)) : bitGreedyFrom r ω k = 0 := by
  rw [bitGreedyFrom, dite_eq_right h]

private lemma length_greedyMinSpanFrom_fromContigEdgeConfig_eq {r n : ℕ} (hr : 2 ≤ r)
    (ω : Fin (n + 1 - r) → Bool) :
    ∀ start, (greedyMinSpanFrom (fromContigEdgeConfig r n ω) start).length =
      bitGreedyFrom r ω start
  | start => by
    rw [greedyMinSpanFrom]
    by_cases hs : start + r ≤ n
    · have hk : start < n + 1 - r := by omega
      have hmem_iff := contigEdge_mem_edges_fromContigEdgeConfig_iff (by omega : 1 ≤ r) ω
        ⟨start, hk⟩ hs
      rw [dite_eq_left_of_eq_true (eq_true ⟨hr, hs⟩)]
      split_ifs with hmem
      · rw [List.length_cons, bitGreedyFrom_pos_true hr hk (hmem_iff.mp hmem),
          length_greedyMinSpanFrom_fromContigEdgeConfig_eq hr ω (start + (r - 1))]; ring
      · rw [bitGreedyFrom_pos_false hr hk (Bool.eq_false_iff.mpr (mt hmem_iff.mpr hmem))]
        exact length_greedyMinSpanFrom_fromContigEdgeConfig_eq hr ω (start + 1)
    · rw [dite_eq_right_of_eq_false (eq_false (by omega)), List.length_nil]
      exact (bitGreedyFrom_of_not (by omega)).symm
termination_by start => n - start
decreasing_by all_goals omega

private lemma maxMinSpanChainLength_fromContigEdgeConfig_eq_bitGreedyFrom {r n : ℕ} (hr : 2 ≤ r)
    (ω : Fin (n + 1 - r) → Bool) :
    maxMinSpanChainLength (fromContigEdgeConfig r n ω) = bitGreedyFrom r ω 0 := by
  rw [← length_greedyMinSpanChain_eq_maxMinSpanChainLength _ hr, greedyMinSpanChain_def]
  exact length_greedyMinSpanFrom_fromContigEdgeConfig_eq hr ω 0

private lemma mul_sum_range_one_sub_pow_mul_add_inv {p : ℝ} (hp : p ≠ 0) :
    ∀ m : ℕ, p * ∑ i ∈ Finset.range (m + 1), (1 - p) ^ i * ((m : ℝ) - (i : ℝ) + p⁻¹) =
      (m : ℝ) + 1
  | 0 => by simp [hp]
  | m + 1 => by
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range (m + 1),
        (1 - p) ^ (i + 1) * (((m + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) + p⁻¹) =
        (1 - p) * ∑ i ∈ Finset.range (m + 1), (1 - p) ^ i * ((m : ℝ) - (i : ℝ) + p⁻¹) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
    rw [hshift, mul_add, mul_left_comm p (1 - p), mul_sum_range_one_sub_pow_mul_add_inv hp m]
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    field_simp; ring

private def firstTrueEvent {N : ℕ} (i : Fin N) : Set (Fin N → Bool) :=
  {ω | (∀ j : Fin N, j < i → ω j = false) ∧ ω i = true}

private lemma pairwiseDisjoint_firstTrueEvent {N : ℕ} :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N)) (firstTrueEvent (N := N)) := by
  intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Bool.false_ne_true ((hj.1 i hlt).symm.trans hi.2)
  · exact Bool.false_ne_true ((hi.1 j hgt).symm.trans hj.2)

private lemma bitGreedyFrom_eq_zero_of_all_false {r N : ℕ} {ω : Fin N → Bool}
    (hfalse : ∀ j : Fin N, ω j = false) : ∀ k : ℕ, bitGreedyFrom r ω k = 0
  | k => by
    by_cases h : 2 ≤ r ∧ k < N
    · rw [bitGreedyFrom_pos_false h.1 h.2 (hfalse ⟨k, h.2⟩)]
      exact bitGreedyFrom_eq_zero_of_all_false hfalse (k + 1)
    · exact bitGreedyFrom_of_not h
termination_by k => N - k
decreasing_by omega

private lemma bitGreedyFrom_eq_of_lt_false {r N : ℕ} {ω : Fin N → Bool} {i : Fin N}
    (hfalse : ∀ j : Fin N, j < i → ω j = false) :
    ∀ k : ℕ, k ≤ i.1 → bitGreedyFrom r ω k = bitGreedyFrom r ω i.1
  | k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · by_cases hr : 2 ≤ r
      · rw [bitGreedyFrom_pos_false hr (lt_trans hlt i.2) (hfalse ⟨k, lt_trans hlt i.2⟩ hlt)]
        exact bitGreedyFrom_eq_of_lt_false hfalse (k + 1) hlt
      · rw [bitGreedyFrom_of_not (by omega), bitGreedyFrom_of_not (by omega)]
termination_by k => N - k
decreasing_by omega

private lemma bitGreedyFrom_shift_eq {r N d : ℕ} (ω : Fin N → Bool) :
    ∀ k : ℕ, bitGreedyFrom r ω (d + k) =
      bitGreedyFrom r (fun t : Fin (N - d) ↦ ω ⟨d + t.1, by omega⟩) k
  | k => by
    by_cases h : 2 ≤ r ∧ d + k < N
    · have hk : k < N - d := by omega
      by_cases hω : ω ⟨d + k, h.2⟩ = true
      · rw [bitGreedyFrom_pos_true h.1 h.2 hω, bitGreedyFrom_pos_true h.1 hk hω,
          Nat.add_assoc, bitGreedyFrom_shift_eq (r := r) (d := d) ω (k + (r - 1))]
      · have hωf := Bool.eq_false_iff.mpr hω
        rw [bitGreedyFrom_pos_false h.1 h.2 hωf, bitGreedyFrom_pos_false h.1 hk hωf,
          Nat.add_assoc, bitGreedyFrom_shift_eq (r := r) (d := d) ω (k + 1)]
    · rw [bitGreedyFrom_of_not h, bitGreedyFrom_of_not (by omega)]
termination_by k => N - (d + k)
decreasing_by all_goals omega

private lemma bitGreedyFrom_of_mem_firstTrueEvent {r N : ℕ} (hr : 2 ≤ r) {ω : Fin N → Bool}
    {i : Fin N} (hmem : ω ∈ firstTrueEvent i) :
    bitGreedyFrom r ω 0 =
      1 + bitGreedyFrom r (fun t : Fin (N - (i.1 + (r - 1))) ↦ ω ⟨i.1 + (r - 1) + t.1, by omega⟩)
        0 := by
  rw [bitGreedyFrom_eq_of_lt_false hmem.1 0 (Nat.zero_le _), bitGreedyFrom_pos_true hr i.2 hmem.2,
    add_left_cancel_iff]
  simpa using bitGreedyFrom_shift_eq (r := r) (d := i.1 + (r - 1)) ω 0

private lemma real_firstTrueEvent_eq {N : ℕ} (p : unitInterval) (i : Fin N) :
    (bernoulliHomMeasure (Fin N) p).real (firstTrueEvent i) = (1 - (p : ℝ)) ^ i.1 * (p : ℝ) := by
  let S : Finset (Fin N) := Finset.univ.filter (· ≤ i)
  let s : Fin N → Set (Fin N → Bool) :=
    fun j ↦ {ω | ω j ∈ (if j = i then ({true} : Set Bool) else {false})}
  have hset : firstTrueEvent i = ⋂ j ∈ S, s j := by
    ext ω; simp only [firstTrueEvent, Set.mem_ofPred_eq, Set.mem_iInter, S, mem_filter, mem_univ,
      true_and, s]
    refine ⟨fun ⟨hlt, hi⟩ j hj ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, by simpa using h i le_rfl⟩⟩
    · by_cases hji : j = i
      · subst hji; simpa using hi
      · simp [hji, hlt j (lt_of_le_of_ne hj hji)]
    · simpa [ne_of_lt hj] using h j (le_of_lt hj)
  have hmeas_s : ∀ j ∈ S,
      MeasurableSet[MeasurableSpace.comap (fun ω : Fin N → Bool ↦ ω j) inferInstance] (s j) :=
    fun j _ ↦ (by split_ifs <;> exact measurableSet_singleton _ :
      MeasurableSet (if j = i then ({true} : Set Bool) else {false})).preimage (comap_measurable _)
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin N ↦ p)).meas_biInter
    (S := S) (s := s) hmeas_s
  rw [hset, bernoulliHomMeasure_def, measureReal_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ j ∈ S, ((bernoulliProdMeasure (fun _ : Fin N ↦ p)) (s j)).toReal =
      if j = i then (p : ℝ) else 1 - (p : ℝ) := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; rw [← measureReal_def]; simp [s]
    · rw [← measureReal_def]; simp [s, hji]
  rw [prod_congr rfl hterm, ← mul_prod_erase S _ (mem_filter.mpr ⟨mem_univ i, le_rfl⟩)]
  have hserase : S.erase i = Finset.Iio i := by
    ext j; simp [S, Finset.mem_Iio, lt_iff_le_and_ne, and_comm]
  have hprod_other : ∏ j ∈ S.erase i, (if j = i then (p : ℝ) else 1 - (p : ℝ)) =
      (1 - (p : ℝ)) ^ i.1 := by
    have hconst : ∀ j ∈ S.erase i, (if j = i then (p : ℝ) else 1 - (p : ℝ)) = 1 - (p : ℝ) :=
      fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hj).1
    rw [prod_congr rfl hconst, prod_const, hserase, Fin.card_Iio]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hprod_other, mul_comm]

private lemma integral_bitGreedyFrom_zero_le {r : ℕ} (hr : 2 ≤ r) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (N : ℕ) :
    ∫ ω, (bitGreedyFrom r ω 0 : ℝ) ∂bernoulliHomMeasure (Fin N) p ≤
      ((N : ℝ) + (r : ℝ) - 1 + (p : ℝ)⁻¹) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hr)
    have hp1 : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by rw [← one_div]; exact one_le_one_div hp p.2.2
    have hden_pos : (0 : ℝ) < (r : ℝ) - 2 + (p : ℝ)⁻¹ := by linarith
    cases N with
    | zero =>
      have h0 : ∀ ω : Fin 0 → Bool, bitGreedyFrom r ω 0 = 0 := fun _ ↦
        bitGreedyFrom_of_not (by omega)
      simp_rw [h0, Nat.cast_zero, integral_zero]
      exact div_nonneg (by linarith [inv_pos.mpr hp]) hden_pos.le
    | succ M =>
      let shift (i : Fin (M + 1)) : Fin ((M + 1) - (i.1 + (r - 1))) → Fin (M + 1) :=
        fun t ↦ ⟨i.1 + (r - 1) + t.1, by omega⟩
      let E (k : ℕ) : ℝ := ∫ ω', (bitGreedyFrom r ω' 0 : ℝ) ∂bernoulliHomMeasure (Fin k) p
      have hdecomp : ∀ ω : Fin (M + 1) → Bool, (bitGreedyFrom r ω 0 : ℝ) =
          ∑ i : Fin (M + 1), (firstTrueEvent i).indicator
            (fun ω ↦ 1 + (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ)) ω := by
        intro ω
        by_cases hex : ∃ i : Fin (M + 1), ω i = true
        · classical
          have hex_nat : ∃ k : ℕ, ∃ hk : k < M + 1, ω ⟨k, hk⟩ = true :=
            let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
          let i₀ : Fin (M + 1) := ⟨Nat.find hex_nat, (Nat.find_spec hex_nat).1⟩
          have hi₀_mem : ω ∈ firstTrueEvent i₀ := ⟨fun j hj ↦ by
            by_contra ht; exact Nat.find_min hex_nat hj ⟨j.2, Bool.eq_true_of_not_eq_false ht⟩,
            (Nat.find_spec hex_nat).2⟩
          rw [Finset.sum_eq_single i₀]
          · rw [Set.indicator_of_mem hi₀_mem]
            exact_mod_cast bitGreedyFrom_of_mem_firstTrueEvent hr hi₀_mem
          · intro j _ hji
            exact Set.indicator_of_notMem (Set.disjoint_left.mp
              (pairwiseDisjoint_firstTrueEvent (Set.mem_univ i₀) (Set.mem_univ j) hji.symm)
              hi₀_mem) _
          · intro hi₀; exact absurd (mem_univ i₀) hi₀
        · push Not at hex
          have hfalse : ∀ j : Fin (M + 1), ω j = false := fun j ↦ Bool.eq_false_iff.mpr (hex j)
          rw [bitGreedyFrom_eq_zero_of_all_false hfalse 0, Nat.cast_zero, Finset.sum_eq_zero]
          intro i _
          rw [Set.indicator_of_notMem
            (fun (hi : ω ∈ firstTrueEvent i) ↦ Bool.false_ne_true ((hfalse i).symm.trans hi.2))]
      simp_rw [hdecomp]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
      have hterm : ∀ i : Fin (M + 1),
          (∫ ω, (firstTrueEvent i).indicator
            (fun ω ↦ 1 + (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ)) ω
              ∂bernoulliHomMeasure (Fin (M + 1)) p) =
            (bernoulliHomMeasure (Fin (M + 1)) p).real (firstTrueEvent i) *
              (1 + E ((M + 1) - (i.1 + (r - 1)))) := by
        intro i
        have hind_eq : ∀ ω : Fin (M + 1) → Bool,
            (firstTrueEvent i).indicator
              (fun ω ↦ 1 + (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ)) ω =
            (firstTrueEvent i).indicator (1 : (Fin (M + 1) → Bool) → ℝ) ω +
              ((firstTrueEvent i).indicator (1 : (Fin (M + 1) → Bool) → ℝ) *
                (fun ω ↦ (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ))) ω := fun ω ↦ by
          by_cases hω : ω ∈ firstTrueEvent i <;> simp [hω]
        simp_rw [hind_eq]
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_indicator_one (measurableSet_pi_bool _)]
        let S : Set (Fin (M + 1)) := {j | j ≤ i}
        let T : Set (Fin (M + 1)) := {j | i.1 + (r - 1) ≤ j.1}
        have hST : Disjoint S T := Set.disjoint_left.mpr fun j hjS hjT ↦ by
          dsimp [S, T] at hjS hjT; have : j.1 ≤ i.1 := hjS; omega
        let f₁ : (S → Bool) → ℝ := fun u ↦
          if (∀ j : S, j.1 < i → u j = false) ∧ u ⟨i, Set.mem_ofPred.mpr le_rfl⟩ = true
          then 1 else 0
        let f₂ : (T → Bool) → ℝ := fun v ↦
          (bitGreedyFrom r (fun t : Fin ((M + 1) - (i.1 + (r - 1))) ↦
            v ⟨shift i t, by dsimp [T, shift]; omega⟩) 0 : ℝ)
        have hf1_eq : (firstTrueEvent i).indicator (1 : (Fin (M + 1) → Bool) → ℝ) =
            f₁ ∘ S.domRestrict := by
          ext ω; dsimp only [Function.comp_apply, f₁]
          by_cases hω : ω ∈ firstTrueEvent i
          · rw [Set.indicator_of_mem hω, ite_eq_left ⟨fun j hj ↦ hω.1 j.1 hj, hω.2⟩]; rfl
          · rw [Set.indicator_of_notMem hω,
              ite_eq_right fun hc ↦ hω ⟨fun j hj ↦ hc.1 ⟨j, le_of_lt hj⟩ hj, hc.2⟩]
        have hindep : IndepFun ((firstTrueEvent i).indicator (1 : (Fin (M + 1) → Bool) → ℝ))
            (fun ω ↦ (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ))
            (bernoulliHomMeasure (Fin (M + 1)) p) := by
          rw [hf1_eq, show (fun ω ↦ (bitGreedyFrom r (ω ∘ shift i) 0 : ℝ)) =
              f₂ ∘ T.domRestrict from rfl, bernoulliHomMeasure_def]
          exact (indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) hST).comp
            (measurable_pi_bool f₁) (measurable_pi_bool f₂)
        rw [hindep.integral_mul_eq_mul_integral Integrable.of_finite.aestronglyMeasurable
            Integrable.of_finite.aestronglyMeasurable,
          integral_indicator_one (measurableSet_pi_bool _)]
        have hshift_inj : Function.Injective (shift i) := fun a b hab ↦
          Fin.ext (by have hv := congrArg Fin.val hab; dsimp [shift] at hv; omega)
        have hmp := measurePreserving_comp_injective (shift i) hshift_inj p
        dsimp [E]
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (measurable_pi_bool _).aestronglyMeasurable]; ring
      simp_rw [hterm, mul_add, mul_one, Finset.sum_add_distrib]
      have hsum_prob :
          ∑ i : Fin (M + 1), (bernoulliHomMeasure (Fin (M + 1)) p).real (firstTrueEvent i) ≤ 1 := by
        rw [← measureReal_biUnion_finset
          (fun i _ j _ hij ↦ pairwiseDisjoint_firstTrueEvent (Set.mem_univ i) (Set.mem_univ j) hij)
          (fun _ _ ↦ measurableSet_pi_bool _)]
        exact measureReal_le_one
      have hle_i : ∀ i : Fin (M + 1),
          (bernoulliHomMeasure (Fin (M + 1)) p).real (firstTrueEvent i) *
            E ((M + 1) - (i.1 + (r - 1))) ≤
            (p : ℝ) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) *
              ((1 - (p : ℝ)) ^ i.1 * (((M + 1 : ℕ) : ℝ) - (i.1 : ℝ) + (p : ℝ)⁻¹)) := by
        intro i
        rw [real_firstTrueEvent_eq p i]
        have hprob_nn : 0 ≤ (1 - (p : ℝ)) ^ i.1 * (p : ℝ) :=
          mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) hp.le
        have hbound : E ((M + 1) - (i.1 + (r - 1))) ≤
            (((M + 1 : ℕ) : ℝ) - (i.1 : ℝ) + (p : ℝ)⁻¹) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
          dsimp [E]
          by_cases hsub : i.1 + (r - 1) ≤ M + 1
          · have ih' := ih ((M + 1) - (i.1 + (r - 1))) (by omega)
            have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hcast : (((M + 1) - (i.1 + (r - 1)) : ℕ) : ℝ) + (r : ℝ) - 1 =
                ((M + 1 : ℕ) : ℝ) - (i.1 : ℝ) := by
              rw [Nat.cast_sub hsub]; push_cast; rw [hr1]; ring
            rwa [hcast] at ih'
          · have hzero : (M + 1) - (i.1 + (r - 1)) = 0 := by omega
            have h0 : ∀ ω' : Fin 0 → Bool, bitGreedyFrom r ω' 0 = 0 := fun _ ↦
              bitGreedyFrom_of_not (by omega)
            rw [hzero]; simp_rw [h0, Nat.cast_zero, integral_zero]
            have hi_lt : (i.1 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
            exact div_nonneg (by linarith [inv_pos.mpr hp]) hden_pos.le
        exact (mul_le_mul_of_nonneg_left hbound hprob_nn).trans_eq (by ring)
      have hsum_ind :
          ∑ i : Fin (M + 1),
            (bernoulliHomMeasure (Fin (M + 1)) p).real (firstTrueEvent i) *
              E ((M + 1) - (i.1 + (r - 1))) ≤
          (((M + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
        let W (i : ℕ) : ℝ := (1 - (p : ℝ)) ^ i * (((M + 1 : ℕ) : ℝ) - (i : ℝ) + (p : ℝ)⁻¹)
        calc ∑ i : Fin (M + 1), (bernoulliHomMeasure (Fin (M + 1)) p).real (firstTrueEvent i) *
              E ((M + 1) - (i.1 + (r - 1)))
            ≤ ∑ i : Fin (M + 1), (p : ℝ) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) * W i.1 :=
              Finset.sum_le_sum fun i _ ↦ hle_i i
          _ = (p : ℝ) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) * ∑ i ∈ Finset.range (M + 1), W i := by
              rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range W (M + 1)]
          _ ≤ (p : ℝ) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) * ∑ i ∈ Finset.range (M + 2), W i := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp.le hden_pos.le)
              rw [Finset.sum_range_succ (n := M + 1)]
              have hlast : 0 ≤ W (M + 1) := by
                dsimp [W]; rw [sub_self, zero_add]
                exact mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) (inv_pos.mpr hp).le
              linarith
          _ = (((M + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
              rw [div_mul_eq_mul_div, mul_sum_range_one_sub_pow_mul_add_inv hp.ne' (M + 1)]
      have hfinal : 1 + (((M + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) =
          (((M + 1 : ℕ) : ℝ) + (r : ℝ) - 1 + (p : ℝ)⁻¹) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
        field_simp [hden_pos.ne']; ring
      linarith

/-- **Lemma 6.1 (contiguous-edge model)**: for `2 ≤ r` and `0 < (p : ℝ)`, the expected
maximum length of a minimal-span chain on `Fin n` under the contiguous-edge `Ber(p)` model is at
most `(n + p⁻¹) / (r - 2 + p⁻¹)`. -/
theorem integral_maxMinSpanChainLength_fromContigEdgeConfig_le {r n : ℕ} (hr : 2 ≤ r)
    {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ ω, (maxMinSpanChainLength (fromContigEdgeConfig r n ω) : ℝ)
        ∂bernoulliHomMeasure (Fin (n + 1 - r)) p ≤
      ((n : ℝ) + (p : ℝ)⁻¹) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
  simp_rw [maxMinSpanChainLength_fromContigEdgeConfig_eq_bitGreedyFrom hr]
  by_cases hrn : r ≤ n
  · have hle := integral_bitGreedyFrom_zero_le hr hp (n + 1 - r)
    have hcast : ((n + 1 - r : ℕ) : ℝ) + (r : ℝ) - 1 = (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rwa [hcast] at hle
  · have h0 : n + 1 - r = 0 := by omega
    have hzero : ∀ ω : Fin (n + 1 - r) → Bool, bitGreedyFrom r ω 0 = 0 := fun _ ↦
      bitGreedyFrom_of_not (by omega)
    simp_rw [hzero, Nat.cast_zero, integral_zero]
    have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hr)
    have hinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp
    exact div_nonneg (by positivity) (by linarith)

/-- **Lemma 6.1 (full random hypergraph model)**: for `2 ≤ r` and `0 < (p : ℝ)`, the expected
maximum length of a minimal-span chain in `H^{(r)}(n, p)` is at most
`(n + p⁻¹) / (r - 2 + p⁻¹)`. -/
theorem integral_maxMinSpanChainLength_le {r n : ℕ} (hr : 2 ≤ r) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ ω, (maxMinSpanChainLength (fromEdgeConfig ω) : ℝ) ∂hypergraphMeasure r (Fin n) p ≤
      ((n : ℝ) + (p : ℝ)⁻¹) / ((r : ℝ) - 2 + (p : ℝ)⁻¹) := by
  simp_rw [maxMinSpanChainLength_fromEdgeConfig_eq hr]
  have hmp := measurePreserving_contigProj (n := n) (by omega : 1 ≤ r) p
  have hcomp :
      ∫ ω, (maxMinSpanChainLength (fromContigEdgeConfig r n (contigProj r n ω)) : ℝ)
        ∂hypergraphMeasure r (Fin n) p =
      ∫ ωc, (maxMinSpanChainLength (fromContigEdgeConfig r n ωc) : ℝ)
        ∂bernoulliHomMeasure (Fin (n + 1 - r)) p := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_pi_bool _).aestronglyMeasurable]
  rw [hcomp]
  exact integral_maxMinSpanChainLength_fromContigEdgeConfig_le hr hp

end Lemma61

/-! ### Concentration of `maxMinSpanChainLength` and Theorem 1.1 upper bound -/

section ConcentrationAndTheorem11

private lemma IsMinSpanChain.pairwise {r n : ℕ} {H : TauCeti.UniformHypergraph r (Fin n)}
    (hr : 2 ≤ r) :
    ∀ {fs : List (Finset (Fin n))}, IsMinSpanChain H fs →
      fs.Pairwise (fun f₁ f₂ ↦
        ∃ (h₁ : f₁.Nonempty) (h₂ : f₂.Nonempty), (f₁.max' h₁ : ℕ) ≤ (f₂.min' h₂ : ℕ))
  | [], _ => List.Pairwise.nil
  | f₁ :: _, hfs => List.pairwise_cons.mpr ⟨fun f hf ↦ by
      have h₁ := (hfs.1 f₁ List.mem_cons_self).2.1
      have hf' := (hfs.1 f (List.mem_cons_of_mem f₁ hf)).2.1
      exact ⟨h₁, hf', hfs.forall_max'_le_min' hr h₁ f hf hf'⟩,
      IsMinSpanChain.pairwise hr (isMinSpanChain_tail hfs)⟩

private lemma le_length_erase_add_one {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, l.length ≤ (l.erase a).length + 1
  | [] => by simp
  | x :: xs => by
    rw [List.erase_cons]
    split_ifs <;> simp only [List.length_cons] <;> have ih := le_length_erase_add_one a xs <;> omega

private lemma notMem_erase_of_nodup {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => by simp
  | _ :: xs, h => by
    rw [List.nodup_cons] at h; rw [List.erase_cons]
    split_ifs with hxa
    · simp only [beq_iff_eq] at hxa; subst hxa; exact h.1
    · simp only [beq_iff_eq] at hxa
      intro hmem; rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hxa rfl
      · exact notMem_erase_of_nodup h.2 hmem'

/-- Changing one contiguous-edge indicator changes `maxMinSpanChainLength` by at most `1`. -/
theorem hasBoundedDifferences_maxMinSpanChainLength_fromContigEdgeConfig {r n : ℕ} (hr : 2 ≤ r) :
    HasBoundedDifferences
      (fun ω : Fin (n + 1 - r) → Bool ↦
        (maxMinSpanChainLength (fromContigEdgeConfig r n ω) : ℝ))
      (fun _ ↦ 1) := by
  have hstep : ∀ (j : Fin (n + 1 - r)) (ω ω' : Fin (n + 1 - r) → Bool),
      (∀ k, k ≠ j → ω k = ω' k) →
      maxMinSpanChainLength (fromContigEdgeConfig r n ω) ≤
        maxMinSpanChainLength (fromContigEdgeConfig r n ω') + 1 := by
    intro j ω ω' hxx'
    rcases exists_isMinSpanChain_length_eq_max (fromContigEdgeConfig r n ω) with ⟨fs, hfs, hlen⟩
    let e₀ := contigEdge r n j.1 (by have := j.2; omega)
    let fs' := fs.erase e₀
    have hnodup : fs.Nodup := hfs.nodup hr
    have hlen_le : fs.length ≤ fs'.length + 1 := le_length_erase_add_one e₀ fs
    have hchain' : IsMinSpanChain (fromContigEdgeConfig r n ω') fs' := by
      refine ⟨fun f hf ↦ ?_,
        ((IsMinSpanChain.pairwise hr hfs).sublist List.erase_sublist).isChain⟩
      have hf_ne : f ≠ e₀ := fun h ↦ notMem_erase_of_nodup hnodup (h ▸ hf)
      obtain ⟨hf_mem, hf_ne_empty, hf_span⟩ := hfs.1 f (List.mem_of_mem_erase hf)
      rcases (mem_edges_fromContigEdgeConfig_iff r n ω f).mp hf_mem with ⟨k, hk, hωk, rfl⟩
      have hkj : k ≠ j := fun h ↦ hf_ne (by subst h; rfl)
      have hmem' := (contigEdge_mem_edges_fromContigEdgeConfig_iff (by omega) ω' k hk).mpr
        (by rw [← hxx' k hkj]; exact hωk)
      exact ⟨hmem', hf_ne_empty, hf_span⟩
    have hmax' : fs'.length ≤ maxMinSpanChainLength (fromContigEdgeConfig r n ω') :=
      (le_maxMinSpanChainLength_iff hr).mpr ⟨fs', hchain', rfl⟩
    omega
  rw [hasBoundedDifferences_iff]
  intro j ω ω' hxx'
  have h1 : (maxMinSpanChainLength (fromContigEdgeConfig r n ω) : ℝ) ≤
      (maxMinSpanChainLength (fromContigEdgeConfig r n ω') : ℝ) + 1 :=
    by exact_mod_cast hstep j ω ω' hxx'
  have h2 : (maxMinSpanChainLength (fromContigEdgeConfig r n ω') : ℝ) ≤
      (maxMinSpanChainLength (fromContigEdgeConfig r n ω) : ℝ) + 1 :=
    by exact_mod_cast hstep j ω' ω (fun k hk ↦ (hxx' k hk).symm)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Equation (4)**: when `2 ≤ r` and `p n` is eventually bounded below by a
positive constant `c > 0`, for every `ε > 0`, a.a.s.
`maxMinSpanChainLength H ≤ (1 + ε) * n / (r - 2 + (p n)⁻¹)`. -/
theorem maxMinSpanChainLength_aas_le {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (p n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p (fun n H ↦
      (maxMinSpanChainLength H : ℝ) ≤ (1 + ε) * (n : ℝ) / ((r : ℝ) - 2 + (p n : ℝ)⁻¹)) := by
  rcases hc with ⟨c, hc_pos, hcp⟩
  let Dmax : ℝ := (r : ℝ) - 2 + c⁻¹
  have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hr)
  have hDmax_pos : 0 < Dmax := by positivity
  let α : ℝ := ε ^ 2 / (2 * Dmax ^ 2)
  have hα_pos : 0 < α := by positivity
  have hbound_exp : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (by
      simp_rw [neg_mul, tendsto_neg_atBot_iff]
      exact Tendsto.const_mul_atTop hα_pos tendsto_natCast_atTop_atTop)
  refine holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_exp (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_)
  have hn_large : ∀ᶠ n : ℕ in atTop,
      r ≤ n ∧ c ≤ (p n : ℝ) ∧ 1 ≤ ε * (n : ℝ) / (2 * Dmax) :=
    (eventually_ge_atTop r).and (hcp.and <|
      ((Tendsto.const_mul_atTop (by positivity : 0 < ε / (2 * Dmax))
        tendsto_natCast_atTop_atTop).congr (fun n ↦ by ring)).eventually_ge_atTop 1)
  filter_upwards [hn_large] with n ⟨hrn, hpc, hneps⟩
  have hp_pos : 0 < (p n : ℝ) := lt_of_lt_of_le hc_pos hpc
  let D : ℝ := (r : ℝ) - 2 + (p n : ℝ)⁻¹
  have hD_pos : 0 < D := by positivity
  have hD_le : D ≤ Dmax := by
    have : (p n : ℝ)⁻¹ ≤ c⁻¹ := (inv_le_inv₀ hp_pos hc_pos).mpr hpc
    dsimp [D, Dmax]; linarith
  let t : ℝ := ε * (n : ℝ) / (2 * D)
  have ht_pos : 0 ≤ t := by positivity
  have ht_ge : ε * (n : ℝ) / (2 * Dmax) ≤ t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h1_le_t : 1 ≤ t := hneps.trans ht_ge
  let f : (Fin (n + 1 - r) → Bool) → ℝ := fun ωc ↦
    (maxMinSpanChainLength (fromContigEdgeConfig r n ωc) : ℝ)
  let μ : Fin (n + 1 - r) → Measure Bool := fun _ ↦ bernoulliMeasure true false (p n)
  have hpi : bernoulliHomMeasure (Fin (n + 1 - r)) (p n) = Measure.pi μ := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]
  have hE : ∫ ωc, f ωc ∂Measure.pi μ ≤ ((n : ℝ) + (p n : ℝ)⁻¹) / D := by
    rw [← hpi]; exact integral_maxMinSpanChainLength_fromContigEdgeConfig_le hr hp_pos
  have hEt : ∫ ωc, f ωc ∂Measure.pi μ + t ≤ (1 + ε) * (n : ℝ) / D := by
    have hsplit : ((n : ℝ) + (p n : ℝ)⁻¹) / D = (n : ℝ) / D + (p n : ℝ)⁻¹ / D := add_div _ _ _
    have hinvD : (p n : ℝ)⁻¹ / D ≤ 1 := (div_le_one hD_pos).mpr (by dsimp [D]; linarith)
    calc ∫ ωc, f ωc ∂Measure.pi μ + t ≤ (n : ℝ) / D + (p n : ℝ)⁻¹ / D + t := by linarith
      _ ≤ (n : ℝ) / D + t + t := by linarith
      _ = (1 + ε) * (n : ℝ) / D := by dsimp [t]; ring
  have hmp := measurePreserving_contigProj (n := n) (by omega : 1 ≤ r) (p n)
  have hpre : {ω : EdgeConfig r (Fin n) |
      ¬ ((maxMinSpanChainLength (fromEdgeConfig ω) : ℝ) ≤ (1 + ε) * (n : ℝ) / D)} ⊆
      contigProj r n ⁻¹'
        {ωc : Fin (n + 1 - r) → Bool | t ≤ f ωc - ∫ y, f y ∂Measure.pi μ} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hω ⊢
    rw [maxMinSpanChainLength_fromEdgeConfig_eq hr ω] at hω
    change (1 + ε) * (n : ℝ) / D < f (contigProj r n ω) at hω
    linarith
  have hprob_le : (hypergraphMeasure r (Fin n) (p n)).real
      {ω | ¬ ((maxMinSpanChainLength (fromEdgeConfig ω) : ℝ) ≤ (1 + ε) * (n : ℝ) / D)} ≤
      (Measure.pi μ).real {ωc | t ≤ f ωc - ∫ y, f y ∂Measure.pi μ} := calc
    (hypergraphMeasure r (Fin n) (p n)).real _ ≤ (hypergraphMeasure r (Fin n) (p n)).real
        (contigProj r n ⁻¹' {ωc | t ≤ f ωc - ∫ y, f y ∂Measure.pi μ}) := measureReal_mono hpre
    _ = (bernoulliHomMeasure (Fin (n + 1 - r)) (p n)).real
        {ωc | t ≤ f ωc - ∫ y, f y ∂Measure.pi μ} := by
        rw [measureReal_def, measureReal_def,
          hmp.measure_preimage (measurableSet_pi_bool _).nullMeasurableSet]
    _ = (Measure.pi μ).real {ωc | t ≤ f ωc - ∫ y, f y ∂Measure.pi μ} := by rw [hpi]
  have hmcd := (hasBoundedDifferences_maxMinSpanChainLength_fromContigEdgeConfig
    (r := r) (n := n) hr).measureReal_sub_integral_ge_le μ (measurable_pi_bool f) ht_pos
  rw [show ∑ _ : Fin (n + 1 - r), (1 : ℝ) ^ 2 = ((n + 1 - r : ℕ) : ℝ) by simp] at hmcd
  have hexp_le : Real.exp (-2 * t ^ 2 / ((n + 1 - r : ℕ) : ℝ)) ≤ Real.exp (-α * (n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv1 : (ε * (n : ℝ) / (2 * Dmax)) ^ 2 / (n : ℝ) ≤ t ^ 2 / ((n + 1 - r : ℕ) : ℝ) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) ht_ge 2)
        (by exact_mod_cast (by omega : 0 < n + 1 - r))
        (by exact_mod_cast (by omega : n + 1 - r ≤ n))
    have hid : -α * (n : ℝ) = -2 * ((ε * (n : ℝ) / (2 * Dmax)) ^ 2 / (n : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      dsimp [α]; field_simp [hn0, hDmax_pos.ne']
    rw [hid, show -2 * t ^ 2 / ((n + 1 - r : ℕ) : ℝ) =
      -2 * (t ^ 2 / ((n + 1 - r : ℕ) : ℝ)) by ring]
    linarith [hdiv1]
  exact hprob_le.trans (hmcd.trans hexp_le)

/-- **Theorem 1.1 (upper bound)**: when `2 ≤ r` and `p n` is eventually bounded below by a
positive constant `c > 0`, for every `ε > 0`, a.a.s.
`maxOrderedLoosePathLength H ≤ (1 + ε) * n * (1 / r + 1 / (r * (r - 2 + (p n)⁻¹)))`. -/
theorem maxOrderedLoosePathLength_aas_le_const {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (p n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HoldsAAS (r := r) p (fun n H ↦ (maxOrderedLoosePathLength H : ℝ) ≤
      (1 + ε) * (n : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 2 + (p n : ℝ)⁻¹)))) := by
  refine (maxMinSpanChainLength_aas_le hr hc hε).mono_eventually ?_
  filter_upwards [eventually_ge_atTop 1] with n hn H hY
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1 := maxOrderedLoosePathLength_le_add_maxMinSpanChainLength_div H hr hn
  have h2 : ((n : ℝ) - 1 + (maxMinSpanChainLength H : ℝ)) / (r : ℝ) ≤
      ((n : ℝ) + (1 + ε) * (n : ℝ) / ((r : ℝ) - 2 + (p n : ℝ)⁻¹)) / (r : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hrpos.le
  have h3 : (n : ℝ) / (r : ℝ) ≤ (1 + ε) * (n : ℝ) / (r : ℝ) := by
    rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h4 : ((n : ℝ) + (1 + ε) * (n : ℝ) / ((r : ℝ) - 2 + (p n : ℝ)⁻¹)) / (r : ℝ) =
      (n : ℝ) / (r : ℝ) + (1 + ε) * (n : ℝ) / ((r : ℝ) * ((r : ℝ) - 2 + (p n : ℝ)⁻¹)) := by
    rw [add_div, div_div, mul_comm ((r : ℝ) - 2 + (p n : ℝ)⁻¹) (r : ℝ)]
  have h5 : (1 + ε) * (n : ℝ) * (1 / (r : ℝ) + 1 / ((r : ℝ) * ((r : ℝ) - 2 + (p n : ℝ)⁻¹))) =
      (1 + ε) * (n : ℝ) / (r : ℝ) +
        (1 + ε) * (n : ℝ) / ((r : ℝ) * ((r : ℝ) - 2 + (p n : ℝ)⁻¹)) := by
    rw [mul_add, mul_one_div, mul_one_div]
  linarith [h1, h2, h3, h4, h5]

end ConcentrationAndTheorem11

/-! ### Section 6.2 first-moment upper bound -/

section FirstMomentUpperBound

private lemma choose_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k)
  have hexp : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k)
    rwa [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at h2
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast hk) k
  have hmul : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (Real.exp 1 * (n : ℝ)) ^ k := calc
    (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n.choose k : ℝ) * ((Real.exp 1) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
    _ = ((k.factorial : ℝ) * (n.choose k : ℝ)) * (Real.exp 1) ^ k := by ring
    _ ≤ (n : ℝ) ^ k * (Real.exp 1) ^ k := mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = (Real.exp 1 * (n : ℝ)) ^ k := by ring
  rw [div_pow]; exact (le_div_iff₀ hkpos).mpr hmul

/-- **Section 6.2 first-moment upper bound**: for `2 ≤ r` and
`(log n)^(r-1) / n^(r-1) =O[atTop] p n`, there exists `C₂ > 0` such that a.a.s.
`maxOrderedLoosePathLength H ≤ C₂ * n * (p n)^(1 / (r - 1))`. -/
theorem maxOrderedLoosePathLength_aas_le_firstMoment {r : ℕ} (hr : 2 ≤ r)
    {p : ℕ → unitInterval}
    (hp : (fun n : ℕ ↦ (Real.log n) ^ (r - 1) / (n : ℝ) ^ (r - 1)) =O[atTop]
      (fun n ↦ (p n : ℝ))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      HoldsAAS (r := r) p (fun n H ↦
        (maxOrderedLoosePathLength H : ℝ) ≤ C₂ * (n : ℝ) * (p n : ℝ) ^ (1 / ((r : ℝ) - 1))) := by
  rcases Asymptotics.isBigO_iff''.mp hp with ⟨c₀, hc₀, hbound_p⟩
  let q : ℝ := (r : ℝ) - 1
  have hq_pos : 0 < q := sub_pos.mpr (by exact_mod_cast (by omega : 1 < r))
  have hq_eq : ((r - 1 : ℕ) : ℝ) = q := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  let K : ℝ := max ((4 : ℝ) ^ (1 / q) * Real.exp 1 / q) (c₀ ^ (-1 / q))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ℓ : ℕ → ℕ := fun n ↦ ⌈K * (n : ℝ) * (p n : ℝ) ^ (1 / q)⌉₊
  refine ⟨K, hK_pos, holdsAAS_of_compl_tendsto_zero ?_⟩
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog27_gt3 : 3 < Real.log 27 := by
    have hexp3 : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = ↑(3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ he_lt3 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
    rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) hexp3
  have hn_ev : ∀ᶠ n : ℕ in atTop,
      27 ≤ n ∧ c₀ * ((Real.log n) ^ (r - 1) / (n : ℝ) ^ (r - 1)) ≤ (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop 27, hbound_p] with n hn hbn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hnum_nn : 0 ≤ (Real.log n) ^ (r - 1) / (n : ℝ) ^ (r - 1) := by positivity
    exact ⟨hn, by simpa only [Real.norm_eq_abs, abs_of_nonneg hnum_nn,
      abs_of_nonneg (p n).2.1] using hbn⟩
  have hlog_le_ell : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (ℓ n : ℝ) := by
    filter_upwards [hn_ev] with n ⟨hn27, hpn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      lt_trans (by norm_num) (hlog27_gt3.trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hn27)))
    have hp_ge : c₀ * (Real.log (n : ℝ) / (n : ℝ)) ^ q ≤ (p n : ℝ) := by
      rwa [← hq_eq, Real.rpow_natCast, div_pow]
    have hprpow : c₀ ^ (1 / q) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ) ^ (1 / q) := by
      have hrp := Real.rpow_le_rpow (by positivity) hp_ge (by positivity : 0 ≤ 1 / q)
      rwa [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrp
    have hprod_ge : Real.log (n : ℝ) ≤ K * (n : ℝ) * (p n : ℝ) ^ (1 / q) := calc
      Real.log (n : ℝ)
          = (c₀ ^ (-1 / q) * c₀ ^ (1 / q)) * ((n : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by
            rw [← Real.rpow_add hc₀, show (-1 / q + 1 / q : ℝ) = 0 by ring, Real.rpow_zero,
              one_mul, mul_div_cancel₀ _ hn_pos.ne']
        _ = c₀ ^ (-1 / q) * (n : ℝ) * (c₀ ^ (1 / q) * (Real.log (n : ℝ) / (n : ℝ))) := by ring
        _ ≤ K * (n : ℝ) * (p n : ℝ) ^ (1 / q) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hn_pos.le) hprpow
              (by positivity) (by positivity)
    exact hprod_ge.trans (Nat.le_ceil _)
  have hell_tendsto : Tendsto ℓ atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' atTop hlog_le_ell
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.exp 1 / 4) (by positivity)
      (by linarith [Real.exp_one_lt_d9])).comp hell_tendsto)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_ev, hlog_le_ell] with n ⟨hn27, hpn⟩ hln
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt3 : 3 < Real.log (n : ℝ) :=
    hlog27_gt3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn27))
  have hell_gt3 : (3 : ℝ) < (ℓ n : ℝ) := hlog_gt3.trans_le hln
  have hell_ge1 : 1 ≤ ℓ n := Nat.one_le_cast.mp (by linarith : (1 : ℝ) ≤ (ℓ n : ℝ))
  have hsub_ev : {ω : EdgeConfig r (Fin n) |
      ¬ ((maxOrderedLoosePathLength (fromEdgeConfig ω) : ℝ) ≤
        K * (n : ℝ) * (p n : ℝ) ^ (1 / q))} ⊆
      {ω : EdgeConfig r (Fin n) | ℓ n ≤ maxOrderedLoosePathLength (fromEdgeConfig ω)} := by
    intro ω hω; rw [Set.mem_ofPred_eq, not_le] at hω; exact Nat.ceil_le.mpr hω.le
  have hmarkov := (measureReal_mono hsub_ev).trans
    (hypergraphMeasure_real_le_maxOrderedLoosePathLength (V := Fin n) (p n) hr hell_ge1)
  rw [Fintype.card_fin] at hmarkov
  refine hmarkov.trans ?_
  by_cases hk : ℓ n * (r - 1) + 1 ≤ n
  · set k := ℓ n * (r - 1) + 1
    let A : ℝ := Real.exp 1 * (n : ℝ) / ((ℓ n : ℝ) * q)
    have hq_ge1 : (1 : ℝ) ≤ q := by rw [← hq_eq]; exact_mod_cast (by omega : 1 ≤ r - 1)
    have hlq_ge : Real.exp 1 ≤ (ℓ n : ℝ) * q := by nlinarith
    have hlq_pos : 0 < (ℓ n : ℝ) * q := by positivity
    have hk_real : ((ℓ n : ℝ) * q) ≤ (k : ℝ) := by dsimp [k]; push_cast [hq_eq]; linarith
    have hchA : (n.choose k : ℝ) ≤ A ^ k :=
      (choose_le_exp_mul_div_pow n (Nat.succ_pos _)).trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hlq_pos hk_real) k)
    have hpow_split : A ^ k * (p n : ℝ) ^ (ℓ n) = A * (A ^ (r - 1) * (p n : ℝ)) ^ (ℓ n) := by
      dsimp [k]; rw [pow_succ', mul_comm (ℓ n) (r - 1), pow_mul, mul_assoc, ← mul_pow]
    have hA_le_n : A ≤ (n : ℝ) := by
      dsimp [A]; rw [mul_comm (Real.exp 1) (n : ℝ), mul_div_assoc]
      exact mul_le_of_le_one_right hn_pos.le ((div_le_one hlq_pos).mpr hlq_ge)
    have hn_le_exp : (n : ℝ) ≤ (Real.exp 1) ^ (ℓ n) := by
      rw [← Real.exp_log hn_pos, ← show Real.exp (ℓ n : ℝ) = (Real.exp 1) ^ (ℓ n) by
        rw [← Real.exp_nat_mul, mul_one]]
      exact Real.exp_le_exp.mpr hln
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hp_pos : 0 < (p n : ℝ) := lt_of_lt_of_le (by positivity) hpn
    have hpr_pos : 0 < (p n : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hp_pos _
    have hA_le_K : A ≤ Real.exp 1 / (K * q) / (p n : ℝ) ^ (1 / q) := by
      have hmul_le := mul_le_mul_of_nonneg_right (Nat.le_ceil (K * (n : ℝ) * (p n : ℝ) ^ (1 / q)))
        hq_pos.le
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_le).trans_eq ?_
      field_simp [hn_pos.ne', hK_pos.ne', hq_pos.ne', hpr_pos.ne']
    have hAr1 : A ^ (r - 1) * (p n : ℝ) ≤ 1 / 4 := by
      have hKpow : 4 * (Real.exp 1) ^ (r - 1) ≤ (K * q) ^ (r - 1) := by
        have hKq : (4 : ℝ) ^ (1 / q) * Real.exp 1 ≤ K * q :=
          (div_le_iff₀ hq_pos).mp (le_max_left _ _)
        have hpow := pow_le_pow_left₀ (by positivity) hKq (r - 1)
        rwa [mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (1 / q)), hq_eq,
          ← Real.rpow_mul (by norm_num), one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
      have hratio : (Real.exp 1 / (K * q)) ^ (r - 1) ≤ 1 / 4 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hpr_eq : ((p n : ℝ) ^ (1 / q)) ^ (r - 1) = (p n : ℝ) := by
        rw [← Real.rpow_natCast, hq_eq, ← Real.rpow_mul (p n).2.1,
          one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      have hpowA := (pow_le_pow_left₀ (by positivity) hA_le_K (r - 1)).trans_eq
        (by rw [div_pow, hpr_eq])
      calc A ^ (r - 1) * (p n : ℝ)
          ≤ ((Real.exp 1 / (K * q)) ^ (r - 1) / (p n : ℝ)) * (p n : ℝ) :=
            mul_le_mul_of_nonneg_right hpowA (p n).2.1
        _ = (Real.exp 1 / (K * q)) ^ (r - 1) := div_mul_cancel₀ _ hp_pos.ne'
        _ ≤ 1 / 4 := hratio
    calc (n.choose k : ℝ) * (p n : ℝ) ^ (ℓ n)
        ≤ A ^ k * (p n : ℝ) ^ (ℓ n) := mul_le_mul_of_nonneg_right hchA (by positivity)
      _ = A * (A ^ (r - 1) * (p n : ℝ)) ^ (ℓ n) := hpow_split
      _ ≤ (Real.exp 1) ^ (ℓ n) * (1 / 4 : ℝ) ^ (ℓ n) :=
          mul_le_mul (hA_le_n.trans hn_le_exp) (pow_le_pow_left₀ (by positivity) hAr1 (ℓ n))
            (by positivity) (by positivity)
      _ = (Real.exp 1 / 4) ^ (ℓ n) := by rw [← mul_pow, mul_one_div]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, zero_mul]
    dsimp only [Function.comp_apply]; positivity

end FirstMomentUpperBound

end Papers.arxiv_2504_12196
