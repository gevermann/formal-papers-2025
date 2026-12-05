module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.Counting
public import Papers.arxiv_2505_11947.Level
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Examples, Counterexamples, and Verified Figures

Concrete verified examples and counterexamples from `arXiv:2505.11947v1` ("Which Phylogenetic
Networks are Level-k Networks with Additional Arcs? Structure and Algorithms"):

- Figure 1 (`fig1Network`): unique maximal zig-zag trail decomposition `Z₁, ..., Z₇`,
  classification into `M`-fences, crown, `W`-fence, and `N`-fences, `baseTier fig1Network = 1`,
  and verification of the `M_4` `𝒞`-admissible sequence note at Section 5 (`⟨1011⟩`/`⟨1101⟩` vs
  `⟨1010⟩`).
- Figure 2 (`fig2Network`, `fig2Support`): separation of base tier `r*(N) = 2` and base level
  `level*(N) = 1`, plus parallel smoothed arcs `6 → 8 → 7 → 15` and `6 → 9 → 10 → 15` in
  `smoothQuiver fig2Support`.
- Figure 3 (`fig3Network`): strict inclusions `𝒞_N ⊊ ℬ_N ⊊ 𝒜_N` with explicit witnesses
  `fig3SupportA ∈ 𝒜 \ ℬ`, `fig3SupportB ∈ ℬ \ 𝒞`, and `fig3SupportC ∈ 𝒞`.
- Figure 4 (`fig4Network`, `fig4SupportOpt`, `fig4SupportMin`): failure of minimum-reticulation
  level minimization, where every `G ∈ 𝒞_N` has `r(G) = 2` and `level(G) = 2` while
  `fig4SupportOpt ∈ ℬ_N \ 𝒞_N` achieves `r = 3` and `level = 1`, so `baseLevel fig4Network = 1`.
- Formalization note counterexamples: the `(2, 2)` almost-binary counterexample to `r(N) = tier(N)`
  and the caterpillar tree counterexamples `caterpillarTree k` to unconditional `Θ(φ^|E|)` and
  `Θ(ψ^|E|)` asymptotics in Theorems 9 and 11.

## Source correspondence

- `takatora-counting.tex`:
  - Figure 1 (, lines 319–324) & Section 5 (line 819)
  - Section 3, Figure 2 (, lines 422, 431–439)
  - Section 3, Figure 3 (, lines 456–466)
  - Section 6.2, Figure 4 (, lines 878–903)
  - Section 3 (line 419), Section 7 (line 938), Section 4.1–4.2 (Theorems 9 & 11, lines 540, 619)
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 1. Topological-Index Acyclicity and List-Based Degree Helpers -/

section Helpers

/-- Construct a finite digraph on `Fin n` from an explicit list of directed arcs. -/
def ofArcList {n : ℕ} (arcs : List (Fin n × Fin n)) : Digraph (Fin n) where
  Adj u v := (u, v) ∈ arcs

/-- Unapplied definitional equality for `ofArcList`. -/
lemma ofArcList_def {n : ℕ} (arcs : List (Fin n × Fin n)) :
    ofArcList arcs = ⟨fun u v ↦ (u, v) ∈ arcs⟩ := by rfl

/-- Adjacency characterization for `ofArcList`. -/
@[simp, grind =] theorem ofArcList_adj {n : ℕ} (arcs : List (Fin n × Fin n)) (u v : Fin n) :
    (ofArcList arcs).Adj u v ↔ (u, v) ∈ arcs := .rfl

/-- Any digraph on `Fin n` whose arcs strictly increase a rank function `rank : Fin n → ℕ` is
acyclic. -/
theorem isAcyclic_of_rank_lt {n : ℕ} {G : Digraph (Fin n)} (rank : Fin n → ℕ)
    (hlt : ∀ u v : Fin n, G.Adj u v → rank u < rank v) : G.IsAcyclic := fun v hv ↦ by
  have htrans : ∀ {a b : Fin n}, TransGen G.Adj a b → rank a < rank b := fun h ↦ by
    induction h with
    | single hab => exact hlt _ _ hab
    | tail _ hbc ih => exact lt_trans ih (hlt _ _ hbc)
  exact lt_irrefl (rank v) (htrans hv)

/-- Any digraph on `Fin n` whose arcs strictly increase the underlying natural-number index is
acyclic. -/
theorem isAcyclic_of_lt {n : ℕ} {G : Digraph (Fin n)}
    (hlt : ∀ u v : Fin n, G.Adj u v → u.1 < v.1) : G.IsAcyclic :=
  isAcyclic_of_rank_lt Fin.val hlt

private def listInDeg {n : ℕ} (arcs : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (arcs.filter (fun e ↦ e.2 == v)).length

private def listOutDeg {n : ℕ} (arcs : List (Fin n × Fin n)) (u : Fin n) : ℕ :=
  (arcs.filter (fun e ↦ e.1 == u)).length

private lemma inDegree_ofArcList {n : ℕ} {arcs : List (Fin n × Fin n)} (hn : arcs.Nodup)
    (v : Fin n) : (ofArcList arcs).inDegree v = listInDeg arcs v := by
  let L := (arcs.filter (fun e ↦ e.2 == v)).map Prod.fst
  have hnd : L.Nodup := (hn.filter _).map_on fun e₁ h₁ e₂ h₂ h ↦ by
    rw [List.mem_filter, beq_iff_eq] at h₁ h₂; exact Prod.ext h (h₁.2.trans h₂.2.symm)
  have hset : (L.toFinset : Set (Fin n)) = (ofArcList arcs).inNeighborSet v := by
    ext u; simp only [L, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
      beq_iff_eq, mem_inNeighborSet_iff, ofArcList_adj]
    exact ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact h, fun h ↦ ⟨(u, v), ⟨h, rfl⟩, rfl⟩⟩
  rw [inDegree_def, ← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  simp [L, listInDeg]

private lemma outDegree_ofArcList {n : ℕ} {arcs : List (Fin n × Fin n)} (hn : arcs.Nodup)
    (u : Fin n) : (ofArcList arcs).outDegree u = listOutDeg arcs u := by
  let L := (arcs.filter (fun e ↦ e.1 == u)).map Prod.snd
  have hnd : L.Nodup := (hn.filter _).map_on fun e₁ h₁ e₂ h₂ h ↦ by
    rw [List.mem_filter, beq_iff_eq] at h₁ h₂; exact Prod.ext (h₁.2.trans h₂.2.symm) h
  have hset : (L.toFinset : Set (Fin n)) = (ofArcList arcs).outNeighborSet u := by
    ext v; simp only [L, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter,
      beq_iff_eq, mem_outNeighborSet_iff, ofArcList_adj]
    exact ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact h, fun h ↦ ⟨(u, v), ⟨h, rfl⟩, rfl⟩⟩
  rw [outDegree_def, ← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  simp [L, listOutDeg]

private lemma arcCount_eq {n : ℕ} {G : Digraph (Fin n)} {arcs : List (Fin n × Fin n)}
    (hG : G = ofArcList arcs) (hn : arcs.Nodup) : G.arcCount = arcs.length := by
  subst hG
  have hset : (arcs.toFinset : Set (Fin n × Fin n)) = (ofArcList arcs).arcSet := by
    ext ⟨u, v⟩; simp [mem_arcSet_iff]
  rw [arcCount_def, ← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]

private lemma reticulationCount_eq {n : ℕ} {G : Digraph (Fin n)} {arcs : List (Fin n × Fin n)}
    (hG : G = ofArcList arcs) (hn : arcs.Nodup) : reticulationCount G =
      ((List.finRange n).filter
        (fun v ↦ listInDeg arcs v == 2 && listOutDeg arcs v == 1)).length := by
  subst hG
  let L := (List.finRange n).filter (fun v ↦ listInDeg arcs v == 2 && listOutDeg arcs v == 1)
  have hfin : L.toFinset = reticulationFinset (ofArcList arcs) := by
    ext v; simp only [L, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, beq_iff_eq, mem_reticulationFinset_iff, isReticulation_iff,
      inDegree_ofArcList hn, outDegree_ofArcList hn]
  rw [reticulationCount_def, ← hfin,
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

private def isNetCheckWith (allowTwoTwo : Bool) (n : ℕ) (rank : Fin n → ℕ)
    (arcs : List (Fin n × Fin n)) : Bool :=
  decide arcs.Nodup && arcs.all (fun e ↦ decide (rank e.1 < rank e.2)) &&
  (List.finRange n).any (fun v ↦ listOutDeg arcs v == 0) &&
  (List.finRange n).all fun v ↦
    if v.1 == 0 then listInDeg arcs v == 0 && (listOutDeg arcs v == 1 || listOutDeg arcs v == 2)
    else if listOutDeg arcs v == 0 then listInDeg arcs v == 1
    else if allowTwoTwo then (listInDeg arcs v == 1 || listInDeg arcs v == 2) &&
      (listOutDeg arcs v == 1 || listOutDeg arcs v == 2)
    else (listInDeg arcs v == 1 && listOutDeg arcs v == 2) ||
      (listInDeg arcs v == 2 && listOutDeg arcs v == 1)

private def isNetCheck (allowTwoTwo : Bool) (n : ℕ) (arcs : List (Fin n × Fin n)) : Bool :=
  isNetCheckWith allowTwoTwo n Fin.val arcs

private lemma netCore_of_check_with {allowTwoTwo : Bool} {n : ℕ} {rank : Fin n → ℕ}
    {arcs : List (Fin n × Fin n)} (hc : isNetCheckWith allowTwoTwo n rank arcs = true) :
    arcs.Nodup ∧ (leafSet (ofArcList arcs)).Nonempty ∧ (ofArcList arcs).IsAcyclic ∧
      (∃ ρ : Fin n, ρ.1 = 0 ∧ ((ofArcList arcs).inDegree ρ = 0 ∧
          ((ofArcList arcs).outDegree ρ = 1 ∨ (ofArcList arcs).outDegree ρ = 2)) ∧
        ∀ v : Fin n, (ofArcList arcs).inDegree v = 0 ∧
          ((ofArcList arcs).outDegree v = 1 ∨ (ofArcList arcs).outDegree v = 2) → v = ρ) ∧
      (∀ x ∈ leafSet (ofArcList arcs), (ofArcList arcs).inDegree x = 1) ∧
      (∀ v : Fin n, v ∉ leafSet (ofArcList arcs) → ¬ ((ofArcList arcs).inDegree v = 0 ∧
          ((ofArcList arcs).outDegree v = 1 ∨ (ofArcList arcs).outDegree v = 2)) →
        if allowTwoTwo then (ofArcList arcs).inDegree v ∈ ({1, 2} : Set ℕ) ∧
          (ofArcList arcs).outDegree v ∈ ({1, 2} : Set ℕ)
        else ((ofArcList arcs).inDegree v = 1 ∧ (ofArcList arcs).outDegree v = 2) ∨
          ((ofArcList arcs).inDegree v = 2 ∧ (ofArcList arcs).outDegree v = 1)) := by
  simp only [isNetCheckWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hnodup, hlt⟩, ⟨x₀, _, hx₀⟩⟩, hdeg⟩ := hc
  let r₀ : Fin n := ⟨0, x₀.pos⟩
  have h0 := hdeg r₀ (List.mem_finRange r₀); have hr0v : r₀.1 = 0 := rfl
  simp only [hr0v, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h0
  have hr₀ : (ofArcList arcs).inDegree r₀ = 0 ∧
      ((ofArcList arcs).outDegree r₀ = 1 ∨ (ofArcList arcs).outDegree r₀ = 2) := by
    rw [inDegree_ofArcList hnodup, outDegree_ofArcList hnodup]; exact h0
  refine ⟨hnodup, ⟨x₀, mem_leafSet_iff.mpr ((outDegree_ofArcList hnodup x₀).trans hx₀)⟩,
    isAcyclic_of_rank_lt rank fun u v huv ↦ hlt (u, v) huv,
    ⟨r₀, rfl, hr₀, fun v hv ↦ by_contra fun hne ↦ ?_⟩, fun x hx ↦ ?_, fun v hvX hnot ↦ ?_⟩
  · have hv0 : v.1 ≠ 0 := fun h0' ↦ hne (Fin.ext h0')
    have hdv := hdeg v (List.mem_finRange v); simp only [hv0, ↓reduceIte] at hdv
    rw [inDegree_ofArcList hnodup, outDegree_ofArcList hnodup] at hv
    split_ifs at hdv <;>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdv <;> omega
  · rw [mem_leafSet_iff, outDegree_ofArcList hnodup] at hx
    have hx0 : x.1 ≠ 0 := fun h0' ↦ by
      have : listOutDeg arcs r₀ = 0 := (Fin.ext h0' : x = r₀) ▸ hx
      rcases h0.2 with h1 | h2 <;> omega
    have hdx := hdeg x (List.mem_finRange x)
    simp only [hx0, ↓reduceIte, hx, beq_iff_eq] at hdx
    exact (inDegree_ofArcList hnodup x).trans hdx
  · have hv0 : v.1 ≠ 0 := fun h0' ↦ hnot ((Fin.ext h0' : v = r₀) ▸ hr₀)
    have hvo : listOutDeg arcs v ≠ 0 := fun h0' ↦
      hvX (mem_leafSet_iff.mpr ((outDegree_ofArcList hnodup v).trans h0'))
    have hdv := hdeg v (List.mem_finRange v); simp only [hv0, ↓reduceIte, hvo] at hdv
    rw [inDegree_ofArcList hnodup, outDegree_ofArcList hnodup]
    cases allowTwoTwo
    · simpa only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        using hdv
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hdv ⊢
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hdv

private lemma isRootedBinaryPhylogeneticNetwork_of_check_with {n : ℕ} {rank : Fin n → ℕ}
    {arcs : List (Fin n × Fin n)} (hc : isNetCheckWith false n rank arcs = true) :
    IsRootedBinaryPhylogeneticNetwork (ofArcList arcs) := by
  obtain ⟨_, hne, hacyc, ⟨r₀, _, hr₀, huniq⟩, hleaf, hint⟩ := netCore_of_check_with hc
  rw [isRootedBinaryPhylogeneticNetwork_def, isRootedBinaryPhylogeneticNetworkOn_def]
  exact ⟨hne, hacyc, ⟨r₀, hr₀, huniq⟩, ⟨rfl, hleaf⟩, fun v hX hn ↦ by simpa using hint v hX hn⟩

private lemma isRootedBinaryPhylogeneticNetwork_of_check {n : ℕ} {arcs : List (Fin n × Fin n)}
    (hc : isNetCheck false n arcs = true) :
    IsRootedBinaryPhylogeneticNetwork (ofArcList arcs) :=
  isRootedBinaryPhylogeneticNetwork_of_check_with hc

private lemma isAlmostBinaryPhylogeneticNetwork_of_check {n : ℕ} {arcs : List (Fin n × Fin n)}
    (hc : isNetCheck true n arcs = true) :
    IsAlmostBinaryPhylogeneticNetwork (ofArcList arcs) := by
  obtain ⟨_, hne, hacyc, ⟨r₀, _, hr₀, huniq⟩, hleaf, hint⟩ := netCore_of_check_with hc
  rw [isAlmostBinaryPhylogeneticNetwork_def, isAlmostBinaryPhylogeneticNetworkOn_def]
  exact ⟨hne, hacyc, ⟨r₀, hr₀, huniq⟩, ⟨rfl, hleaf⟩, fun v hX hn ↦ by simpa using hint v hX hn⟩

private lemma root_val_eq_zero_of_check_with {n : ℕ} {rank : Fin n → ℕ}
    {arcs : List (Fin n × Fin n)} (hc : isNetCheckWith false n rank arcs = true)
    (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList arcs)) : hN.root.1 = 0 := by
  obtain ⟨_, _, _, ⟨r₀, hr0, hr₀_spec, _⟩, _, _⟩ := netCore_of_check_with hc
  exact (congrArg Fin.val (hN.inDegree_eq_zero_iff.mp hr₀_spec.1).symm).trans hr0

private lemma root_val_eq_zero_of_check {n : ℕ} {arcs : List (Fin n × Fin n)}
    (hc : isNetCheck false n arcs = true)
    (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList arcs)) : hN.root.1 = 0 :=
  root_val_eq_zero_of_check_with hc hN

private def isSupportNetCheck (n : ℕ) (nArcs gArcs : List (Fin n × Fin n)) : Bool :=
  decide gArcs.Nodup && gArcs.all (fun e ↦ decide (e ∈ nArcs)) &&
  (List.finRange n).all fun v ↦
    if v.1 == 0 then
      listInDeg gArcs v == 0 && (listOutDeg gArcs v == 1 || listOutDeg gArcs v == 2)
    else if listOutDeg nArcs v == 0 then listOutDeg gArcs v == 0 && listInDeg gArcs v == 1
    else (listInDeg gArcs v == 1 && listOutDeg gArcs v == 1) ||
      (listInDeg gArcs v == 1 && listOutDeg gArcs v == 2) ||
      (listInDeg gArcs v == 2 && listOutDeg gArcs v == 1)

private lemma mem_supportNetworks_of_check {n : ℕ} {nArcs gArcs : List (Fin n × Fin n)}
    (hnN : nArcs.Nodup) (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList nArcs))
    (hroot : hN.root.1 = 0) (hc : isSupportNetCheck n nArcs gArcs = true) :
    ofArcList gArcs ∈ supportNetworks (ofArcList nArcs) := by
  simp only [isSupportNetCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hnodup, hsub⟩, hdeg⟩ := hc
  rw [mem_supportNetworks_iff, hN.isSupportNetwork_iff_degrees]
  have hroot_deg := hdeg hN.root (List.mem_finRange hN.root)
  simp only [hroot, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hroot_deg
  have hleaf_eq : leafSet (ofArcList gArcs) = leafSet (ofArcList nArcs) := by
    ext v; simp only [mem_leafSet_iff, outDegree_ofArcList hnodup, outDegree_ofArcList hnN]
    by_cases hv0 : v.1 = 0
    · obtain rfl : v = hN.root := Fin.ext (hv0.trans hroot.symm)
      rcases hN.outDegree_root with h1 | h1 <;> rw [outDegree_ofArcList hnN] at h1 <;>
        rcases hroot_deg.2 with g1 | g2 <;> omega
    · have hdv := hdeg v (List.mem_finRange v); simp only [beq_iff_eq, hv0, ↓reduceIte] at hdv
      split_ifs at hdv with hn0 <;>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdv hn0 <;>
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  refine ⟨fun u v huv ↦ hsub (u, v) huv, (inDegree_ofArcList hnodup _).trans hroot_deg.1,
    by simpa [outDegree_ofArcList hnodup] using hroot_deg.2, hleaf_eq, fun x hx ↦ ?_,
    fun v hvX hvρ ↦ ?_⟩
  · rw [mem_leafSet_iff, outDegree_ofArcList hnN] at hx
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hN.root_notMem_leafSet (by
      rw [← (Fin.ext (h0.trans hroot.symm) : x = hN.root), mem_leafSet_iff,
        outDegree_ofArcList hnN]; exact hx)
    have hdx := hdeg x (List.mem_finRange x)
    simp only [beq_iff_eq, hx0, ↓reduceIte, hx, Bool.and_eq_true] at hdx
    exact (inDegree_ofArcList hnodup x).trans hdx.2
  · have hv0 : v.1 ≠ 0 := fun h0 ↦ hvρ (Fin.ext (h0.trans hroot.symm))
    have hvn : listOutDeg nArcs v ≠ 0 := fun h0 ↦
      hvX (mem_leafSet_iff.mpr ((outDegree_ofArcList hnN v).trans h0))
    have hdv := hdeg v (List.mem_finRange v)
    simp only [beq_iff_eq, hv0, ↓reduceIte, hvn, Bool.or_eq_true, Bool.and_eq_true] at hdv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      inDegree_ofArcList hnodup, outDegree_ofArcList hnodup]; tauto

private def isForcedSubSupportArc {n : ℕ} (nArcs gArcs : List (Fin n × Fin n))
    (e : Fin n × Fin n) : Bool :=
  decide (e ∈ nArcs) && (listOutDeg nArcs e.1 == 1 || listInDeg nArcs e.2 == 1 ||
    nArcs.any (fun e' ↦ e'.1 == e.1 && e'.2 != e.2 && !decide (e' ∈ gArcs)) ||
    nArcs.any (fun e' ↦ e'.2 == e.2 && e'.1 != e.1 && !decide (e' ∈ gArcs)))

private lemma mem_minimalSupportNetworks_of_check {n : ℕ} {nArcs gArcs : List (Fin n × Fin n)}
    (hnN : nArcs.Nodup) (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList nArcs))
    (hroot : hN.root.1 = 0) (hc : isSupportNetCheck n nArcs gArcs = true)
    (hforced : gArcs.all (isForcedSubSupportArc nArcs gArcs) = true) :
    ofArcList gArcs ∈ minimalSupportNetworks (ofArcList nArcs) := by
  rw [mem_minimalSupportNetworks_iff]
  refine ⟨mem_supportNetworks_iff.mp (mem_supportNetworks_of_check hnN hN hroot hc),
    fun G' hG' hle u v huv ↦ ?_⟩
  have hAA := isAAdmissible_iff.mp (hG'.isAAdmissible_arcSet hN)
  simp only [List.all_eq_true, isForcedSubSupportArc, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq, bne_iff_ne] at hforced
  obtain ⟨heN, ((hc1o | hc1i) | ⟨⟨a, b⟩, he', ⟨hu, hne⟩, hnot⟩) |
    ⟨⟨a, b⟩, he', ⟨hv, hne⟩, hnot⟩⟩ := hforced (u, v) huv
  · exact hAA.2.1 u v heN (.inl ((outDegree_ofArcList hnN u).trans hc1o))
  · exact hAA.2.1 u v heN (.inr ((inDegree_ofArcList hnN v).trans hc1i))
  · dsimp only at hu hne; rcases hu with rfl
    exact (hAA.2.2.1 a v b heN he' hne.symm).resolve_right (fun h ↦ hnot (hle h))
  · dsimp only at hv hne; rcases hv with rfl
    exact (hAA.2.2.2 u a b heN he' hne.symm).resolve_right (fun h ↦ hnot (hle h))

private lemma not_twoEdgeConn_of_cut_check {n : ℕ} {G : Digraph (Fin n)}
    {arcs : List (Fin n × Fin n)} (hG : G = ofArcList arcs) {a b u v : Fin n} (S : Finset (Fin n))
    (hu : u ∈ S) (hv : v ∉ S)
    (hc : arcs.all (fun e ↦ decide (e.1 ∈ S ↔ e.2 ∈ S) ||
        ((e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))) = true) : ¬ TwoEdgeConn G u v := by
  subst hG; intro hconn; obtain ⟨W⟩ := twoEdgeConn_iff.mp hconn s(a, b)
  have hcut : ∀ p q : Fin n, (ofArcList arcs).Adj p q → (p ∈ S ↔ q ∈ S) ∨ s(p, q) = s(a, b) :=
    fun p q hpq ↦ by
      have h := List.all_eq_true.mp hc (p, q) hpq
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with hiff | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl hiff
      · exact .inr rfl
      · exact .inr Sym2.eq_swap
  have hwalk : ∀ {x y : Fin n},
      ((ofArcList arcs).toSimpleGraphInclusive.deleteEdges {s(a, b)}).Walk x y →
        (x ∈ S ↔ y ∈ S) := fun p ↦ by
    induction p with
    | nil => rfl
    | @cons x z y hadj _ ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
      rcases hadj.1.2 with hfw | hbw
      · exact ((hcut x z hfw).resolve_right hadj.2).trans ih
      · exact ((hcut z x hbw).resolve_right (Sym2.eq_swap ▸ hadj.2)).symm.trans ih
  exact hv ((hwalk W).mp hu)

private lemma level_eq_one_of_rets {n : ℕ} {G : Digraph (Fin n)} {arcs : List (Fin n × Fin n)}
    (hG : G = ofArcList arcs) (hn : arcs.Nodup) {r₀ : Fin n}
    (hr₀ : (listInDeg arcs r₀ == 2 && listOutDeg arcs r₀ == 1) = true)
    {rets : List (Fin n)} (hmem : (List.finRange n).all
      (fun v ↦ !(listInDeg arcs v == 2 && listOutDeg arcs v == 1) || decide (v ∈ rets)) = true)
    (hcut : ∀ u ∈ rets, ∀ v ∈ rets, u ≠ v → ¬ TwoEdgeConn G u v) : level G = 1 := by
  subst hG
  have hr₀' : IsReticulation (ofArcList arcs) r₀ := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hr₀
    rwa [isReticulation_iff, inDegree_ofArcList hn, outDegree_ofArcList hn]
  have hlo : 1 ≤ level (ofArcList arcs) := by
    have hpos : 0 < blockReticulationCount (ofArcList arcs) (blockOf (ofArcList arcs) r₀) := by
      rw [blockReticulationCount_eq_ncard, Set.ncard_pos (Set.toFinite _)]
      exact ⟨r₀, self_mem_verts_blockOf _ r₀, hr₀'⟩
    exact Nat.le_trans hpos (isBlock_blockOf _ r₀).blockReticulationCount_le_level
  have hhi : level (ofArcList arcs) ≤ 1 := by
    rw [level_eq_sup_univ_blockOf]; refine Finset.sup_le fun x _ ↦ ?_
    rw [blockReticulationCount_eq_ncard, Set.ncard_le_one_iff_subsingleton]
    intro u hu v hv; by_contra hne
    have hret : ∀ z : Fin n, IsReticulation (ofArcList arcs) z → z ∈ rets := fun z hz ↦ by
      rw [isReticulation_iff, inDegree_ofArcList hn, outDegree_ofArcList hn] at hz
      have h := List.all_eq_true.mp hmem z (List.mem_finRange z)
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, decide_eq_true_eq] at h
      rcases h with (h1 | h2) | hz' <;> [exact absurd hz.1 h1; exact absurd hz.2 h2; exact hz']
    exact hcut u (hret u hu.2) v (hret v hv.2) hne
      ((mem_verts_blockOf_iff.mp hu.1).symm.trans (mem_verts_blockOf_iff.mp hv.1))
  exact le_antisymm hhi hlo

private def isZigZagAdjBool {n : ℕ} (e₁ e₂ : Fin n × Fin n) : Bool :=
  e₁ != e₂ && (e₁.1 == e₂.1 || e₁.2 == e₂.2)

private lemma isZigZagAdjBool_eq_true {n : ℕ} {e₁ e₂ : Fin n × Fin n} :
    isZigZagAdjBool e₁ e₂ = true ↔ AreZigZagAdj e₁ e₂ := by
  simp [isZigZagAdjBool, areZigZagAdj_iff]

private def trailCheck {n : ℕ} (nArcs subArcs : List (Fin n × Fin n)) : Bool :=
  decide subArcs.Nodup && !subArcs.isEmpty && subArcs.all (fun e ↦ decide (e ∈ nArcs)) &&
  (List.range (subArcs.length - 1)).all (fun i ↦
    match subArcs[i]?, subArcs[i + 1]? with
    | some e₁, some e₂ => isZigZagAdjBool e₁ e₂ | _, _ => false) &&
  subArcs.all (fun e ↦ nArcs.all fun e' ↦ !isZigZagAdjBool e e' || decide (e' ∈ subArcs))

private lemma isMaximalZigZagTrail_of_trailCheck {n : ℕ} {G : Digraph (Fin n)}
    (hN : IsRootedBinaryPhylogeneticNetwork G) {nArcs subArcs : List (Fin n × Fin n)}
    (hG : G = ofArcList nArcs) (hc : trailCheck nArcs subArcs = true) :
    IsMaximalZigZagTrail G (edgeInduce G {e | e ∈ subArcs}) ∧
      (edgeInduce G {e | e ∈ subArcs}).edgeCount = subArcs.length := by
  subst hG
  simp only [trailCheck, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    decide_eq_true_eq, List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨hnodup, hne⟩, hsub⟩, hchain⟩, hclosed⟩ := hc
  have hpos : 0 < subArcs.length := List.length_pos_of_ne_nil hne
  let e₀ : (ofArcList nArcs).arcSet := ⟨subArcs[0], hsub _ (List.getElem_mem hpos)⟩
  let c := (zigZagGraph (ofArcList nArcs)).connectedComponentMk e₀
  have hsupp_eq : Subtype.val '' c.supp = {e | e ∈ subArcs} := by
    ext e; refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.eq.mp
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c a).mp ha)
      have hwalk : ∀ {x y : (ofArcList nArcs).arcSet},
          (zigZagGraph (ofArcList nArcs)).Walk x y → y.1 ∈ subArcs → x.1 ∈ subArcs := by
        intro x y p hy; induction p with
        | nil => exact hy
        | @cons x z y hadj _ ih =>
          by_contra hnx
          rcases hclosed z.1 (ih hy) x.1 x.2 with hna | hmem
          · exact absurd (isZigZagAdjBool_eq_true.mpr ((zigZagGraph_adj x z).mp hadj).symm)
              (by simp [hna])
          · exact hnx hmem
      exact hwalk W (List.getElem_mem hpos)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have hreach : ∀ j : ℕ, (hj : j < subArcs.length) → (zigZagGraph (ofArcList nArcs)).Reachable
          e₀ ⟨subArcs[j], hsub _ (List.getElem_mem hj)⟩ := fun j ↦ by
        induction j with
        | zero => intro _; exact .refl _
        | succ j ih =>
          intro hj; have hstep := hchain j (Nat.lt_sub_of_add_lt hj)
          simp only [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj),
            List.getElem?_eq_getElem hj, isZigZagAdjBool_eq_true] at hstep
          exact (ih (Nat.lt_of_succ_lt hj)).trans ((zigZagGraph_adj _ _).mpr hstep).reachable
      exact ⟨⟨subArcs[k], hsub _ (List.getElem_mem hk)⟩,
        (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr (hreach k hk).symm), rfl⟩
  have hcount : (edgeInduce (ofArcList nArcs) {e | e ∈ subArcs}).edgeCount = subArcs.length := by
    have hsub' : {e | e ∈ subArcs} ⊆ (ofArcList nArcs).arcSet := fun e he ↦ hsub e he
    rw [Subdigraph.edgeCount_eq_ncard, edgeSet_edgeInduce_of_subset hsub',
      ← show (subArcs.toFinset : Set (Fin n × Fin n)) = {e | e ∈ subArcs} by ext; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  exact ⟨hN.isMaximalZigZagTrail_iff_exists_connectedComponent.mpr ⟨c, by rw [hsupp_eq]⟩, hcount⟩

private lemma nodup_edgeInduce_of_check {n : ℕ} (nArcs : List (Fin n × Fin n))
    (Ls : List (List (Fin n × Fin n)))
    (hne : Ls.all (fun L ↦ L.any fun e ↦ decide (e ∈ nArcs)) = true)
    (hdisj : Ls.Pairwise (fun A B ↦ A.all fun e ↦ !decide (e ∈ B))) :
    (Ls.map fun L ↦ edgeInduce (ofArcList nArcs) {e | e ∈ L}).Nodup := by
  induction Ls with
  | nil => simp
  | cons A Ls ih =>
    simp only [List.all_cons, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hne
    rw [List.pairwise_cons] at hdisj; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hne.2 hdisj.2⟩
    obtain ⟨B, hBLs, hAB⟩ := List.mem_map.mp hmem; obtain ⟨e, heA, heN⟩ := hne.1
    have h1 : e ∈ (edgeInduce (ofArcList nArcs) {x | x ∈ A}).edgeSet :=
      (edgeSet_edgeInduce _ _).symm ▸ ⟨by simp [heN], heA⟩
    rw [← hAB, edgeSet_edgeInduce] at h1
    exact absurd h1.2 (by simpa using List.all_eq_true.mp (hdisj.1 B hBLs) e heA)

private lemma isReticulation_of_two_in_adj {n : ℕ} {N G : Digraph (Fin n)}
    (hN : IsRootedBinaryPhylogeneticNetwork N) (hG : IsSupportNetwork N G)
    {a b v : Fin n} (hab : a ≠ b) (ha : G.Adj a v) (hb : G.Adj b v) : IsReticulation G v := by
  have hge := Set.ncard_le_ncard (show ({a, b} : Set (Fin n)) ⊆ G.inNeighborSet v by
    rintro z (rfl | rfl) <;> assumption) (Set.toFinite _)
  rw [Set.ncard_pair hab, ← inDegree_def] at hge
  have hle := (inDegree_mono hG.le v).trans (hN.inDegree_le_two v)
  exact (hG.isReticulation_iff_inDegree_eq_two hN).mpr (by omega)

private lemma forcedArc_of_outDeg_one {n : ℕ} {nArcs : List (Fin n × Fin n)} (hn : nArcs.Nodup)
    (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList nArcs)) {G : Digraph (Fin n)}
    (hG : IsSupportNetwork (ofArcList nArcs) G) {u v : Fin n} (huv : (u, v) ∈ nArcs)
    (ho : listOutDeg nArcs u = 1) : G.Adj u v :=
  (isAAdmissible_iff.mp (hG.isAAdmissible_arcSet hN)).2.1 u v huv
    (.inl ((outDegree_ofArcList hn u).trans ho))

private lemma forcedArc_of_inDeg_one {n : ℕ} {nArcs : List (Fin n × Fin n)} (hn : nArcs.Nodup)
    (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList nArcs)) {G : Digraph (Fin n)}
    (hG : IsSupportNetwork (ofArcList nArcs) G) {u v : Fin n} (huv : (u, v) ∈ nArcs)
    (hi : listInDeg nArcs v = 1) : G.Adj u v :=
  (isAAdmissible_iff.mp (hG.isAAdmissible_arcSet hN)).2.1 u v huv
    (.inr ((inDegree_ofArcList hn v).trans hi))

private lemma branch_in_of_inDeg_two {n : ℕ} {nArcs : List (Fin n × Fin n)}
    (hN : IsRootedBinaryPhylogeneticNetwork (ofArcList nArcs)) {G : Digraph (Fin n)}
    (hG : IsSupportNetwork (ofArcList nArcs) G) {u₁ u₂ v : Fin n}
    (h1 : (u₁, v) ∈ nArcs) (h2 : (u₂, v) ∈ nArcs) (hne : u₁ ≠ u₂) : G.Adj u₁ v ∨ G.Adj u₂ v :=
  (isAAdmissible_iff.mp (hG.isAAdmissible_arcSet hN)).2.2.2 u₁ u₂ v h1 h2 hne

private lemma reachable_deleteEdges_of_adj {n : ℕ} {G : Digraph (Fin n)}
    {e : Sym2 (Fin n)} {a b : Fin n} (hab : G.Adj a b) (hne : a ≠ b) (hns : s(a, b) ≠ e) :
    (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable a b :=
  SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨⟨hne, .inl hab⟩, hns⟩)

end Helpers

/-! ### 2. Figure 1: Maximal Zig-Zag Trail Decomposition, Base Tier, and Sequence Witness -/

section Figure1

private def fig1Arcs : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (2, 3), (2, 5), (1, 10), (1, 4), (3, 4), (3, 6),
   (5, 7), (5, 9), (6, 7), (6, 9), (4, 8), (7, 8), (9, 12), (8, 11)]

private def fig1Z1Arcs : List (Fin 13 × Fin 13) := [(0, 1), (0, 2)]
private def fig1Z2Arcs : List (Fin 13 × Fin 13) := [(2, 3), (2, 5)]
private def fig1Z3Arcs : List (Fin 13 × Fin 13) := [(1, 10), (1, 4), (3, 4), (3, 6)]
private def fig1Z4Arcs : List (Fin 13 × Fin 13) := [(5, 7), (5, 9), (6, 9), (6, 7)]
private def fig1Z5Arcs : List (Fin 13 × Fin 13) := [(4, 8), (7, 8)]
private def fig1Z6Arcs : List (Fin 13 × Fin 13) := [(9, 12)]
private def fig1Z7Arcs : List (Fin 13 × Fin 13) := [(8, 11)]

/-- Concrete 13-vertex, 16-arc rooted binary phylogenetic network `fig1Network`. -/
def fig1Network : Digraph (Fin 13) := ofArcList fig1Arcs

/-- Maximal zig-zag trail `Z₁` (size-2 `M`-fence) of `fig1Network`. -/
def fig1Z1 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z1Arcs}
/-- Maximal zig-zag trail `Z₂` (size-2 `M`-fence) of `fig1Network`. -/
def fig1Z2 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z2Arcs}
/-- Maximal zig-zag trail `Z₃` (size-4 `M`-fence) of `fig1Network`. -/
def fig1Z3 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z3Arcs}
/-- Maximal zig-zag trail `Z₄` (size-4 crown) of `fig1Network`. -/
def fig1Z4 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z4Arcs}
/-- Maximal zig-zag trail `Z₅` (size-2 `W`-fence) of `fig1Network`. -/
def fig1Z5 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z5Arcs}
/-- Maximal zig-zag trail `Z₆` (size-1 `N`-fence) of `fig1Network`. -/
def fig1Z6 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z6Arcs}
/-- Maximal zig-zag trail `Z₇` (size-1 `N`-fence) of `fig1Network`. -/
def fig1Z7 : Subdigraph fig1Network := edgeInduce fig1Network {e | e ∈ fig1Z7Arcs}

/-- `fig1Network` is a rooted binary phylogenetic network. -/
theorem fig1Network_isNetwork : IsRootedBinaryPhylogeneticNetwork fig1Network :=
  isRootedBinaryPhylogeneticNetwork_of_check (n := 13) (arcs := fig1Arcs) (by decide)

private lemma fig1_mFence_of_check {subArcs : List (Fin 13 × Fin 13)}
    (hc : trailCheck fig1Arcs subArcs = true) (hev : Even subArcs.length)
    (e0 : Fin 13 × Fin 13) (he0 : e0 ∈ subArcs) (hin : listInDeg fig1Arcs e0.2 ≠ 2) :
    IsMFence fig1Network (edgeInduce fig1Network {e | e ∈ subArcs}) := by
  have hN := fig1Network_isNetwork
  obtain ⟨hmax, hcnt⟩ := isMaximalZigZagTrail_of_trailCheck hN rfl hc
  have ha : subArcs.all (fun e ↦ decide (e ∈ fig1Arcs)) = true := by
    simp only [trailCheck, Bool.and_eq_true] at hc; exact hc.1.1.2
  have heN : fig1Network.Adj e0.1 e0.2 :=
    show (e0.1, e0.2) ∈ fig1Arcs from of_decide_eq_true (List.all_eq_true.mp ha e0 he0)
  have heZ : e0 ∈ (edgeInduce fig1Network {e | e ∈ subArcs}).edgeSet :=
    (edgeSet_edgeInduce _ _).symm ▸ ⟨heN, he0⟩
  have hnin : fig1Network.inDegree e0.2 ≠ 2 := by
    rwa [show fig1Network.inDegree e0.2 = listInDeg fig1Arcs e0.2 from
      inDegree_ofArcList (by decide) e0.2]
  rcases hN.crown_or_mFence_or_nFence_or_wFence (mem_zigZagDecomp_iff.mpr hmax) with
    hC | hM | hNf | hW
  · exact absurd (hN.degree_eq_two_of_isCrown hC (a := ⟨e0, heN⟩) heZ).2.1 hnin
  · exact hM
  · exact absurd (hcnt ▸ hNf.2.1) (Nat.not_odd_iff_even.mpr hev)
  · exact absurd (hN.degrees_of_isWFence hW ⟨e0, heN⟩ heZ) hnin

private lemma fig1_nFence_of_check {subArcs : List (Fin 13 × Fin 13)}
    (hc : trailCheck fig1Arcs subArcs = true) (hlen : subArcs.length = 1) :
    IsNFence fig1Network (edgeInduce fig1Network {e | e ∈ subArcs}) := by
  obtain ⟨hmax, hcnt⟩ := isMaximalZigZagTrail_of_trailCheck fig1Network_isNetwork rfl hc
  have hcnt' : (edgeInduce fig1Network {e | e ∈ subArcs}).edgeCount = 1 := hcnt.trans hlen
  rcases fig1Network_isNetwork.crown_or_mFence_or_nFence_or_wFence
      (mem_zigZagDecomp_iff.mpr hmax) with hC | hM | hNf | hW
  · exact absurd (hcnt' ▸ hC.2.1) (by decide)
  · exact absurd (hcnt' ▸ hM.2.1) (by decide)
  · exact hNf
  · exact absurd (hcnt' ▸ hW.2.1) (by decide)

/-- Explicit maximal zig-zag trail decomposition `{Z₁, ..., Z₇}` of `fig1Network`
(three `M`-fences, one crown, one `W`-fence, and two `N`-fences). -/
theorem fig1Network_zigZagDecomp :
    (zigZagDecomp fig1Network : Set (Subdigraph fig1Network)) =
      {fig1Z1, fig1Z2, fig1Z3, fig1Z4, fig1Z5, fig1Z6, fig1Z7} ∧
    [fig1Z1, fig1Z2, fig1Z3, fig1Z4, fig1Z5, fig1Z6, fig1Z7].Nodup ∧
    IsMFence fig1Network fig1Z1 ∧ IsMFence fig1Network fig1Z2 ∧
    IsMFence fig1Network fig1Z3 ∧ IsCrown fig1Network fig1Z4 ∧
    IsWFence fig1Network fig1Z5 ∧ IsNFence fig1Network fig1Z6 ∧
    IsNFence fig1Network fig1Z7 := by
  have hN := fig1Network_isNetwork; have hnodup : fig1Arcs.Nodup := by decide
  let Zs := [fig1Z1Arcs, fig1Z2Arcs, fig1Z3Arcs, fig1Z4Arcs, fig1Z5Arcs, fig1Z6Arcs, fig1Z7Arcs]
  have htr : Zs.all (trailCheck fig1Arcs) = true := by decide
  have mkM : ∀ L ∈ Zs, IsMaximalZigZagTrail fig1Network (edgeInduce fig1Network {e | e ∈ L}) :=
    fun L hL ↦ (isMaximalZigZagTrail_of_trailCheck hN rfl (List.all_eq_true.mp htr L hL)).1
  have hset : (zigZagDecomp fig1Network : Set (Subdigraph fig1Network)) =
      {fig1Z1, fig1Z2, fig1Z3, fig1Z4, fig1Z5, fig1Z6, fig1Z7} := by
    ext Z; simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_zigZagDecomp_iff]
    refine ⟨fun hZ ↦ ?_, ?_⟩
    · obtain ⟨e, heF⟩ := Finset.card_pos.mp (Z.edgeCount_def ▸ hZ.one_le_edgeCount)
      have heZ : e ∈ Z.edgeSet := Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp heF)
      have heN : e ∈ fig1Arcs := Z.edgeSet_subset_arcSet heZ
      have hcov : fig1Arcs.all (fun x ↦ Zs.any fun L ↦ decide (x ∈ L)) = true := by decide
      obtain ⟨L, hLm, heL⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov e heN)
      have hZeq : Z = edgeInduce fig1Network {x | x ∈ L} := by_contra fun hne ↦
        Set.disjoint_left.mp (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet
          (mem_zigZagDecomp_iff.mpr hZ) (mem_zigZagDecomp_iff.mpr (mkM L hLm)) hne) heZ
          ((edgeSet_edgeInduce _ _).symm ▸ ⟨mem_arcSet_iff.mpr heN, of_decide_eq_true heL⟩)
      simp only [Zs, List.mem_cons, List.not_mem_nil, or_false] at hLm
      rcases hLm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hZeq, fig1Z1, fig1Z2, fig1Z3, fig1Z4, fig1Z5, fig1Z6, fig1Z7]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [exact mkM fig1Z1Arcs (by simp [Zs]); exact mkM fig1Z2Arcs (by simp [Zs]);
         exact mkM fig1Z3Arcs (by simp [Zs]); exact mkM fig1Z4Arcs (by simp [Zs]);
         exact mkM fig1Z5Arcs (by simp [Zs]); exact mkM fig1Z6Arcs (by simp [Zs]);
         exact mkM fig1Z7Arcs (by simp [Zs])]
  have hnd : [fig1Z1, fig1Z2, fig1Z3, fig1Z4, fig1Z5, fig1Z6, fig1Z7].Nodup :=
    nodup_edgeInduce_of_check fig1Arcs Zs (by decide) (by decide)
  have hZ4 : IsCrown fig1Network fig1Z4 := hN.isCrown_of_forall_deg_two (mkM _ (by simp [Zs]))
    fun a ha ↦ by
      rw [fig1Z4, edgeSet_edgeInduce] at ha
      have hp := List.all_eq_true.mp (by decide : fig1Z4Arcs.all
        (fun e ↦ listOutDeg fig1Arcs e.1 == 2 && listInDeg fig1Arcs e.2 == 2) = true) a.1 ha.2
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rw [hN.degree_zigZagGraph a,
        show fig1Network.outDegree a.1.1 = 2 from (outDegree_ofArcList hnodup _).trans hp.1,
        show fig1Network.inDegree a.1.2 = 2 from (inDegree_ofArcList hnodup _).trans hp.2]
  have hZ5 : IsWFence fig1Network fig1Z5 := by
    have h5c : fig1Z5.edgeCount = fig1Z5Arcs.length :=
      (isMaximalZigZagTrail_of_trailCheck hN rfl (List.all_eq_true.mp htr _ (by simp [Zs]))).2
    rcases hN.crown_or_mFence_or_nFence_or_wFence
        (mem_zigZagDecomp_iff.mpr (mkM fig1Z5Arcs (by simp [Zs]))) with hC | hM | hNf | hW
    · exact absurd (h5c ▸ hC.2.2.1) (by decide)
    · have he4 : (4, 8) ∈ fig1Arcs := by decide
      have heZ : (4, 8) ∈ fig1Z5.edgeSet := (edgeSet_edgeInduce _ _).symm ▸ ⟨he4, by decide⟩
      have hout : fig1Network.outDegree 4 ≠ 2 := by
        rw [show fig1Network.outDegree 4 = listOutDeg fig1Arcs 4 from
          outDegree_ofArcList hnodup 4]; decide
      exact absurd (hN.degrees_of_isMFence hM ⟨(4, 8), he4⟩ heZ) hout
    · exact absurd (h5c ▸ hNf.2.1) (by decide)
    · exact hW
  exact ⟨hset, hnd,
    fig1_mFence_of_check (by decide) ⟨1, rfl⟩ (0, 1) (by decide) (by decide),
    fig1_mFence_of_check (by decide) ⟨1, rfl⟩ (2, 3) (by decide) (by decide),
    fig1_mFence_of_check (by decide) ⟨2, rfl⟩ (1, 10) (by decide) (by decide),
    hZ4, hZ5,
    fig1_nFence_of_check (subArcs := fig1Z6Arcs) (by decide) rfl,
    fig1_nFence_of_check (subArcs := fig1Z7Arcs) (by decide) rfl⟩

/-- The base tier of `fig1Network` equals `1` (one `W`-fence `fig1Z5`). -/
theorem fig1Network_baseTier : baseTier fig1Network = 1 := by
  classical
  have hN := fig1Network_isNetwork
  obtain ⟨hset, -, h1, h2, h3, h4, h5, h6, h7⟩ := fig1Network_zigZagDecomp
  rw [hN.baseTier_eq_card_wFences]
  have hfilt : (zigZagDecomp fig1Network).filter (IsWFence fig1Network) = {fig1Z5} := by
    ext Z; rw [Finset.mem_filter, Finset.mem_singleton, ← Finset.mem_coe, hset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨.inr (.inr (.inr (.inr (.inl rfl)))), h5⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hW⟩
    · exact absurd ⟨h1, hW⟩ hN.disjoint_trail_types.2.2.2.2.1
    · exact absurd ⟨h2, hW⟩ hN.disjoint_trail_types.2.2.2.2.1
    · exact absurd ⟨h3, hW⟩ hN.disjoint_trail_types.2.2.2.2.1
    · exact absurd ⟨h4, hW⟩ hN.disjoint_trail_types.2.2.1
    · rfl
    · exact absurd ⟨h6, hW⟩ hN.disjoint_trail_types.2.2.2.2.2
    · exact absurd ⟨h7, hW⟩ hN.disjoint_trail_types.2.2.2.2.2
  rw [hfilt, Finset.card_singleton]

/-- Verification on the size-4 `M`-fence `fig1Z3`: `⟨1010⟩` is not `𝒞`-admissible whereas
`⟨1011⟩` is `𝒞`-admissible. -/
theorem fig1_z3_cAdmissible_witness :
    ¬ FenceCSeq 4 ![true, false, true, false] ∧ FenceCSeq 4 ![true, false, true, true] := by
  refine ⟨fun h ↦ by have hlast := (h.fenceASeq.1 (by omega)).2; simp at hlast, ?_⟩
  refine (fenceCSeq_iff_of_even ⟨2, rfl⟩ (by omega)).mpr
    ((mFenceTreeSeq_iff ⟨2, rfl⟩ (by omega)).mpr ⟨1, by omega, rfl, rfl, fun k hk ↦ ?_, by omega⟩)
  obtain rfl : k = 0 := by omega
  exact ⟨rfl, rfl⟩

end Figure1

/-! ### 3. Figure 2: Base Tier vs. Base Level Separation and Parallel Smoothed Arcs -/

section Figure2

private def fig2Arcs : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (1, 3), (1, 14), (2, 14), (2, 20), (3, 4), (3, 11), (4, 5), (4, 6),
   (5, 17), (5, 7), (6, 8), (6, 9), (8, 7), (8, 10), (9, 10), (9, 12), (11, 12), (11, 13),
   (14, 13), (7, 15), (10, 15), (15, 18), (12, 16), (13, 16), (16, 19)]

private def fig2SupportArcs : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (1, 3), (2, 14), (2, 20), (3, 4), (3, 11), (4, 5), (4, 6),
   (5, 17), (6, 8), (6, 9), (8, 7), (9, 10), (11, 12), (14, 13),
   (7, 15), (10, 15), (15, 18), (12, 16), (13, 16), (16, 19)]

private def fig2Rank (v : Fin 21) : ℕ :=
  match v.1 with | 7 => 8 | 8 => 7 | 13 => 14 | 14 => 13 | k => k

/-- A 21-vertex, 27-arc rooted binary phylogenetic network separating base tier (`2`) from
base level (`1`). -/
def fig2Network : Digraph (Fin 21) := ofArcList fig2Arcs

/-- A 2-reticulation, level-1 support network of `fig2Network`. -/
def fig2Support : Digraph (Fin 21) := ofArcList fig2SupportArcs

/-- `fig2Network` is a rooted binary phylogenetic network. -/
theorem fig2Network_isNetwork : IsRootedBinaryPhylogeneticNetwork fig2Network :=
  isRootedBinaryPhylogeneticNetwork_of_check_with (n := 21) (rank := fig2Rank) (arcs := fig2Arcs)
    (by decide)

/-- `fig2Support` is a support network of `fig2Network`. -/
theorem fig2Support_mem_supportNetworks :
    fig2Support ∈ supportNetworks fig2Network ∧ IsSupportNetwork fig2Network fig2Support := by
  have hN := fig2Network_isNetwork
  have hm : fig2Support ∈ supportNetworks fig2Network := mem_supportNetworks_of_check (by decide) hN
    (root_val_eq_zero_of_check_with (rank := fig2Rank) (by decide) hN) (by decide)
  exact ⟨hm, mem_supportNetworks_iff.mp hm⟩

/-- `fig2Support` has exactly `2` reticulations (vertices `15` and `16`). -/
theorem fig2Support_reticulationCount : reticulationCount fig2Support = 2 :=
  (reticulationCount_eq rfl (by decide)).trans (by decide)

/-- `fig2Support` has level `1`. -/
theorem fig2Support_level : level fig2Support = 1 := by
  have hcut : ¬ TwoEdgeConn fig2Support 15 16 :=
    not_twoEdgeConn_of_cut_check rfl (a := 3) (b := 4) {4, 5, 6, 7, 8, 9, 10, 15, 17, 18}
      (by decide) (by decide) (by decide)
  refine level_eq_one_of_rets rfl (by decide) (r₀ := 15) (by decide)
    (rets := [15, 16]) (by decide) fun u hu v hv hne ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> (first
    | exact absurd rfl hne | exact hcut | exact fun h ↦ hcut h.symm)

/-- `fig2Network` separates base tier (`baseTier = 2`) from base level (`baseLevel = 1`). -/
theorem fig2Network_baseTier_baseLevel :
    baseTier fig2Network = 2 ∧ baseLevel fig2Network = 1 := by
  have hN := fig2Network_isNetwork; have hnodup : fig2Arcs.Nodup := by decide
  have htier : baseTier fig2Network = 2 := by
    rw [baseTier_def]
    refine le_antisymm
      (Nat.sInf_le ⟨fig2Support, fig2Support_mem_supportNetworks.1, fig2Support_reticulationCount⟩)
      (le_csInf ⟨_, fig2Support, fig2Support_mem_supportNetworks.1, rfl⟩ ?_)
    rintro _ ⟨G, hGm, rfl⟩; have hGs := mem_supportNetworks_iff.mp hGm
    let mk (u v : Fin 21) (h1 : (u, v) ∈ fig2Arcs) (h2 : listOutDeg fig2Arcs u = 1) :=
      forcedArc_of_outDeg_one hnodup hN hGs h1 h2
    have hr15 := isReticulation_of_two_in_adj hN hGs (a := 7) (b := 10) (v := 15) (by decide)
      (mk 7 15 (by decide) (by decide)) (mk 10 15 (by decide) (by decide))
    have hr16 := isReticulation_of_two_in_adj hN hGs (a := 12) (b := 13) (v := 16) (by decide)
      (mk 12 16 (by decide) (by decide)) (mk 13 16 (by decide) (by decide))
    have hc := Finset.card_le_card (show ({15, 16} : Finset (Fin 21)) ⊆ reticulationFinset G from
      fun z hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton,
        mem_reticulationFinset_iff] at hz ⊢; rcases hz with rfl | rfl <;> assumption)
    rwa [Finset.card_pair (by decide), ← reticulationCount_def] at hc
  have hntb : ¬ IsTreeBased fig2Network := by
    rw [← baseTier_eq_zero_iff_isTreeBased hN, htier]; decide
  exact ⟨htier, le_antisymm ((baseLevel_le_level_of_isSupportNetwork
      fig2Support_mem_supportNetworks.2).trans_eq fig2Support_level)
    (Nat.pos_of_ne_zero (mt (baseLevel_eq_zero_iff_isTreeBased hN).mp hntb))⟩

/-- Vertex `6` belongs to `smoothedSet fig2Support`. -/
lemma fig2Support_six_mem_smoothedSet : (6 : Fin 21) ∈ smoothedSet fig2Support := by
  rw [mem_smoothedSet_iff, mem_subdivisionSet_iff,
    show fig2Support.outDegree 6 = listOutDeg fig2SupportArcs 6 from
      outDegree_ofArcList (by decide) 6]
  intro h; exact absurd h.2 (by decide)

/-- Vertex `15` belongs to `smoothedSet fig2Support`. -/
lemma fig2Support_fifteen_mem_smoothedSet : (15 : Fin 21) ∈ smoothedSet fig2Support := by
  rw [mem_smoothedSet_iff, mem_subdivisionSet_iff,
    show fig2Support.inDegree 15 = listInDeg fig2SupportArcs 15 from
      inDegree_ofArcList (by decide) 15]
  intro h; exact absurd h.1 (by decide)

/-- Smoothing degree-`(1, 1)` vertices in `fig2Support` creates two distinct parallel smoothed
paths `6 → 8 → 7 → 15` and `6 → 9 → 10 → 15` in `SmoothedPath fig2Support`. -/
theorem fig2Support_parallel_smoothedPath :
    ¬ Subsingleton (SmoothedPath fig2Support
      ⟨6, fig2Support_six_mem_smoothedSet⟩ ⟨15, fig2Support_fifteen_mem_smoothedSet⟩) := by
  have hnodup : fig2SupportArcs.Nodup := by decide
  let st : ∀ u v : Fin 21, (u, v) ∈ fig2SupportArcs → fig2Support.AdjHom u v := fun _ _ h ↦ ⟨h⟩
  let w₁ : TauCeti.ArrowWalk fig2Support.AdjHom 6 15 := (((TauCeti.ArrowWalk.nil 6).cons
    (st 6 8 (by decide))).cons (st 8 7 (by decide))).cons (st 7 15 (by decide))
  let w₂ : TauCeti.ArrowWalk fig2Support.AdjHom 6 15 := (((TauCeti.ArrowWalk.nil 6).cons
    (st 6 9 (by decide))).cons (st 9 10 (by decide))).cons (st 10 15 (by decide))
  have hw1 : w₁.vertices.tail.dropLast = [8, 7] := by
    simp only [w₁, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]; rfl
  have hw2 : w₂.vertices.tail.dropLast = [9, 10] := by
    simp only [w₂, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]; rfl
  let mkP (w : TauCeti.ArrowWalk fig2Support.AdjHom 6 15) (mid : List (Fin 21))
      (hlen : 1 ≤ w.length) (hw : w.vertices.tail.dropLast = mid)
      (hm : mid.all (fun v ↦ listInDeg fig2SupportArcs v == 1 &&
        listOutDeg fig2SupportArcs v == 1) = true) :
      SmoothedPath fig2Support ⟨6, fig2Support_six_mem_smoothedSet⟩
        ⟨15, fig2Support_fifteen_mem_smoothedSet⟩ := ⟨w, hlen, fun v hv ↦ by
    have h := List.all_eq_true.mp hm v (hw ▸ hv)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [mem_subdivisionSet_iff, show fig2Support.inDegree v = listInDeg fig2SupportArcs v from
      inDegree_ofArcList hnodup v, show fig2Support.outDegree v = listOutDeg fig2SupportArcs v from
      outDegree_ofArcList hnodup v]
    exact h⟩
  intro hs
  have heq := congrArg (fun p ↦ p.walk.vertices.tail.dropLast) (hs.elim
    (mkP w₁ [8, 7] (Nat.succ_le_succ (Nat.zero_le _)) hw1 (by decide))
    (mkP w₂ [9, 10] (Nat.succ_le_succ (Nat.zero_le _)) hw2 (by decide)))
  dsimp only [mkP] at heq; rw [hw1, hw2] at heq; exact absurd (List.cons.inj heq).1 (by decide)

end Figure2

/-! ### 4. Figure 3: Strict Inclusions `𝒞_N ⊊ ℬ_N ⊊ 𝒜_N` -/

section Figure3

private def fig3Arcs : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (3, 10), (3, 6), (4, 5), (4, 7),
   (2, 7), (2, 12), (5, 6), (5, 8), (7, 8), (6, 9), (8, 9), (9, 11)]

private def fig3SupportAArcs : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (3, 10), (3, 6), (4, 5), (4, 7),
   (2, 7), (2, 12), (5, 8), (7, 8), (6, 9), (8, 9), (9, 11)]

private def fig3SupportBArcs : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (3, 10), (3, 6), (4, 5),
   (2, 7), (2, 12), (5, 8), (7, 8), (6, 9), (8, 9), (9, 11)]

private def fig3SupportCArcs : List (Fin 13 × Fin 13) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (3, 10), (4, 5),
   (2, 7), (2, 12), (5, 6), (7, 8), (6, 9), (8, 9), (9, 11)]

/-- A 13-vertex, 16-arc rooted binary phylogenetic network witnessing `𝒞_N ⊊ ℬ_N ⊊ 𝒜_N`. -/
def fig3Network : Digraph (Fin 13) := ofArcList fig3Arcs

/-- Witness in `𝒜_N \ ℬ_N` (dropping `(5, 6)` from `fig3Network`). -/
def fig3SupportA : Digraph (Fin 13) := ofArcList fig3SupportAArcs

/-- Witness in `ℬ_N \ 𝒞_N` (dropping `(5, 6)` and `(4, 7)` from `fig3Network`). -/
def fig3SupportB : Digraph (Fin 13) := ofArcList fig3SupportBArcs

/-- Simple support-network witness in `𝒞_N` (dropping `(3, 6)`, `(4, 7)`, and `(5, 8)` from
`fig3Network`). -/
def fig3SupportC : Digraph (Fin 13) := ofArcList fig3SupportCArcs

/-- `fig3Network` is a rooted binary phylogenetic network. -/
theorem fig3Network_isNetwork : IsRootedBinaryPhylogeneticNetwork fig3Network :=
  isRootedBinaryPhylogeneticNetwork_of_check (n := 13) (arcs := fig3Arcs) (by decide)

/-- Strict inclusion chain `𝒞_N ⊊ ℬ_N ⊊ 𝒜_N` on `fig3Network` witnessed by `fig3SupportA`,
`fig3SupportB`, and `fig3SupportC`. -/
theorem strict_subset_families_fig3 :
    minimumSupportNetworks fig3Network ⊂ minimalSupportNetworks fig3Network ∧
    minimalSupportNetworks fig3Network ⊂ supportNetworks fig3Network ∧
    (fig3SupportA ∈ supportNetworks fig3Network ∧
      fig3SupportA ∉ minimalSupportNetworks fig3Network) ∧
    (fig3SupportB ∈ minimalSupportNetworks fig3Network ∧
      fig3SupportB ∉ minimumSupportNetworks fig3Network) ∧
    fig3SupportC ∈ minimumSupportNetworks fig3Network := by
  have hN := fig3Network_isNetwork; have hnodup : fig3Arcs.Nodup := by decide
  have hr : hN.root.1 = 0 := root_val_eq_zero_of_check (by decide) hN
  have hA_mem : fig3SupportA ∈ supportNetworks fig3Network :=
    mem_supportNetworks_of_check hnodup hN hr (by decide)
  have hB_min : fig3SupportB ∈ minimalSupportNetworks fig3Network :=
    mem_minimalSupportNetworks_of_check hnodup hN hr (by decide) (by decide)
  have hB_sup := minimalSupportNetworks_subset_supportNetworks fig3Network hB_min
  have hC_sup : fig3SupportC ∈ supportNetworks fig3Network :=
    mem_supportNetworks_of_check hnodup hN hr (by decide)
  have hC_arc : fig3SupportC.arcCount = 13 := (arcCount_eq rfl (by decide)).trans (by decide)
  have hB_arc : fig3SupportB.arcCount = 14 := (arcCount_eq rfl (by decide)).trans (by decide)
  have hC_min : fig3SupportC ∈ minimumSupportNetworks fig3Network :=
    mem_minimumSupportNetworks_iff.mpr ⟨mem_supportNetworks_iff.mp hC_sup, fun G hG ↦ by
      have hr9 : IsReticulation G 9 := isReticulation_of_two_in_adj hN hG (a := 6) (b := 8) (v := 9)
        (by decide) (forcedArc_of_outDeg_one hnodup hN hG (by decide) (by decide))
        (forcedArc_of_outDeg_one hnodup hN hG (by decide) (by decide))
      have h1_ret : 1 ≤ reticulationCount G := by
        rw [reticulationCount_def]; exact Finset.card_pos.mpr ⟨9,
          mem_reticulationFinset_iff.mpr hr9⟩
      have hh := hG.reticulationCount_add_card_eq_arcCount_add_one hN
      rw [Fintype.card_fin] at hh; omega⟩
  have hA_nmin : fig3SupportA ∉ minimalSupportNetworks fig3Network := fun hAmin ↦ by
    have hle := (mem_minimalSupportNetworks_iff.mp hAmin).2 (mem_supportNetworks_iff.mp hB_sup)
      fun u v huv ↦ show (u, v) ∈ fig3SupportAArcs from of_decide_eq_true (List.all_eq_true.mp
        (by decide : fig3SupportBArcs.all (fun e ↦ decide (e ∈ fig3SupportAArcs)) = true)
        (u, v) huv)
    exact absurd (hle (by change (4, 7) ∈ fig3SupportAArcs; decide))
      (by change (4, 7) ∉ fig3SupportBArcs; decide)
  have hB_nmin : fig3SupportB ∉ minimumSupportNetworks fig3Network := fun hBm ↦ by
    have hle := (mem_minimumSupportNetworks_iff.mp hBm).2 fig3SupportC
      (mem_supportNetworks_iff.mp hC_sup)
    omega
  exact ⟨Finset.ssubset_iff_subset_ne.mpr
      ⟨minimumSupportNetworks_subset_minimalSupportNetworks fig3Network,
        fun h ↦ hB_nmin (h ▸ hB_min)⟩,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨minimalSupportNetworks_subset_supportNetworks fig3Network, fun h ↦ hA_nmin (h ▸ hA_mem)⟩,
    ⟨hA_mem, hA_nmin⟩, ⟨hB_min, hB_nmin⟩, hC_min⟩

/-- Concrete non-vacuity witness for `IsSimpleSupportNetwork`: `fig3SupportC` is a simple
support network of `fig3Network` (no parallel smoothed paths), so `smoothSimple fig3SupportC`
preserves `level` (`IsSimpleSupportNetwork.level_smoothSimple_eq_level`). -/
theorem fig3SupportC_isSimpleSupportNetwork :
    IsSimpleSupportNetwork fig3Network fig3SupportC := by
  have hN := fig3Network_isNetwork; have hnodup : fig3Arcs.Nodup := by decide
  have hr : hN.root.1 = 0 := root_val_eq_zero_of_check (by decide) hN
  have hC_sup : fig3SupportC ∈ supportNetworks fig3Network :=
    mem_supportNetworks_of_check hnodup hN hr (by decide)
  have hndC : fig3SupportCArcs.Nodup := by decide
  refine isSimpleSupportNetwork_iff_isSupportNetwork_and_subsingleton.mpr
    ⟨mem_supportNetworks_iff.mp hC_sup, fun u w ↦ ⟨fun p₁ p₂ ↦ ?_⟩⟩
  have hacyc : fig3SupportC.IsAcyclic := (mem_supportNetworks_iff.mp hC_sup).isAcyclic
  have hfc : fig3SupportC = ofArcList fig3SupportCArcs := rfl
  have hin1 : ∀ v : Fin 13, v ≠ 9 → fig3SupportC.inDegree v ≤ 1 := fun v hv ↦ by
    have hc : (v == 9 || decide (listInDeg fig3SupportCArcs v ≤ 1)) = true :=
      List.all_eq_true.mp (by decide : (List.finRange 13).all
        (fun x ↦ x == 9 || decide (listInDeg fig3SupportCArcs x ≤ 1)) = true)
        v (List.mem_finRange v)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rw [hfc, inDegree_ofArcList hndC]
    exact hc.resolve_left hv
  have hwalk_eq : ∀ {a₁ a₂ b : Fin 13} (q₁ : TauCeti.ArrowWalk fig3SupportC.AdjHom a₁ b)
      (q₂ : TauCeti.ArrowWalk fig3SupportC.AdjHom a₂ b),
      (∀ z ∈ q₁.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
      (∀ z ∈ q₂.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
      a₁ ∉ subdivisionSet fig3SupportC → a₂ ∉ subdivisionSet fig3SupportC → a₁ = a₂ := by
    intro a₁ a₂ b q₁ q₂ hsub₁ hsub₂ ha₁ ha₂
    have heq := (existsUnique_prefix_walk hacyc b).unique
      (y₁ := ⟨⟨a₁, mem_smoothedSet_iff.mpr ha₁⟩, q₁⟩)
      (y₂ := ⟨⟨a₂, mem_smoothedSet_iff.mpr ha₂⟩, q₂⟩) hsub₁ hsub₂
    exact congrArg Subtype.val (Sigma.mk.inj_iff.mp heq).1
  have hwalk_same : ∀ {a b : Fin 13} (q₁ q₂ : TauCeti.ArrowWalk fig3SupportC.AdjHom a b),
      (∀ z ∈ q₁.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
      (∀ z ∈ q₂.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
      a ∉ subdivisionSet fig3SupportC → q₁ = q₂ := by
    intro a b q₁ q₂ hsub₁ hsub₂ ha
    have heq := (existsUnique_prefix_walk hacyc b).unique
      (y₁ := ⟨⟨a, mem_smoothedSet_iff.mpr ha⟩, q₁⟩)
      (y₂ := ⟨⟨a, mem_smoothedSet_iff.mpr ha⟩, q₂⟩) hsub₁ hsub₂
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  obtain ⟨x₁, r₁, e₁, hp₁_eq⟩ := arrowWalk_eq_cons_of_length_pos p₁.walk p₁.one_le_length
  obtain ⟨x₂, r₂, e₂, hp₂_eq⟩ := arrowWalk_eq_cons_of_length_pos p₂.walk p₂.one_le_length
  have hr₁_sub : ∀ z ∈ r₁.vertices.tail, z ∈ subdivisionSet fig3SupportC := by
    have h := p₁.mem_subdivisionSet; rwa [hp₁_eq, vertices_tail_dropLast_cons] at h
  have hr₂_sub : ∀ z ∈ r₂.vertices.tail, z ∈ subdivisionSet fig3SupportC := by
    have h := p₂.mem_subdivisionSet; rwa [hp₂_eq, vertices_tail_dropLast_cons] at h
  by_cases hw9 : w.1 = 9
  · have hadj1 : (x₁, (9 : Fin 13)) ∈ fig3SupportCArcs := hw9 ▸ e₁.down
    have hadj2 : (x₂, (9 : Fin 13)) ∈ fig3SupportCArcs := hw9 ▸ e₂.down
    have hx_cases : ∀ x : Fin 13, (x, (9 : Fin 13)) ∈ fig3SupportCArcs → x = 6 ∨ x = 8 := by
      decide
    have h6_uniq : ∀ (a : Fin 13) (q : TauCeti.ArrowWalk fig3SupportC.AdjHom a 6),
        (∀ z ∈ q.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
        a ∉ subdivisionSet fig3SupportC → a = 1 := fun a q hq ha ↦ by
      let st : ∀ x y : Fin 13, (x, y) ∈ fig3SupportCArcs → fig3SupportC.AdjHom x y :=
        fun _ _ h ↦ ⟨h⟩
      let q6 : TauCeti.ArrowWalk fig3SupportC.AdjHom 1 6 :=
        (((TauCeti.ArrowWalk.nil 1).cons (st 1 4 (by decide))).cons (st 4 5 (by decide))).cons
          (st 5 6 (by decide))
      have hq6 : ∀ z ∈ q6.vertices.tail, z ∈ subdivisionSet fig3SupportC := by
        intro z hz
        have hmem : z = 4 ∨ z = 5 ∨ z = 6 := by
          simpa [q6, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] using hz
        have hok : ∀ t : Fin 13, t = 4 ∨ t = 5 ∨ t = 6 →
            listInDeg fig3SupportCArcs t = 1 ∧ listOutDeg fig3SupportCArcs t = 1 := by
          rintro t (rfl | rfl | rfl) <;> decide
        rw [mem_subdivisionSet_iff, hfc, inDegree_ofArcList hndC, outDegree_ofArcList hndC]
        exact hok z hmem
      have h1ns : (1 : Fin 13) ∉ subdivisionSet fig3SupportC := by
        rw [mem_subdivisionSet_iff, hfc, outDegree_ofArcList hndC]
        intro h; exact absurd h.2 (by decide)
      exact hwalk_eq q q6 hq hq6 ha h1ns
    have h8_uniq : ∀ (a : Fin 13) (q : TauCeti.ArrowWalk fig3SupportC.AdjHom a 8),
        (∀ z ∈ q.vertices.tail, z ∈ subdivisionSet fig3SupportC) →
        a ∉ subdivisionSet fig3SupportC → a = 2 := fun a q hq ha ↦ by
      let st : ∀ x y : Fin 13, (x, y) ∈ fig3SupportCArcs → fig3SupportC.AdjHom x y :=
        fun _ _ h ↦ ⟨h⟩
      let q8 : TauCeti.ArrowWalk fig3SupportC.AdjHom 2 8 :=
        ((TauCeti.ArrowWalk.nil 2).cons (st 2 7 (by decide))).cons (st 7 8 (by decide))
      have hq8 : ∀ z ∈ q8.vertices.tail, z ∈ subdivisionSet fig3SupportC := by
        intro z hz
        have hmem : z = 7 ∨ z = 8 := by
          simpa [q8, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] using hz
        have hok : ∀ t : Fin 13, t = 7 ∨ t = 8 →
            listInDeg fig3SupportCArcs t = 1 ∧ listOutDeg fig3SupportCArcs t = 1 := by
          rintro t (rfl | rfl) <;> decide
        rw [mem_subdivisionSet_iff, hfc, inDegree_ofArcList hndC, outDegree_ofArcList hndC]
        exact hok z hmem
      have h2ns : (2 : Fin 13) ∉ subdivisionSet fig3SupportC := by
        rw [mem_subdivisionSet_iff, hfc, outDegree_ofArcList hndC]
        intro h; exact absurd h.2 (by decide)
      exact hwalk_eq q q8 hq hq8 ha h2ns
    rcases hx_cases x₁ hadj1 with rfl | rfl <;> rcases hx_cases x₂ hadj2 with rfl | rfl
    · have hr_eq := hwalk_same r₁ r₂ hr₁_sub hr₂_sub (mem_smoothedSet_iff.mp u.2)
      have he_eq : e₁ = e₂ := by cases e₁; cases e₂; rfl
      exact SmoothedPath.ext (by rw [hp₁_eq, hp₂_eq, hr_eq, he_eq])
    · have hu1 := h6_uniq u.1 r₁ hr₁_sub (mem_smoothedSet_iff.mp u.2)
      have hu2 := h8_uniq u.1 r₂ hr₂_sub (mem_smoothedSet_iff.mp u.2)
      exact absurd (hu1.symm.trans hu2) (by decide)
    · have hu1 := h8_uniq u.1 r₁ hr₁_sub (mem_smoothedSet_iff.mp u.2)
      have hu2 := h6_uniq u.1 r₂ hr₂_sub (mem_smoothedSet_iff.mp u.2)
      exact absurd (hu1.symm.trans hu2) (by decide)
    · have hr_eq := hwalk_same r₁ r₂ hr₁_sub hr₂_sub (mem_smoothedSet_iff.mp u.2)
      have he_eq : e₁ = e₂ := by cases e₁; cases e₂; rfl
      exact SmoothedPath.ext (by rw [hp₁_eq, hp₂_eq, hr_eq, he_eq])
  · have hx_eq : x₁ = x₂ := by
      by_contra hne
      have h2 : 2 ≤ fig3SupportC.inDegree w.1 := by
        rw [inDegree_def, ← Set.ncard_pair hne]
        exact Set.ncard_le_ncard (fun z hz ↦ by rcases hz with rfl | rfl; exacts [e₁.down, e₂.down])
          (Set.toFinite _)
      have := hin1 w.1 hw9; omega
    subst hx_eq
    have hr_eq := hwalk_same r₁ r₂ hr₁_sub hr₂_sub (mem_smoothedSet_iff.mp u.2)
    have he_eq : e₁ = e₂ := by cases e₁; cases e₂; rfl
    exact SmoothedPath.ext (by rw [hp₁_eq, hp₂_eq, hr_eq, he_eq])

end Figure3

/-! ### 5. Figure 4: Suboptimality of Minimum-Reticulation Support Networks for Level -/

section Figure4

private def fig4Arcs : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (4, 3), (4, 5), (3, 6), (5, 6), (5, 14), (6, 7),
   (7, 8), (7, 9), (8, 10), (8, 17), (9, 10), (10, 17), (17, 19),
   (2, 11), (2, 13), (11, 12), (11, 13), (12, 9), (12, 14), (13, 15),
   (14, 16), (15, 16), (15, 18), (16, 18), (18, 20)]

private def fig4SupportOptArcs : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (4, 5), (3, 6), (5, 6), (6, 7),
   (7, 8), (7, 9), (8, 17), (9, 10), (10, 17), (17, 19),
   (2, 11), (2, 13), (11, 12), (12, 14), (13, 15),
   (14, 16), (15, 18), (16, 18), (18, 20)]

private def fig4SupportMinArcs : List (Fin 21 × Fin 21) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (4, 5), (3, 6), (5, 14), (6, 7),
   (7, 8), (8, 17), (9, 10), (10, 17), (17, 19),
   (2, 11), (2, 13), (11, 12), (12, 9), (13, 15),
   (14, 16), (16, 18), (15, 18), (18, 20)]

private def fig4Rank (v : Fin 21) : ℕ :=
  match v.1 with
  | 3 => 4 | 4 => 3 | 9 => 11 | 10 => 12 | 11 => 9 | 12 => 10 | k => k

/-- A 21-vertex, 29-arc rooted binary phylogenetic network where minimum-reticulation support
networks fail to achieve `baseLevel`. -/
def fig4Network : Digraph (Fin 21) := ofArcList fig4Arcs

/-- Optimal-level minimal support network (`r = 3`, `level = 1`) in `ℬ_N \ 𝒞_N` for
`fig4Network`. -/
def fig4SupportOpt : Digraph (Fin 21) := ofArcList fig4SupportOptArcs

/-- A 2-reticulation minimum support network (`22` arcs) of `fig4Network` (`level = 2`). -/
def fig4SupportMin : Digraph (Fin 21) := ofArcList fig4SupportMinArcs

/-- `fig4Network` is a rooted binary phylogenetic network. -/
theorem fig4Network_isNetwork : IsRootedBinaryPhylogeneticNetwork fig4Network :=
  isRootedBinaryPhylogeneticNetwork_of_check_with (n := 21) (rank := fig4Rank) (arcs := fig4Arcs)
    (by decide)

private lemma fig4_wFence_retics {G : Digraph (Fin 21)} (hG : IsSupportNetwork fig4Network G) :
    (IsReticulation G 10 ∨ IsReticulation G 17) ∧
      (IsReticulation G 16 ∨ IsReticulation G 18) := by
  have hN := fig4Network_isNetwork; have hnodup : fig4Arcs.Nodup := by decide
  let mk (u v : Fin 21) (h1 : (u, v) ∈ fig4Arcs) (h2 : listOutDeg fig4Arcs u = 1) :=
    forcedArc_of_outDeg_one hnodup hN hG h1 h2
  have h910 := mk 9 10 (by decide) (by decide)
  have h1017 := mk 10 17 (by decide) (by decide)
  have h1416 := mk 14 16 (by decide) (by decide)
  have h1618 := mk 16 18 (by decide) (by decide)
  have hAA := isAAdmissible_iff.mp (hG.isAAdmissible_arcSet hN)
  have hb8 := (hAA.2.2.1 8 10 17 (by change (8, 10) ∈ fig4Arcs; decide)
    (by change (8, 17) ∈ fig4Arcs; decide) (by decide))
  have hb15 := (hAA.2.2.1 15 16 18 (by change (15, 16) ∈ fig4Arcs; decide)
    (by change (15, 18) ∈ fig4Arcs; decide) (by decide))
  refine ⟨hb8.elim (fun h ↦ .inl (isReticulation_of_two_in_adj hN hG (by decide) h h910))
      (fun h ↦ .inr (isReticulation_of_two_in_adj hN hG (by decide) h h1017)),
    hb15.elim (fun h ↦ .inl (isReticulation_of_two_in_adj hN hG (by decide) h h1416))
      (fun h ↦ .inr (isReticulation_of_two_in_adj hN hG (by decide) h h1618))⟩

/-- `fig4SupportOpt` belongs to `minimalSupportNetworks fig4Network \ minimumSupportNetworks
fig4Network`. -/
theorem fig4SupportOpt_mem_minimalSupportNetworks :
    fig4SupportOpt ∈ minimalSupportNetworks fig4Network ∧
      fig4SupportOpt ∉ minimumSupportNetworks fig4Network := by
  have hN := fig4Network_isNetwork; have hnodup : fig4Arcs.Nodup := by decide
  have hr : hN.root.1 = 0 := root_val_eq_zero_of_check_with (rank := fig4Rank) (by decide) hN
  refine ⟨mem_minimalSupportNetworks_of_check hnodup hN hr
      (gArcs := fig4SupportOptArcs) (by decide) (by decide), fun hm ↦ ?_⟩
  have hle := (mem_minimumSupportNetworks_iff.mp hm).2 fig4SupportMin (mem_supportNetworks_iff.mp
    (mem_supportNetworks_of_check hnodup hN hr (gArcs := fig4SupportMinArcs) (by decide)))
  have ha1 : fig4SupportOpt.arcCount = 23 := (arcCount_eq rfl (by decide)).trans (by decide)
  have ha2 : fig4SupportMin.arcCount = 22 := (arcCount_eq rfl (by decide)).trans (by decide)
  omega

/-- `fig4SupportOpt` has `reticulationCount = 3` and `level = 1`. -/
theorem fig4SupportOpt_reticulationCount_and_level :
    reticulationCount fig4SupportOpt = 3 ∧ level fig4SupportOpt = 1 := by
  have hnodup : fig4SupportOptArcs.Nodup := by decide
  let S₁ : Finset (Fin 21) := {1, 3, 4, 5, 6, 7, 8, 9, 10, 17, 19}
  let S₂ : Finset (Fin 21) := {7, 8, 9, 10, 17, 19}
  have c1 : ¬ TwoEdgeConn fig4SupportOpt 6 18 :=
    not_twoEdgeConn_of_cut_check rfl (a := 0) (b := 1) S₁ (by decide) (by decide) (by decide)
  have c2 : ¬ TwoEdgeConn fig4SupportOpt 17 18 :=
    not_twoEdgeConn_of_cut_check rfl (a := 0) (b := 1) S₁ (by decide) (by decide) (by decide)
  have c3 : ¬ TwoEdgeConn fig4SupportOpt 17 6 :=
    not_twoEdgeConn_of_cut_check rfl (a := 6) (b := 7) S₂ (by decide) (by decide) (by decide)
  refine ⟨(reticulationCount_eq rfl hnodup).trans (by decide),
    level_eq_one_of_rets rfl hnodup (r₀ := 6) (by decide) (rets := [6, 17, 18]) (by decide)
      fun u hu v hv hne ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (first
    | exact absurd rfl hne | exact c1 | exact c2 | exact c3
    | exact fun h ↦ c1 h.symm | exact fun h ↦ c2 h.symm | exact fun h ↦ c3 h.symm)

/-- The base level of `fig4Network` equals `1`. -/
theorem fig4Network_baseLevel : baseLevel fig4Network = 1 := by
  have hN := fig4Network_isNetwork
  have hle1 : baseLevel fig4Network ≤ 1 := (baseLevel_le_level_of_isSupportNetwork
    (mem_supportNetworks_iff.mp (minimalSupportNetworks_subset_supportNetworks fig4Network
      fig4SupportOpt_mem_minimalSupportNetworks.1))).trans_eq
    fig4SupportOpt_reticulationCount_and_level.2
  have hntb : ¬ IsTreeBased fig4Network := by
    rw [← baseTier_eq_zero_iff_isTreeBased hN]; intro h0
    have hge1 : 1 ≤ baseTier fig4Network := by
      rw [baseTier_def]
      refine le_csInf ⟨_, fig4Network, mem_supportNetworks_iff.mpr hN.self_isSupportNetwork, rfl⟩ ?_
      rintro _ ⟨G, hG, rfl⟩; rw [reticulationCount_def]
      rcases (fig4_wFence_retics (mem_supportNetworks_iff.mp hG)).1 with hr10 | hr17
      · exact Finset.card_pos.mpr ⟨10, mem_reticulationFinset_iff.mpr hr10⟩
      · exact Finset.card_pos.mpr ⟨17, mem_reticulationFinset_iff.mpr hr17⟩
    omega
  exact le_antisymm hle1 (Nat.pos_of_ne_zero (mt (baseLevel_eq_zero_iff_isTreeBased hN).mp hntb))

/-- Every minimum support network `G ∈ 𝒞_{fig4Network}` has `reticulationCount G = 2` and
`level G = 2` (exceeding `baseLevel fig4Network = 1`). -/
theorem fig4Network_forall_minimumSupportNetworks :
    ∀ G ∈ minimumSupportNetworks fig4Network, reticulationCount G = 2 ∧ level G = 2 := by
  intro G hGm
  have hN := fig4Network_isNetwork; have hnodup : fig4Arcs.Nodup := by decide
  have hr : hN.root.1 = 0 := root_val_eq_zero_of_check_with (rank := fig4Rank) (by decide) hN
  obtain ⟨hGs, hmin⟩ := mem_minimumSupportNetworks_iff.mp hGm
  have hG_arc : G.arcCount ≤ 22 := by
    have := hmin fig4SupportMin (mem_supportNetworks_iff.mp
      (mem_supportNetworks_of_check hnodup hN hr (gArcs := fig4SupportMinArcs) (by decide)))
    have h22 : fig4SupportMin.arcCount = 22 := (arcCount_eq rfl (by decide)).trans (by decide)
    omega
  have hhand := hGs.reticulationCount_add_card_eq_arcCount_add_one hN
  rw [Fintype.card_fin] at hhand
  obtain ⟨hL_ret, hR_ret⟩ := fig4_wFence_retics hGs
  obtain ⟨rL, hrL_mem, hrL_ret⟩ : ∃ rL : Fin 21, (rL = 10 ∨ rL = 17) ∧ IsReticulation G rL :=
    hL_ret.elim (fun h ↦ ⟨10, .inl rfl, h⟩) (fun h ↦ ⟨17, .inr rfl, h⟩)
  obtain ⟨rR, hrR_mem, hrR_ret⟩ : ∃ rR : Fin 21, (rR = 16 ∨ rR = 18) ∧ IsReticulation G rR :=
    hR_ret.elim (fun h ↦ ⟨16, .inl rfl, h⟩) (fun h ↦ ⟨18, .inr rfl, h⟩)
  have hne_LR : rL ≠ rR := by
    rcases hrL_mem with rfl | rfl <;> rcases hrR_mem with rfl | rfl <;> decide
  have hsub_ret : ({rL, rR} : Finset (Fin 21)) ⊆ reticulationFinset G := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_reticulationFinset_iff] at hz ⊢
    rcases hz with rfl | rfl <;> assumption
  have hret_eq2 : reticulationCount G = 2 := by
    have hge := Finset.card_le_card hsub_ret
    rw [Finset.card_pair hne_LR, ← reticulationCount_def] at hge; omega
  have hret_fin : reticulationFinset G = {rL, rR} := (Finset.eq_of_subset_of_card_le hsub_ret
    (by rw [Finset.card_pair hne_LR, ← reticulationCount_def, hret_eq2])).symm
  have hnot_ret : ∀ v : Fin 21, v ≠ 10 → v ≠ 17 → v ≠ 16 → v ≠ 18 →
      v ∉ reticulationFinset G := fun v h10 h17 h16 h18 hv ↦ by
    rw [hret_fin, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> [rcases hrL_mem with rfl | rfl; rcases hrR_mem with rfl | rfl] <;>
      contradiction
  have aI : ∀ u v : Fin 21, (decide ((u, v) ∈ fig4Arcs) && (listInDeg fig4Arcs v == 1)) = true →
      G.Adj u v := fun u v h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact forcedArc_of_inDeg_one hnodup hN hGs h.1 h.2
  have aO : ∀ u v : Fin 21, (decide ((u, v) ∈ fig4Arcs) && (listOutDeg fig4Arcs u == 1)) = true →
      G.Adj u v := fun u v h ↦ by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact forcedArc_of_outDeg_one hnodup hN hGs h.1 h.2
  have h56_not : ¬ G.Adj 5 6 := fun h56 ↦ hnot_ret 6 (by decide) (by decide) (by decide) (by decide)
    (mem_reticulationFinset_iff.mpr (isReticulation_of_two_in_adj hN hGs (by decide)
      (aO 3 6 (by decide)) h56))
  have h514 : G.Adj 5 14 := ((isAAdmissible_iff.mp (hGs.isAAdmissible_arcSet hN)).2.2.1 5 6 14
    (by change (5, 6) ∈ fig4Arcs; decide) (by change (5, 14) ∈ fig4Arcs; decide)
    (by decide)).resolve_left h56_not
  have h1214_not : ¬ G.Adj 12 14 := fun h1214 ↦
    hnot_ret 14 (by decide) (by decide) (by decide) (by decide) (mem_reticulationFinset_iff.mpr
      (isReticulation_of_two_in_adj hN hGs (by decide) h514 h1214))
  have h129 : G.Adj 12 9 := ((isAAdmissible_iff.mp (hGs.isAAdmissible_arcSet hN)).2.2.1 12 14 9
    (by change (12, 14) ∈ fig4Arcs; decide) (by change (12, 9) ∈ fig4Arcs; decide)
    (by decide)).resolve_left h1214_not
  have h79_not : ¬ G.Adj 7 9 := fun h79 ↦
    hnot_ret 9 (by decide) (by decide) (by decide) (by decide) (mem_reticulationFinset_iff.mpr
      (isReticulation_of_two_in_adj hN hGs (by decide) h129 h79))
  have h78 : G.Adj 7 8 := ((isAAdmissible_iff.mp (hGs.isAAdmissible_arcSet hN)).2.2.1 7 9 8
    (by change (7, 9) ∈ fig4Arcs; decide) (by change (7, 8) ∈ fig4Arcs; decide)
    (by decide)).resolve_left h79_not
  have hb3 := branch_in_of_inDeg_two hN hGs (u₁ := 1) (u₂ := 4) (v := 3)
    (by decide) (by decide) (by decide)
  have hb13 := branch_in_of_inDeg_two hN hGs (u₁ := 2) (u₂ := 11) (v := 13)
    (by decide) (by decide) (by decide)
  have h8_ret : G.Adj 8 rL := by
    rcases hrL_mem with rfl | rfl
    · by_contra h810
      have h10_1 : G.inDegree 10 ≤ 1 := by
        have hsub_in : G.inNeighborSet 10 ⊆ {9} := fun x hx ↦ by
          have hxN : (x, (10 : Fin 21)) ∈ fig4Arcs := hGs.le hx
          have hcases : ∀ y : Fin 21, (y, (10 : Fin 21)) ∈ fig4Arcs → y = 8 ∨ y = 9 := by decide
          rcases hcases x hxN with rfl | rfl
          · exact absurd hx h810
          · rfl
        rw [inDegree_def]
        exact (Set.ncard_le_ncard hsub_in (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      have := (isReticulation_iff.mp hrL_ret).1; omega
    · by_contra h817
      have h17_1 : G.inDegree 17 ≤ 1 := by
        have hsub_in : G.inNeighborSet 17 ⊆ {10} := fun x hx ↦ by
          have hxN : (x, (17 : Fin 21)) ∈ fig4Arcs := hGs.le hx
          have hcases : ∀ y : Fin 21, (y, (17 : Fin 21)) ∈ fig4Arcs → y = 8 ∨ y = 10 := by decide
          rcases hcases x hxN with rfl | rfl
          · exact absurd hx h817
          · rfl
        rw [inDegree_def]
        exact (Set.ncard_le_ncard hsub_in (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      have := (isReticulation_iff.mp hrL_ret).1; omega
  have h15_ret : G.Adj 15 rR := by
    rcases hrR_mem with rfl | rfl
    · by_contra h1516
      have h16_1 : G.inDegree 16 ≤ 1 := by
        have hsub_in : G.inNeighborSet 16 ⊆ {14} := fun x hx ↦ by
          have hxN : (x, (16 : Fin 21)) ∈ fig4Arcs := hGs.le hx
          have hcases : ∀ y : Fin 21, (y, (16 : Fin 21)) ∈ fig4Arcs → y = 14 ∨ y = 15 := by decide
          rcases hcases x hxN with rfl | rfl
          · rfl
          · exact absurd hx h1516
        rw [inDegree_def]
        exact (Set.ncard_le_ncard hsub_in (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      have := (isReticulation_iff.mp hrR_ret).1; omega
    · by_contra h1518
      have h18_1 : G.inDegree 18 ≤ 1 := by
        have hsub_in : G.inNeighborSet 18 ⊆ {16} := fun x hx ↦ by
          have hxN : (x, (18 : Fin 21)) ∈ fig4Arcs := hGs.le hx
          have hcases : ∀ y : Fin 21, (y, (18 : Fin 21)) ∈ fig4Arcs → y = 15 ∨ y = 16 := by decide
          rcases hcases x hxN with rfl | rfl
          · exact absurd hx h1518
          · rfl
        rw [inDegree_def]
        exact (Set.ncard_le_ncard hsub_in (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      have := (isReticulation_iff.mp hrR_ret).1; omega
  have hconn : TwoEdgeConn G rL rR := by
    rw [twoEdgeConn_iff]; intro e
    let E₁ : Finset (Sym2 (Fin 21)) := {s(8, 10), s(8, 17), s(7, 8), s(6, 7), s(3, 6),
      s(1, 3), s(4, 3), s(1, 4), s(4, 5), s(5, 14), s(14, 16), s(16, 18)}
    let E₂ : Finset (Sym2 (Fin 21)) := {s(10, 17), s(9, 10), s(12, 9), s(11, 12),
      s(2, 11), s(2, 13), s(11, 13), s(13, 15), s(15, 16), s(15, 18)}
    have hdisj : Disjoint E₁ E₂ := by decide
    by_cases he1 : e ∉ E₁
    · have st : ∀ a b : Fin 21, G.Adj a b → (decide (a ≠ b) && decide (s(a, b) ∈ E₁)) = true →
          (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable a b := fun a b hab h ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact reachable_deleteEdges_of_adj hab h.1 fun heq ↦ he1 (heq ▸ h.2)
      have r31 := hb3.elim
        (fun h ↦ (st 1 3 h (by decide)).symm)
        (fun h ↦ (st 4 3 h (by decide)).symm.trans (st 1 4 (aI 1 4 (by decide)) (by decide)).symm)
      have r114 := (st 1 4 (aI 1 4 (by decide)) (by decide)).trans
        ((st 4 5 (aI 4 5 (by decide)) (by decide)).trans (st 5 14 h514 (by decide)))
      have r14R : (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable 14 rR := by
        rcases hrR_mem with rfl | rfl
        · exact st 14 16 (aO 14 16 (by decide)) (by decide)
        · exact (st 14 16 (aO 14 16 (by decide)) (by decide)).trans
            (st 16 18 (aO 16 18 (by decide)) (by decide))
      have hr8 : (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable rL 8 := by
        rcases hrL_mem with rfl | rfl
        · exact (st 8 10 h8_ret (by decide)).symm
        · exact (st 8 17 h8_ret (by decide)).symm
      exact hr8.trans ((st 7 8 h78 (by decide)).symm.trans
        ((st 6 7 (aO 6 7 (by decide)) (by decide)).symm.trans
          ((st 3 6 (aO 3 6 (by decide)) (by decide)).symm.trans (r31.trans (r114.trans r14R)))))
    · have he2 : e ∉ E₂ := Finset.disjoint_left.mp hdisj (not_not.mp he1)
      have st : ∀ a b : Fin 21, G.Adj a b → (decide (a ≠ b) && decide (s(a, b) ∈ E₂)) = true →
          (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable a b := fun a b hab h ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact reachable_deleteEdges_of_adj hab h.1 fun heq ↦ he2 (heq ▸ h.2)
      have rL9 : (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable rL 9 := by
        rcases hrL_mem with rfl | rfl
        · exact (st 9 10 (aO 9 10 (by decide)) (by decide)).symm
        · exact (st 10 17 (aO 10 17 (by decide)) (by decide)).symm.trans
            (st 9 10 (aO 9 10 (by decide)) (by decide)).symm
      have r1113 := hb13.elim
        (fun h ↦ (st 2 11 (aI 2 11 (by decide)) (by decide)).symm.trans (st 2 13 h (by decide)))
        (fun h ↦ st 11 13 h (by decide))
      have r15R : (G.toSimpleGraphInclusive.deleteEdges {e}).Reachable 15 rR := by
        rcases hrR_mem with rfl | rfl
        · exact st 15 16 h15_ret (by decide)
        · exact st 15 18 h15_ret (by decide)
      exact rL9.trans ((st 12 9 h129 (by decide)).symm.trans
        ((st 11 12 (aI 11 12 (by decide)) (by decide)).symm.trans
          (r1113.trans ((st 13 15 (aI 13 15 (by decide)) (by decide)).trans r15R))))
  have h2_le_lev : 2 ≤ level G := by
    have hsubB : ({rL, rR} : Set (Fin 21)) ⊆
        {v | v ∈ (blockOf G rL).verts ∧ IsReticulation G v} := by
      rintro z (rfl | rfl)
      · exact ⟨self_mem_verts_blockOf G _, hrL_ret⟩
      · exact ⟨mem_verts_blockOf_iff.mpr hconn, hrR_ret⟩
    have hblk : 2 ≤ blockReticulationCount G (blockOf G rL) := by
      rw [blockReticulationCount_eq_ncard]
      simpa [Set.ncard_pair hne_LR] using Set.ncard_le_ncard hsubB (Set.toFinite _)
    exact hblk.trans (isBlock_blockOf G rL).blockReticulationCount_le_level
  exact ⟨hret_eq2, le_antisymm ((level_le_reticulationCount G).trans_eq hret_eq2) h2_le_lev⟩

private def fig4OutList (u : Fin 21) : List (Fin 21) :=
  (fig4Arcs.filter (fun e ↦ e.1 == u)).map Prod.snd

/-- Explicit outgoing neighbor list vector for `fig4Network` indexed by `Fin 21`. -/
def fig4OutNbrs : Vector (List (Fin 21)) 21 := Vector.ofFn fig4OutList

/-- Each outgoing neighbor list in `fig4OutNbrs` is duplicate-free. -/
theorem fig4OutNbrs_nodup (u : Fin 21) : (fig4OutNbrs[u]).Nodup := by
  have hn : fig4Arcs.Nodup := by decide
  change (fig4OutNbrs[u.1]).Nodup
  rw [fig4OutNbrs, Vector.getElem_ofFn]
  simp only [fig4OutList, Fin.eta]
  exact (hn.filter _).map_on fun e₁ h₁ e₂ h₂ h ↦ by
    rw [List.mem_filter, beq_iff_eq] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h

/-- Membership in `fig4OutNbrs[u]` characterizes directed adjacency in `fig4Network`. -/
theorem mem_fig4OutNbrs_iff (u v : Fin 21) : v ∈ fig4OutNbrs[u] ↔ fig4Network.Adj u v := by
  change v ∈ fig4OutNbrs[u.1] ↔ (u, v) ∈ fig4Arcs
  rw [fig4OutNbrs, Vector.getElem_ofFn]
  dsimp only [fig4OutList, Fin.eta]
  rw [List.mem_map]
  simp only [List.mem_filter, beq_iff_eq]
  exact ⟨by rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact h, fun h ↦ ⟨(u, v), ⟨h, rfl⟩, rfl⟩⟩

end Figure4

/-! ### 6. Formalization Note Counterexamples -/

section FormalizationNotes

private def almostBinaryArcs : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 5)]

/-- The `(2, 2)` almost-binary phylogenetic network on `Fin 6` refuting
`r(N) = |E(N)| - |V(N)| + 1` when degree-`(2, 2)` internal vertices are permitted. -/
def almostBinaryCounterexample : Digraph (Fin 6) := ofArcList almostBinaryArcs

/-- `almostBinaryCounterexample` is an almost-binary phylogenetic network with
`r = 1 ≠ 2 = tier`. -/
theorem almostBinaryCounterexample_reticulationCount_ne_tier :
    IsAlmostBinaryPhylogeneticNetwork almostBinaryCounterexample ∧
    reticulationCount almostBinaryCounterexample = 1 ∧
    tier almostBinaryCounterexample = 2 ∧
    reticulationCount almostBinaryCounterexample ≠ tier almostBinaryCounterexample := by
  have hnodup : almostBinaryArcs.Nodup := by decide
  have h1 : reticulationCount almostBinaryCounterexample = 1 :=
    (reticulationCount_eq rfl hnodup).trans (by decide)
  have h2 : tier almostBinaryCounterexample = 2 := by
    rw [tier_def, (arcCount_eq rfl hnodup : almostBinaryCounterexample.arcCount = _),
      Fintype.card_fin]; decide
  exact ⟨isAlmostBinaryPhylogeneticNetwork_of_check (n := 6) (arcs := almostBinaryArcs)
    (by decide), h1, h2, by omega⟩

/-- Rooted binary caterpillar tree on `2 * k + 1` vertices with `k + 1` leaves (`1 ≤ k`). -/
def caterpillarTree (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  Adj u v := ∃ i < k, u.1 = 2 * i ∧ (v.1 = 2 * i + 1 ∨ v.1 = 2 * i + 2)

/-- Unapplied definitional equality for `caterpillarTree`. -/
lemma caterpillarTree_def (k : ℕ) :
    caterpillarTree k =
      ⟨fun u v ↦ ∃ i < k, u.1 = 2 * i ∧ (v.1 = 2 * i + 1 ∨ v.1 = 2 * i + 2)⟩ := by rfl

/-- Adjacency characterization for `caterpillarTree`. -/
@[simp, grind =] theorem caterpillarTree_adj (k : ℕ) (u v : Fin (2 * k + 1)) :
    (caterpillarTree k).Adj u v ↔
      ∃ i < k, u.1 = 2 * i ∧ (v.1 = 2 * i + 1 ∨ v.1 = 2 * i + 2) := .rfl

private lemma caterpillarTree_inDegree_zero {k : ℕ} :
    (caterpillarTree k).inDegree (0 : Fin (2 * k + 1)) = 0 := by
  rw [inDegree_def, show (caterpillarTree k).inNeighborSet 0 = ∅ from by
    ext u; simp only [mem_inNeighborSet_iff, caterpillarTree_adj, Set.mem_empty_iff_false,
      iff_false]; rintro ⟨i, _, _, h | h⟩ <;> simp only [Fin.val_zero] at h <;> omega,
    Set.ncard_empty]

private lemma caterpillarTree_inDegree_of_ne_zero {k : ℕ} {v : Fin (2 * k + 1)} (hv : v.1 ≠ 0) :
    (caterpillarTree k).inDegree v = 1 := by
  let u₀ : Fin (2 * k + 1) := ⟨2 * ((v.1 - 1) / 2), by omega⟩
  rw [inDegree_def, show (caterpillarTree k).inNeighborSet v = {u₀} from by
    ext u; simp only [mem_inNeighborSet_iff, caterpillarTree_adj, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, _, hu, h | h⟩ <;> exact Fin.ext (by dsimp [u₀]; omega),
      by rintro rfl; exact ⟨(v.1 - 1) / 2, by omega, rfl, by omega⟩⟩, Set.ncard_singleton]

private lemma caterpillarTree_outDegree_even {k : ℕ} {u : Fin (2 * k + 1)}
    (he : u.1 % 2 = 0) (hlt : u.1 < 2 * k) : (caterpillarTree k).outDegree u = 2 := by
  let v₁ : Fin (2 * k + 1) := ⟨u.1 + 1, by omega⟩
  let v₂ : Fin (2 * k + 1) := ⟨u.1 + 2, by omega⟩
  rw [outDegree_def, show (caterpillarTree k).outNeighborSet u = {v₁, v₂} from by
    ext v; simp only [mem_outNeighborSet_iff, caterpillarTree_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨by rintro ⟨i, _, hu, h | h⟩ <;> [left; right] <;>
        exact Fin.ext (by dsimp [v₁, v₂]; omega),
      by rintro (rfl | rfl) <;> refine ⟨u.1 / 2, by omega, by omega, ?_⟩ <;>
        [exact .inl (by dsimp [v₁]; omega); exact .inr (by dsimp [v₂]; omega)]⟩,
    Set.ncard_pair (Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega))]

private lemma caterpillarTree_outDegree_leaf {k : ℕ} {u : Fin (2 * k + 1)}
    (hl : u.1 % 2 = 1 ∨ u.1 = 2 * k) : (caterpillarTree k).outDegree u = 0 := by
  rw [outDegree_def, show (caterpillarTree k).outNeighborSet u = ∅ from by
    ext v; simp only [mem_outNeighborSet_iff, caterpillarTree_adj, Set.mem_empty_iff_false,
      iff_false]; rintro ⟨i, hik, hu, _⟩; rcases hl with hodd | hlast <;> omega, Set.ncard_empty]

/-- For every `1 ≤ k`, `caterpillarTree k` is a rooted binary phylogenetic tree with
`arcCount = 2 * k` and `reticulationCount = 0`. -/
theorem caterpillarTree_isTree {k : ℕ} (hk : 1 ≤ k) :
    IsRootedBinaryPhylogeneticTree (caterpillarTree k) ∧
    (caterpillarTree k).arcCount = 2 * k ∧
    reticulationCount (caterpillarTree k) = 0 := by
  have hacyc : (caterpillarTree k).IsAcyclic := isAcyclic_of_lt fun u v huv ↦ by
    rw [caterpillarTree_adj] at huv; obtain ⟨_, _, hu, h | h⟩ := huv <;> omega
  let r₀ : Fin (2 * k + 1) := 0; let x₀ : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  have hr₀ : (caterpillarTree k).inDegree r₀ = 0 ∧
      ((caterpillarTree k).outDegree r₀ = 1 ∨ (caterpillarTree k).outDegree r₀ = 2) :=
    ⟨caterpillarTree_inDegree_zero,
      .inr (caterpillarTree_outDegree_even (u := r₀) (by simp [r₀]) (by simp [r₀]; omega))⟩
  have hN : IsRootedBinaryPhylogeneticNetwork (caterpillarTree k) := by
    rw [isRootedBinaryPhylogeneticNetwork_def, isRootedBinaryPhylogeneticNetworkOn_def]
    refine ⟨⟨x₀, mem_leafSet_iff.mpr (caterpillarTree_outDegree_leaf (.inr rfl))⟩, hacyc,
      ⟨r₀, hr₀, fun v hv ↦ by_contra fun hne ↦ by
        have := caterpillarTree_inDegree_of_ne_zero (k := k) fun h0 ↦
          hne (Fin.ext (h0.trans (Fin.val_zero _).symm)); omega⟩,
      ⟨rfl, fun x hx ↦ caterpillarTree_inDegree_of_ne_zero fun h0 ↦ by
        rw [(Fin.ext (h0.trans (Fin.val_zero _).symm) : x = r₀), mem_leafSet_iff] at hx; omega⟩,
      fun v hvX hnot ↦ ?_⟩
    have hv0 : v.1 ≠ 0 := fun h0 ↦
      hnot ((Fin.ext (h0.trans (Fin.val_zero _).symm) : v = r₀) ▸ hr₀)
    have hnl : ¬ (v.1 % 2 = 1 ∨ v.1 = 2 * k) := fun hl ↦
      hvX (mem_leafSet_iff.mpr (caterpillarTree_outDegree_leaf hl))
    exact .inl ⟨caterpillarTree_inDegree_of_ne_zero hv0,
      caterpillarTree_outDegree_even (by omega) (by omega)⟩
  have hret0 : reticulationCount (caterpillarTree k) = 0 := by
    rw [reticulationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv; rw [mem_reticulationFinset_iff, isReticulation_iff] at hv
    by_cases hv0 : v.1 = 0
    · rw [(Fin.ext (hv0.trans (Fin.val_zero _).symm) : v = r₀), hr₀.1] at hv; omega
    · rw [caterpillarTree_inDegree_of_ne_zero hv0] at hv; omega
  have harc : (caterpillarTree k).arcCount = 2 * k := by
    rw [← sum_inDegree_eq_arcCount, Fin.sum_univ_succ]
    simp [caterpillarTree_inDegree_zero, fun j : Fin (2 * k) ↦
      caterpillarTree_inDegree_of_ne_zero (k := k) (v := j.succ) (Nat.succ_ne_zero j.1)]
  exact ⟨(isRootedBinaryPhylogeneticTree_def _).mpr ⟨hN, hret0⟩, harc, hret0⟩

private lemma caterpillarTree_not_isTheta_of_one_lt {base : ℝ} (hb : 1 < base) :
    ¬ ((fun k : ℕ ↦ ((supportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ base ^ (caterpillarTree (k + 1)).arcCount) ∧
    ¬ ((fun k : ℕ ↦
        ((minimalSupportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ base ^ (caterpillarTree (k + 1)).arcCount) := by
  have ht := fun k ↦ caterpillarTree_isTree (k := k + 1) (by omega)
  have hnot :
      ¬ ((fun _ : ℕ ↦ (1 : ℝ)) =Θ[Filter.atTop] fun k : ℕ ↦ base ^ (2 * (k + 1))) := by
    intro hth; obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hth.2
    have htend : Filter.Tendsto (fun k : ℕ ↦ base ^ (2 * (k + 1))) Filter.atTop Filter.atTop :=
      Filter.Tendsto.congr (fun k ↦ (pow_mul base 2 (k + 1)).symm)
        ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (n := 2) hb (by decide))).comp
          (Filter.tendsto_add_atTop_nat 1))
    obtain ⟨k, hk1, hk2⟩ := (hc.and (htend.eventually_gt_atTop c)).exists
    have hnn : 0 ≤ base ^ (2 * (k + 1)) := pow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_one, mul_one] at hk1; linarith
  simp only [fun k ↦ (ht k).1.card_supportNetworks_eq_one.1,
    fun k ↦ (ht k).1.card_supportNetworks_eq_one.2.1, fun k ↦ (ht k).2.1, Nat.cast_one]
  exact ⟨hnot, hnot⟩

/-- Unconditional `= Θ(φ ^ |E|)` fails on the unbounded-trail caterpillar tree family
`caterpillarTree (k + 1)`, for both `supportNetworks` and `minimalSupportNetworks`. -/
theorem caterpillarTree_not_isTheta_goldenRatio :
    ¬ ((fun k : ℕ ↦ ((supportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ Real.goldenRatio ^ (caterpillarTree (k + 1)).arcCount) ∧
    ¬ ((fun k : ℕ ↦
        ((minimalSupportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ Real.goldenRatio ^ (caterpillarTree (k + 1)).arcCount) :=
  caterpillarTree_not_isTheta_of_one_lt Real.one_lt_goldenRatio

/-- Unconditional `= Θ(ψ ^ |E|)` fails on the unbounded-trail caterpillar tree family
`caterpillarTree (k + 1)`, for both `supportNetworks` and `minimalSupportNetworks`. -/
theorem caterpillarTree_not_isTheta_plasticNumber :
    ¬ ((fun k : ℕ ↦ ((supportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ Real.plasticNumber ^ (caterpillarTree (k + 1)).arcCount) ∧
    ¬ ((fun k : ℕ ↦
        ((minimalSupportNetworks (caterpillarTree (k + 1))).card : ℝ)) =Θ[Filter.atTop]
        fun k : ℕ ↦ Real.plasticNumber ^ (caterpillarTree (k + 1)).arcCount) :=
  caterpillarTree_not_isTheta_of_one_lt Real.one_lt_plasticNumber

end FormalizationNotes

end Papers.arxiv_2505_11947
