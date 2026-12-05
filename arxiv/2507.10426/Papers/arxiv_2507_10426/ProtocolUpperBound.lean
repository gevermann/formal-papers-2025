module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10426.GraphGadget
import CslibFrontier.Computability.Communication.FoolingSet

/-!
# Non-Binary Protocol Upper Bounds and Padded Gap Reduction (`main.tex:113-160, 192-197`)

Formalizes the protocol upper bound on `CC(f_G)` (`\npar 4`, `main.tex:113-140` and `fig1.pdf`) and
the exact padded communication-complexity gap (`\npar 5`, `main.tex:142-160`):

* `communicationComplexity_graphMatrix_le_of_isVertexCover` and
  `communicationComplexity_graphMatrix_le` (`main.tex:115-140`):
  `CC(f_G) ≤ ⌈log₂(n + 2|E| + κ(G))⌉ + 2`, proved via the explicit non-binary protocol tree
  `graphMultiaryProtocol` whose right subtree has `4|E|` leaves (`main.tex:125`) and whose left
  subtree has `2n + 4|E| + 2|C|` leaves (`main.tex:136`).
* Analysis of literal `paddedGraphMatrix G k = diag(f_G, Id_d)` (`main.tex:144-160`):
  * `paddedGraphMatrix_cc_ge_of_lt`: whenever `1 ≤ n` and `k < κ(G)`, `CC(f_G') ≥ ℓ + 3`;
  * `paddedGraphMatrix_cc_eq_of_gt`: whenever `1 ≤ n` and `κ(G) < k`, `CC(f_G') = ℓ + 2`;
  * `paddedGraphMatrix_k2_zero_counterexample` and `paddedGraphMatrix_k2_two_counterexample`:
    explicit `K₂` witnesses showing that the literal inequalities `k ≤ κ(G)` and `k > κ(G)` at
    `main.tex:159-160, 194-195` are transposed, and `paddedGraphMatrix_leftBranch_zero_row`
    exhibiting the additional all-zero row class on Bob's `0`-branch for the `d₁` rows of `Id_d`.
* Sharp unconditional repair `repairedPaddedGraphMatrix` (`pinnedIdentityMatrix` with
  `ℓ* = ⌈log₂(n + 2|E| + k + 1)⌉`):
  * `onePartitionNumber_repairedPaddedGraphMatrix_eq`:
    `χ₁(f_G^*) = 2^(ℓ* + 1) + κ(G) - k`;
  * `communicationComplexity_repairedPaddedGraphMatrix_eq_of_le`:
    if `κ(G) ≤ k`, then `CC(f_G^*) = ℓ* + 2`;
  * `communicationComplexity_repairedPaddedGraphMatrix_ge_of_gt`:
    if `κ(G) > k`, then `CC(f_G^*) ≥ ℓ* + 3`;
  * `minVertexCoverSize_le_iff_communicationComplexity_repairedPaddedGraphMatrix_le`:
    `κ(G) ≤ k ↔ CC(f_G^*) ≤ ℓ* + 2` unconditionally for every graph `G` and every `k : ℕ`.
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication

/-! ### Structure of `NFCV` and Alice's row classes (`main.tex:120-139` & `fig1.pdf`) -/

/-- Explicit enumeration of the `2|E|` columns in `NFCV` (`main.tex:120-122`). -/
private def nfcvColOf {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (p : OrderedEdge G × Fin 2) : GraphCol G :=
  if p.1.fst ∈ C then
    .inr (p.1, if p.2.val = 0 then 2 else 3)
  else
    .inr (p.1, if p.2.val = 0 then 0 else 1)

private theorem isNfcvCol_nfcvColOf {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (p : OrderedEdge G × Fin 2) :
    isNfcvCol C (nfcvColOf C p) = true := by
  rcases p with ⟨e, b⟩
  fin_cases b <;> by_cases h : e.fst ∈ C <;> simp [nfcvColOf, h]

/-- Equivalence `{y : GraphCol G // isNfcvCol C y = true} ≃ OrderedEdge G × Fin 2`
(`main.tex:122`). -/
public noncomputable def nfcvEquiv {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    {y : GraphCol G // isNfcvCol C y = true} ≃ OrderedEdge G × Fin 2 :=
  (Equiv.ofBijective (fun p ↦ ⟨nfcvColOf C p, isNfcvCol_nfcvColOf C p⟩)
    ⟨fun ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h ↦ by
      have hval := Subtype.ext_iff.mp h
      by_cases h1 : e₁.fst ∈ C <;> by_cases h2 : e₂.fst ∈ C <;>
        fin_cases b₁ <;> fin_cases b₂ <;> simp_all [nfcvColOf],
     fun ⟨y, hy⟩ ↦ by
      rcases y with w | ⟨e, c⟩
      · simp at hy
      · by_cases h : e.fst ∈ C
        · simp only [isNfcvCol_inr, h, ↓reduceIte, decide_eq_true_eq] at hy
          fin_cases c
          · simp at hy
          · simp at hy
          · exact ⟨(e, 0), Subtype.ext (by simp [nfcvColOf, h])⟩
          · exact ⟨(e, 1), Subtype.ext (by simp [nfcvColOf, h])⟩
          · simp at hy
        · simp only [isNfcvCol_inr, h, ↓reduceIte, decide_eq_true_eq] at hy
          fin_cases c
          · exact ⟨(e, 0), Subtype.ext (by simp [nfcvColOf, h])⟩
          · exact ⟨(e, 1), Subtype.ext (by simp [nfcvColOf, h])⟩
          · simp at hy
          · simp at hy
          · simp at hy⟩).symm

/-- `|NFCV| = 2|E|` (`main.tex:122`). -/
public theorem card_nfcvCol {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) :
    Fintype.card {y : GraphCol G // isNfcvCol C y = true} =
      2 * Fintype.card (OrderedEdge G) := by
  rw [Fintype.card_congr (nfcvEquiv G C), Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Type of Alice's `n + 2|E| + |C|` row classes in the left subtree (`y ∉ NFCV`,
`main.tex:126-135`):
* `2|C|` classes for `(v, b)` with `v ∈ C` (Case 1);
* `n - |C|` classes for `(v, b)` with `v ∉ C` (Case 2);
* `2|E|` classes for `(e, er)` split according to `[e.fst ∈ C]` (Cases 3 and 4). -/
public abbrev LeftRowClass {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Type :=
  ({v : Fin n // v ∈ C} × Fin 2) ⊕ {v : Fin n // v ∉ C} ⊕ (OrderedEdge G × Fin 2)

/-- Count of Alice's row classes: `n + 2|E| + |C|` (`main.tex:134`). -/
public theorem card_leftRowClass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) :
    Fintype.card (LeftRowClass G C) = n + 2 * Fintype.card (OrderedEdge G) + C.card := by
  have hC : Fintype.card {v : Fin n // v ∈ C} = C.card := Fintype.card_coe C
  have hNC : Fintype.card {v : Fin n // v ∉ C} = n - C.card := by
    have hsum := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ C)
    simp only [Fintype.card_fin, hC] at hsum
    omega
  have hle : C.card ≤ n := (C.card_le_univ).trans_eq (Fintype.card_fin n)
  simp only [LeftRowClass, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hC, hNC]
  omega

/-- Alice's row-classification map on `GraphRow G` (`main.tex:128-133`). -/
public def rowToLeftClass {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n)) :
    GraphRow G → LeftRowClass G C
  | .inl (v, b) =>
    if hv : v ∈ C then .inl (⟨v, hv⟩, b) else .inr (.inl ⟨v, hv⟩)
  | .inr (e, er) =>
    if e.fst ∈ C then
      .inr (.inr (e, if er.val < 2 then 0 else 1))
    else
      .inr (.inr (e, if er.val % 2 = 0 then 0 else 1))

/-- Canonical representative row for each `LeftRowClass G C` (`main.tex:135-139`). -/
public def leftClassRepRow {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n)) :
    LeftRowClass G C → GraphRow G
  | .inl (⟨v, _⟩, b) => .inl (v, b)
  | .inr (.inl ⟨v, _⟩) => .inl (v, 0)
  | .inr (.inr (e, bit)) =>
    if e.fst ∈ C then
      .inr (e, if bit.val = 0 then 0 else 2)
    else
      .inr (e, if bit.val = 0 then 0 else 1)

/-- Correctness of Alice's row classification (`main.tex:135-139`): whenever `C` is a vertex cover
of `G` and `y ∉ NFCV`, `f_G(x, y)` depends on `x` only through `rowToLeftClass C x`. -/
public theorem graphMatrix_eq_leftClassRepRow {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : G.IsVertexCover (C : Set (Fin n))) (x : GraphRow G)
    {y : GraphCol G} (hy : isNfcvCol C y = false) :
    graphMatrix G (leftClassRepRow C (rowToLeftClass C x)) y = graphMatrix G x y := by
  have hcover := isVertexCover_coe_iff.mp hC
  rcases x with ⟨v, b⟩ | ⟨e, er⟩
  · by_cases hv : v ∈ C
    · simp [rowToLeftClass, leftClassRepRow, hv]
    · simp only [rowToLeftClass, hv, ↓reduceDIte, leftClassRepRow]
      rcases y with w | ⟨e, c⟩
      · simp
      · have hzero : ∀ b' : Fin 2, graphMatrix G (.inl (v, b')) (.inr (e, c)) = false := by
          intro b'
          by_contra htrue
          simp only [Bool.not_eq_false] at htrue
          simp only [graphMatrix_inl_inr, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at htrue
          rcases htrue with ⟨rfl, hc01⟩ | ⟨rfl, hc23⟩
          · have hnf : isNfcvCol C (.inr (e, c)) = true := by
              rcases hc01 with ⟨_, hc⟩ | ⟨_, hc⟩ <;> simp [hv, hc]
            exact Bool.noConfusion (hy.symm.trans hnf)
          · have hfst : e.fst ∈ C := (hcover e).resolve_right hv
            have hnf : isNfcvCol C (.inr (e, c)) = true := by
              rcases hc23 with ⟨_, hc⟩ | ⟨_, hc⟩ <;> simp [hfst, hc]
            exact Bool.noConfusion (hy.symm.trans hnf)
        rw [hzero 0, hzero b]
  · rcases y with w | ⟨e', c⟩
    · by_cases hf : e.fst ∈ C <;> fin_cases er <;>
        simp [rowToLeftClass, leftClassRepRow, hf]
    · by_cases hee : e = e'
      · subst hee
        by_cases hf : e.fst ∈ C
        · simp only [isNfcvCol_inr, hf, ↓reduceIte, decide_eq_false_iff_not] at hy
          fin_cases er <;> fin_cases c <;>
            simp_all [rowToLeftClass, leftClassRepRow, edgeBottomEntry_eq_bool]
        · simp only [isNfcvCol_inr, hf, ↓reduceIte, decide_eq_false_iff_not] at hy
          fin_cases er <;> fin_cases c <;>
            simp_all [rowToLeftClass, leftClassRepRow, edgeBottomEntry_eq_bool]
      · by_cases hf : e.fst ∈ C <;> fin_cases er <;>
          simp [rowToLeftClass, leftClassRepRow, hf, hee]

/-! ### Non-binary protocol tree `π` for `f_G` (`main.tex:117-140` & `fig1.pdf`) -/

/-- Left subtree of `fig1.pdf` (`y ∉ NFCV`, `2n + 4|E| + 2|C|` leaves) when `n + 2|E| + |C| > 0`. -/
public noncomputable def graphLeftSubtree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (hL : 0 < n + 2 * Fintype.card (OrderedEdge G) + C.card) :
    MultiaryProtocol (GraphRow G) (GraphCol G) Bool :=
  let L := n + 2 * Fintype.card (OrderedEdge G) + C.card
  let eL : LeftRowClass G C ≃ Fin L := Fintype.equivFinOfCardEq (card_leftRowClass G C)
  .alice L hL (fun x ↦ eL (rowToLeftClass C x)) fun i ↦
    .bob 2 (by omega)
      (fun y ↦ if graphMatrix G (leftClassRepRow C (eL.symm i)) y then 1 else 0)
      fun b ↦ .output (decide (b.val = 1))

/-- Right subtree of `fig1.pdf` (`y ∈ NFCV`, `4|E|` leaves) when `|E| > 0`. -/
public noncomputable def graphRightSubtree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (hR : 0 < 2 * Fintype.card (OrderedEdge G)) :
    MultiaryProtocol (GraphRow G) (GraphCol G) Bool :=
  let R := 2 * Fintype.card (OrderedEdge G)
  let eR : {y : GraphCol G // isNfcvCol C y = true} ≃ Fin R :=
    Fintype.equivFinOfCardEq (card_nfcvCol G C)
  .bob R hR (fun y ↦ if hy : isNfcvCol C y = true then eR ⟨y, hy⟩ else ⟨0, hR⟩) fun j ↦
    .alice 2 (by omega)
      (fun x ↦ if graphMatrix G x (eR.symm j).val then 1 else 0)
      fun b ↦ .output (decide (b.val = 1))

/-- Leaf counts of `graphLeftSubtree` (`2n + 4|E| + 2|C|`, `main.tex:136`) and `graphRightSubtree`
(`4|E|`, `main.tex:125`). -/
public theorem leafCount_graphSubtrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Finset (Fin n)) (hR : 0 < 2 * Fintype.card (OrderedEdge G)) :
    (graphLeftSubtree G C (by omega)).leafCount =
        2 * n + 4 * Fintype.card (OrderedEdge G) + 2 * C.card ∧
      (graphRightSubtree G C hR).leafCount = 4 * Fintype.card (OrderedEdge G) := by
  refine ⟨?_, ?_⟩
  · simp only [graphLeftSubtree, MultiaryProtocol.leafCount_alice, MultiaryProtocol.leafCount_bob,
      MultiaryProtocol.leafCount_output, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  · simp only [graphRightSubtree, MultiaryProtocol.leafCount_bob,
      MultiaryProtocol.leafCount_alice, MultiaryProtocol.leafCount_output, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- Complete non-binary protocol `π` computing `f_G` given any vertex cover `C` (`main.tex:117-140`,
`fig1.pdf`). -/
public noncomputable def graphMultiaryProtocol {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Finset (Fin n)) :
    MultiaryProtocol (GraphRow G) (GraphCol G) Bool :=
  if hR : 0 < 2 * Fintype.card (OrderedEdge G) then
    .bob 2 (by omega) (fun y ↦ if isNfcvCol C y then 1 else 0) fun b ↦
      if b.val = 0 then graphLeftSubtree G C (by omega) else graphRightSubtree G C hR
  else if hL : 0 < n + 2 * Fintype.card (OrderedEdge G) + C.card then
    graphLeftSubtree G C hL
  else
    .output false

/-- `graphMultiaryProtocol G C` computes `graphMatrix G` whenever `C` is a vertex cover of `G`
(`main.tex:117-140`). -/
public theorem run_graphMultiaryProtocol {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {C : Finset (Fin n)} (hC : G.IsVertexCover (C : Set (Fin n))) :
    (graphMultiaryProtocol G C).run = graphMatrix G := by
  have hleft_run : ∀ (hL : 0 < n + 2 * Fintype.card (OrderedEdge G) + C.card) x y,
      isNfcvCol C y = false → (graphLeftSubtree G C hL).run x y = graphMatrix G x y := by
    intro hL x y hy
    simp only [graphLeftSubtree, MultiaryProtocol.run_alice, MultiaryProtocol.run_bob,
      MultiaryProtocol.run_output, Equiv.symm_apply_apply, graphMatrix_eq_leftClassRepRow hC x hy]
    cases graphMatrix G x y <;> simp
  have hright_run : ∀ (hR : 0 < 2 * Fintype.card (OrderedEdge G)) x y,
      isNfcvCol C y = true → (graphRightSubtree G C hR).run x y = graphMatrix G x y := by
    intro hR x y hy
    simp only [graphRightSubtree, MultiaryProtocol.run_bob, MultiaryProtocol.run_alice,
      MultiaryProtocol.run_output, hy, ↓reduceDIte, Equiv.symm_apply_apply]
    cases graphMatrix G x y <;> simp
  funext x y
  unfold graphMultiaryProtocol
  split_ifs with hR hL
  · simp only [MultiaryProtocol.run_bob]
    by_cases hy : isNfcvCol C y = true
    · simpa [hy] using hright_run hR x y hy
    · have hyf : isNfcvCol C y = false := Bool.eq_false_iff.mpr hy
      simpa [hyf] using hleft_run (by omega) x y hyf
  · have hm0 : Fintype.card (OrderedEdge G) = 0 := by omega
    have hy : isNfcvCol C y = false := by
      rcases y with w | ⟨e, _⟩
      · rfl
      · exact absurd (Fintype.card_pos_iff.mpr ⟨e⟩) (by omega)
    exact hleft_run hL x y hy
  · have hn0 : n = 0 := by omega
    have hm0 : Fintype.card (OrderedEdge G) = 0 := by omega
    rcases x with ⟨v, _⟩ | ⟨e, _⟩
    · exact absurd v.isLt (by omega)
    · exact absurd (Fintype.card_pos_iff.mpr ⟨e⟩) (by omega)

/-- Binary depth bound of `graphMultiaryProtocol G C`:
`binaryDepth ≤ ⌈log₂(n + 2|E| + |C|)⌉ + 2` (`main.tex:139-140`). -/
public theorem binaryDepth_graphMultiaryProtocol_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Finset (Fin n)) :
    (graphMultiaryProtocol G C).binaryDepth ≤
      Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) + 2 := by
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have hleft_d : ∀ hL, (graphLeftSubtree G C hL).binaryDepth ≤
      Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) + 1 := by
    intro hL
    simp only [graphLeftSubtree, MultiaryProtocol.binaryDepth_alice,
      MultiaryProtocol.binaryDepth_bob, MultiaryProtocol.binaryDepth_output, hclog2]
    refine Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ ?_) _
    exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
  have hright_d : ∀ hR, (graphRightSubtree G C hR).binaryDepth ≤
      Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) + 1 := by
    intro hR
    simp only [graphRightSubtree, MultiaryProtocol.binaryDepth_bob,
      MultiaryProtocol.binaryDepth_alice, MultiaryProtocol.binaryDepth_output, hclog2]
    have hmono : Nat.clog 2 (2 * Fintype.card (OrderedEdge G)) ≤
        Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) :=
      Nat.clog_mono_right 2 (by omega)
    refine (Nat.add_le_add hmono (MultiaryProtocol.finMax_le fun _ ↦ ?_))
    exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
  unfold graphMultiaryProtocol
  split_ifs with hR hL
  · simp only [MultiaryProtocol.binaryDepth_bob, hclog2]
    have hmax : MultiaryProtocol.finMax 2
        (fun b ↦ (if b.val = 0 then graphLeftSubtree G C (by omega)
          else graphRightSubtree G C hR).binaryDepth) ≤
        Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) + 1 := by
      refine MultiaryProtocol.finMax_le fun b ↦ ?_
      fin_cases b
      · simpa using hleft_d (by omega)
      · simpa using hright_d hR
    omega
  · exact (hleft_d hL).trans (by omega)
  · simp

/-- **Protocol upper bound given a vertex cover `C` (`main.tex:115-140`):**
`CC(f_G) ≤ ⌈log₂(n + 2|E| + |C|)⌉ + 2`. -/
public theorem communicationComplexity_graphMatrix_le_of_isVertexCover {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : G.IsVertexCover (C : Set (Fin n))) :
    communicationComplexity (graphMatrix G) ≤
      (Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + C.card) + 2 : ℕ) :=
  (MultiaryProtocol.communicationComplexity_le_binaryDepth (graphMultiaryProtocol G C)
    (run_graphMultiaryProtocol G hC)).trans
    (by exact_mod_cast binaryDepth_graphMultiaryProtocol_le G C)

/-- **Headline protocol upper bound (`main.tex:115`):**
for every finite simple graph `G : SimpleGraph (Fin n)`,
`CC(f_G) ≤ ⌈log₂(n + 2|E| + κ(G))⌉ + 2`. -/
public theorem communicationComplexity_graphMatrix_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    communicationComplexity (graphMatrix G) ≤
      (Nat.clog 2 (n + 2 * Fintype.card (OrderedEdge G) + minVertexCoverSize G) + 2 : ℕ) := by
  obtain ⟨C, hC_vc, hC_card⟩ := exists_minVertexCover_finset G
  exact hC_card ▸ communicationComplexity_graphMatrix_le_of_isVertexCover G hC_vc

/-! ### Analysis & Counterexamples on Literal `paddedGraphMatrix G k` (`main.tex:144-160`) -/

/-- `paddedGraphMatrix G k` is non-constant whenever `1 ≤ n`. -/
public theorem isNonConstantMatrix_paddedGraphMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) (hn : 1 ≤ n) :
    IsNonConstantMatrix (paddedGraphMatrix G k) := by
  set m := Fintype.card (OrderedEdge G)
  have hd : 0 < padDim n m k := by
    have := padRight_pos_of_pos (numEdges := m) (k := k) hn
    have := padDim_eq_add n m k
    omega
  exact isNonConstantMatrix_iff.mpr
    ⟨⟨.inl (.inl (⟨0, hn⟩, 0)), .inl (.inl ⟨0, hn⟩), by simp⟩,
     ⟨.inl (.inl (⟨0, hn⟩, 0)), .inr ⟨0, hd⟩, by simp⟩⟩

/-- When `1 ≤ n` and `k < κ(G)` (`κ(G) > k`), literal `paddedGraphMatrix G k` satisfies
`CC(f_G') ≥ ℓ + 3` (`main.tex:157-160`). -/
public theorem paddedGraphMatrix_cc_ge_of_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k : ℕ} (hn : 1 ≤ n) (hk : k < minVertexCoverSize G) :
    ((padExp n (Fintype.card (OrderedEdge G)) k + 3 : ℕ) : ℕ∞) ≤
      communicationComplexity (paddedGraphMatrix G k) := by
  set m := Fintype.card (OrderedEdge G)
  set ℓ := padExp n m k
  have hnc := isNonConstantMatrix_paddedGraphMatrix G k hn
  have hr := (onePartitionNumber_paddedGraphMatrix_eq G k).1
  set r := 2 ^ (ℓ + 1) + minVertexCoverSize G - k
  have hr_gt : 2 ^ (ℓ + 1) < r := by omega
  have hclog : ℓ + 2 ≤ Nat.clog 2 r :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hr_gt)
  have hcc := clog_onePartitionNumber_add_one_le_communicationComplexity hnc hr
  refine le_trans ?_ hcc
  exact_mod_cast (by omega : ℓ + 3 ≤ Nat.clog 2 r + 1)

/-- Right-subtree column predicate for `paddedGraphMatrix G k` (`main.tex:159`):
`NFCV` columns together with the last `d₁` extra columns of `Id_d`. -/
public def isPaddedRightCol {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (C : Finset (Fin n)) (k : ℕ) :
    (GraphCol G ⊕ Fin (padDim n (Fintype.card (OrderedEdge G)) k)) → Bool
  | .inl y => isNfcvCol C y
  | .inr i => decide (padLeft n (Fintype.card (OrderedEdge G)) k ≤ i.val)

/-- On Bob's `0`-branch (`isPaddedRightCol C k y = false`), every row `i` among the last `d₁`
rows of `Id_d` (`d₀ ≤ i.val`) is identically `false`, whereas every row of `f_G` and every row
among the first `d₀` rows of `Id_d` attains `true` on at least one `0`-branch column
(`main.tex:159`). -/
public theorem paddedGraphMatrix_leftBranch_zero_row {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : Finset (Fin n)) (k : ℕ) :
    (∀ (i : Fin (padDim n (Fintype.card (OrderedEdge G)) k)),
      padLeft n (Fintype.card (OrderedEdge G)) k ≤ i.val →
      ∀ y, isPaddedRightCol C k y = false → paddedGraphMatrix G k (.inr i) y = false) ∧
    (∀ x : GraphRow G, ∃ y, isPaddedRightCol C k y = false ∧
      paddedGraphMatrix G k (.inl x) y = true) ∧
    (∀ (j : Fin (padDim n (Fintype.card (OrderedEdge G)) k)),
      j.val < padLeft n (Fintype.card (OrderedEdge G)) k →
      ∃ y, isPaddedRightCol C k y = false ∧ paddedGraphMatrix G k (.inr j) y = true) := by
  refine ⟨fun i hi y hy ↦ ?_, fun x ↦ ?_, fun j hj ↦ ?_⟩
  · rcases y with y₀ | j
    · rfl
    · simp only [isPaddedRightCol, decide_eq_false_iff_not] at hy
      simp only [paddedGraphMatrix_inr_inr, identityMatrix_eq_false_iff]
      omega
  · rcases x with ⟨v, b⟩ | ⟨e, er⟩
    · exact ⟨.inl (.inl v), rfl, by simp⟩
    · refine ⟨.inl (.inr (e, 4)), ?_, ?_⟩
      · by_cases hf : e.fst ∈ C <;> simp [isPaddedRightCol, hf]
      · fin_cases er <;> simp [edgeBottomEntry_eq_bool]
  · refine ⟨.inr j, ?_, by simp⟩
    simp only [isPaddedRightCol, decide_eq_false_iff_not]
    omega

/-- When `1 ≤ n` and `κ(G) < k` (strict inequality, leaving room for the all-zero `d₁` row class),
literal `paddedGraphMatrix G k` satisfies `CC(f_G') = ℓ + 2`. -/
public theorem paddedGraphMatrix_cc_eq_of_gt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {k : ℕ} (hn : 1 ≤ n) (hk : minVertexCoverSize G < k) :
    communicationComplexity (paddedGraphMatrix G k) =
      (padExp n (Fintype.card (OrderedEdge G)) k + 2 : ℕ) := by
  set m := Fintype.card (OrderedEdge G)
  set ℓ := padExp n m k
  obtain ⟨hle1, hle2⟩ := le_two_pow_padExp n m k
  change n + 2 * m + k ≤ 2 ^ ℓ at hle1
  change 2 * m ≤ 2 ^ ℓ at hle2
  apply le_antisymm
  · -- Upper bound via `MultiaryProtocol` adding Case (5) (`Fin d₀`) AND Case (6) (`Unit` = all `0`)
    obtain ⟨C, hC_vc, hC_card⟩ := exists_minVertexCover_finset G
    set d₀ := padLeft n m k
    set d₁ := padRight n m k
    set d := padDim n m k
    let LeftCls := LeftRowClass G C ⊕ Fin d₀ ⊕ Unit
    have hcardL : Fintype.card LeftCls = n + 2 * m + C.card + d₀ + 1 := by
      dsimp only [LeftCls]
      rw [Fintype.card_sum, card_leftRowClass, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_unique (α := Unit)]
      omega
    have hL_le : Fintype.card LeftCls ≤ 2 ^ ℓ := by
      rw [hcardL]
      have hl_eq : (n + 2 * m + k) + d₀ = 2 ^ ℓ := add_padLeft_eq_two_pow n m k
      omega
    have hL_pos : 0 < Fintype.card LeftCls := by omega
    let RightCol := {y : GraphCol G ⊕ Fin d // isPaddedRightCol C k y = true}
    have hcardR : Fintype.card RightCol = 2 ^ ℓ := by
      let eqv : RightCol ≃ {y : GraphCol G // isNfcvCol C y = true} ⊕ {i : Fin d // d₀ ≤ i.val} :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | .inl y₀ => .inl ⟨y₀, hy⟩
            | .inr i => .inr ⟨i, by simpa [isPaddedRightCol] using hy⟩
          invFun := fun s ↦ match s with
            | .inl ⟨y₀, hy⟩ => ⟨.inl y₀, hy⟩
            | .inr ⟨i, hi⟩ => ⟨.inr i, by simpa [isPaddedRightCol] using hi⟩
          left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
          right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
      have hd_eq : d = d₀ + d₁ := padDim_eq_add n m k
      have hcard_d1 : Fintype.card {i : Fin d // d₀ ≤ i.val} = d₁ := by
        have hcomp := Fintype.card_subtype_compl (fun i : Fin d ↦ i.val < d₀)
        have hlt : Fintype.card {i : Fin d // i.val < d₀} = d₀ := by
          refine Fintype.card_congr
            { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
              invFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin d₀)
        have heq_sub : Fintype.card {i : Fin d // ¬i.val < d₀} =
            Fintype.card {i : Fin d // d₀ ≤ i.val} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_lt)
        rw [Fintype.card_fin, hlt, heq_sub] at hcomp
        omega
      rw [Fintype.card_congr eqv, Fintype.card_sum, card_nfcvCol, hcard_d1]
      exact two_mul_add_padRight_eq_two_pow n m k
    have hR_pos : 0 < Fintype.card RightCol := by
      rw [hcardR]; exact Nat.pos_of_ne_zero (by positivity)
    let eL := Fintype.equivFin LeftCls
    let eR := Fintype.equivFin RightCol
    let rowCls : GraphRow G ⊕ Fin d → LeftCls
      | .inl x => .inl (rowToLeftClass C x)
      | .inr i => if hi : i.val < d₀ then .inr (.inl ⟨i.val, hi⟩) else .inr (.inr ())
    let evalLeft : LeftCls → (GraphCol G ⊕ Fin d) → Bool
      | .inl cls, .inl y => graphMatrix G (leftClassRepRow C cls) y
      | .inl _, .inr _ => false
      | .inr (.inl j), .inl _ => false
      | .inr (.inl j), .inr y => decide (j.val = y.val)
      | .inr (.inr ()), _ => false
    let πL : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .alice (Fintype.card LeftCls) hL_pos (fun x ↦ eL (rowCls x)) fun idx ↦
        .bob 2 (by omega) (fun y ↦ if evalLeft (eL.symm idx) y then 1 else 0)
          fun b ↦ .output (decide (b.val = 1))
    let πR : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .bob (Fintype.card RightCol) hR_pos
        (fun y ↦ if hy : isPaddedRightCol C k y = true then eR ⟨y, hy⟩ else ⟨0, hR_pos⟩)
        fun idx ↦ .alice 2 (by omega)
          (fun x ↦ if paddedGraphMatrix G k x (eR.symm idx).val then 1 else 0)
          fun b ↦ .output (decide (b.val = 1))
    let π : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .bob 2 (by omega) (fun y ↦ if isPaddedRightCol C k y then 1 else 0) fun b ↦
        if b.val = 0 then πL else πR
    have hrun : π.run = paddedGraphMatrix G k := by
      funext x y
      by_cases hy : isPaddedRightCol C k y = true
      · have hstep : π.run x y = πR.run x y := by simp [π, hy]
        rw [hstep]
        simp only [πR, MultiaryProtocol.run_bob, MultiaryProtocol.run_alice,
          MultiaryProtocol.run_output, hy, ↓reduceDIte, Equiv.symm_apply_apply]
        cases paddedGraphMatrix G k x y <;> simp
      · have hyf : isPaddedRightCol C k y = false := Bool.eq_false_iff.mpr hy
        have hstep : π.run x y = πL.run x y := by simp [π, hyf]
        rw [hstep]
        simp only [πL, MultiaryProtocol.run_alice, MultiaryProtocol.run_bob,
          MultiaryProtocol.run_output, Equiv.symm_apply_apply]
        have heval : evalLeft (rowCls x) y = paddedGraphMatrix G k x y := by
          rcases x with x₀ | i
          · rcases y with y₀ | j
            · exact graphMatrix_eq_leftClassRepRow hC_vc x₀ hyf
            · rfl
          · by_cases hi : i.val < d₀
            · rcases y with y₀ | j
              · simp only [rowCls, hi, ↓reduceDIte, evalLeft]
                exact (paddedGraphMatrix_inr_inl G k i y₀).symm
              · rw [paddedGraphMatrix_inr_inr G k i j, identityMatrix_eq_decide]
                simp [rowCls, hi, evalLeft, Fin.ext_iff]
            · have hzero :=
                (paddedGraphMatrix_leftBranch_zero_row G C k).1 i (Nat.not_lt.mp hi) y hyf
              simp [rowCls, hi, evalLeft, hzero]
        rw [heval]
        cases paddedGraphMatrix G k x y <;> simp
    have hdepth : π.binaryDepth ≤ ℓ + 2 := by
      have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hdL : πL.binaryDepth ≤ ℓ + 1 := by
        simp only [πL, MultiaryProtocol.binaryDepth_alice, MultiaryProtocol.binaryDepth_bob,
          MultiaryProtocol.binaryDepth_output, hclog2]
        have hcL : Nat.clog 2 (Fintype.card LeftCls) ≤ ℓ := Nat.clog_le_of_le_pow hL_le
        refine Nat.add_le_add hcL (MultiaryProtocol.finMax_le fun _ ↦ ?_)
        exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
      have hdR : πR.binaryDepth ≤ ℓ + 1 := by
        simp only [πR, MultiaryProtocol.binaryDepth_bob, MultiaryProtocol.binaryDepth_alice,
          MultiaryProtocol.binaryDepth_output, hclog2, hcardR, Nat.clog_pow _ _ Nat.one_lt_two]
        refine Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ ?_) _
        exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
      simp only [π, MultiaryProtocol.binaryDepth_bob, hclog2]
      have hmax : MultiaryProtocol.finMax 2 (fun b ↦ (if b.val = 0 then πL else πR).binaryDepth) ≤
          ℓ + 1 := by
        refine MultiaryProtocol.finMax_le fun b ↦ ?_
        fin_cases b
        · simpa using hdL
        · simpa using hdR
      omega
    exact (MultiaryProtocol.communicationComplexity_le_binaryDepth π hrun).trans
      (by exact_mod_cast hdepth)
  · -- Lower bound: `χ₁(f_G') = 2^(ℓ + 1) + κ(G) - k > 2^ℓ` since `k < n + 2m + k ≤ 2^ℓ` (`1 ≤ n`)
    have hnc := isNonConstantMatrix_paddedGraphMatrix G k hn
    have hr := (onePartitionNumber_paddedGraphMatrix_eq G k).1
    set r := 2 ^ (ℓ + 1) + minVertexCoverSize G - k
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
    have hr_gt : 2 ^ ℓ < r := by omega
    have hclog : ℓ + 1 ≤ Nat.clog 2 r :=
      Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hr_gt)
    have hcc := clog_onePartitionNumber_add_one_le_communicationComplexity hnc hr
    refine le_trans ?_ hcc
    exact_mod_cast (by omega : ℓ + 2 ≤ Nat.clog 2 r + 1)

/-- Helper computing `#(OrderedEdge (completeGraph (Fin 2))) = 1` and
`minVertexCoverSize (completeGraph (Fin 2)) = 1`. -/
public theorem completeGraph_fin2_params :
    Fintype.card (OrderedEdge (SimpleGraph.completeGraph (Fin 2))) = 1 ∧
      minVertexCoverSize (SimpleGraph.completeGraph (Fin 2)) = 1 := by
  let G := SimpleGraph.completeGraph (Fin 2)
  have hcardE : Fintype.card (OrderedEdge G) = 1 := by
    have heq : Finset.univ = ({⟨0, 1, by omega, by decide⟩} : Finset (OrderedEdge G)) := by
      ext ⟨u, v, hlt, _⟩
      fin_cases u <;> fin_cases v <;> simp at hlt ⊢
    simpa [heq] using (Finset.card_univ (α := OrderedEdge G)).symm
  have hvc : minVertexCoverSize G = 1 := by
    apply le_antisymm
    · have hcov : G.IsVertexCover (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
        refine isVertexCover_coe_iff.mpr fun ⟨u, v, hlt, _⟩ ↦ ?_
        fin_cases u <;> fin_cases v <;> simp at hlt ⊢
      have hle := hcov.vertexCoverNum_le
      rw [Set.encard_coe_eq_coe_finsetCard] at hle
      simpa [minVertexCoverSize_eq] using ENat.toNat_le_of_le_natCast hle
    · obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
      classical
      let C := s.toFinset
      have h1 : 1 ≤ C.card := by
        rcases hs_vc (show G.Adj 0 1 by decide) with h0 | h1
        · exact Finset.card_pos.mpr ⟨0, Set.mem_toFinset.mpr h0⟩
        · exact Finset.card_pos.mpr ⟨1, Set.mem_toFinset.mpr h1⟩
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
      rw [minVertexCoverSize_eq]
      have hceq : C.card = G.vertexCoverNum.toNat := by
        simpa [C] using congrArg ENat.toNat hs_card
      omega
  exact ⟨hcardE, hvc⟩

/-- **Counterexample 1 (`main.tex:159, 194`):** on `G = K₂` (`n = 2, |E| = 1, κ(K₂) = 1`) and
`k = 0`, we have `k ≤ κ(K₂)`, `ℓ = 2` (`2^(ℓ-1) = 2 < 4 = n + 2|E| + k ≤ 2^ℓ`), yet
`CC(f_{K₂}') ≥ 5 > 4 = ℓ + 2`, refuting the transposed condition `k ≤ κ(G) → CC(f_G') = ℓ + 2`. -/
public theorem paddedGraphMatrix_k2_zero_counterexample :
    let G := SimpleGraph.completeGraph (Fin 2)
    let m := Fintype.card (OrderedEdge G)
    let ℓ := padExp 2 m 0
    0 ≤ minVertexCoverSize G ∧
      2 ^ (ℓ - 1) < 2 + 2 * m + 0 ∧ 2 + 2 * m + 0 ≤ 2 ^ ℓ ∧
      ℓ = 2 ∧
      communicationComplexity (paddedGraphMatrix G 0) ≠ (ℓ + 2 : ℕ) := by
  obtain ⟨hm, hvc⟩ := completeGraph_fin2_params
  have hℓ : padExp 2 1 0 = 2 := by decide
  have hge := paddedGraphMatrix_cc_ge_of_lt (SimpleGraph.completeGraph (Fin 2)) (k := 0)
    (by omega) (by omega)
  refine ⟨by omega, by simp [hm, hℓ], by simp [hm, hℓ], ?_, ?_⟩
  · simpa [hm] using hℓ
  · intro heq
    rw [heq] at hge
    have : padExp 2 (Fintype.card (OrderedEdge (SimpleGraph.completeGraph (Fin 2)))) 0 + 3 ≤
        padExp 2 (Fintype.card (OrderedEdge (SimpleGraph.completeGraph (Fin 2)))) 0 + 2 := by
      exact_mod_cast hge
    omega

/-- **Counterexample 2 (`main.tex:160, 195`):** on `G = K₂` (`n = 2, |E| = 1, κ(K₂) = 1`) and
`k = 2`, we have `k > κ(K₂)`, `ℓ = 3` (`2^(ℓ-1) = 4 < 6 = n + 2|E| + k ≤ 2^ℓ`), yet
`CC(f_{K₂}') = 5 < 6 = ℓ + 3`, refuting the transposed condition `k > κ(G) → CC(f_G') ≥ ℓ + 3`. -/
public theorem paddedGraphMatrix_k2_two_counterexample :
    let G := SimpleGraph.completeGraph (Fin 2)
    let m := Fintype.card (OrderedEdge G)
    let ℓ := padExp 2 m 2
    minVertexCoverSize G < 2 ∧
      2 ^ (ℓ - 1) < 2 + 2 * m + 2 ∧ 2 + 2 * m + 2 ≤ 2 ^ ℓ ∧
      ℓ = 3 ∧
      ¬(((ℓ + 3 : ℕ) : ℕ∞) ≤ communicationComplexity (paddedGraphMatrix G 2)) := by
  obtain ⟨hm, hvc⟩ := completeGraph_fin2_params
  have hℓ : padExp 2 1 2 = 3 := by decide
  have heq := paddedGraphMatrix_cc_eq_of_gt (SimpleGraph.completeGraph (Fin 2)) (k := 2)
    (by omega) (by omega)
  refine ⟨by omega, by simp [hm, hℓ], by simp [hm, hℓ], ?_, ?_⟩
  · simpa [hm] using hℓ
  · intro hle
    rw [heq] at hle
    have : padExp 2 (Fintype.card (OrderedEdge (SimpleGraph.completeGraph (Fin 2)))) 2 + 3 ≤
        padExp 2 (Fintype.card (OrderedEdge (SimpleGraph.completeGraph (Fin 2)))) 2 + 2 := by
      exact_mod_cast hle
    omega

/-! ### Sharp Unconditional Repair `repairedPaddedGraphMatrix` (`main.tex:144-160, 192-197`) -/

/-- Repaired exponent `ℓ* = ⌈log₂(n + 2|E| + k + 1)⌉` satisfying `n + 2|E| + k < 2^(ℓ*)`, so that
`d₀ = 2^(ℓ*) - (n + 2|E| + k) ≥ 1` always provides a dedicated first extra row/column (`0`). -/
@[expose] public def repairedPadExp (n numEdges k : ℕ) : ℕ :=
  Nat.clog 2 (n + 2 * numEdges + k + 1)

/-- Repaired left-subtree deficit `d₀ = 2^(ℓ*) - (n + 2|E| + k) ≥ 1`. -/
@[expose] public def repairedPadLeft (n numEdges k : ℕ) : ℕ :=
  2 ^ repairedPadExp n numEdges k - (n + 2 * numEdges + k)

/-- Repaired right-subtree deficit `d₁ = 2^(ℓ*) - 2|E| ≥ 1`. -/
@[expose] public def repairedPadRight (n numEdges k : ℕ) : ℕ :=
  2 ^ repairedPadExp n numEdges k - 2 * numEdges

/-- Repaired padding dimension `d = d₀ + d₁ ≥ 2`. -/
@[expose] public def repairedPadDim (n numEdges k : ℕ) : ℕ :=
  repairedPadLeft n numEdges k + repairedPadRight n numEdges k

/-- Arithmetic bounds for `repairedPadExp`: `n + 2|E| + k + 1 ≤ 2^(ℓ*)`, `1 ≤ d₀`, `1 ≤ d₁`, and
`2 ≤ d`. -/
public theorem repairedPad_bounds (n numEdges k : ℕ) :
    n + 2 * numEdges + k + 1 ≤ 2 ^ repairedPadExp n numEdges k ∧
      1 ≤ repairedPadLeft n numEdges k ∧
      1 ≤ repairedPadRight n numEdges k ∧
      2 ≤ repairedPadDim n numEdges k := by
  have h : n + 2 * numEdges + k + 1 ≤ 2 ^ repairedPadExp n numEdges k :=
    Nat.le_pow_clog Nat.one_lt_two (n + 2 * numEdges + k + 1)
  simp only [repairedPadDim, repairedPadLeft, repairedPadRight]
  refine ⟨h, by omega, by omega, by omega⟩

/-- Pinned `d × d` identity matrix (`1 ≤ d₀ ≤ d`): `Id_d` augmented with `1`s in column `0` on rows
`i ≥ d₀`, aligning the `d₁` rows with row `0` on Bob's `0`-branch while preserving `χ₁ = d`. -/
@[expose] public def pinnedIdentityMatrix (d d₀ : ℕ) : Fin d → Fin d → Bool :=
  fun i j ↦ decide (i = j ∨ (d₀ ≤ i.val ∧ j.val = 0))

public theorem pinnedIdentityMatrix_eq_decide {d d₀ : ℕ} (i j : Fin d) :
    pinnedIdentityMatrix d d₀ i j = decide (i = j ∨ (d₀ ≤ i.val ∧ j.val = 0)) := rfl

/-- `χ₁(pinnedIdentityMatrix d d₀) = d` whenever `1 ≤ d₀ ≤ d`. -/
public theorem onePartitionNumber_pinnedIdentityMatrix {d d₀ : ℕ} (hd₀ : 1 ≤ d₀) (hle : d₀ ≤ d) :
    onePartitionNumber (pinnedIdentityMatrix d d₀) = d := by
  have hd : 1 ≤ d := le_trans hd₀ hle
  apply le_antisymm
  · rw [onePartitionNumber_le_iff]
    let C : Fin d → Set (Fin d) × Set (Fin d) := fun i ↦
      if i.val = 0 then ({x | x.val = 0 ∨ d₀ ≤ x.val}, {⟨0, by omega⟩})
      else ({i}, {i})
    refine ⟨C, isDisjointOnePartition_iff.mpr
      ⟨fun i x hx y hy ↦ ?_, fun i₁ i₂ x y hx₁ hy₁ hx₂ hy₂ ↦ ?_, fun x y hxy ↦ ?_⟩⟩
    · dsimp only [C] at hx hy
      split_ifs at hx hy with hi
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx hy
        subst hy
        rcases hx with hx0 | hxd
        · have heq : x = ⟨0, by omega⟩ := Fin.ext hx0
          simp [pinnedIdentityMatrix, heq]
        · simp [pinnedIdentityMatrix, hxd]
      · simp only [Set.mem_singleton_iff] at hx hy
        subst hx; subst hy
        simp [pinnedIdentityMatrix]
    · have hy_owner : ∀ i, y ∈ (C i).2 → (y.val = 0 → i.val = 0) ∧ (y.val ≠ 0 → i = y) := by
        intro i hyi
        dsimp only [C] at hyi
        split_ifs at hyi with hi
        · simp only [Set.mem_singleton_iff, Fin.ext_iff] at hyi
          exact ⟨fun _ ↦ hi, fun hne ↦ absurd hyi hne⟩
        · simp only [Set.mem_singleton_iff] at hyi
          subst hyi
          exact ⟨fun h0 ↦ absurd h0 hi, fun _ ↦ rfl⟩
      by_cases hy0 : y.val = 0
      · exact Fin.ext (((hy_owner i₁ hy₁).1 hy0).trans ((hy_owner i₂ hy₂).1 hy0).symm)
      · exact ((hy_owner i₁ hy₁).2 hy0).trans ((hy_owner i₂ hy₂).2 hy0).symm
    · simp only [pinnedIdentityMatrix, decide_eq_true_eq] at hxy
      by_cases hy0 : y.val = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have hyeq : y = ⟨0, by omega⟩ := Fin.ext hy0
        rcases hxy with rfl | ⟨hxd, _⟩
        · simp [C, hyeq]
        · simp [C, hyeq, hxd]
      · rcases hxy with rfl | ⟨_, h0⟩
        · exact ⟨x, by simp [C, hy0]⟩
        · exact absurd h0 hy0
  · let diag : Fin d → Fin d × Fin d := fun i ↦ (i, i)
    have hdiag_inj : Function.Injective diag := fun _ _ h ↦ (Prod.mk.inj h).1
    let S : Finset (Fin d × Fin d) := Finset.univ.image diag
    have hS : IsFoolingSet (pinnedIdentityMatrix d d₀) true S := by
      refine ⟨fun q hq ↦ ?_, fun q hq q' hq' h1 h2 ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        simp [diag, pinnedIdentityMatrix]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
        simp only [diag, pinnedIdentityMatrix, decide_eq_true_eq] at h1 h2
        by_cases hij : i = j
        · simp [diag, hij]
        · have h1' := h1.resolve_left hij
          have h2' := h2.resolve_left (Ne.symm hij)
          omega
    have hcov := Nondeterministic.card_le_coverNumberFun_of_isFoolingSet hS
      (A := Set.univ) (B := Set.univ) (fun _ _ ↦ ⟨trivial, trivial⟩)
    have hcard : S.card = d := by
      rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hcov
    exact hcov.trans Nondeterministic.coverNumberFun_le_partitionCoverNumberFun

/-- Repaired padded communication matrix `f_G^* = diag(f_G, pinnedIdentityMatrix d d₀)`
(`main.tex:147-160`). -/
@[expose] public def repairedPaddedGraphMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    (GraphRow G ⊕ Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) →
      (GraphCol G ⊕ Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) → Bool :=
  directSum (graphMatrix G)
    (pinnedIdentityMatrix (repairedPadDim n (Fintype.card (OrderedEdge G)) k)
      (repairedPadLeft n (Fintype.card (OrderedEdge G)) k))

@[simp]
public theorem repairedPaddedGraphMatrix_inl_inl {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) (x : GraphRow G) (y : GraphCol G) :
    repairedPaddedGraphMatrix G k (.inl x) (.inl y) = graphMatrix G x y := rfl

@[simp]
public theorem repairedPaddedGraphMatrix_inr_inr {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ)
    (i j : Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) :
    repairedPaddedGraphMatrix G k (.inr i) (.inr j) =
      pinnedIdentityMatrix (repairedPadDim n (Fintype.card (OrderedEdge G)) k)
        (repairedPadLeft n (Fintype.card (OrderedEdge G)) k) i j := rfl

@[simp]
public theorem repairedPaddedGraphMatrix_inl_inr {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) (x : GraphRow G)
    (j : Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) :
    repairedPaddedGraphMatrix G k (.inl x) (.inr j) = false := rfl

@[simp]
public theorem repairedPaddedGraphMatrix_inr_inl {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ)
    (i : Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) (y : GraphCol G) :
    repairedPaddedGraphMatrix G k (.inr i) (.inl y) = false := rfl

/-- Exact `1`-partition identity `χ₁(f_G^*) = 2^(ℓ* + 1) + κ(G) - k` (`main.tex:157`). -/
public theorem onePartitionNumber_repairedPaddedGraphMatrix_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    onePartitionNumber (repairedPaddedGraphMatrix G k) =
      ((2 ^ (repairedPadExp n (Fintype.card (OrderedEdge G)) k + 1) + minVertexCoverSize G - k :
          ℕ) : ℕ∞) := by
  set m := Fintype.card (OrderedEdge G)
  set ℓ := repairedPadExp n m k
  obtain ⟨hle1, hd₀, _, _⟩ := repairedPad_bounds n m k
  change n + 2 * m + k + 1 ≤ 2 ^ ℓ at hle1
  have hd_le : repairedPadLeft n m k ≤ repairedPadDim n m k := Nat.le_add_right _ _
  rw [repairedPaddedGraphMatrix, onePartitionNumber_directSum, onePartitionNumber_graphMatrix_eq,
    onePartitionNumber_pinnedIdentityMatrix hd₀ hd_le, ← Nat.cast_add]
  have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
  have hval : n + 4 * m + minVertexCoverSize G + repairedPadDim n m k =
      2 ^ (ℓ + 1) + minVertexCoverSize G - k := by
    simp only [repairedPadDim, repairedPadLeft, repairedPadRight]
    change n + 4 * m + minVertexCoverSize G +
      ((2 ^ ℓ - (n + 2 * m + k)) + (2 ^ ℓ - 2 * m)) =
      2 ^ (ℓ + 1) + minVertexCoverSize G - k
    omega
  exact_mod_cast hval

/-- `repairedPaddedGraphMatrix G k` is unconditionally non-constant for every `n, G, k`. -/
public theorem isNonConstantMatrix_repairedPaddedGraphMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    IsNonConstantMatrix (repairedPaddedGraphMatrix G k) := by
  obtain ⟨_, hd₀, _, hd2⟩ := repairedPad_bounds n (Fintype.card (OrderedEdge G)) k
  refine isNonConstantMatrix_iff.mpr
    ⟨⟨.inr ⟨0, by omega⟩, .inr ⟨0, by omega⟩, by simp [pinnedIdentityMatrix]⟩,
     ⟨.inr ⟨0, by omega⟩, .inr ⟨1, by omega⟩, ?_⟩⟩
  simp only [repairedPaddedGraphMatrix_inr_inr, pinnedIdentityMatrix, decide_eq_false_iff_not,
    Fin.ext_iff]
  omega

/-- Right-subtree column predicate for `repairedPaddedGraphMatrix G k`. -/
public def isRepairedRightCol {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (C : Finset (Fin n)) (k : ℕ) :
    (GraphCol G ⊕ Fin (repairedPadDim n (Fintype.card (OrderedEdge G)) k)) → Bool
  | .inl y => isNfcvCol C y
  | .inr i => decide (repairedPadLeft n (Fintype.card (OrderedEdge G)) k ≤ i.val)

/-- **Repaired YES-case (`main.tex:159, 194`):** for every graph `G` and every `k` with
`κ(G) ≤ k`, `CC(repairedPaddedGraphMatrix G k) = ℓ* + 2`. -/
public theorem communicationComplexity_repairedPaddedGraphMatrix_eq_of_le {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k : ℕ} (hk : minVertexCoverSize G ≤ k) :
    communicationComplexity (repairedPaddedGraphMatrix G k) =
      (repairedPadExp n (Fintype.card (OrderedEdge G)) k + 2 : ℕ) := by
  set m := Fintype.card (OrderedEdge G)
  set ℓ := repairedPadExp n m k
  obtain ⟨hle1, hd₀, _, _⟩ := repairedPad_bounds n m k
  change n + 2 * m + k + 1 ≤ 2 ^ ℓ at hle1
  apply le_antisymm
  · obtain ⟨C, hC_vc, hC_card⟩ := exists_minVertexCover_finset G
    set d₀ := repairedPadLeft n m k
    set d₁ := repairedPadRight n m k
    set d := repairedPadDim n m k
    let LeftCls := LeftRowClass G C ⊕ Fin d₀
    have hcardL : Fintype.card LeftCls = n + 2 * m + C.card + d₀ := by
      dsimp only [LeftCls]
      rw [Fintype.card_sum, card_leftRowClass, Fintype.card_fin]
    have hL_le : Fintype.card LeftCls ≤ 2 ^ ℓ := by
      rw [hcardL]
      simp only [d₀, repairedPadLeft]
      change n + 2 * m + C.card + (2 ^ ℓ - (n + 2 * m + k)) ≤ 2 ^ ℓ
      omega
    have hL_pos : 0 < Fintype.card LeftCls := by omega
    let RightCol := {y : GraphCol G ⊕ Fin d // isRepairedRightCol C k y = true}
    have hcardR : Fintype.card RightCol = 2 ^ ℓ := by
      let eqv : RightCol ≃ {y : GraphCol G // isNfcvCol C y = true} ⊕ {i : Fin d // d₀ ≤ i.val} :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | .inl y₀ => .inl ⟨y₀, hy⟩
            | .inr i => .inr ⟨i, by simpa [isRepairedRightCol] using hy⟩
          invFun := fun s ↦ match s with
            | .inl ⟨y₀, hy⟩ => ⟨.inl y₀, hy⟩
            | .inr ⟨i, hi⟩ => ⟨.inr i, by simpa [isRepairedRightCol] using hi⟩
          left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
          right_inv := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
      have hcard_d1 : Fintype.card {i : Fin d // d₀ ≤ i.val} = d₁ := by
        have hcomp := Fintype.card_subtype_compl (fun i : Fin d ↦ i.val < d₀)
        have hlt : Fintype.card {i : Fin d // i.val < d₀} = d₀ := by
          refine Fintype.card_congr
            { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
              invFun := fun j ↦ ⟨⟨j.val, by simp [d, repairedPadDim]; omega⟩, j.isLt⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin d₀)
        have heq_sub : Fintype.card {i : Fin d // ¬i.val < d₀} =
            Fintype.card {i : Fin d // d₀ ≤ i.val} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_lt)
        rw [Fintype.card_fin, hlt, heq_sub] at hcomp
        have hd_eq : d = d₀ + d₁ := rfl
        omega
      rw [Fintype.card_congr eqv, Fintype.card_sum, card_nfcvCol, hcard_d1]
      simp only [d₁, repairedPadRight]
      change 2 * m + (2 ^ ℓ - 2 * m) = 2 ^ ℓ
      omega
    have hR_pos : 0 < Fintype.card RightCol := by
      rw [hcardR]; exact Nat.pos_of_ne_zero (by positivity)
    let eL := Fintype.equivFin LeftCls
    let eR := Fintype.equivFin RightCol
    -- Rows `i ≥ d₀` route to extra class `⟨0, hd₀⟩`, which has the identical column-`0` profile!
    let rowCls : GraphRow G ⊕ Fin d → LeftCls
      | .inl x => .inl (rowToLeftClass C x)
      | .inr i => .inr (if hi : i.val < d₀ then ⟨i.val, hi⟩ else ⟨0, hd₀⟩)
    let evalLeft : LeftCls → (GraphCol G ⊕ Fin d) → Bool
      | .inl cls, .inl y => graphMatrix G (leftClassRepRow C cls) y
      | .inl _, .inr _ => false
      | .inr _, .inl _ => false
      | .inr j, .inr y => decide (j.val = y.val)
    let πL : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .alice (Fintype.card LeftCls) hL_pos (fun x ↦ eL (rowCls x)) fun idx ↦
        .bob 2 (by omega) (fun y ↦ if evalLeft (eL.symm idx) y then 1 else 0)
          fun b ↦ .output (decide (b.val = 1))
    let πR : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .bob (Fintype.card RightCol) hR_pos
        (fun y ↦ if hy : isRepairedRightCol C k y = true then eR ⟨y, hy⟩ else ⟨0, hR_pos⟩)
        fun idx ↦ .alice 2 (by omega)
          (fun x ↦ if repairedPaddedGraphMatrix G k x (eR.symm idx).val then 1 else 0)
          fun b ↦ .output (decide (b.val = 1))
    let π : MultiaryProtocol (GraphRow G ⊕ Fin d) (GraphCol G ⊕ Fin d) Bool :=
      .bob 2 (by omega) (fun y ↦ if isRepairedRightCol C k y then 1 else 0) fun b ↦
        if b.val = 0 then πL else πR
    have hrun : π.run = repairedPaddedGraphMatrix G k := by
      funext x y
      by_cases hy : isRepairedRightCol C k y = true
      · have hstep : π.run x y = πR.run x y := by simp [π, hy]
        rw [hstep]
        simp only [πR, MultiaryProtocol.run_bob, MultiaryProtocol.run_alice,
          MultiaryProtocol.run_output, hy, ↓reduceDIte, Equiv.symm_apply_apply]
        cases repairedPaddedGraphMatrix G k x y <;> simp
      · have hyf : isRepairedRightCol C k y = false := Bool.eq_false_iff.mpr hy
        have hstep : π.run x y = πL.run x y := by simp [π, hyf]
        rw [hstep]
        simp only [πL, MultiaryProtocol.run_alice, MultiaryProtocol.run_bob,
          MultiaryProtocol.run_output, Equiv.symm_apply_apply]
        have heval : evalLeft (rowCls x) y = repairedPaddedGraphMatrix G k x y := by
          rcases x with x₀ | i
          · rcases y with y₀ | j
            · exact graphMatrix_eq_leftClassRepRow hC_vc x₀ hyf
            · rfl
          · rcases y with y₀ | j
            · simp only [rowCls, evalLeft]
              exact (repairedPaddedGraphMatrix_inr_inl G k i y₀).symm
            · simp only [isRepairedRightCol, decide_eq_false_iff_not] at hyf
              have hj_lt : j.val < d₀ := Nat.lt_of_not_ge hyf
              rw [repairedPaddedGraphMatrix_inr_inr G k i j]
              by_cases hi : i.val < d₀
              · have hi' : ¬repairedPadLeft n (Fintype.card (OrderedEdge G)) k ≤ i.val :=
                  not_le.mpr hi
                simp [rowCls, hi, evalLeft, pinnedIdentityMatrix, Fin.ext_iff, hi']
              · have hi' : repairedPadLeft n (Fintype.card (OrderedEdge G)) k ≤ i.val :=
                  Nat.not_lt.mp hi
                have hne : i ≠ j := fun h ↦ hi (h ▸ hj_lt)
                simp [rowCls, hi, evalLeft, pinnedIdentityMatrix, hne, hi', eq_comm]
        rw [heval]
        cases repairedPaddedGraphMatrix G k x y <;> simp
    have hdepth : π.binaryDepth ≤ ℓ + 2 := by
      have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hdL : πL.binaryDepth ≤ ℓ + 1 := by
        simp only [πL, MultiaryProtocol.binaryDepth_alice, MultiaryProtocol.binaryDepth_bob,
          MultiaryProtocol.binaryDepth_output, hclog2]
        have hcL : Nat.clog 2 (Fintype.card LeftCls) ≤ ℓ := Nat.clog_le_of_le_pow hL_le
        refine Nat.add_le_add hcL (MultiaryProtocol.finMax_le fun _ ↦ ?_)
        exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
      have hdR : πR.binaryDepth ≤ ℓ + 1 := by
        simp only [πR, MultiaryProtocol.binaryDepth_bob, MultiaryProtocol.binaryDepth_alice,
          MultiaryProtocol.binaryDepth_output, hclog2, hcardR, Nat.clog_pow _ _ Nat.one_lt_two]
        refine Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ ?_) _
        exact Nat.add_le_add_left (MultiaryProtocol.finMax_le fun _ ↦ le_rfl) _
      simp only [π, MultiaryProtocol.binaryDepth_bob, hclog2]
      have hmax : MultiaryProtocol.finMax 2 (fun b ↦ (if b.val = 0 then πL else πR).binaryDepth) ≤
          ℓ + 1 := by
        refine MultiaryProtocol.finMax_le fun b ↦ ?_
        fin_cases b
        · simpa using hdL
        · simpa using hdR
      omega
    exact (MultiaryProtocol.communicationComplexity_le_binaryDepth π hrun).trans
      (by exact_mod_cast hdepth)
  · have hnc := isNonConstantMatrix_repairedPaddedGraphMatrix G k
    have hr := onePartitionNumber_repairedPaddedGraphMatrix_eq G k
    set r := 2 ^ (ℓ + 1) + minVertexCoverSize G - k
    have hpow : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
    have hr_gt : 2 ^ ℓ < r := by omega
    have hclog : ℓ + 1 ≤ Nat.clog 2 r :=
      Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hr_gt)
    have hcc := clog_onePartitionNumber_add_one_le_communicationComplexity hnc hr
    refine le_trans ?_ hcc
    exact_mod_cast (by omega : ℓ + 2 ≤ Nat.clog 2 r + 1)

/-- **Repaired NO-case (`main.tex:160, 195`):** for every graph `G` and every `k` with
`k < κ(G)` (`κ(G) > k`), `CC(repairedPaddedGraphMatrix G k) ≥ ℓ* + 3`. -/
public theorem communicationComplexity_repairedPaddedGraphMatrix_ge_of_gt {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k : ℕ} (hk : k < minVertexCoverSize G) :
    ((repairedPadExp n (Fintype.card (OrderedEdge G)) k + 3 : ℕ) : ℕ∞) ≤
      communicationComplexity (repairedPaddedGraphMatrix G k) := by
  set m := Fintype.card (OrderedEdge G)
  set ℓ := repairedPadExp n m k
  have hnc := isNonConstantMatrix_repairedPaddedGraphMatrix G k
  have hr := onePartitionNumber_repairedPaddedGraphMatrix_eq G k
  set r := 2 ^ (ℓ + 1) + minVertexCoverSize G - k
  have hr_gt : 2 ^ (ℓ + 1) < r := by omega
  have hclog : ℓ + 2 ≤ Nat.clog 2 r :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hr_gt)
  have hcc := clog_onePartitionNumber_add_one_le_communicationComplexity hnc hr
  refine le_trans ?_ hcc
  exact_mod_cast (by omega : ℓ + 3 ≤ Nat.clog 2 r + 1)

/-- **Exact decision equivalence (`main.tex:159-160, 192-197`):** for every finite simple graph
`G : SimpleGraph (Fin n)` and every target `k : ℕ`,
`κ(G) ≤ k ↔ CC(repairedPaddedGraphMatrix G k) ≤ ℓ* + 2`. -/
public theorem minVertexCoverSize_le_iff_communicationComplexity_repairedPaddedGraphMatrix_le
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    minVertexCoverSize G ≤ k ↔
      communicationComplexity (repairedPaddedGraphMatrix G k) ≤
        (repairedPadExp n (Fintype.card (OrderedEdge G)) k + 2 : ℕ) := by
  constructor
  · intro hk
    exact (communicationComplexity_repairedPaddedGraphMatrix_eq_of_le G hk).le
  · intro hcc
    by_contra hgt
    have hk : k < minVertexCoverSize G := Nat.lt_of_not_ge hgt
    have hge := communicationComplexity_repairedPaddedGraphMatrix_ge_of_gt G hk
    have hle := le_trans hge hcc
    have : repairedPadExp n (Fintype.card (OrderedEdge G)) k + 3 ≤
        repairedPadExp n (Fintype.card (OrderedEdge G)) k + 2 := by exact_mod_cast hle
    omega

end Papers.arxiv_2507_10426
