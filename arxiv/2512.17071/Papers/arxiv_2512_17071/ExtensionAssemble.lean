module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.Graphing.BalancedOrientation
public import Papers.arxiv_2512_17071.Deficiency
public import Papers.arxiv_2512_17071.SurgeryColorComb
public import Papers.arxiv_2512_17071.SurgeryComb
public import Papers.arxiv_2512_17071.SurgeryFlow
public import Papers.arxiv_2512_17071.SurgeryStubs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Multi-Copy Boundary Surgery Assembly

Formalizes the multi-copy boundary-surgery assembly stage of Kun–Tóth (`arXiv:2512.17071`,
Section 3.3.2 `\label{lemma:extension}` and Section 4 applications):
1. Partition of copy-0 boundary stubs `CopyStub` into single-tight cube pieces `some m` and the
   multi-tight boundary piece `none`, with cardinality, parity, deficiency-zero, and potential
   gradient bounds (`pieceStubs`, `stubPiece`, `even_card_pieceStubs`, `sum_pieceStubs_eq_zero`).
2. Generic replicated assembly `AssembledCore` / `asmGraph` across `deg^(2|ι|)` copies of
   `boxCopyGraph`, proving `deg`-regularity, `V₀` embedding, `M_n`-Lipschitz potentials with zero
   gradient across boundary edges, edge-preimage `deg^2`-divisibility, reachability from `V₀`,
   and `O(1/K)` boundary and extra-vertex bounds (`card_extra_le`, `card_bdry_le`).
3. Instantiations for all four constructions: `FlowAssembledData`, `BalancedAssembledData`,
   `SchreierAssembledData`, and `ColorAssembledData`.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section StubPartition

/-- Index type for cubes `m : ι → Fin K` with exactly one tight coordinate. -/
abbrev OneTightIdx (K : ℕ) (ι : Type*) [Fintype ι] :=
  {m : ι → Fin K // oneTightBox K m}

/-- Index of boundary surgery pieces in copy `0`: `some m` for single-tight cube `m`, and
`none` for the union `geTwoTightVerts` of multi-tight cubes. -/
abbrev PieceIdx (K : ℕ) (ι : Type*) [Fintype ι] :=
  Option (OneTightIdx K ι)

/-- Partition of copy-0 boundary stubs by piece index `p : PieceIdx K ι`. -/
noncomputable def pieceStubs {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    [Fintype (CopyStub G β K M_n D_n)] (p : PieceIdx K ι) :
    Finset (CopyStub G β K M_n D_n) := by
  classical
  exact match p with
  | some m => Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 ∈ cubeFinset M_n m.1
  | none => Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
      s.1.1 ∈ geTwoTightVerts K M_n D_n

lemma pieceStubs_some_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    [Fintype (CopyStub G β K M_n D_n)] (m : OneTightIdx K ι) :
    pieceStubs G β K M_n D_n (some m) = by
      classical exact Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
        s.1.1 ∈ cubeFinset M_n m.1 := by
  rfl

lemma pieceStubs_none_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    [Fintype (CopyStub G β K M_n D_n)] :
    pieceStubs G β K M_n D_n none = by
      classical exact Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦
        s.1.1 ∈ geTwoTightVerts K M_n D_n := by
  rfl

@[simp] lemma mem_pieceStubs_some {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] {m : OneTightIdx K ι}
    {s : CopyStub G β K M_n D_n} :
    s ∈ pieceStubs G β K M_n D_n (some m) ↔ s.1.1 ∈ cubeFinset M_n m.1 := by
  classical simp [pieceStubs]

@[simp] lemma mem_pieceStubs_none {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] {s : CopyStub G β K M_n D_n} :
    s ∈ pieceStubs G β K M_n D_n none ↔ s.1.1 ∈ geTwoTightVerts K M_n D_n := by
  classical simp [pieceStubs]

/-- Unique piece index `stubPiece s` containing a copy-0 boundary stub `s`. -/
noncomputable def stubPiece {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    (s : CopyStub G β K M_n D_n) : PieceIdx K ι := by
  classical
  exact if h : oneTightBox K (cubeOfVertex s.1.1) then some ⟨cubeOfVertex s.1.1, h⟩ else none

theorem mem_pieceStubs_iff_stubPiece {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (s : CopyStub G β K M_n D_n) (p : PieceIdx K ι) :
    s ∈ pieceStubs G β K M_n D_n p ↔ stubPiece s = p := by
  classical
  have hc := inCube_cubeOfVertex s.1.1
  constructor
  · intro hs
    rcases p with _ | m
    · rw [mem_pieceStubs_none, mem_geTwoTightVerts_iff] at hs
      rcases hs with ⟨m, hm1, hm2⟩
      have hm : cubeOfVertex s.1.1 = m := eq_of_inCube hc hm1
      dsimp only [stubPiece]
      refine dite_eq_right fun ho ↦ ?_
      rw [oneTightBox_def, hm] at ho
      rw [geTwoTightBox_def] at hm2
      omega
    · rw [mem_pieceStubs_some, mem_cubeFinset_iff] at hs
      have hm : cubeOfVertex s.1.1 = m.1 := eq_of_inCube hc hs
      dsimp only [stubPiece]
      rw [dite_eq_left (hm ▸ m.2)]
      exact congrArg some (Subtype.ext hm)
  · rintro rfl
    dsimp only [stubPiece]
    split_ifs with h1
    · rw [mem_pieceStubs_some, mem_cubeFinset_iff]
      exact hc
    · rw [mem_pieceStubs_none, mem_geTwoTightVerts_iff]
      refine ⟨cubeOfVertex s.1.1, hc, ?_⟩
      rw [oneTightBox_def] at h1
      rw [geTwoTightBox_def]
      have hne0 : tightCount K (cubeOfVertex s.1.1) ≠ 0 := fun h0 ↦
        isCopyStub_false_of_interior hD hβ_bound hβ_den
          (mem_interiorVerts_iff.mpr ⟨cubeOfVertex s.1.1, hc, by rw [interiorBox_def]; exact h0⟩)
          s.1.2 s.2
      omega

theorem mem_pieceStubs_stubPiece {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (s : CopyStub G β K M_n D_n) :
    s ∈ pieceStubs G β K M_n D_n (stubPiece s) :=
  (mem_pieceStubs_iff_stubPiece hD hβ_bound hβ_den s (stubPiece s)).mpr rfl

theorem pieceStubs_pairwiseDisjoint {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n : ℕ)
    [Fintype (CopyStub G β K M_n D_n)] :
    Set.PairwiseDisjoint (Set.univ : Set (PieceIdx K ι)) (pieceStubs G β K M_n D_n) := by
  intro p₁ _ p₂ _ hne
  refine Finset.disjoint_left.mpr fun s h1 h2 ↦ hne ?_
  have hc := inCube_cubeOfVertex s.1.1
  rcases p₁ with _ | m₁ <;> rcases p₂ with _ | m₂
  · rfl
  · rw [mem_pieceStubs_none, mem_geTwoTightVerts_iff] at h1
    rw [mem_pieceStubs_some, mem_cubeFinset_iff] at h2
    rcases h1 with ⟨m, hm1, hm2⟩
    have hm : m₂.1 = m := (eq_of_inCube hc h2).symm.trans (eq_of_inCube hc hm1)
    have ho := m₂.2
    rw [oneTightBox_def, hm] at ho
    rw [geTwoTightBox_def] at hm2
    omega
  · rw [mem_pieceStubs_some, mem_cubeFinset_iff] at h1
    rw [mem_pieceStubs_none, mem_geTwoTightVerts_iff] at h2
    rcases h2 with ⟨m, hm1, hm2⟩
    have hm : m₁.1 = m := (eq_of_inCube hc h1).symm.trans (eq_of_inCube hc hm1)
    have ho := m₁.2
    rw [oneTightBox_def, hm] at ho
    rw [geTwoTightBox_def] at hm2
    omega
  · rw [mem_pieceStubs_some, mem_cubeFinset_iff] at h1 h2
    exact congrArg some (Subtype.ext ((eq_of_inCube hc h1).symm.trans (eq_of_inCube hc h2)))

theorem sum_card_pieceStubs_some_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n d : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] [G.LocallyFinite]
    (hdeg : ∀ u, G.degree u = d) [Fintype (OneTightIdx K ι)] :
    ∑ m : OneTightIdx K ι, (pieceStubs G β K M_n D_n (some m)).card ≤
      d * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card := by
  classical
  have h1 : ∀ m : OneTightIdx K ι,
      (pieceStubs G β K M_n D_n (some m)).card ≤
        d * (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m.1).card := fun m ↦ by
    rw [pieceStubs_some_def]
    exact card_astub_le_d_mul hdeg (cubeFinset M_n m.1)
  have h2 : ∑ m : OneTightIdx K ι,
      (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m.1).card =
      (oneTightVerts (V := V) (ι := ι) K M_n D_n).card := by
    rw [oneTightVerts_eq_biUnion, Finset.card_biUnion fun _ _ _ _ hne ↦ cubeFinset_disjoint hne,
      ← Finset.sum_coe_sort (Finset.univ.filter (oneTightBox K))
        (fun m ↦ (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m).card)]
    exact Fintype.sum_equiv
      ((Equiv.subtypeEquivRight fun m ↦ by simp).trans (Equiv.refl _)) _ _ fun _ ↦ rfl
  calc ∑ m : OneTightIdx K ι, (pieceStubs G β K M_n D_n (some m)).card
      ≤ ∑ m : OneTightIdx K ι,
          d * (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m.1).card :=
        Finset.sum_le_sum fun m _ ↦ h1 m
    _ = d * ∑ m : OneTightIdx K ι,
          (cubeFinset (V := V) (ι := ι) (K := K) (scale := D_n) M_n m.1).card := by
        rw [Finset.mul_sum]
    _ = d * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card := by rw [h2]

theorem card_pieceStubs_none_le {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n d : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] [G.LocallyFinite]
    (hdeg : ∀ u, G.degree u = d) :
    (pieceStubs G β K M_n D_n none).card ≤
      d * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card := by
  classical
  rw [pieceStubs_none_def]
  exact card_astub_le_d_mul hdeg (geTwoTightVerts K M_n D_n)

theorem even_card_pieceStubs {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    {K M_n D_n : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    (hK : 2 ≤ K) (hι : 2 ≤ Fintype.card ι) (hM : Even M_n) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (p : PieceIdx K ι) :
    Even (pieceStubs G β K M_n D_n p).card := by
  classical
  rcases p with _ | m
  · rw [pieceStubs_none_def]
    exact even_card_geTwoTightStubs hβ hK hι hM hD hβ_bound hβ_den
  · rw [pieceStubs_some_def]
    exact even_card_oneTightStubs hβ hK hι hM hD hβ_bound hβ_den m.2

theorem sum_pieceStubs_eq_zero {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {K M_n D_n : ℕ} [Fintype (CopyStub G β K M_n D_n)]
    (hK : 2 ≤ K) (hD : 0 < D_n) {α : V × V → ℝ} (hα : IsFiniteCirculation G α)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (h_orth : ∀ b : ι, finiteEdgeInner G α (fun p ↦ (β b p : ℝ)) = 0)
    (p : PieceIdx K ι) :
    ∑ s ∈ pieceStubs G β K M_n D_n p, α (s.1.1.1, s.1.2) = 0 := by
  classical
  rcases p with _ | m
  · rw [pieceStubs_none_def,
      sum_stubs_eq_neg_sum_deficiency (hβ := hβ) hα (geTwoTightVerts K M_n D_n),
      boxCopyDeficiency_eq_zero_of_geTwoTight hK hD hα hβ_bound hβ_den h_orth, neg_zero]
  · rw [pieceStubs_some_def, sum_stubs_eq_neg_sum_deficiency (hβ := hβ) hα (cubeFinset M_n m.1)]
    have hm_tight : tightCount K m.1 = 1 := by rw [← oneTightBox_def]; exact m.2
    have hdef := deficiency_eq_zero_of_oneTight (hβ := hβ) hK hD dvd_rfl hα hβ_bound hβ_den
      h_orth hm_tight
    rw [← boxCopyGraph_def] at hdef
    rw [hdef, neg_zero]

/-- Target potential `potTarget x b = (x.2 b).1` on copy-0 box vertices. -/
def potTarget {V ι : Type*} {K M_n D_n : ℕ} (x : BoxVert V ι K M_n D_n) (b : ι) : ℝ :=
  ((x.2 b).1 : ℝ)

lemma potTarget_def {V ι : Type*} {K M_n D_n : ℕ} (x : BoxVert V ι K M_n D_n) (b : ι) :
    potTarget x b = ((x.2 b).1 : ℝ) := by rfl

@[simp] lemma potTarget_apply {V ι : Type*} {K M_n D_n : ℕ}
    (x : BoxVert V ι K M_n D_n) (b : ι) :
    potTarget x b = ((x.2 b).1 : ℝ) := by rfl

theorem potTarget_mem_Icc {V ι : Type*} {K M_n D_n : ℕ} (hD : 0 < D_n)
    (x : BoxVert V ι K M_n D_n) (b : ι) :
    potTarget x b ∈ Set.Icc (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ) := by
  rcases mem_boxCoords_iff.mp (x.2 b).2 with ⟨m, hm1, hm2, hq⟩
  rw [potTarget_apply, hq]
  push_cast
  have hD_pos : (0 : ℝ) < (D_n : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hm1) hD_pos.le,
    (div_le_iff₀ hD_pos).mpr ?_⟩
  exact_mod_cast (by simpa [Nat.mul_assoc] using hm2 : m ≤ K * M_n * D_n)

theorem abs_potTarget_sub_le_some {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    [Fintype (CopyStub G β K M_n D_n)] {m : OneTightIdx K ι}
    {s₁ s₂ : CopyStub G β K M_n D_n}
    (h₁ : s₁ ∈ pieceStubs G β K M_n D_n (some m))
    (h₂ : s₂ ∈ pieceStubs G β K M_n D_n (some m)) (b : ι) :
    |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max 1 1 : ℕ) + 1 : ℝ) * (M_n : ℝ) := by
  rw [mem_pieceStubs_some, mem_cubeFinset_iff, inCube_def] at h₁ h₂
  rw [potTarget_apply, potTarget_apply]
  have hb₁ := h₁ b
  have hb₂ := h₂ b
  have hlo₁ : (((m.1 b).1 * M_n : ℕ) : ℝ) < ((s₁.1.1.2 b).1 : ℝ) := by exact_mod_cast hb₁.1
  have hhi₁ : ((s₁.1.1.2 b).1 : ℝ) ≤ ((((m.1 b).1 + 1) * M_n : ℕ) : ℝ) := by
    exact_mod_cast hb₁.2
  have hlo₂ : (((m.1 b).1 * M_n : ℕ) : ℝ) < ((s₂.1.1.2 b).1 : ℝ) := by exact_mod_cast hb₂.1
  have hhi₂ : ((s₂.1.1.2 b).1 : ℝ) ≤ ((((m.1 b).1 + 1) * M_n : ℕ) : ℝ) := by
    exact_mod_cast hb₂.2
  have hdiff : ((((m.1 b).1 + 1) * M_n : ℕ) : ℝ) - (((m.1 b).1 * M_n : ℕ) : ℝ) = (M_n : ℝ) := by
    push_cast; ring
  have habs : |((s₂.1.1.2 b).1 : ℝ) - ((s₁.1.1.2 b).1 : ℝ)| ≤ (M_n : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hM0 : (0 : ℝ) ≤ (M_n : ℝ) := Nat.cast_nonneg M_n
  nlinarith

theorem abs_potTarget_sub_le_none {V ι : Type*}
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n : ℕ}
    (hD : 0 < D_n) (s₁ s₂ : CopyStub G β K M_n D_n) (b : ι) :
    |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max K 1 : ℕ) + 1 : ℝ) * (M_n : ℝ) := by
  have h₁ := potTarget_mem_Icc hD s₁.1.1 b
  have h₂ := potTarget_mem_Icc hD s₂.1.1 b
  have hpos : (0 : ℝ) < 1 / (D_n : ℝ) := by positivity
  have habs : |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (K : ℝ) * (M_n : ℝ) := by
    rw [show ((K * M_n : ℕ) : ℝ) = (K : ℝ) * (M_n : ℝ) by push_cast; ring] at h₁ h₂
    exact abs_sub_le_iff.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have hK : (K : ℝ) ≤ (2 * (max K 1 : ℕ) + 1 : ℝ) := by
    exact_mod_cast (by omega : K ≤ 2 * max K 1 + 1)
  have hM0 : (0 : ℝ) ≤ (M_n : ℝ) := Nat.cast_nonneg M_n
  exact habs.trans (mul_le_mul_of_nonneg_right hK hM0)

theorem nonempty_copyStub_of_ne_zero {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M_n) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hne : ∃ (b : ι) (u v : V), G.Adj u v ∧ β b (u, v) ≠ 0) :
    Nonempty (CopyStub G β K M_n D_n) := by
  rcases hne with ⟨b, u, v, huv, hnz⟩
  have hD_pos : (0 : ℚ) < (D_n : ℚ) := Nat.cast_pos.mpr hD
  have hpos_prod : 1 ≤ K * M_n * D_n := Nat.mul_pos (Nat.mul_pos hK hM) hD
  rcases lt_or_gt_of_ne hnz with hlt | hgt
  · have hmem : ((1 : ℚ) / (D_n : ℚ)) ∈ boxCoords K M_n D_n :=
      mem_boxCoords_iff.mpr ⟨1, le_rfl, hpos_prod, by simp⟩
    let q : BoxCoord K M_n D_n := ⟨1 / (D_n : ℚ), hmem⟩
    refine ⟨⟨((u, fun _ ↦ q), v), isCopyStub_iff.mpr ⟨huv, b, fun hmem' ↦ ?_⟩⟩⟩
    have hpos := boxCoords_pos hD hmem'
    rcases hβ_den b u v huv with ⟨z, hz⟩
    have hz_neg : z ≤ -1 := by
      have h1 : (z : ℚ) / (D_n : ℚ) < 0 := hz ▸ hlt
      have h2 : (z : ℚ) < 0 := by simpa using (div_lt_iff₀ hD_pos).mp h1
      have h3 : z < 0 := Int.cast_lt_zero.mp h2
      omega
    have hle0 : q.1 + β b (u, v) ≤ 0 := by
      dsimp [q]
      rw [hz, ← add_div, div_le_iff₀ hD_pos, zero_mul]
      exact_mod_cast (by omega : (1 : ℤ) + z ≤ 0)
    linarith
  · have hmem : (((K * M_n : ℕ) : ℚ)) ∈ boxCoords K M_n D_n :=
      mem_boxCoords_iff.mpr ⟨K * M_n * D_n, hpos_prod, le_rfl, by
        push_cast; field_simp [hD_pos.ne']⟩
    let q : BoxCoord K M_n D_n := ⟨((K * M_n : ℕ) : ℚ), hmem⟩
    refine ⟨⟨((u, fun _ ↦ q), v), isCopyStub_iff.mpr ⟨huv, b, fun hmem' ↦ ?_⟩⟩⟩
    have hle := boxCoords_le hD hmem'
    dsimp [q] at hle
    linarith

end StubPartition

section MultiCopyAssembly

/-- Undirected edge preimage `{e' : H.edgeSet | φ.mapEdgeSet e' = e}` of `e : G.edgeSet` under
a graph homomorphism `φ : H →g G`. -/
noncomputable def edgePreimage {W V : Type*} [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : H →g G) (e : G.edgeSet) : Finset H.edgeSet := by
  classical
  let _ : Fintype H.edgeSet := Subtype.fintype _
  exact Finset.univ.filter fun e' : H.edgeSet ↦ φ.mapEdgeSet e' = e

lemma mem_edgePreimage_iff {W V : Type*} [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : H →g G) (e : G.edgeSet) (e' : H.edgeSet) :
    e' ∈ edgePreimage φ e ↔ φ.mapEdgeSet e' = e := by
  classical
  simp [edgePreimage]

/-- Uniform interface for a family of boundary surgery pieces indexed by `p : PieceIdx K ι`,
gluing onto `pieceStubs G β K M_n D_n p` in each copy of `boxCopyGraph`. -/
structure AssembledCore {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) (β : ι → V × V → ℚ) (K M_n D_n deg : ℕ)
    [Fintype (CopyStub G β K M_n D_n)] where
  /-- Vertex type of piece `p`. -/
  P_Vert : PieceIdx K ι → Type (max u₁ u₂)
  /-- Fintype witness on `P_Vert p` (not registered as a global instance). -/
  P_fintype : ∀ p, Fintype (P_Vert p)
  /-- Decidable equality on `P_Vert p` (not registered as a global instance). -/
  P_decEq : ∀ p, DecidableEq (P_Vert p)
  /-- Simple graph of piece `p`. -/
  P_graph : ∀ p, SimpleGraph (P_Vert p)
  /-- Decidable adjacency on `P_graph p` (not registered as a global instance). -/
  P_decRel : ∀ p, DecidableRel (P_graph p).Adj
  /-- Port injection identifying `pieceStubs G β K M_n D_n p` with degree-`(deg - 1)` terminals. -/
  P_port : ∀ p : PieceIdx K ι, ↥(pieceStubs G β K M_n D_n p) → P_Vert p
  /-- `P_port p` is injective. -/
  P_port_inj : ∀ p, Function.Injective (P_port p)
  /-- Every port in `P_Vert p` has degree `deg - 1`. -/
  P_deg_port : ∀ p (s : ↥(pieceStubs G β K M_n D_n p)),
    @SimpleGraph.degree (P_Vert p) (P_graph p) (P_port p s)
      (@Subtype.fintype _ _ (fun a ↦
        @SimpleGraph.neighborSet.memDecidable (P_Vert p) (P_graph p) (P_port p s)
          (P_decRel p) a) (P_fintype p)) = deg - 1
  /-- Every non-port vertex in `P_Vert p` has degree `deg`. -/
  P_deg_other : ∀ p (u : P_Vert p), (∀ s, P_port p s ≠ u) →
    @SimpleGraph.degree (P_Vert p) (P_graph p) u
      (@Subtype.fintype _ _ (fun a ↦
        @SimpleGraph.neighborSet.memDecidable (P_Vert p) (P_graph p) u
          (P_decRel p) a) (P_fintype p)) = deg
  /-- Every vertex in `P_Vert p` is reachable from some port vertex. -/
  P_reach_port : ∀ p (u : P_Vert p), ∃ s, (P_graph p).Reachable (P_port p s) u
  /-- Graph homomorphism `P_graph p →g G`. -/
  P_hom : ∀ p, P_graph p →g G
  /-- Each port `P_port p s` maps to `s.1.1.2`. -/
  P_hom_port : ∀ p (s : ↥(pieceStubs G β K M_n D_n p)), P_hom p (P_port p s) = s.1.1.2
  /-- Coordinate potentials on `P_Vert p`. -/
  P_pot : ∀ p, ι → P_Vert p → ℝ
  /-- Potentials stay within `[1 / D_n, K * M_n]`. -/
  P_pot_range : ∀ p b u, P_pot p b u ∈ Set.Icc (1 / (D_n : ℝ)) ((K * M_n : ℕ) : ℝ)
  /-- Potentials at `P_port p s` agree with `potTarget s.1.1.1`. -/
  P_pot_port : ∀ p b (s : ↥(pieceStubs G β K M_n D_n p)),
    P_pot p b (P_port p s) = potTarget s.1.1.1 b
  /-- Potentials change by at most `M_n` across internal edges of `P_graph p`. -/
  P_pot_grad : ∀ p b u v, (P_graph p).Adj u v → |P_pot p b v - P_pot p b u| ≤ (M_n : ℝ)
  /-- Uniform vertex-bound multiplier `B` (independent of `K`, `M_n`, `D_n`, `ι`). -/
  P_vertBound : ℕ
  /-- Vertex count bound for single-tight pieces `some m` (`L₀ = 1`). -/
  P_card_le_some : ∀ m : OneTightIdx K ι,
    @Fintype.card (P_Vert (some m)) (P_fintype (some m)) ≤
      P_vertBound * max 1 1 * (pieceStubs G β K M_n D_n (some m)).card
  /-- Vertex count bound for the multi-tight piece `none` (`L₀ = K`). -/
  P_card_le_none :
    @Fintype.card (P_Vert none) (P_fintype none) ≤
      P_vertBound * max K 1 * (pieceStubs G β K M_n D_n none).card

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]

/-- Port vertex in `C.P_Vert (stubPiece s)` corresponding to copy-0 boundary stub `s`. -/
noncomputable def asmPiecePort (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (s : CopyStub G β K M_n D_n) : C.P_Vert (stubPiece s) :=
  C.P_port (stubPiece s) ⟨s, mem_pieceStubs_stubPiece hD hβ_bound hβ_den s⟩

lemma asmPiecePort_def (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (s : CopyStub G β K M_n D_n) :
    asmPiecePort C hD hβ_bound hβ_den s =
      C.P_port (stubPiece s) ⟨s, mem_pieceStubs_stubPiece hD hβ_bound hβ_den s⟩ := by rfl

lemma piece_port_eq_of_sigma_eq (C : AssembledCore G β K M_n D_n deg)
    {p₁ p₂ : PieceIdx K ι} {s₁ : ↥(pieceStubs G β K M_n D_n p₁)}
    {s₂ : ↥(pieceStubs G β K M_n D_n p₂)}
    (h : (⟨p₁, C.P_port p₁ s₁⟩ : Σ p, C.P_Vert p) = ⟨p₂, C.P_port p₂ s₂⟩) :
    s₁.1 = s₂.1 := by
  have hp : p₁ = p₂ := congrArg Sigma.fst h
  subst hp
  exact congrArg Subtype.val (C.P_port_inj p₁ (eq_of_heq (Sigma.mk.inj_iff.mp h).2))

lemma piece_sigma_eq_of_val_eq (C : AssembledCore G β K M_n D_n deg)
    {p₁ p₂ : PieceIdx K ι} (s₁ : ↥(pieceStubs G β K M_n D_n p₁))
    (s₂ : ↥(pieceStubs G β K M_n D_n p₂)) (hs : s₁.1 = s₂.1) :
    (⟨p₁, C.P_port p₁ s₁⟩ : Σ p, C.P_Vert p) = ⟨p₂, C.P_port p₂ s₂⟩ := by
  have hp : p₁ = p₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (pieceStubs_pairwiseDisjoint G β K M_n D_n (Set.mem_univ p₁) (Set.mem_univ p₂) hne)
      s₁.2 (hs ▸ s₂.2)
  subst hp
  have hs' : s₁ = s₂ := Subtype.ext hs
  subst hs'
  rfl

lemma asmPiecePort_sigma_inj (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)) :
    Function.Injective fun s : CopyStub G β K M_n D_n ↦
      (⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩ : Σ p, C.P_Vert p) :=
  fun _ _ h ↦ piece_port_eq_of_sigma_eq C h

/-- Single-copy glued vertex type `V₀ ⊕ (⨆ p, P_Vert p)`. -/
abbrev Copy0AsmVert (C : AssembledCore G β K M_n D_n deg) : Type (max u₁ u₂) :=
  BoxVert V ι K M_n D_n ⊕ ((p : PieceIdx K ι) × C.P_Vert p)

noncomputable instance instFintypeCopy0AsmVert (C : AssembledCore G β K M_n D_n deg) :
    Fintype (Copy0AsmVert C) := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  exact @instFintypeSum _ _ _ Sigma.instFintype

/-- Adjacency relation of the single-copy glued graph `copy0AsmGraph`. -/
def copy0AsmAdj (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) : Copy0AsmVert C → Copy0AsmVert C → Prop
  | Sum.inl x, Sum.inl y => (boxCopyGraph G β hβ K M_n D_n).Adj x y
  | Sum.inl x, Sum.inr ⟨p, u⟩ =>
      ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
  | Sum.inr ⟨p, u⟩, Sum.inl x =>
      ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
  | Sum.inr ⟨p₁, u₁⟩, Sum.inr ⟨p₂, u₂⟩ =>
      ∃ hp : p₁ = p₂, (C.P_graph p₁).Adj u₁ (hp ▸ u₂)

/-- Single-copy boundary-surgery graph `copy0AsmGraph`. -/
def copy0AsmGraph (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) : SimpleGraph (Copy0AsmVert C) where
  Adj := copy0AsmAdj hβ hD hβ_bound hβ_den C
  symm := ⟨fun x y h ↦ by
    rcases x with x | ⟨p₁, u₁⟩ <;> rcases y with y | ⟨p₂, u₂⟩
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x | ⟨p, u⟩
    · exact (boxCopyGraph G β hβ K M_n D_n).loopless.irrefl x h
    · rcases h with ⟨hp, hadj⟩; rw [Subsingleton.elim hp rfl] at hadj
      exact (C.P_graph p).loopless.irrefl u hadj⟩

/-- Graph homomorphism `copy0AsmGraph →g G`. -/
def copy0AsmHom (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) :
    copy0AsmGraph hβ hD hβ_bound hβ_den C →g G where
  toFun
    | Sum.inl x => x.1
    | Sum.inr ⟨p, u⟩ => C.P_hom p u
  map_rel' := by
    intro a b hadj
    rcases a with x | ⟨p₁, u₁⟩ <;> rcases b with y | ⟨p₂, u₂⟩
    · change (boxCopyGraph G β hβ K M_n D_n).Adj x y at hadj
      rw [boxCopyGraph_adj] at hadj; exact hadj.1
    · rcases hadj with ⟨s, rfl, hsig⟩
      have hp : p₂ = stubPiece s := congrArg Sigma.fst hsig
      subst hp
      obtain rfl : u₂ = asmPiecePort C hD hβ_bound hβ_den s :=
        eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      dsimp only [asmPiecePort]; rw [C.P_hom_port]
      exact (isCopyStub_iff.mp s.2).1
    · rcases hadj with ⟨s, rfl, hsig⟩
      have hp : p₁ = stubPiece s := congrArg Sigma.fst hsig
      subst hp
      obtain rfl : u₁ = asmPiecePort C hD hβ_bound hβ_den s :=
        eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
      dsimp only [asmPiecePort]; rw [C.P_hom_port]
      exact (isCopyStub_iff.mp s.2).1.symm
    · rcases hadj with ⟨rfl, hadj⟩
      exact (C.P_hom p₁).map_rel hadj

private lemma copy0AsmGraph_degree (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hdeg_pos : 1 ≤ deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (u : Copy0AsmVert C)
    [Fintype ((copy0AsmGraph hβ hD hβ_bound hβ_den C).neighborSet u)] :
    (copy0AsmGraph hβ hD hβ_bound hβ_den C).degree u = deg := by
  classical
  let H := copy0AsmGraph hβ hD hβ_bound hβ_den C
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  let _ : ∀ p, DecidableEq (C.P_Vert p) := C.P_decEq
  let _ : ∀ p, DecidableRel (C.P_graph p).Adj := C.P_decRel
  have hinj := asmPiecePort_sigma_inj C hD hβ_bound hβ_den
  rcases u with x | ⟨p, w⟩
  · let e : H.neighborSet (Sum.inl x) ≃
        (boxCopyGraph G β hβ K M_n D_n).neighborSet x ⊕
          {s : CopyStub G β K M_n D_n // s.1.1 = x} :=
      { toFun := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl y' => Sum.inl ⟨y', hy⟩
          | Sum.inr ⟨p', u'⟩ => Sum.inr ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        invFun := fun
          | Sum.inl y' => ⟨Sum.inl y'.1, y'.2⟩
          | Sum.inr s =>
              ⟨Sum.inr ⟨stubPiece s.1, asmPiecePort C hD hβ_bound hβ_den s.1⟩, ⟨s.1, s.2, rfl⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          rcases y with y' | ⟨p', u'⟩
          · rfl
          · exact Subtype.ext (congrArg Sum.inr (Classical.choose_spec hy).2.symm)
        right_inv := fun
          | Sum.inl ⟨_, _⟩ => rfl
          | Sum.inr s => congrArg Sum.inr <| Subtype.ext <|
              hinj (Classical.choose_spec
                (⟨s.1, s.2, rfl⟩ : H.Adj (Sum.inl x)
                  (Sum.inr ⟨stubPiece s.1, asmPiecePort C hD hβ_bound hβ_den s.1⟩))).2.symm }
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum,
      SimpleGraph.card_neighborSet_eq_degree,
      show Fintype.card {s : CopyStub G β K M_n D_n // s.1.1 = x} =
        (Finset.univ.filter fun s : CopyStub G β K M_n D_n ↦ s.1.1 = x).card by
        rw [Fintype.card_subtype],
      boxCopyGraph_degree_add_stub_card x, hdeg x.1]
  · by_cases hport : ∃ s : ↥(pieceStubs G β K M_n D_n p), C.P_port p s = w
    · obtain ⟨s₀, rfl⟩ := hport
      have hsp0 : (⟨p, C.P_port p s₀⟩ : Σ p', C.P_Vert p') =
          ⟨stubPiece s₀.1, asmPiecePort C hD hβ_bound hβ_den s₀.1⟩ :=
        piece_sigma_eq_of_val_eq C s₀ ⟨s₀.1, mem_pieceStubs_stubPiece hD hβ_bound hβ_den s₀.1⟩ rfl
      let e : H.neighborSet (Sum.inr ⟨p, C.P_port p s₀⟩) ≃
          (C.P_graph p).neighborSet (C.P_port p s₀) ⊕ Unit :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | Sum.inl _ => Sum.inr ()
            | Sum.inr ⟨p', u'⟩ => Sum.inl ⟨hy.1 ▸ u', hy.2⟩
          invFun := fun
            | Sum.inl v => ⟨Sum.inr ⟨p, v.1⟩, ⟨rfl, v.2⟩⟩
            | Sum.inr () => ⟨Sum.inl s₀.1.1.1, ⟨s₀.1, rfl, hsp0⟩⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with x' | ⟨p', u'⟩
            · rcases hy with ⟨s', rfl, hsp'⟩
              have hs_eq : s' = s₀.1 := hinj (hsp'.symm.trans hsp0)
              subst hs_eq; rfl
            · rcases hy with ⟨rfl, _⟩; rfl
          right_inv := fun
            | Sum.inl ⟨_, _⟩ => rfl
            | Sum.inr () => rfl }
      rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_sum,
        Fintype.card_unit, SimpleGraph.card_neighborSet_eq_degree,
        show (C.P_graph p).degree (C.P_port p s₀) = deg - 1 by convert C.P_deg_port p s₀,
        Nat.sub_add_cancel hdeg_pos]
    · push Not at hport
      let e : H.neighborSet (Sum.inr ⟨p, w⟩) ≃ (C.P_graph p).neighborSet w :=
        { toFun := fun ⟨y, hy⟩ ↦ match y with
            | Sum.inl x' => False.elim <| by
                rcases hy with ⟨s', rfl, hsp'⟩
                have hp : stubPiece s' = p := (congrArg Sigma.fst hsp').symm
                have hw' : C.P_port p ⟨s', hp ▸ mem_pieceStubs_stubPiece hD hβ_bound hβ_den s'⟩ =
                  w := by
                  refine eq_of_heq (HEq.trans ?_ (Sigma.mk.inj_iff.mp hsp').2.symm)
                  rcases hp with rfl; rfl
                exact hport _ hw'
            | Sum.inr ⟨p', u'⟩ => ⟨hy.1 ▸ u', hy.2⟩
          invFun := fun v ↦ ⟨Sum.inr ⟨p, v.1⟩, ⟨rfl, v.2⟩⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with x' | ⟨p', u'⟩
            · rcases hy with ⟨s', rfl, hsp'⟩
              have hp : stubPiece s' = p := (congrArg Sigma.fst hsp').symm
              have hw' : C.P_port p ⟨s', hp ▸ mem_pieceStubs_stubPiece hD hβ_bound hβ_den s'⟩ =
                w := by
                refine eq_of_heq (HEq.trans ?_ (Sigma.mk.inj_iff.mp hsp').2.symm)
                rcases hp with rfl; rfl
              exact False.elim (hport _ hw')
            · rcases hy with ⟨rfl, _⟩; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
        SimpleGraph.card_neighborSet_eq_degree]
      convert C.P_deg_other p w hport

/-- Extra (non-`V₀`) vertex set across all `(deg ^ 2) ^ |ι|` copies. -/
abbrev AsmExtraVert (C : AssembledCore G β K M_n D_n deg) : Type (max u₁ u₂) :=
  (_ : ι → Fin (deg ^ 2)) × (p : PieceIdx K ι) × C.P_Vert p

noncomputable instance instFintypeAsmExtraVert (C : AssembledCore G β K M_n D_n deg) :
    Fintype (AsmExtraVert C) := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  exact Sigma.instFintype

/-- Vertex set of the replicated boundary-surgery assembly across `(deg ^ 2) ^ |ι|` copies. -/
abbrev AsmVert (C : AssembledCore G β K M_n D_n deg) : Type (max u₁ u₂) :=
  ((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) ⊕ AsmExtraVert C

noncomputable instance instFintypeAsmVert (C : AssembledCore G β K M_n D_n deg) :
    Fintype (AsmVert C) :=
  @instFintypeSum _ _ _ (instFintypeAsmExtraVert C)

lemma card_asmVert (C : AssembledCore G β K M_n D_n deg) :
    Fintype.card (AsmVert C) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) +
        Fintype.card (AsmExtraVert C) := by
  change Fintype.card (((ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) ⊕ AsmExtraVert C) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Left (`V₀`) endpoint of boundary bridge `(r, s)`. -/
def asmBridgeLeft {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) : AsmVert C :=
  Sum.inl (r, s.1.1)

lemma asmBridgeLeft_def {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmBridgeLeft (C := C) r s = Sum.inl (r, s.1.1) := by rfl

/-- Right (piece port) endpoint of boundary bridge `(r, s)`. -/
noncomputable def asmBridgeRight (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) : AsmVert C :=
  Sum.inr ⟨r, stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩

lemma asmBridgeRight_def (C : AssembledCore G β K M_n D_n deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmBridgeRight C hD hβ_bound hβ_den r s =
      Sum.inr ⟨r, stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩ := by rfl

/-- Adjacency relation of the replicated assembly graph `asmGraph`. -/
def asmAdj (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) : AsmVert C → AsmVert C → Prop
  | Sum.inl a, Sum.inl b => (boxCopyUnionGraph G β hβ K M_n (deg ^ 2) D_n).Adj a b
  | Sum.inl (r, x), Sum.inr ⟨r', p, u⟩ =>
      r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
  | Sum.inr ⟨r', p, u⟩, Sum.inl (r, x) =>
      r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩
  | Sum.inr ⟨r₁, p₁, u₁⟩, Sum.inr ⟨r₂, p₂, u₂⟩ =>
      r₁ = r₂ ∧ ∃ hp : p₁ = p₂, (C.P_graph p₁).Adj u₁ (hp ▸ u₂)

/-- Replicated boundary-surgery graph `asmGraph` on `AsmVert C`. -/
def asmGraph (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) : SimpleGraph (AsmVert C) where
  Adj := asmAdj hβ hD hβ_bound hβ_den C
  symm := ⟨fun x y h ↦ by
    rcases x with a | ⟨r₁, p₁, u₁⟩ <;> rcases y with b | ⟨r₂, p₂, u₂⟩
    · exact h.symm
    · rcases a with ⟨r, x⟩; exact h
    · rcases b with ⟨r, x⟩; exact h
    · rcases h with ⟨rfl, rfl, hadj⟩; exact ⟨rfl, rfl, hadj.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with a | ⟨r, p, u⟩
    · exact (boxCopyUnionGraph G β hβ K M_n (deg ^ 2) D_n).loopless.irrefl a h
    · rcases h with ⟨_, hp, hadj⟩; rw [Subsingleton.elim hp rfl] at hadj
      exact (C.P_graph p).loopless.irrefl u hadj⟩

@[simp] lemma asmGraph_adj_inl_inl {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    {a b : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n} :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (Sum.inl a) (Sum.inl b) ↔
      (boxCopyUnionGraph G β hβ K M_n (deg ^ 2) D_n).Adj a b := by rfl

@[simp] lemma asmGraph_adj_inl_inr {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    {r r' : ι → Fin (deg ^ 2)} {x : BoxVert V ι K M_n D_n}
    {p : PieceIdx K ι} {u : C.P_Vert p} :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (Sum.inl (r, x)) (Sum.inr ⟨r', p, u⟩) ↔
      r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩ := by
  rfl

@[simp] lemma asmGraph_adj_inr_inl {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    {r r' : ι → Fin (deg ^ 2)} {x : BoxVert V ι K M_n D_n}
    {p : PieceIdx K ι} {u : C.P_Vert p} :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (Sum.inr ⟨r', p, u⟩) (Sum.inl (r, x)) ↔
      r = r' ∧ ∃ s : CopyStub G β K M_n D_n, s.1.1 = x ∧
        (⟨p, u⟩ : Σ p', C.P_Vert p') = ⟨stubPiece s, asmPiecePort C hD hβ_bound hβ_den s⟩ := by
  rfl

@[simp] lemma asmGraph_adj_inr_inr {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    {r₁ r₂ : ι → Fin (deg ^ 2)} {p₁ p₂ : PieceIdx K ι}
    {u₁ : C.P_Vert p₁} {u₂ : C.P_Vert p₂} :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj (Sum.inr ⟨r₁, p₁, u₁⟩) (Sum.inr ⟨r₂, p₂, u₂⟩) ↔
      r₁ = r₂ ∧ ∃ hp : p₁ = p₂, (C.P_graph p₁).Adj u₁ (hp ▸ u₂) := by rfl

lemma asmGraph_bridge_adj (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg)
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj
      (asmBridgeLeft r s) (asmBridgeRight C hD hβ_bound hβ_den r s) :=
  ⟨rfl, s, rfl, rfl⟩

/-- Canonical splitting `AsmVert C ≃ (ι → Fin (deg ^ 2)) × Copy0AsmVert C` into `(deg ^ 2) ^ |ι|`
disjoint isomorphic copies of the single-copy assembly. -/
def asmCopyEquiv (C : AssembledCore G β K M_n D_n deg) :
    AsmVert C ≃ (ι → Fin (deg ^ 2)) × Copy0AsmVert C where
  toFun
    | Sum.inl (r, x) => (r, Sum.inl x)
    | Sum.inr ⟨r, p, u⟩ => (r, Sum.inr ⟨p, u⟩)
  invFun
    | (r, Sum.inl x) => Sum.inl (r, x)
    | (r, Sum.inr ⟨p, u⟩) => Sum.inr ⟨r, p, u⟩
  left_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr ⟨_, _, _⟩ => rfl
  right_inv
    | (_, Sum.inl _) => rfl
    | (_, Sum.inr ⟨_, _⟩) => rfl

private lemma asmCopyEquiv_adj_iff (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (a b : AsmVert C) :
    (asmGraph hβ hD hβ_bound hβ_den C).Adj a b ↔
      (asmCopyEquiv C a).1 = (asmCopyEquiv C b).1 ∧
        (copy0AsmGraph hβ hD hβ_bound hβ_den C).Adj
          (asmCopyEquiv C a).2 (asmCopyEquiv C b).2 := by
  rcases a with ⟨r₁, x₁⟩ | ⟨r₁, p₁, u₁⟩ <;> rcases b with ⟨r₂, x₂⟩ | ⟨r₂, p₂, u₂⟩
  · exact boxCopyUnionGraph_adj
  · rfl
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
  · rfl

/-- `asmGraph` is `deg`-regular everywhere. -/
theorem asmGraph_degree (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hdeg_pos : 1 ≤ deg)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (u : AsmVert C)
    [Fintype ((asmGraph hβ hD hβ_bound hβ_den C).neighborSet u)] :
    (asmGraph hβ hD hβ_bound hβ_den C).degree u = deg := by
  classical
  let H := asmGraph hβ hD hβ_bound hβ_den C
  let H₀ := copy0AsmGraph hβ hD hβ_bound hβ_den C
  let e : H.neighborSet u ≃ H₀.neighborSet (asmCopyEquiv C u).2 :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨(asmCopyEquiv C v).2, ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C u v).mp hv).2⟩
      invFun := fun ⟨w, hw⟩ ↦
        ⟨(asmCopyEquiv C).symm ((asmCopyEquiv C u).1, w),
          (asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C u _).mpr ⟨by simp, by simpa using hw⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        have hr := ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C u v).mp hv).1
        change (asmCopyEquiv C).symm ((asmCopyEquiv C u).1, (asmCopyEquiv C v).2) = v
        rw [hr]; exact (asmCopyEquiv C).symm_apply_apply v
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp) }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    SimpleGraph.card_neighborSet_eq_degree]
  exact copy0AsmGraph_degree hβ hdeg hdeg_pos hD hβ_bound hβ_den C (asmCopyEquiv C u).2

/-- Graph homomorphism `asmHom : asmGraph →g G` extending `boxProj0Hom` on `V₀`. -/
def asmHom (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) :
    asmGraph hβ hD hβ_bound hβ_den C →g G where
  toFun u := copy0AsmHom hβ hD hβ_bound hβ_den C (asmCopyEquiv C u).2
  map_rel' := fun {a b} hadj ↦
    (copy0AsmHom hβ hD hβ_bound hβ_den C).map_rel
      ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C a b).mp hadj).2

@[simp] lemma asmHom_inl {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n) :
    asmHom hβ hD hβ_bound hβ_den C (Sum.inl (r, x)) = x.1 := by rfl

@[simp] lemma asmHom_inr {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (p : PieceIdx K ι) (u : C.P_Vert p) :
    asmHom hβ hD hβ_bound hβ_den C (Sum.inr ⟨r, p, u⟩) = C.P_hom p u := by rfl

@[simp] lemma asmHom_bridgeLeft {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmHom hβ hD hβ_bound hβ_den C (asmBridgeLeft r s) = s.1.1.1 := by rfl

@[simp] lemma asmHom_bridgeRight {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    {hD : 0 < D_n} {hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ)}
    {hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ)}
    {C : AssembledCore G β K M_n D_n deg}
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmHom hβ hD hβ_bound hβ_den C (asmBridgeRight C hD hβ_bound hβ_den r s) = s.1.2 := by
  dsimp [asmBridgeRight, asmHom, copy0AsmHom, asmCopyEquiv, asmPiecePort]
  exact C.P_hom_port (stubPiece s) _

/-- Exact undirected edge-preimage cardinality formula for `asmHom`. -/
theorem card_edgePreimage_asmHom (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (e : G.edgeSet) :
    (edgePreimage (asmHom hβ hD hβ_bound hβ_den C) e).card =
      (deg ^ 2) ^ Fintype.card ι *
        (edgePreimage (copy0AsmHom hβ hD hβ_bound hβ_den C) e).card := by
  classical
  let H := asmGraph hβ hD hβ_bound hβ_den C
  let H₀ := copy0AsmGraph hβ hD hβ_bound hβ_den C
  let φ := asmHom hβ hD hβ_bound hβ_den C
  let φ₀ := copy0AsmHom hβ hD hβ_bound hβ_den C
  let R := ι → Fin (deg ^ 2)
  have hexR : ∀ e' : H.edgeSet, ∃ r : R, ∀ a ∈ e'.1, (asmCopyEquiv C a).1 = r := fun ⟨z, hz⟩ ↦ by
    induction z using Sym2.ind with
    | _ a b =>
      dsimp only [SimpleGraph.edgeSet, Set.mem_ofPred_eq] at hz
      refine ⟨(asmCopyEquiv C a).1, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with hxa | hxb
      · rw [hxa]
      · rw [hxb]; exact ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C a b).mp hz).1.symm
  let copyOfEdge (e' : H.edgeSet) : R := Classical.choose (hexR e')
  have hcopyOfEdge : ∀ (e' : H.edgeSet) (a : AsmVert C),
      a ∈ e'.1 → (asmCopyEquiv C a).1 = copyOfEdge e' :=
    fun e' ↦ Classical.choose_spec (hexR e')
  have hmap : ∀ (r : R) (e₀ : H₀.edgeSet),
      φ.mapEdgeSet ⟨Sym2.map (fun w ↦ (asmCopyEquiv C).symm (r, w)) e₀.1, by
        rcases e₀ with ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ x y =>
          dsimp only [SimpleGraph.edgeSet, Set.mem_ofPred_eq] at hz ⊢
          exact (asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C _ _).mpr ⟨by simp,
            by simpa using hz⟩⟩ =
      φ₀.mapEdgeSet e₀ := by
    intro r ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      apply Subtype.ext; simp [SimpleGraph.Hom.mapEdgeSet, φ, asmHom, φ₀]
  rw [← Fintype.card_fin (deg ^ 2), ← Fintype.card_fun, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij
    (fun (e' : H.edgeSet) (_ : e' ∈ edgePreimage φ e) ↦
      (copyOfEdge e',
        (⟨Sym2.map (fun a ↦ (asmCopyEquiv C a).2) e'.1, by
          rcases e' with ⟨z, hz⟩
          induction z using Sym2.ind with
          | _ a b =>
            dsimp only [SimpleGraph.edgeSet, Set.mem_ofPred_eq] at hz ⊢
            exact ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C a b).mp hz).2⟩ : H₀.edgeSet)))
    ?_ ?_ ?_
  · intro e' he'
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_edgePreimage_iff φ₀ e _).mpr ?_⟩
    refine Eq.trans ?_ ((mem_edgePreimage_iff φ e e').mp he')
    rcases e' with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      apply Subtype.ext; simp [SimpleGraph.Hom.mapEdgeSet, φ, asmHom, φ₀]
  · intro e₁ _ e₂ _ heq
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
    have hr_eq : copyOfEdge e₁ = copyOfEdge e₂ := heq.1
    rcases e₁ with ⟨z₁, hz₁⟩; rcases e₂ with ⟨z₂, hz₂⟩
    induction z₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction z₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have ha1 := hcopyOfEdge ⟨s(a₁, b₁), hz₁⟩ a₁ (Sym2.mem_mk_left a₁ b₁)
        have hb1 := hcopyOfEdge ⟨s(a₁, b₁), hz₁⟩ b₁ (Sym2.mem_mk_right a₁ b₁)
        have ha2 := hcopyOfEdge ⟨s(a₂, b₂), hz₂⟩ a₂ (Sym2.mem_mk_left a₂ b₂)
        have hb2 := hcopyOfEdge ⟨s(a₂, b₂), hz₂⟩ b₂ (Sym2.mem_mk_right a₂ b₂)
        have hsym : s((asmCopyEquiv C a₁).2, (asmCopyEquiv C b₁).2) =
            s((asmCopyEquiv C a₂).2, (asmCopyEquiv C b₂).2) := heq.2
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' := (asmCopyEquiv C).injective (Prod.ext (ha1.trans (hr_eq.trans ha2.symm)) ha)
          have hb' := (asmCopyEquiv C).injective (Prod.ext (hb1.trans (hr_eq.trans hb2.symm)) hb)
          subst ha'; subst hb'; rfl
        · have ha' := (asmCopyEquiv C).injective (Prod.ext (ha1.trans (hr_eq.trans hb2.symm)) ha)
          have hb' := (asmCopyEquiv C).injective (Prod.ext (hb1.trans (hr_eq.trans ha2.symm)) hb)
          subst ha'; subst hb'; exact Subtype.ext Sym2.eq_swap
  · intro ⟨r, e₀⟩ hp
    rcases Finset.mem_product.mp hp with ⟨_, he₀⟩
    let e' : H.edgeSet := ⟨Sym2.map (fun w ↦ (asmCopyEquiv C).symm (r, w)) e₀.1, by
      rcases e₀ with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ x y =>
        dsimp only [SimpleGraph.edgeSet, Set.mem_ofPred_eq] at hz ⊢
        exact (asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C _ _).mpr ⟨by simp, by simpa using hz⟩⟩
    refine ⟨e', (mem_edgePreimage_iff φ e e').mpr ((hmap r e₀).trans
      ((mem_edgePreimage_iff φ₀ e e₀).mp he₀)), ?_⟩
    rcases e₀ with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ x y =>
      apply Prod.ext
      · have h1 := hcopyOfEdge e' ((asmCopyEquiv C).symm (r, x)) (Sym2.mem_mk_left _ _)
        simp only [Equiv.apply_symm_apply] at h1
        exact h1.symm
      · apply Subtype.ext; simp [e']

/-- For `1 ≤ |ι|`, `deg ^ 2` divides the edge-preimage size `|(edgePreimage (asmHom ...) e)|`
for every edge `e : G.edgeSet`. -/
theorem dvd_card_edgePreimage_asmHom (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hι : 1 ≤ Fintype.card ι) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (e : G.edgeSet) :
    deg ^ 2 ∣ (edgePreimage (asmHom hβ hD hβ_bound hβ_den C) e).card := by
  rw [card_edgePreimage_asmHom hβ hD hβ_bound hβ_den C e]
  refine dvd_mul_of_dvd_left ⟨(deg ^ 2) ^ (Fintype.card ι - 1), ?_⟩ _
  rw [← pow_succ', Nat.sub_add_cancel hι]

/-- Directed edge preimage divisibility by `deg ^ 2` for `asmHom` when `1 ≤ |ι|`. -/
theorem dvd_ncard_dirEdgePreimage_asmHom (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hι : 1 ≤ Fintype.card ι) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (u v : V) :
    deg ^ 2 ∣
      {p : AsmVert C × AsmVert C |
        (asmGraph hβ hD hβ_bound hβ_den C).Adj p.1 p.2 ∧
          asmHom hβ hD hβ_bound hβ_den C p.1 = u ∧
          asmHom hβ hD hβ_bound hβ_den C p.2 = v}.ncard := by
  classical
  let H := asmGraph hβ hD hβ_bound hβ_den C
  let H₀ := copy0AsmGraph hβ hD hβ_bound hβ_den C
  let φ := asmHom hβ hD hβ_bound hβ_den C
  let φ₀ := copy0AsmHom hβ hD hβ_bound hβ_den C
  let S := Finset.univ.filter fun p : AsmVert C × AsmVert C ↦ H.Adj p.1 p.2 ∧ φ p.1 = u ∧ φ p.2 = v
  let S₀ := Finset.univ.filter fun p : Copy0AsmVert C × Copy0AsmVert C ↦
    H₀.Adj p.1 p.2 ∧ φ₀ p.1 = u ∧ φ₀ p.2 = v
  have hnc1 : {p : AsmVert C × AsmVert C | H.Adj p.1 p.2 ∧ φ p.1 = u ∧
    φ p.2 = v}.ncard = S.card := by
    rw [show {p : AsmVert C × AsmVert C | H.Adj p.1 p.2 ∧ φ p.1 = u ∧ φ p.2 = v} = (S : Set _) by
      ext; simp [S], Set.ncard_coe_finset]
  have hcard : S.card = (deg ^ 2) ^ Fintype.card ι * S₀.card := by
    rw [← Fintype.card_fin (deg ^ 2), ← Fintype.card_fun, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij
      (fun p _ ↦ ((asmCopyEquiv C p.1).1, ((asmCopyEquiv C p.1).2, (asmCopyEquiv C p.2).2)))
      (fun p hp ↦ by
        rcases (Finset.mem_filter.mp hp).2 with ⟨hadj, hu, hv⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C p.1 p.2).mp hadj).2, hu, hv⟩⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        have hr1 := ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C p₁.1 p₁.2).mp
          (Finset.mem_filter.mp hp₁).2.1).1
        have hr2 := ((asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C p₂.1 p₂.2).mp
          (Finset.mem_filter.mp hp₂).2.1).1
        exact Prod.ext ((asmCopyEquiv C).injective (Prod.ext heq.1 heq.2.1))
          ((asmCopyEquiv C).injective (Prod.ext (hr1.symm.trans (heq.1.trans hr2)) heq.2.2)))
      (fun ⟨r, q₀⟩ hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨_, hq₀⟩
        rcases (Finset.mem_filter.mp hq₀).2 with ⟨hadj₀, hu, hv⟩
        refine ⟨((asmCopyEquiv C).symm (r, q₀.1), (asmCopyEquiv C).symm (r, q₀.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (asmCopyEquiv_adj_iff hβ hD hβ_bound hβ_den C _ _).mpr ⟨by simp, by simpa using hadj₀⟩,
            by simpa [φ, asmHom] using hu, by simpa [φ, asmHom] using hv⟩,
          by simp⟩)
  rw [hnc1, hcard]
  refine dvd_mul_of_dvd_left ⟨(deg ^ 2) ^ (Fintype.card ι - 1), ?_⟩ _
  rw [← pow_succ', Nat.sub_add_cancel hι]

/-- Extended rational-grid potentials on `AsmVert C`. -/
noncomputable def asmPot (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (C : AssembledCore G β K M_n D_n deg) (b : ι) : AsmVert C → ℝ
  | Sum.inl (r, x) => ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r b, x.2 b)).1 : ℝ)
  | Sum.inr ⟨_, p, u⟩ => C.P_pot p b u

@[simp] lemma asmPot_inl (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n) :
    asmPot hdeg hD C b (Sum.inl (r, x)) =
      ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r b, x.2 b)).1 : ℝ) := by rfl

@[simp] lemma asmPot_inr (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r : ι → Fin (deg ^ 2)) (p : PieceIdx K ι) (u : C.P_Vert p) :
    asmPot hdeg hD C b (Sum.inr ⟨r, p, u⟩) = C.P_pot p b u := by rfl

theorem asmPot_mem_Icc (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (C : AssembledCore G β K M_n D_n deg) (b : ι) (u : AsmVert C) :
    asmPot hdeg hD C b u ∈ Set.Icc (1 / ((deg ^ 2 * D_n : ℕ) : ℝ)) ((K * M_n : ℕ) : ℝ) := by
  rcases u with ⟨r, x⟩ | ⟨_, p, w⟩
  · rw [asmPot_inl]
    let q := copyCoordEquiv (Nat.pow_pos hdeg) hD (r b, x.2 b)
    rcases mem_boxCoords_iff.mp q.2 with ⟨m, hm1, hm2, hq⟩
    change (q.1 : ℝ) ∈ _; rw [hq]; push_cast
    have hs_prod : (0 : ℝ) < (deg ^ 2 : ℝ) * (D_n : ℝ) := by positivity
    refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hm1) hs_prod.le,
      (div_le_iff₀ hs_prod).mpr ?_⟩
    exact_mod_cast (by simpa [Nat.mul_assoc] using hm2 : m ≤ K * M_n * (deg ^ 2 * D_n))
  · rw [asmPot_inr]
    rcases C.P_pot_range p b w with ⟨hlo, hhi⟩
    have hD_pos : (0 : ℝ) < (D_n : ℝ) := Nat.cast_pos.mpr hD
    have h1 : 1 ≤ deg ^ 2 := Nat.one_le_pow 2 deg hdeg
    have hleD : (D_n : ℝ) ≤ ((deg ^ 2 * D_n : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : D_n ≤ deg ^ 2 * D_n)
    exact ⟨(one_div_le_one_div_of_le hD_pos hleD).trans hlo, hhi⟩

theorem asmPot_inl_sub {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    (hdeg : 1 ≤ deg) (hD : 0 < D_n) (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r : ι → Fin (deg ^ 2)) {x y : BoxVert V ι K M_n D_n}
    (hadj : (boxCopyGraph G β hβ K M_n D_n).Adj x y) :
    asmPot hdeg hD C b (Sum.inl (r, y)) - asmPot hdeg hD C b (Sum.inl (r, x)) =
      (β b (x.1, y.1) : ℝ) := by
  rw [boxCopyGraph_adj] at hadj
  rw [asmPot_inl, asmPot_inl, ← Rat.cast_sub, copyCoordEquiv_sub, hadj.2 b]

theorem asmPot_bridge_sub (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r s) -
        asmPot hdeg hD C b (asmBridgeLeft r s) =
      ((s.1.1.2 b).1 : ℝ) - ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r b, s.1.1.2 b)).1 : ℝ) := by
  dsimp [asmBridgeRight, asmBridgeLeft, asmPiecePort]
  rw [asmPot_inr, asmPot_inl, C.P_pot_port, potTarget_apply]

/-- Across copies `r₁, r₂`, the bridge gradient depends only on `(r₁ b, r₂ b)` and is strictly
injective in `r b`. -/
theorem asmPot_bridge_sub_copy_eq (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r₁ r₂ : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    (asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r₂ s) -
        asmPot hdeg hD C b (asmBridgeLeft r₂ s)) -
      (asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r₁ s) -
        asmPot hdeg hD C b (asmBridgeLeft r₁ s)) =
      ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r₁ b, s.1.1.2 b)).1 : ℝ) -
        ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r₂ b, s.1.1.2 b)).1 : ℝ) := by
  rw [asmPot_bridge_sub, asmPot_bridge_sub]; ring

theorem asmPot_bridge_sub_ne_of_ne (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    {r₁ r₂ : ι → Fin (deg ^ 2)} (hr : r₁ b ≠ r₂ b) (s : CopyStub G β K M_n D_n) :
    asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r₁ s) -
        asmPot hdeg hD C b (asmBridgeLeft r₁ s) ≠
      asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r₂ s) -
        asmPot hdeg hD C b (asmBridgeLeft r₂ s) := by
  intro heq
  have h1 := asmPot_bridge_sub_copy_eq hdeg hD hβ_bound hβ_den C b r₁ r₂ s
  rw [heq, sub_self] at h1
  have hq : (copyCoordEquiv (Nat.pow_pos hdeg) hD (r₂ b, s.1.1.2 b)).1 -
      (copyCoordEquiv (Nat.pow_pos hdeg) hD (r₁ b, s.1.1.2 b)).1 = ((0 : ℤ) : ℚ) / (D_n : ℚ) := by
    simp only [Int.cast_zero, zero_div]
    exact_mod_cast (by linarith :
      ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r₂ b, s.1.1.2 b)).1 : ℝ) -
        ((copyCoordEquiv (Nat.pow_pos hdeg) hD (r₁ b, s.1.1.2 b)).1 : ℝ) = 0)
  exact hr (copyCoordEquiv_eq_coset_of_sub_intDiv (Nat.pow_pos hdeg) hD hq)

theorem abs_asmPot_bridge_sub_le (hdeg : 1 ≤ deg) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (b : ι)
    (r : ι → Fin (deg ^ 2)) (s : CopyStub G β K M_n D_n) :
    |asmPot hdeg hD C b (asmBridgeRight C hD hβ_bound hβ_den r s) -
        asmPot hdeg hD C b (asmBridgeLeft r s)| ≤ 1 := by
  rw [asmPot_bridge_sub]
  have hs_pos : 0 < deg ^ 2 := Nat.pow_pos hdeg
  have hD_pos : (0 : ℚ) < (D_n : ℚ) := Nat.cast_pos.mpr hD
  have h1q : (1 : ℚ) / (D_n : ℚ) ∈ boxCoords K M_n D_n := by
    rcases mem_boxCoords_iff.mp (s.1.1.2 b).2 with ⟨m, hm1, hm2, _⟩
    exact mem_boxCoords_iff.mpr ⟨1, le_rfl, hm1.trans hm2, by simp⟩
  let q₁ : BoxCoord K M_n D_n := ⟨1 / (D_n : ℚ), h1q⟩
  have hsub := copyCoordEquiv_sub hs_pos hD (r b) q₁ (s.1.1.2 b)
  have hpos1 : (0 : ℚ) < (copyCoordEquiv hs_pos hD (r b, q₁)).1 :=
    boxCoords_pos (Nat.mul_pos hs_pos hD) (copyCoordEquiv hs_pos hD (r b, q₁)).2
  have hle1 : (copyCoordEquiv hs_pos hD (r b, q₁)).1 ≤ (1 : ℕ) :=
    (copyCoordEquiv_le_nat_iff hs_pos hD (r b) q₁ 1).mpr
      ((div_le_one hD_pos).mpr (by exact_mod_cast hD))
  have hq1_nonneg : (0 : ℚ) ≤ (1 : ℚ) / (D_n : ℚ) := by positivity
  have hq1_le : (1 : ℚ) / (D_n : ℚ) ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast hD)
  have hdiff_q : |(s.1.1.2 b).1 - (copyCoordEquiv hs_pos hD (r b, s.1.1.2 b)).1| ≤ 1 := by
    have heq : (s.1.1.2 b).1 - (copyCoordEquiv hs_pos hD (r b, s.1.1.2 b)).1 =
        (1 : ℚ) / (D_n : ℚ) - (copyCoordEquiv hs_pos hD (r b, q₁)).1 := by
      dsimp [q₁] at hsub; linarith
    rw [heq]; norm_num at hle1
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast hdiff_q

/-- `M_n`-Lipschitz property of `asmPot b` along all edges of `asmGraph`. -/
theorem asmPot_grad {hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)}
    (hdeg : 1 ≤ deg) (hM : 1 ≤ M_n) (hD : 0 < D_n)
    (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (b : ι) {u v : AsmVert C}
    (hadj : (asmGraph hβ hD hβ_bound hβ_den C).Adj u v) :
    |asmPot hdeg hD C b v - asmPot hdeg hD C b u| ≤ (M_n : ℝ) := by
  have h1M : (1 : ℝ) ≤ (M_n : ℝ) := by exact_mod_cast hM
  rcases u with ⟨r₁, x₁⟩ | ⟨r₁, p₁, w₁⟩ <;> rcases v with ⟨r₂, x₂⟩ | ⟨r₂, p₂, w₂⟩
  · rw [asmGraph_adj_inl_inl, boxCopyUnionGraph_adj] at hadj
    rcases hadj with ⟨rfl, hadj'⟩
    rw [asmPot_inl_sub hdeg hD C b r₁ hadj', boxCopyGraph_adj] at *
    exact_mod_cast hβ_bound b x₁.1 x₂.1 hadj'.1
  · rcases hadj with ⟨rfl, s, rfl, hsp⟩
    have hp : p₂ = stubPiece s := congrArg Sigma.fst hsp
    subst hp
    obtain rfl : w₂ = asmPiecePort C hD hβ_bound hβ_den s :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsp).2
    exact (abs_asmPot_bridge_sub_le hdeg hD hβ_bound hβ_den C b r₁ s).trans h1M
  · rw [abs_sub_comm]
    rcases hadj with ⟨rfl, s, rfl, hsp⟩
    have hp : p₁ = stubPiece s := congrArg Sigma.fst hsp
    subst hp
    obtain rfl : w₁ = asmPiecePort C hD hβ_bound hβ_den s :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsp).2
    exact (abs_asmPot_bridge_sub_le hdeg hD hβ_bound hβ_den C b r₂ s).trans h1M
  · rcases hadj with ⟨rfl, rfl, hadj'⟩
    rw [asmPot_inr, asmPot_inr]
    exact C.P_pot_grad p₁ b w₁ w₂ hadj'

/-- Every vertex of `AsmVert C` is reachable in `asmGraph` from some `V₀` vertex
`Sum.inl (r, x)`. -/
theorem asm_reach_inl (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v))
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) (u : AsmVert C) :
    ∃ (r : ι → Fin (deg ^ 2)) (x : BoxVert V ι K M_n D_n),
      (asmGraph hβ hD hβ_bound hβ_den C).Reachable (Sum.inl (r, x)) u := by
  rcases u with ⟨r, x⟩ | ⟨r, p, w⟩
  · exact ⟨r, x, SimpleGraph.Reachable.refl _⟩
  · obtain ⟨s, ⟨walk⟩⟩ := C.P_reach_port p w
    have hsig : (⟨p, C.P_port p s⟩ : Σ p', C.P_Vert p') =
        ⟨stubPiece s.1, asmPiecePort C hD hβ_bound hβ_den s.1⟩ :=
      piece_sigma_eq_of_val_eq C s ⟨s.1, mem_pieceStubs_stubPiece hD hβ_bound hβ_den s.1⟩ rfl
    have hbr : (asmGraph hβ hD hβ_bound hβ_den C).Adj
        (Sum.inl (r, s.1.1.1)) (Sum.inr ⟨r, p, C.P_port p s⟩) := ⟨rfl, s.1, rfl, hsig⟩
    let f : C.P_graph p →g asmGraph hβ hD hβ_bound hβ_den C :=
      ⟨fun z ↦ Sum.inr ⟨r, p, z⟩, fun h ↦ ⟨rfl, rfl, h⟩⟩
    exact ⟨r, s.1.1.1, hbr.reachable.trans ⟨walk.map f⟩⟩

omit [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype (CopyStub G β K M_n D_n)] in
/-- Nonemptiness of the boundary bridge index type `(ι → Fin (deg ^ 2)) × CopyStub ...` whenever
`deg ≥ 1` and `β` is not identically zero on `G`-edges. -/
theorem nonempty_asmBridge_of_ne_zero (hdeg : 1 ≤ deg) (hK : 1 ≤ K) (hM : 1 ≤ M_n) (hD : 0 < D_n)
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (hne : ∃ (b : ι) (u v : V), G.Adj u v ∧ β b (u, v) ≠ 0) :
    Nonempty ((ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n) := by
  let _ : NeZero (deg ^ 2) := ⟨(Nat.pow_pos hdeg).ne'⟩
  obtain ⟨s⟩ := nonempty_copyStub_of_ne_zero hK hM hD hβ_den hne
  exact ⟨(fun _ ↦ 0, s)⟩

/-- `O(1 / K)` integer bound on the number of extra (non-`V₀`) vertices in `AsmVert C`:
`K * |Extra| ≤ C.P_vertBound * deg * (2 * |ι| + 4 * choose(|ι|, 2)) * |AsmVert C|`. -/
theorem card_extra_le_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hK : 1 ≤ K)
    (C : AssembledCore G β K M_n D_n deg) :
    K * Fintype.card (AsmExtraVert C) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card (AsmVert C) := by
  classical
  let _ : ∀ p, Fintype (C.P_Vert p) := C.P_fintype
  have hsome : K * ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m)) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι) * Fintype.card (BoxVert V ι K M_n D_n) := by
    have h1 : ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m)) ≤
        C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) := calc
      ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m))
          ≤ ∑ m : OneTightIdx K ι,
              C.P_vertBound * max 1 1 * (pieceStubs G β K M_n D_n (some m)).card :=
            Finset.sum_le_sum fun m _ ↦ C.P_card_le_some m
      _ = C.P_vertBound * ∑ m : OneTightIdx K ι, (pieceStubs G β K M_n D_n (some m)).card := by
            simp [Finset.mul_sum]
      _ ≤ C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) :=
            Nat.mul_le_mul_left _ (sum_card_pieceStubs_some_le hdeg)
    have h2 := card_oneTightVerts_le_nat (V := V) (ι := ι) K M_n D_n
    calc K * ∑ m : OneTightIdx K ι, Fintype.card (C.P_Vert (some m))
        ≤ K * (C.P_vertBound * (deg * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card)) :=
          Nat.mul_le_mul_left K h1
      _ = C.P_vertBound * deg * (K * (oneTightVerts (V := V) (ι := ι) K M_n D_n).card) := by ring
      _ ≤ C.P_vertBound * deg *
            (2 * Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ h2
      _ = C.P_vertBound * deg * (2 * Fintype.card ι) * Fintype.card (BoxVert V ι K M_n D_n) := by
          ring
  have hnone : K * Fintype.card (C.P_Vert none) ≤
      C.P_vertBound * deg * (4 * (Fintype.card ι).choose 2) *
        Fintype.card (BoxVert V ι K M_n D_n) := by
    have h1 : Fintype.card (C.P_Vert none) ≤
        C.P_vertBound * K * (deg * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card) := by
      have hmax : max K 1 = K := Nat.max_eq_left hK
      exact (C.P_card_le_none).trans (by
        rw [hmax]; exact Nat.mul_le_mul_left _ (card_pieceStubs_none_le hdeg))
    have h2 := card_geTwoTightVerts_le_nat (V := V) (ι := ι) K M_n D_n
    calc K * Fintype.card (C.P_Vert none)
        ≤ K * (C.P_vertBound * K * (deg * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card)) :=
          Nat.mul_le_mul_left K h1
      _ = C.P_vertBound * deg *
            (K ^ 2 * (geTwoTightVerts (V := V) (ι := ι) K M_n D_n).card) := by ring
      _ ≤ C.P_vertBound * deg *
            (4 * (Fintype.card ι).choose 2 * Fintype.card (BoxVert V ι K M_n D_n)) :=
          Nat.mul_le_mul_left _ h2
      _ = C.P_vertBound * deg * (4 * (Fintype.card ι).choose 2) *
            Fintype.card (BoxVert V ι K M_n D_n) := by ring
  have hcopy0 : K * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p) ≤
      C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
        Fintype.card (BoxVert V ι K M_n D_n) := by
    rw [Fintype.card_sigma, Fintype.sum_option, add_comm, mul_add]
    exact (Nat.add_le_add hsome hnone).trans_eq (by ring)
  have hR : Fintype.card (ι → Fin (deg ^ 2)) = (deg ^ 2) ^ Fintype.card ι := by simp
  have hv0_le : (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) ≤
      Fintype.card (AsmVert C) := by rw [card_asmVert]; exact Nat.le_add_right _ _
  have hextra_card : Fintype.card (AsmExtraVert C) =
      (deg ^ 2) ^ Fintype.card ι * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p) := by
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (ι →
      Fin (deg ^ 2)) ((p : PieceIdx K ι) × C.P_Vert p)), Fintype.card_prod, hR]
  calc K * Fintype.card (AsmExtraVert C)
      = (deg ^ 2) ^ Fintype.card ι * (K * Fintype.card ((p : PieceIdx K ι) × C.P_Vert p)) := by
          rw [hextra_card]; ring
    _ ≤ (deg ^ 2) ^ Fintype.card ι *
          (C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
            Fintype.card (BoxVert V ι K M_n D_n)) := Nat.mul_le_mul_left _ hcopy0
    _ = C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
          ((deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n)) := by ring
    _ ≤ C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) *
          Fintype.card (AsmVert C) := Nat.mul_le_mul_left _ hv0_le

/-- `O(1 / K)` real-ratio bound on extra vertices in `AsmVert C`. -/
theorem card_extra_le [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hK : 1 ≤ K)
    (C : AssembledCore G β K M_n D_n deg) :
    (Fintype.card (AsmExtraVert C) : ℝ) / (Fintype.card (AsmVert C) : ℝ) ≤
      ((C.P_vertBound * deg * (2 * Fintype.card ι + 4 * (Fintype.card ι).choose 2) : ℕ) : ℝ) /
        (K : ℝ) := by
  by_cases hV0 : Fintype.card (AsmVert C) = 0
  · simp only [hV0, Nat.cast_zero, div_zero]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (Fintype.card (AsmVert C) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  rw [div_le_div_iff₀ hV_pos hK_pos, mul_comm]
  exact_mod_cast card_extra_le_nat hdeg hK C

/-- `O(1 / K)` integer bound on the number of boundary bridge edges:
`K * |(ι → Fin (deg ^ 2)) × CopyStub| ≤ |ι| * deg * |AsmVert C|`. -/
theorem card_bdry_le_nat [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hK : 1 ≤ K)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) :
    K * Fintype.card ((ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n) ≤
      Fintype.card ι * deg * Fintype.card (AsmVert C) := by
  have hstub := card_copyStub_le (G := G) (β := β) (K := K) (M_n := M_n) (D_n := D_n)
    hK hD hβ_bound hβ_den
  have hdir : dirEdgeCount G = deg * Fintype.card V := by
    rw [dirEdgeCount_eq_sum_degree]; simp [hdeg, mul_comm]
  have hbox : Fintype.card (BoxVert V ι K M_n D_n) =
      Fintype.card V * (K * M_n * D_n) ^ Fintype.card ι := card_boxVert hD
  have hR : Fintype.card (ι → Fin (deg ^ 2)) = (deg ^ 2) ^ Fintype.card ι := by simp
  have hv0_le : (deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n) ≤
      Fintype.card (AsmVert C) := by rw [card_asmVert]; exact Nat.le_add_right _ _
  calc K * Fintype.card ((ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n)
      = (deg ^ 2) ^ Fintype.card ι * (K * Fintype.card (CopyStub G β K M_n D_n)) := by
          rw [Fintype.card_prod, hR]; ring
    _ ≤ (deg ^ 2) ^ Fintype.card ι *
          (Fintype.card ι * dirEdgeCount G * (K * M_n * D_n) ^ Fintype.card ι) :=
          Nat.mul_le_mul_left _ hstub
    _ = Fintype.card ι * deg *
          ((deg ^ 2) ^ Fintype.card ι * Fintype.card (BoxVert V ι K M_n D_n)) := by
          rw [hdir, hbox]; ring
    _ ≤ Fintype.card ι * deg * Fintype.card (AsmVert C) := Nat.mul_le_mul_left _ hv0_le

/-- `O(1 / K)` real-ratio bound on boundary bridge edges. -/
theorem card_bdry_le [G.LocallyFinite] (hdeg : ∀ u, G.degree u = deg) (hK : 1 ≤ K)
    (hD : 0 < D_n) (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
    (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
    (C : AssembledCore G β K M_n D_n deg) :
    (Fintype.card ((ι → Fin (deg ^ 2)) × CopyStub G β K M_n D_n) : ℝ) /
        (Fintype.card (AsmVert C) : ℝ) ≤
      ((Fintype.card ι * deg : ℕ) : ℝ) / (K : ℝ) := by
  by_cases hV0 : Fintype.card (AsmVert C) = 0
  · simp only [hV0, Nat.cast_zero, div_zero]; positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < (Fintype.card (AsmVert C) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  rw [div_le_div_iff₀ hV_pos hK_pos, mul_comm]
  exact_mod_cast card_bdry_le_nat hdeg hK hD hβ_bound hβ_den C

end MultiCopyAssembly

end Papers.arxiv_2512_17071
