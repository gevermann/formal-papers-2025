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

public import Papers.arxiv_2505_11947.TrailAdmissibility

/-!
# Tree-Based Criterion, Minimum-Support Sequences, and Base Tier `r*(N)`

Final structure-theorem characterization of tree-based networks, minimum-weight `𝒞`-admissible
bit-sequence encodings on trails, head-finset counting, and `baseTier N = #W-fences`
(`arXiv:2505.11947v1`).

## Main declarations

- `IsRootedBinaryPhylogeneticNetwork.isTreeBased_iff_forall_zigZagDecomp_not_isWFence`,
  `IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_nFence_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_evenFence_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_crown_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork` invariants
  (`reticulationCount_eq_card_wFences_of_mem_minimumSupportNetworks`,
  `baseTier_eq_card_wFences`)

## Source correspondence

- `takatora-counting.tex`: Theorem 4(3),
  Eq. `(7)`, and Section 5 (line 828).
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

section ZigZagFinal
variable {V : Type*} [Fintype V] {N : Digraph V}
namespace IsRootedBinaryPhylogeneticNetwork

/-- A rooted binary phylogenetic network is tree-based if and only if its maximal zig-zag trail
decomposition contains no `W`-fence. -/
theorem isTreeBased_iff_forall_zigZagDecomp_not_isWFence
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    IsTreeBased N ↔ ∀ Z ∈ zigZagDecomp N, ¬ IsWFence N Z := by
  rw [isTreeBased_iff_supportTrees_nonempty]
  have hne_iff : (supportTrees N).Nonempty ↔ Nonempty {T : Digraph V // T ∈ supportTrees N} :=
    ⟨fun ⟨T, hT⟩ ↦ ⟨⟨T, hT⟩⟩, fun ⟨T⟩ ↦ ⟨T.1, T.2⟩⟩
  rw [hne_iff, Equiv.nonempty_congr hN.supportTreesEquivPi]
  constructor
  · rintro ⟨f⟩ Z hZ hW
    exact hN.not_exists_isAdmissibleOn_of_isWFence hW
      ⟨((f ⟨Z, hZ⟩).1 : Set (V × V)), (f ⟨Z, hZ⟩).2⟩
  · intro hno; refine ⟨fun ⟨Z, hZ⟩ ↦ Classical.choice ?_⟩
    rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with hC | hM | hNf | hW
    · have hC0 := hC
      obtain ⟨-, -, -, e, v, hcl, he0, he1⟩ := hC
      let b : Fin Z.edgeCount → Bool := fun i ↦ decide (Even i.1)
      exact ⟨⟨(bitSeqEquivEdgeSubset e b).1,
        (hN.isAdmissibleOn_crown_iff_bitSeq hC0 hcl he0 he1 b).mpr (.inl fun _ ↦ rfl)⟩⟩
    · obtain ⟨hF, hev, hm2, e, v, he0, he1⟩ := hM
      obtain ⟨r, hr⟩ := hev
      let b : Fin Z.edgeCount → Bool := fun i ↦ decide (i.1 = 0 ∨ Odd i.1)
      have hb_adm : IsAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) := by
        refine (hN.isAdmissibleOn_mFence_iff_bitSeq hF ⟨r, hr⟩ hm2 he0 he1 b).mpr
          ⟨0, Nat.zero_le _, by simp [b],
            by simp [b, show Odd (Z.edgeCount - 1) from ⟨r - 1, by omega⟩],
            fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, fun k _ hk ↦ ?_⟩
        exact ⟨by simp [b, show Odd (2 * k + 1) from ⟨k, rfl⟩],
          decide_eq_false (by
            have hne0 : 2 * k + 2 ≠ 0 := by omega
            have hno : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
            exact not_or.mpr ⟨hne0, hno⟩)⟩
      exact ⟨⟨(bitSeqEquivEdgeSubset e b).1, hb_adm⟩⟩
    · obtain ⟨hF, hodd, -, e, v, he0, he1⟩ := hNf
      let b : Fin Z.edgeCount → Bool := fun i ↦ decide (Even i.1)
      exact ⟨⟨(bitSeqEquivEdgeSubset e b).1,
        (hN.isAdmissibleOn_nFence_iff_bitSeq hF hodd he0 he1 b).mpr fun _ ↦ rfl⟩⟩
    · exact absurd hW (hno Z hZ)

/-- On any `N`-fence trail ordering `e`, `IsCAdmissibleOn N Z` is uniquely realized by
`b i = decide (Even i.1)`, of cardinality `(Z.edgeCount + 1) / 2`. -/
theorem isCAdmissibleOn_nFence_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) (hodd : Odd Z.edgeCount)
    (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1)
    (b : Fin Z.edgeCount → Bool) :
    IsCAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      ∀ i : Fin Z.edgeCount, b i = decide (Even i.1) := by
  obtain ⟨r, hr⟩ := hodd
  let f : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1, by omega⟩
  let g : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  let w : (Fin Z.edgeCount → Bool) → ℕ := fun b' ↦
    (Finset.univ.filter fun i ↦ b' i = true).card
  have hwt : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      w b' = (∑ k : Fin r,
        ((if b' (f k) = true then 1 else 0) + (if b' (g k) = true then 1 else 0))) + 1 := by
    intro b' hb'
    obtain ⟨-, hbl, -⟩ := (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b').mp hb'
    let eqv : Fin (2 * r + 1) ≃ Fin Z.edgeCount := finCongr (by omega)
    rw [show w b' = ∑ i : Fin Z.edgeCount, if b' i = true then 1 else 0 by
        dsimp [w]; rw [Finset.card_filter],
      ← Equiv.sum_comp eqv, Fin.sum_univ_castSucc, sum_fin_two_mul r]
    have hlast : b' (eqv (Fin.last (2 * r))) = true :=
      (Fin.ext (by simp [eqv]; omega) :
        eqv (Fin.last (2 * r)) = ⟨Z.edgeCount - 1, by omega⟩) ▸ hbl
    simp only [hlast, ↓reduceIte]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rfl
  have horA : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      ∀ k : Fin r, b' (f k) = true ∨ b' (g k) = true := fun b' hb' k ↦
    ((hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b').mp hb').2.2 (2 * k.1) (by omega)
  have hlower : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      r + 1 ≤ w b' := fun b' hb' ↦ by
    rw [hwt b' hb']; have := (pair_sum_ge_and_eq b' f g (horA b' hb')).1; omega
  let b₀ : Fin Z.edgeCount → Bool := fun i ↦ decide (Even i.1)
  have hb₀A : IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b₀).1 : Set (V × V)) := by
    refine (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b₀).mpr ⟨rfl, ?_, fun i hi ↦ ?_⟩
    · exact decide_eq_true ⟨r, by dsimp; omega⟩
    · rcases Nat.even_or_odd i with he | ho
      · exact .inl (decide_eq_true he)
      · exact .inr (decide_eq_true (by obtain ⟨k, rfl⟩ := ho; exact ⟨k + 1, by dsimp; omega⟩))
  have hwb₀ : w b₀ = r + 1 := by
    dsimp [w, b₀]; rw [card_evenSeq, hr]; omega
  rw [isCAdmissibleOn_iff_bitSeq]
  constructor
  · rintro ⟨hbA, hbmin⟩
    have hbw : w b = r + 1 := le_antisymm (hwb₀ ▸ hbmin b₀ hb₀A) (hlower b hbA)
    have hne := (pair_sum_ge_and_eq b f g (horA b hbA)).2 (by rw [hwt b hbA] at hbw; omega)
    obtain ⟨hb0, -, hcons⟩ := (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b).mp hbA
    have heven : ∀ k : ℕ, (hk : k ≤ r) → b ⟨2 * k, by omega⟩ = true := fun k hk ↦ by
      induction k with
      | zero => exact hb0
      | succ k ih =>
        have hk1 := bool_ne_of_true (ih (by omega)) (hne ⟨k, by omega⟩)
        exact (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 1 + 1, by omega⟩ : Fin Z.edgeCount) = ⟨2 * (k + 1), by omega⟩) ▸
          (hcons (2 * k + 1) (by omega)).resolve_left (by simp [g, hk1])
    intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [two_mul] using heven k (by omega)
    · simpa [g] using bool_ne_of_true (heven k (by omega)) (hne ⟨k, by omega⟩)
  · intro hb
    have hbe : b = b₀ := funext hb
    subst hbe; refine ⟨hb₀A, fun b' hb' ↦ ?_⟩
    change w b₀ ≤ w b'; rw [hwb₀]; exact hlower b' hb'

/-- On any even-length fence trail ordering `e` (`M`-fence or `W`-fence), `IsCAdmissibleOn N Z`
corresponds to the `m / 2` transition sequences `⟨1(01)^p(10)^q 1⟩` of weight
`Z.edgeCount / 2 + 1`. -/
theorem isCAdmissibleOn_evenFence_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) (hev : Even Z.edgeCount) (hm2 : 2 ≤ Z.edgeCount)
    (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1)
    (b : Fin Z.edgeCount → Bool) :
    IsCAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      ∃ p : ℕ, ∃ _ : p ≤ (Z.edgeCount - 2) / 2,
        b ⟨0, by omega⟩ = true ∧ b ⟨Z.edgeCount - 1, by omega⟩ = true ∧
        (∀ k : ℕ, (hk : k < p) →
          b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
        (∀ k : ℕ, p ≤ k → (hk : k < (Z.edgeCount - 2) / 2) →
          b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) := by
  obtain ⟨r0, hr0⟩ := hev; set r := (Z.edgeCount - 2) / 2
  let eqv : Fin (2 * r + 2) ≃ Fin Z.edgeCount := finCongr (by omega)
  let f : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  let g : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1 + 2, by omega⟩
  let w : (Fin Z.edgeCount → Bool) → ℕ := fun b' ↦
    (Finset.univ.filter fun i ↦ b' i = true).card
  have hwt : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      w b' = (∑ k : Fin r,
        ((if b' (f k) = true then 1 else 0) + (if b' (g k) = true then 1 else 0))) + 2 := by
    intro b' hb'
    obtain ⟨hb0, hbm, -⟩ := (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b').mp hb'
    rw [show w b' = ∑ i : Fin Z.edgeCount, if b' i = true then 1 else 0 by
        dsimp [w]; rw [Finset.card_filter],
      ← Equiv.sum_comp eqv, Fin.sum_univ_castSucc, Fin.sum_univ_succ, sum_fin_two_mul r]
    have h0 : (if b' (eqv (Fin.castSucc 0)) = true then 1 else 0) = 1 := by
      rw [show eqv (Fin.castSucc 0) = ⟨0, by omega⟩ by ext; simp [eqv], hb0]; rfl
    have hl : (if b' (eqv (Fin.last (2 * r + 1))) = true then 1 else 0) = 1 := by
      rw [show eqv (Fin.last (2 * r + 1)) = ⟨Z.edgeCount - 1, by omega⟩ by ext; simp [eqv]; omega,
        hbm]; rfl
    have hsum : (∑ k : Fin r,
        ((if b' (eqv (Fin.castSucc (Fin.succ ⟨2 * k.1, by omega⟩))) = true then 1 else 0) +
        (if b' (eqv (Fin.castSucc (Fin.succ ⟨2 * k.1 + 1, by omega⟩))) = true then 1 else 0))) =
        ∑ k : Fin r,
          ((if b' (f k) = true then 1 else 0) + (if b' (g k) = true then 1 else 0)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show eqv (Fin.castSucc (Fin.succ ⟨2 * k.1, by omega⟩)) = f k by ext; simp [eqv, f],
          show eqv (Fin.castSucc (Fin.succ ⟨2 * k.1 + 1, by omega⟩)) = g k by ext; simp [eqv, g]]
    rw [h0, hl, hsum]; omega
  have hlower : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      Z.edgeCount / 2 + 1 ≤ w b' := fun b' hb' ↦ by
    rw [hwt b' hb']
    have := (pair_sum_ge_and_eq b' f g fun k ↦
      ((hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b').mp hb').2.2 (2 * k.1 + 1)
        (by omega)).1
    omega
  let b₀ : Fin Z.edgeCount → Bool := fun i ↦ decide (i.1 = 0 ∨ Odd i.1)
  have hb₀A : IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b₀).1 : Set (V × V)) := by
    refine (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b₀).mpr ⟨by simp [b₀],
      by simp [b₀, show Odd (Z.edgeCount - 1) from ⟨r0 - 1, by omega⟩], fun i hi ↦ ?_⟩
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ho
    · exact .inr (by simp [b₀, show Odd (k + k + 1) from ⟨k, by omega⟩])
    · exact .inl (by simp [b₀, ho])
  have hwb₀ : w b₀ = Z.edgeCount / 2 + 1 := by
    have hne₀ : ∀ k : ℕ, (hk : 2 * k + 2 < Z.edgeCount) →
        b₀ ⟨2 * k + 1, by omega⟩ ≠ b₀ ⟨2 * k + 2, hk⟩ := fun k hk ↦ by
      have h1 : b₀ ⟨2 * k + 1, by omega⟩ = true := by
        simp [b₀, show Odd (2 * k + 1) from ⟨k, rfl⟩]
      have h2 : b₀ ⟨2 * k + 2, hk⟩ = false := decide_eq_false <| not_or.mpr
        ⟨by dsimp; omega, by
          change ¬ Odd (2 * k + 2)
          exact Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩⟩
      rw [h1, h2]; decide
    rw [hwt b₀ hb₀A]
    have hsum : (∑ k : Fin r,
        ((if b₀ (f k) = true then 1 else 0) + (if b₀ (g k) = true then 1 else 0))) = r := by
      calc _ = ∑ _k : Fin r, 1 := Finset.sum_congr rfl fun k _ ↦ by
            have hk := hne₀ k.1 (by omega)
            revert hk; cases b₀ (f k) <;> cases b₀ (g k) <;> simp
        _ = r := by simp
    rw [hsum]; omega
  rw [isCAdmissibleOn_iff_bitSeq]
  constructor
  · rintro ⟨hbA, hbmin⟩
    have hbw : w b = Z.edgeCount / 2 + 1 := le_antisymm (hwb₀ ▸ hbmin b₀ hb₀A) (hlower b hbA)
    have hne := (pair_sum_ge_and_eq b f g fun k ↦
      ((hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b).mp hbA).2.2 (2 * k.1 + 1) (by omega)).2
      (by rw [hwt b hbA] at hbw; omega)
    obtain ⟨hb0, hbm, hcons⟩ := (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b).mp hbA
    exact mFence_transition_of_local ⟨r0, hr0⟩ hm2 hb0 hbm (fun k hk ↦ hcons (2 * k) hk)
      (fun k hk ↦ hne ⟨k, by omega⟩)
  · rintro ⟨p, hp, hb0, hbm, hlt, hge⟩
    obtain ⟨-, -, hor, hne⟩ := local_of_mFence_transition ⟨r0, hr0⟩ hm2 hb0 hbm hp hlt hge
    have hbA : IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) := by
      refine (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b).mpr ⟨hb0, hbm, fun i hi ↦ ?_⟩
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simpa [two_mul] using hor k (by omega)
      · have hk := hne k hi
        revert hk; cases b ⟨2 * k + 1, _⟩ <;> cases b ⟨2 * k + 1 + 1, hi⟩ <;> simp
    have hbw : w b = Z.edgeCount / 2 + 1 := by
      rw [hwt b hbA]
      have hsum : (∑ k : Fin r,
          ((if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0))) = r := by
        calc _ = ∑ _k : Fin r, 1 := Finset.sum_congr rfl fun k _ ↦ by
              have hk := hne k.1 (by omega)
              revert hk; cases b (f k) <;> cases b (g k) <;> simp
          _ = r := by simp
      rw [hsum]; omega
    refine ⟨hbA, fun b' hb' ↦ ?_⟩
    change w b ≤ w b'; rw [hbw]; exact hlower b' hb'

/-- On any crown cyclic ordering `e`, `IsCAdmissibleOn N Z` corresponds to the two alternating
sequences `b i = decide (Even i.1)` and `b i = decide (Odd i.1)`, of weight `Z.edgeCount / 2`. -/
theorem isCAdmissibleOn_crown_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) (e : Fin Z.edgeCount ≃ Z.edgeSet)
    (hchain : ∀ i : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1)
    (b : Fin Z.edgeCount → Bool) :
    IsCAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      (∀ i : Fin Z.edgeCount, b i = decide (Even i.1)) ∨
        (∀ i : Fin Z.edgeCount, b i = decide (Odd i.1)) := by
  obtain ⟨r, hr⟩ := hC.2.1; have hm4 : 4 ≤ Z.edgeCount := hC.2.2.1
  let eqv : Fin (2 * r) ≃ Fin Z.edgeCount := finCongr (by omega)
  let f : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1, by omega⟩
  let g : Fin r → Fin Z.edgeCount := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  let w : (Fin Z.edgeCount → Bool) → ℕ := fun b' ↦
    (Finset.univ.filter fun i ↦ b' i = true).card
  have hwt : ∀ b' : Fin Z.edgeCount → Bool, w b' = ∑ k : Fin r,
      ((if b' (f k) = true then 1 else 0) + (if b' (g k) = true then 1 else 0)) := fun b' ↦ by
    rw [show w b' = ∑ i : Fin Z.edgeCount, if b' i = true then 1 else 0 by
        dsimp [w]; rw [Finset.card_filter],
      ← Equiv.sum_comp eqv, sum_fin_two_mul r]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show eqv ⟨2 * k.1, by omega⟩ = f k by ext; simp [eqv, f],
        show eqv ⟨2 * k.1 + 1, by omega⟩ = g k by ext; simp [eqv, g]]
  have horA : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) →
      ∀ k : Fin r, b' (f k) = true ∨ b' (g k) = true := fun b' hb' k ↦ by
    have hx := ((hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain b').mp hb') (f k)
    rwa [show (⟨((f k).1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos (f k))⟩ : Fin Z.edgeCount) =
      g k from Fin.ext (Nat.mod_eq_of_lt (by dsimp [f]; omega))] at hx
  have hlower : ∀ b' : Fin Z.edgeCount → Bool,
      IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b').1 : Set (V × V)) → r ≤ w b' :=
    fun b' hb' ↦ by rw [hwt b']; exact (pair_sum_ge_and_eq b' f g (horA b' hb')).1
  let b₀ : Fin Z.edgeCount → Bool := fun i ↦ decide (Even i.1)
  have hnext_ev : ∀ i : Fin Z.edgeCount, Even ((i.1 + 1) % Z.edgeCount) ↔ ¬ Even i.1 := fun i ↦ by
    by_cases hlt : i.1 + 1 < Z.edgeCount
    · rw [Nat.mod_eq_of_lt hlt, Nat.even_add_one]
    · rw [show i.1 + 1 = Z.edgeCount by omega, Nat.mod_self]; simp only [Even.zero, true_iff]
      rintro ⟨k, hk⟩; omega
  have hb₀A : IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b₀).1 : Set (V × V)) := by
    refine (hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain b₀).mpr fun i ↦ ?_
    by_cases hi : Even i.1
    · exact .inl (decide_eq_true hi)
    · exact .inr (decide_eq_true ((hnext_ev i).mpr hi))
  have hwb₀ : w b₀ = r := by dsimp [w, b₀]; rw [card_evenSeq, hr]; omega
  rw [isCAdmissibleOn_iff_bitSeq]
  constructor
  · rintro ⟨hbA, hbmin⟩
    have hbw : w b = r := le_antisymm (hwb₀ ▸ hbmin b₀ hb₀A) (hlower b hbA)
    have hne := (pair_sum_ge_and_eq b f g (horA b hbA)).2 (by rw [hwt b] at hbw; exact hbw)
    have hcons := (hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain b).mp hbA
    by_cases hb0 : b ⟨0, by omega⟩ = true
    · left
      have hev : ∀ k : ℕ, (hk : k < r) →
          b ⟨2 * k, by omega⟩ = true ∧ b ⟨2 * k + 1, by omega⟩ = false := fun k hk ↦ by
        induction k with
        | zero => exact ⟨hb0, bool_ne_of_true hb0 (hne ⟨0, hk⟩)⟩
        | succ k ih =>
          obtain ⟨-, hk1⟩ := ih (by omega)
          have hx := hcons ⟨2 * k + 1, by omega⟩
          rw [show (⟨(2 * k + 1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) =
              ⟨2 * (k + 1), by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))] at hx
          have hk2 := hx.resolve_left (by simp [hk1])
          exact ⟨hk2, bool_ne_of_true hk2 (hne ⟨k + 1, hk⟩)⟩
      intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simpa [two_mul] using (hev k (by omega)).1
      · simpa using (hev k (by omega)).2
    · right
      have hb0f := Bool.eq_false_iff.mpr hb0
      have hbm1 : b ⟨Z.edgeCount - 1, by omega⟩ = true := by
        have hx := hcons ⟨Z.edgeCount - 1, by omega⟩
        rw [show (⟨(Z.edgeCount - 1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = ⟨0, by omega⟩ from
            Fin.ext (by
              dsimp; rw [show Z.edgeCount - 1 + 1 = Z.edgeCount by omega, Nat.mod_self]),
          hb0f] at hx
        exact hx.resolve_right (by decide)
      have hdown : ∀ d : ℕ, (hd : d < r) →
          b ⟨2 * (r - 1 - d), by omega⟩ = false ∧ b ⟨2 * (r - 1 - d) + 1, by omega⟩ = true := by
        intro d hd; induction d with
        | zero =>
          have h1 : b ⟨2 * (r - 1 - 0) + 1, by omega⟩ = true :=
            (Fin.ext (by dsimp; omega) :
              (⟨Z.edgeCount - 1, by omega⟩ : Fin Z.edgeCount) =
                ⟨2 * (r - 1 - 0) + 1, by omega⟩) ▸ hbm1
          exact ⟨bool_ne_of_true h1 (hne ⟨r - 1 - 0, by omega⟩).symm, h1⟩
        | succ d ih =>
          obtain ⟨hf, -⟩ := ih (by omega); set j := r - 1 - (d + 1)
          have hx := hcons ⟨2 * j + 1, by omega⟩
          rw [show (⟨(2 * j + 1 + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) =
              ⟨2 * (r - 1 - d), by omega⟩ from
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega), hf] at hx
          have hj1 := hx.resolve_right (by decide)
          exact ⟨bool_ne_of_true hj1 (hne ⟨j, by omega⟩).symm, hj1⟩
      intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hn : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
        simpa [hn] using ((Fin.ext (by dsimp; omega) :
          (⟨2 * (r - 1 - (r - 1 - k)), by omega⟩ : Fin Z.edgeCount) = ⟨k + k, hi⟩) ▸
            (hdown (r - 1 - k) (by omega)).1)
      · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
        simpa [ho] using ((Fin.ext (by dsimp; omega) :
          (⟨2 * (r - 1 - (r - 1 - k)) + 1, by omega⟩ : Fin Z.edgeCount) = ⟨2 * k + 1, hi⟩) ▸
            (hdown (r - 1 - k) (by omega)).2)
  · intro hb_alt
    rcases hb_alt with hev_b | hodd_b
    · have hbe : b = b₀ := funext hev_b; subst hbe
      refine ⟨hb₀A, fun b' hb' ↦ ?_⟩
      change w b₀ ≤ w b'; rw [hwb₀]; exact hlower b' hb'
    · have hb1A : IsAAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) := by
        refine (hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain b).mpr fun i ↦ ?_
        rw [hodd_b, hodd_b]; by_cases hi : Odd i.1
        · exact .inl (decide_eq_true hi)
        · exact .inr (decide_eq_true (Nat.not_even_iff_odd.mp
            (mt (hnext_ev i).mp (not_not.mpr (Nat.not_odd_iff_even.mp hi)))))
      have hwb : w b = r := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin Z.edgeCount)))
          (p := fun i : Fin Z.edgeCount ↦ decide (Even i.1))
        have hfilt : (Finset.univ.filter fun i : Fin Z.edgeCount ↦ b i = true) =
            Finset.univ.filter fun i : Fin Z.edgeCount ↦ ¬ decide (Even i.1) = true := by
          ext i; simp [hodd_b i, Nat.not_even_iff_odd]
        rw [show w b = (Finset.univ.filter fun i : Fin Z.edgeCount ↦ b i = true).card from rfl,
          hfilt]
        have hev := card_evenSeq Z.edgeCount
        simp only [hr, Finset.card_fin] at hev hpart
        have hsum : (Finset.univ.filter fun i : Fin Z.edgeCount ↦ decide (Even i.1) = true).card =
            r := by rw [hev]; omega
        omega
      refine ⟨hb1A, fun b' hb' ↦ ?_⟩
      change w b ≤ w b'; rw [hwb]; exact hlower b' hb'

private lemma headFinset_pairwiseDisjoint (hN : IsRootedBinaryPhylogeneticNetwork N) :
    (zigZagDecomp N : Set (Subdigraph N)).PairwiseDisjoint headFinset :=
  fun Z₁ h₁ Z₂ h₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    obtain ⟨u₁, hu₁⟩ := mem_headFinset_iff.mp hv₁
    obtain ⟨u₂, hu₂⟩ := mem_headFinset_iff.mp hv₂
    have hna₁ := Z₁.edgeSet_subset_arcSet hu₁
    have hna₂ := Z₂.edgeSet_subset_arcSet hu₂
    have hu_ne : (u₁, v) ≠ (u₂, v) := fun heq ↦ hne <| by
      have hu₂' : (u₁, v) ∈ Z₂.edgeSet := heq ▸ hu₂
      by_contra hne'
      exact Set.disjoint_left.mp
        (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet h₁ h₂ hne') hu₁ hu₂'
    have hsame := (hN.mem_same_trail_of_adj hna₁ hna₂ ⟨hu_ne, .inr rfl⟩ Z₁ h₁).mp hu₁
    exact Set.disjoint_left.mp
      (hN.isDecomposition_zigZagDecomp.pairwiseDisjoint_edgeSet h₁ h₂ hne) hsame hu₂

private lemma biUnion_headFinset [DecidableEq V] (hN : IsRootedBinaryPhylogeneticNetwork N) :
    (zigZagDecomp N).biUnion headFinset = Finset.univ.erase hN.root := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_headFinset_iff]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨Z, -, u, hu⟩ rfl
    have := inDegree_pos_iff.mpr ⟨u, Z.edgeSet_subset_arcSet hu⟩
    rw [hN.inDegree_root] at this; omega
  · have hpos : 0 < N.inDegree v := Nat.pos_of_ne_zero (mt hN.inDegree_eq_zero_iff.mp hv)
    obtain ⟨u, hu⟩ := inDegree_pos_iff.mp hpos
    obtain ⟨Z, ⟨hZ, huZ⟩, -⟩ :=
      hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet (e := (u, v)) hu
    exact ⟨Z, hZ, u, huZ⟩

private lemma headFinset_eq_image_of_even_odd [DecidableEq V] {Z : Subdigraph N} {n : ℕ}
    (e : Fin Z.edgeCount ≃ Z.edgeSet) (f : Fin n → V)
    (heven : ∀ (k : ℕ) (hk : 2 * k < Z.edgeCount), ∃ idx : Fin n, (e ⟨2 * k, hk⟩).1.2 = f idx)
    (hodd : ∀ (k : ℕ) (hk : 2 * k + 1 < Z.edgeCount),
      ∃ idx : Fin n, (e ⟨2 * k + 1, hk⟩).1.2 = f idx)
    (hbwd : ∀ idx : Fin n, ∃ u : V, (u, f idx) ∈ Z.edgeSet) :
    headFinset Z = Finset.univ.image f := by
  ext x; simp only [mem_headFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨idx, hidx⟩ ↦ hidx ▸ hbwd idx⟩
  rintro ⟨u, hu⟩; obtain ⟨i, hi⟩ := e.surjective ⟨(u, x), hu⟩
  have hx : x = (e i).1.2 := congrArg (fun p : Z.edgeSet ↦ p.1.2) hi.symm
  rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : 2 * k < Z.edgeCount := by omega
    obtain ⟨idx, hidx⟩ := heven k hk'
    exact ⟨idx, by rw [hx, congrArg (fun j ↦ (e j).1.2) (Fin.ext (by dsimp; omega) :
      i = ⟨2 * k, hk'⟩), hidx]⟩
  · have hk' : 2 * k + 1 < Z.edgeCount := by omega
    obtain ⟨idx, hidx⟩ := hodd k hk'
    exact ⟨idx, by rw [hx, congrArg (fun j ↦ (e j).1.2) (Fin.ext hk :
      i = ⟨2 * k + 1, hk'⟩), hidx]⟩

private lemma card_headFinset_of_isCrown (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z) : (headFinset Z).card = Z.edgeCount / 2 := by
  classical
  obtain ⟨-, ⟨r, hr⟩, hm4, e, v, hcl, he0, he1⟩ := hC
  let f : Fin r → V := fun k ↦ v ⟨2 * k.1, by omega⟩
  have himg : headFinset Z = Finset.univ.image f :=
    headFinset_eq_image_of_even_odd e f
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he0 k hk]⟩)
      (fun k hk ↦ by
        rw [he1 k hk]; dsimp
        by_cases hkr : k + 1 < r
        · exact ⟨⟨k + 1, hkr⟩, congrArg v (Fin.ext (by dsimp; omega))⟩
        · exact ⟨⟨0, by omega⟩, (congrArg v (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 2, _⟩ : Fin (Z.edgeCount + 1)) = ⟨Z.edgeCount, _⟩)).trans hcl⟩)
      (fun k ↦ ⟨v ⟨2 * k.1 + 1, by omega⟩, by
        rw [← he0 k.1 (by omega)]; exact (e ⟨2 * k.1, by omega⟩).2⟩)
  rw [himg, Finset.card_image_of_injective _ fun k₁ k₂ heq ↦ Fin.ext (by
    have := hN.distinct_verts_of_crown ⟨r, hr⟩ hm4 hcl he0 he1 (by omega) (by omega) heq; omega)]
  simp [hr]; omega

private lemma card_headFinset_of_isNFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hNf : IsNFence N Z) : (headFinset Z).card = (Z.edgeCount + 1) / 2 := by
  classical
  obtain ⟨-, ⟨r, hr⟩, -, e, v, he0, he1⟩ := hNf
  let f : Fin (r + 1) → V := fun k ↦ v ⟨2 * k.1 + 1, by omega⟩
  have himg : headFinset Z = Finset.univ.image f :=
    headFinset_eq_image_of_even_odd e f
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he0 k hk]⟩)
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he1 k hk]⟩)
      (fun k ↦ ⟨v ⟨2 * k.1, by omega⟩, by
        rw [← he0 k.1 (by omega)]; exact (e ⟨2 * k.1, by omega⟩).2⟩)
  have hinj : Injective f := fun k₁ k₂ heq ↦ by
    by_contra hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this k₂ k₁ heq.symm (Ne.symm hne) (by omega)
    by_cases hk₂ : k₂.1 < r
    · have := hN.distinct_internal_verts_of_nwFence he0 he1 (by omega) (by omega) (by omega)
        (by omega) heq
      omega
    · have hk₂_eq : k₂.1 = r := by omega
      let ea : Fin Z.edgeCount → N.arcSet := fun i ↦ ⟨(e i).1, Z.edgeSet_subset_arcSet (e i).2⟩
      have hea_inj : ∀ i j : Fin Z.edgeCount, ea i = ea j → i.1 = j.1 := fun _ _ h ↦
        congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
      let ar := ea ⟨2 * r, by omega⟩
      let a₁ := ea ⟨2 * k₁.1, by omega⟩
      let a₂ := ea ⟨2 * k₁.1 + 1, by omega⟩
      have har : ar.1.2 = v ⟨2 * r + 1, by omega⟩ := by dsimp [ar, ea]; rw [he0 r (by omega)]
      have ha₁ : a₁.1.2 = f k₁ := by dsimp [a₁, ea, f]; rw [he0 k₁.1 (by omega)]
      have ha₂ : a₂.1.2 = f k₁ := by dsimp [a₂, ea, f]; rw [he1 k₁.1 (by omega)]
      have hf2 : f k₂ = v ⟨2 * r + 1, by omega⟩ := congrArg v (Fin.ext (by simp [hk₂_eq]))
      have heq_a := hN.subsingleton_headMate ar
        ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
         ha₁.trans (heq.trans hf2) |>.trans har.symm⟩
        ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
         ha₂.trans (heq.trans hf2) |>.trans har.symm⟩
      have hv := hea_inj _ _ heq_a; dsimp at hv; omega
  rw [himg, Finset.card_image_of_injective _ hinj]; simp [hr]; omega

private lemma card_headFinset_of_isMFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hM : IsMFence N Z) : (headFinset Z).card = Z.edgeCount / 2 + 1 := by
  classical
  have hMF := hM
  obtain ⟨-, ⟨r, hr⟩, hm2, e, v, he0, he1⟩ := hM
  let f : Fin (Z.edgeCount / 2 + 1) → V := fun k ↦ v ⟨2 * k.1, by omega⟩
  have himg : headFinset Z = Finset.univ.image f :=
    headFinset_eq_image_of_even_odd e f
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he0 k hk]⟩)
      (fun k hk ↦ ⟨⟨k + 1, by omega⟩, by
        rw [he1 k hk]; exact congrArg v (Fin.ext (by dsimp; omega))⟩)
      (fun k ↦ by
        by_cases hk : 2 * k.1 < Z.edgeCount
        · exact ⟨v ⟨2 * k.1 + 1, by omega⟩, by rw [← he0 k.1 hk]; exact (e ⟨2 * k.1, hk⟩).2⟩
        · refine ⟨v ⟨2 * (k.1 - 1) + 1, by omega⟩, ?_⟩
          have heq := he1 (k.1 - 1) (by omega)
          have hlt : 2 * (k.1 - 1) + 1 < Z.edgeCount := by omega
          have hsub : (⟨2 * (k.1 - 1) + 2, by omega⟩ : Fin (Z.edgeCount + 1)) =
              ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hsub] at heq; rw [← heq]; exact (e ⟨2 * (k.1 - 1) + 1, hlt⟩).2)
  have hinj : Injective f := fun k₁ k₂ heq ↦ by
    by_contra hne
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this k₂ k₁ heq.symm (Ne.symm hne) (by omega)
    let ea : Fin Z.edgeCount → N.arcSet := fun i ↦ ⟨(e i).1, Z.edgeSet_subset_arcSet (e i).2⟩
    have hea_inj : ∀ i j : Fin Z.edgeCount, ea i = ea j → i.1 = j.1 := fun _ _ h ↦
      congrArg Fin.val (e.injective (Subtype.ext (congrArg (fun x : N.arcSet ↦ x.1) h)))
    have hdiv : Z.edgeCount / 2 = r := by omega
    by_cases hk₁0 : k₁.1 = 0
    · by_cases hk₂l : 2 * k₂.1 = Z.edgeCount
      · have h0L : (ea ⟨0, by omega⟩).1.2 = (ea ⟨Z.edgeCount - 1, by omega⟩).1.2 := by
          have hlast : (⟨Z.edgeCount - 1, by omega⟩ : Fin Z.edgeCount) =
              ⟨2 * (r - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h0_eq : (ea ⟨0, by omega⟩).1.2 = f k₁ := by
            dsimp [ea, f]; rw [he0 0 (by omega)]
            exact congrArg v (Fin.ext (by simp [hk₁0]))
          have hL_eq : (ea ⟨Z.edgeCount - 1, by omega⟩).1.2 = f k₂ := by
            dsimp [ea, f]; rw [hlast, he1 (r - 1) (by omega)]; dsimp
            exact congrArg v (Fin.ext (by dsimp; omega))
          exact h0_eq.trans (heq.trans hL_eq.symm)
        exact hMF.1.2 <| hN.isCrown_of_forall_deg_two hMF.1.1 fun a ha ↦ by
          obtain ⟨i, hi⟩ := e.surjective ⟨a.1, ha⟩
          have hai : a.1 = (e i).1 := (congrArg Subtype.val hi).symm
          have hout2 := hN.degrees_of_isMFence hMF a ha
          have hin2 : N.inDegree a.1.2 = 2 := by
            by_cases hi0 : i.1 = 0
            · have ha0 : a.1.2 = (ea ⟨0, by omega⟩).1.2 := by
                rw [hai, congrArg (fun j ↦ (e j).1.2)
                  (Fin.ext hi0 : i = ⟨0, by omega⟩)]
              rw [ha0]; exact (hN.exists_headMate_iff _).mp ⟨ea ⟨Z.edgeCount - 1, by omega⟩,
                fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega, h0L.symm⟩
            · by_cases hil : i.1 = Z.edgeCount - 1
              · have haL : a.1.2 = (ea ⟨Z.edgeCount - 1, by omega⟩).1.2 := by
                  rw [hai, congrArg (fun j ↦ (e j).1.2)
                    (Fin.ext hil : i = ⟨Z.edgeCount - 1, by omega⟩)]
                rw [haL]; exact (hN.exists_headMate_iff _).mp ⟨ea ⟨0, by omega⟩,
                  fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega, h0L⟩
              · have hchain := chain_of_tfRep he0 he1
                have hd := (hN.fence_adj_and_deg_iff hMF.1 e hchain).2 i
                have hno : ¬ (N.outDegree (e i).1.1 = 1 ∨ N.inDegree (e i).1.2 = 1) := by
                  rw [hd]; omega
                have hle := hN.inDegree_le_two (e i).1.2
                have hpos : 0 < N.inDegree (e i).1.2 :=
                  inDegree_pos_iff.mpr ⟨(e i).1.1, Z.edgeSet_subset_arcSet (e i).2⟩
                push Not at hno; rw [hai]; omega
          rw [hN.degree_zigZagGraph, hout2, hin2]
      · have hk₂_lt : 2 * k₂.1 < Z.edgeCount := by omega
        let a_ref := ea ⟨2 * k₂.1, hk₂_lt⟩
        let a_prev := ea ⟨2 * (k₂.1 - 1) + 1, by omega⟩
        let a_zero := ea ⟨0, by omega⟩
        have ha_ref : a_ref.1.2 = f k₂ := by dsimp [a_ref, ea, f]; rw [he0 k₂.1 hk₂_lt]
        have ha0 : a_zero.1.2 = f k₁ := by
          dsimp [a_zero, ea, f]; rw [he0 0 (by omega)]
          exact congrArg v (Fin.ext (by simp [hk₁0]))
        have hap : a_prev.1.2 = f k₂ := by
          dsimp [a_prev, ea, f]; rw [he1 (k₂.1 - 1) (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))
        have heq_a := hN.subsingleton_headMate a_ref
          ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
           ha0.trans (heq.trans ha_ref.symm)⟩
          ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
           hap.trans ha_ref.symm⟩
        have hv := hea_inj _ _ heq_a; dsimp at hv; omega
    · by_cases hk₂l : 2 * k₂.1 = Z.edgeCount
      · let a_ref := ea ⟨2 * k₁.1, by omega⟩
        let a_prev := ea ⟨2 * (k₁.1 - 1) + 1, by omega⟩
        let a_last := ea ⟨Z.edgeCount - 1, by omega⟩
        have ha_ref : a_ref.1.2 = f k₁ := by dsimp [a_ref, ea, f]; rw [he0 k₁.1 (by omega)]
        have haL : a_last.1.2 = f k₂ := by
          have hlast : (⟨Z.edgeCount - 1, by omega⟩ : Fin Z.edgeCount) =
              ⟨2 * (r - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp [a_last, ea, f]; rw [hlast, he1 (r - 1) (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))
        have hap : a_prev.1.2 = f k₁ := by
          dsimp [a_prev, ea, f]; rw [he1 (k₁.1 - 1) (by omega)]; dsimp
          exact congrArg v (Fin.ext (by dsimp; omega))
        have heq_a := hN.subsingleton_headMate a_ref
          ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
           haL.trans (heq.symm.trans ha_ref.symm)⟩
          ⟨fun h ↦ by have hv := hea_inj _ _ h; dsimp at hv; omega,
           hap.trans ha_ref.symm⟩
        have hv := hea_inj _ _ heq_a; dsimp at hv; omega
      · have := hN.distinct_internal_verts_of_mFence he0 he1 (by omega) (by omega) (by omega)
          (by omega) heq
        omega
  rw [himg, Finset.card_image_of_injective _ hinj]; simp

private lemma card_headFinset_of_isWFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hW : IsWFence N Z) : (headFinset Z).card = Z.edgeCount / 2 := by
  classical
  obtain ⟨-, ⟨r, hr⟩, hm2, e, v, he0, he1⟩ := hW
  let f : Fin (Z.edgeCount / 2) → V := fun k ↦ v ⟨2 * k.1 + 1, by omega⟩
  have himg : headFinset Z = Finset.univ.image f :=
    headFinset_eq_image_of_even_odd e f
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he0 k hk]⟩)
      (fun k hk ↦ ⟨⟨k, by omega⟩, by rw [he1 k hk]⟩)
      (fun k ↦ ⟨v ⟨2 * k.1, by omega⟩, by
        rw [← he0 k.1 (by omega)]; exact (e ⟨2 * k.1, by omega⟩).2⟩)
  rw [himg, Finset.card_image_of_injective _ fun k₁ k₂ heq ↦ Fin.ext (by
    have := hN.distinct_internal_verts_of_nwFence he0 he1 (by omega) (by omega) (by omega)
      (by omega) heq
    omega)]
  simp

private lemma evenFence_transition_card {m : ℕ} (hev : Even m) (hm2 : 2 ≤ m)
    {b : Fin m → Bool} {p : ℕ} (hp : p ≤ (m - 2) / 2)
    (hb0 : b ⟨0, by omega⟩ = true) (hbm : b ⟨m - 1, by omega⟩ = true)
    (hlt : ∀ k : ℕ, (hk : k < p) →
      b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true)
    (hge : ∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
      b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) :
    (Finset.univ.filter fun i : Fin m ↦ b i = true).card = m / 2 + 1 := by
  obtain ⟨r0, hr0⟩ := hev; set r := (m - 2) / 2
  let eqv : Fin (2 * r + 2) ≃ Fin m := finCongr (by omega)
  rw [Finset.card_filter, ← Equiv.sum_comp eqv, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    sum_fin_two_mul r]
  have h0 : (if b (eqv (Fin.castSucc 0)) = true then 1 else 0) = 1 := by
    rw [show eqv (Fin.castSucc 0) = ⟨0, by omega⟩ by ext; simp [eqv], hb0]; rfl
  have hl : (if b (eqv (Fin.last (2 * r + 1))) = true then 1 else 0) = 1 := by
    rw [show eqv (Fin.last (2 * r + 1)) = ⟨m - 1, by omega⟩ by ext; simp [eqv]; omega, hbm]; rfl
  have hsum : (∑ k : Fin r,
      ((if b (eqv (Fin.castSucc (Fin.succ ⟨2 * k.1, by omega⟩))) = true then 1 else 0) +
      (if b (eqv (Fin.castSucc (Fin.succ ⟨2 * k.1 + 1, by omega⟩))) = true then 1 else 0))) =
      r := by
    calc _ = ∑ _k : Fin r, 1 := Finset.sum_congr rfl fun k _ ↦ by
          rw [show eqv (Fin.castSucc (Fin.succ ⟨2 * k.1, by omega⟩)) = ⟨2 * k.1 + 1, by omega⟩
              by ext; simp [eqv],
            show eqv (Fin.castSucc (Fin.succ ⟨2 * k.1 + 1, by omega⟩)) = ⟨2 * k.1 + 2, by omega⟩
              by ext; simp [eqv]]
          by_cases hkp : k.1 < p
          · obtain ⟨h1, h2⟩ := hlt k.1 hkp; simp [h1, h2]
          · obtain ⟨h1, h2⟩ := hge k.1 (by omega) (by omega); simp [h1, h2]
      _ = r := by simp
  rw [h0, hl, hsum]; omega

private lemma isCAdmissibleOn_minWeight_eq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hZ : Z ∈ zigZagDecomp N) {S : Finset (V × V)}
    (hS : IsCAdmissibleOn N Z (S : Set (V × V))) [DecidablePred (IsWFence N)] :
    S.card = (headFinset Z).card + if IsWFence N Z then 1 else 0 := by
  classical
  have card_of_bitSeq : ∀ (e : Fin Z.edgeCount ≃ Z.edgeSet) (b : Fin Z.edgeCount → Bool),
      ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S →
      S.card = (Finset.univ.filter fun i ↦ b i = true).card := fun e b h ↦ by
    rw [← Finset.coe_inj.mp h, card_bitSeqEquivEdgeSubset]
  rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with hC | hM | hNf | hW
  · have hC0 := hC
    have hnotW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨hC0, h⟩
    obtain ⟨-, ⟨r, hr⟩, hm4, e, v, hcl, he0, he1⟩ := hC
    let b := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb_set : ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S :=
      bitSeqOfSet_eq e hS.isAAdmissibleOn.subset_edgeSet
    have hb_alt := (hN.isCAdmissibleOn_crown_iff_bitSeq hC0 e
      (chain_of_crownRep ⟨r, hr⟩ hm4 hcl he0 he1) b).mp (hb_set.symm ▸ hS)
    rw [card_of_bitSeq e b hb_set, hN.card_headFinset_of_isCrown hC0,
      ite_eq_right_iff.mpr fun h ↦ (hnotW h).elim, add_zero]
    rcases hb_alt with hev | hodd
    · have hfilt : (Finset.univ.filter fun i : Fin Z.edgeCount ↦ b i = true) =
          Finset.univ.filter fun i : Fin Z.edgeCount ↦ decide (Even i.1) = true := by
        ext i; simp [hev i]
      rw [hfilt, card_evenSeq, hr]; omega
    · have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin Z.edgeCount)))
        (p := fun i : Fin Z.edgeCount ↦ decide (Even i.1))
      have hfilt : (Finset.univ.filter fun i : Fin Z.edgeCount ↦ b i = true) =
          Finset.univ.filter fun i : Fin Z.edgeCount ↦ ¬ decide (Even i.1) = true := by
        ext i; simp [hodd i, Nat.not_even_iff_odd]
      rw [hfilt, card_evenSeq, Finset.card_fin, hr] at *; omega
  · have hM0 := hM
    have hnotW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.1 ⟨hM0, h⟩
    obtain ⟨hF, hev, hm2, e, v, he0, he1⟩ := hM
    let b := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb_set : ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S :=
      bitSeqOfSet_eq e hS.isAAdmissibleOn.subset_edgeSet
    obtain ⟨p, hp, hb0, hbm, hlt, hge⟩ := (hN.isCAdmissibleOn_evenFence_iff_bitSeq hF hev hm2 e
      (chain_of_tfRep he0 he1) b).mp (hb_set.symm ▸ hS)
    rw [card_of_bitSeq e b hb_set, hN.card_headFinset_of_isMFence hM0,
      ite_eq_right_iff.mpr fun h ↦ (hnotW h).elim, add_zero]
    exact evenFence_transition_card hev hm2 hp hb0 hbm hlt hge
  · have hNf0 := hNf
    have hnotW : ¬ IsWFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨hNf0, h⟩
    obtain ⟨hF, hodd, -, e, v, he0, he1⟩ := hNf
    let b := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb_set : ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S :=
      bitSeqOfSet_eq e hS.isAAdmissibleOn.subset_edgeSet
    have hb_eq := (hN.isCAdmissibleOn_nFence_iff_bitSeq hF hodd e (chain_of_hfRep he0 he1) b).mp
      (hb_set.symm ▸ hS)
    rw [card_of_bitSeq e b hb_set, hN.card_headFinset_of_isNFence hNf0,
      ite_eq_right_iff.mpr fun h ↦ (hnotW h).elim, add_zero]
    have hfilt : (Finset.univ.filter fun i : Fin Z.edgeCount ↦ b i = true) =
        Finset.univ.filter fun i : Fin Z.edgeCount ↦ decide (Even i.1) = true := by
      ext i; simp [hb_eq i]
    rw [hfilt, card_evenSeq]
  · have hW0 := hW
    obtain ⟨hF, hev, hm2, e, v, he0, he1⟩ := hW
    let b := (bitSeqEquivEdgeSubset e).symm
      ⟨Z.edgeFinset.filter (· ∈ S), fun x hx ↦
        Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
    have hb_set : ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S :=
      bitSeqOfSet_eq e hS.isAAdmissibleOn.subset_edgeSet
    obtain ⟨p, hp, hb0, hbm, hlt, hge⟩ := (hN.isCAdmissibleOn_evenFence_iff_bitSeq hF hev hm2 e
      (chain_of_hfRep he0 he1) b).mp (hb_set.symm ▸ hS)
    rw [card_of_bitSeq e b hb_set, hN.card_headFinset_of_isWFence hW0,
      ite_eq_left_iff.mpr fun h ↦ (h hW0).elim]
    exact evenFence_transition_card hev hm2 hp hb0 hbm hlt hge

/-- For any minimum support network `G ∈ minimumSupportNetworks N`, `r(G)` equals the number of
`W`-fences in `zigZagDecomp N`. -/
theorem reticulationCount_eq_card_wFences_of_mem_minimumSupportNetworks
    (hN : IsRootedBinaryPhylogeneticNetwork N) {G : Digraph V}
    (hG : G ∈ minimumSupportNetworks N) [dW : DecidablePred (IsWFence N)] :
    reticulationCount G = ((zigZagDecomp N).filter (IsWFence N)).card := by
  classical
  let f := hN.minimumSupportNetworksEquivPi ⟨G, hG⟩
  have hG_sup := mem_supportNetworks_iff.mp (minimumSupportNetworks_subset_supportNetworks N hG)
  have hret := hG_sup.reticulationCount_add_card_eq_arcCount_add_one hN
  have harc : G.arcCount = ∑ Z ∈ zigZagDecomp N,
      ((arcFinset G ∩ Z.edgeFinset : Finset (V × V)).card) := by
    have hS : G.arcSet ⊆ N.arcSet := fun _ he ↦ hG_sup.le he
    rw [← card_arcFinset, ← Set.ncard_coe_finset, coe_arcFinset,
      ← hN.sum_ncard_inter_zigZagDecomp hS]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_arcFinset, Z.coe_edgeFinset]
  have hcoord : ∀ Z : zigZagDecomp N,
      (arcFinset G ∩ Z.1.edgeFinset).card =
        (headFinset Z.1).card + if IsWFence N Z.1 then 1 else 0 := fun Z ↦ by
    have hmem : (f Z).1 = arcFinset G ∩ Z.1.edgeFinset := by
      simp [f]
    rw [← hmem]; exact hN.isCAdmissibleOn_minWeight_eq Z.2 (f Z).2
  have hsum_hd : ∑ Z ∈ zigZagDecomp N, (headFinset Z).card = Fintype.card V - 1 := by
    rw [← Finset.card_biUnion (headFinset_pairwiseDisjoint hN), biUnion_headFinset hN,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have harc_eq : G.arcCount =
      (Fintype.card V - 1) + ((zigZagDecomp N).filter (IsWFence N)).card := by
    calc G.arcCount = ∑ Z ∈ zigZagDecomp N, (arcFinset G ∩ Z.edgeFinset).card := harc
      _ = ∑ Z ∈ zigZagDecomp N, ((headFinset Z).card + if IsWFence N Z then 1 else 0) :=
          Finset.sum_congr rfl fun Z hZ ↦ hcoord ⟨Z, hZ⟩
      _ = (∑ Z ∈ zigZagDecomp N, (headFinset Z).card) +
          ∑ Z ∈ zigZagDecomp N, (if IsWFence N Z then 1 else 0) := Finset.sum_add_distrib
      _ = (Fintype.card V - 1) + ((zigZagDecomp N).filter (IsWFence N)).card := by
          rw [hsum_hd, Finset.card_filter]
  have hcard1 := hN.two_le_card; omega

/-- Base tier `r*(N)` equals the number of `W`-fences in the maximal zig-zag trail decomposition
of `N`. -/
theorem baseTier_eq_card_wFences (hN : IsRootedBinaryPhylogeneticNetwork N)
    [dW : DecidablePred (IsWFence N)] :
    baseTier N = ((zigZagDecomp N).filter (IsWFence N)).card := by
  obtain ⟨G₀, hG₀⟩ := hN.minimumSupportNetworks_nonempty
  have hG₀_sup := mem_supportNetworks_iff.mp (minimumSupportNetworks_subset_supportNetworks N hG₀)
  have hmin0 := hN.reticulationCount_eq_card_wFences_of_mem_minimumSupportNetworks hG₀
  have hmem0 : reticulationCount G₀ ∈
      reticulationCount '' (supportNetworks N : Set (Digraph V)) :=
    ⟨G₀, mem_supportNetworks_iff.mpr hG₀_sup, rfl⟩
  rw [baseTier_def]
  refine le_antisymm ((Nat.sInf_le hmem0).trans_eq hmin0) (le_csInf ⟨_, hmem0⟩ ?_)
  rintro _ ⟨G, hG, rfl⟩
  have hGs := mem_supportNetworks_iff.mp hG
  have hrG := hGs.reticulationCount_add_card_eq_arcCount_add_one hN
  have hrG₀ := hG₀_sup.reticulationCount_add_card_eq_arcCount_add_one hN
  have hle : G₀.arcCount ≤ G.arcCount := (mem_minimumSupportNetworks_iff.mp hG₀).2 G hGs
  omega

end IsRootedBinaryPhylogeneticNetwork
end ZigZagFinal
end Papers.arxiv_2505_11947
