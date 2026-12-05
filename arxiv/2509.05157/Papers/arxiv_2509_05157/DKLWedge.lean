module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.CactusDefs
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cactus Building Blocks: Contractions, Base Cases, and Wedge Sums

This module provides the structural building blocks for the Dinits–Karzanov–Lomonosov (1976)
existence proof completed in `DKLCactus.lean`:

* **Multigraph contractions & cross-weights**: `contractBy`, `contractBy_isContractionOf`,
  `crossWeight`, and the disjoint-union cut identity `cutWeight_disjoint_union`.
* **Base cases & Case A (all minimum cuts trivial)**: disconnected graphs
  (`exists_cactus_of_minCut_zero`), 2-vertex bridges (`exists_cactus_card_two`), 3-cycles
  (`exists_cactus_three_cycle`), and star cacti (`exists_cactus_all_trivial`) with `|K| ≤ 2|V|-3`.
* **Wedge sums of DKL cacti (Case B)**: `WedgeNode`, `wedgeInr`, `wedgeSum`,
  `wedgeSum_isDKLCactus`, and the exact additive cut-weight law `cutWeight_wedgeSum`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Multigraph contractions and cross-weights -/

section ContractionAndCross

/-- Contraction weight matrix of a multigraph `W` along a surjection `π : V → U`. -/
def contractBy {V U : Type*} [Fintype V] [DecidableEq U]
    (W : V → V → ℕ) (π : V → U) (a b : U) : ℕ :=
  if a = b then 0 else
    ∑ u ∈ Finset.univ.filter fun x => π x = a,
      ∑ v ∈ Finset.univ.filter fun y => π y = b, W u v

/-- Diagonal entries of `contractBy` vanish. -/
theorem contractBy_self {V U : Type*} [Fintype V] [DecidableEq U]
    (W : V → V → ℕ) (π : V → U) (a : U) :
    contractBy W π a a = 0 := by
  simp [contractBy]

/-- Off-diagonal entries of `contractBy` sum `W` across the two fibers. -/
theorem contractBy_of_ne {V U : Type*} [Fintype V] [DecidableEq U]
    (W : V → V → ℕ) (π : V → U) {a b : U} (hab : a ≠ b) :
    contractBy W π a b =
      ∑ u ∈ Finset.univ.filter fun x => π x = a,
        ∑ v ∈ Finset.univ.filter fun y => π y = b, W u v := by
  simp [contractBy, hab]

/-- `contractBy W π` witnesses `IsContractionOf W π (contractBy W π)` for any surjection `π`. -/
theorem contractBy_isContractionOf {V U : Type*} [Fintype V] [DecidableEq U]
    {W : V → V → ℕ} (hW : IsMultigraph W) {π : V → U} (hπ : Function.Surjective π) :
    IsContractionOf W π (contractBy W π) := by
  refine ⟨hπ, ⟨fun a b => ?_, fun a => by simp [contractBy]⟩, fun a b hab => ?_⟩
  · by_cases hab : a = b
    · subst hab; simp [contractBy]
    · have hba : b ≠ a := Ne.symm hab
      simp only [contractBy, hab, hba, ↓reduceIte]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hW.1 v u
  · simp [contractBy, hab]

/-- Total weight of edges between two vertex subsets `P` and `Q`. -/
def crossWeight {V : Type*} (W : V → V → ℕ) (P Q : Finset V) : ℕ :=
  ∑ u ∈ P, ∑ v ∈ Q, W u v

/-- Sum expansion of `crossWeight`. -/
theorem crossWeight_eq_sum {V : Type*} (W : V → V → ℕ) (P Q : Finset V) :
    crossWeight W P Q = ∑ u ∈ P, ∑ v ∈ Q, W u v := by
  unfold crossWeight
  rfl

/-- Symmetry of `crossWeight` for any multigraph. -/
theorem crossWeight_comm {V : Type*} {W : V → V → ℕ} (hW : IsMultigraph W)
    (P Q : Finset V) : crossWeight W P Q = crossWeight W Q P := by
  unfold crossWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hW.1 v u

/-- Right additivity of `crossWeight` over disjoint unions. -/
theorem crossWeight_union_right {V : Type*} [DecidableEq V] (W : V → V → ℕ)
    (P Q₁ Q₂ : Finset V) (hdisj : Disjoint Q₁ Q₂) :
    crossWeight W P (Q₁ ∪ Q₂) = crossWeight W P Q₁ + crossWeight W P Q₂ := by
  unfold crossWeight
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]

/-- Left additivity of `crossWeight` over disjoint unions. -/
theorem crossWeight_union_left {V : Type*} [DecidableEq V] (W : V → V → ℕ)
    (P₁ P₂ Q : Finset V) (hdisj : Disjoint P₁ P₂) :
    crossWeight W (P₁ ∪ P₂) Q = crossWeight W P₁ Q + crossWeight W P₂ Q := by
  unfold crossWeight
  rw [Finset.sum_union hdisj]

/-- `cutWeight W S` equals `crossWeight W S (Finset.univ \ S)`. -/
theorem cutWeight_eq_crossWeight {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (S : Finset V) :
    cutWeight W S = crossWeight W S (Finset.univ \ S) := by
  unfold crossWeight cutWeight; rfl

/-- Evaluation of `crossWeight` on singleton sets. -/
theorem crossWeight_singleton {V : Type*} (W : V → V → ℕ) (u v : V) :
    crossWeight W {u} {v} = W u v := by
  simp [crossWeight]

/-- Evaluation of `crossWeight` with a singleton on the left. -/
theorem crossWeight_singleton_left {V : Type*} (W : V → V → ℕ) (u : V) (Q : Finset V) :
    crossWeight W {u} Q = ∑ v ∈ Q, W u v := by
  simp [crossWeight]

/-- Exact cut-weight identity for disjoint unions:
`cutWeight W (P ∪ Q) + 2 * crossWeight W P Q = cutWeight W P + cutWeight W Q`. -/
theorem cutWeight_disjoint_union {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {P Q : Finset V} (hdisj : Disjoint P Q) :
    cutWeight W (P ∪ Q) + 2 * crossWeight W P Q = cutWeight W P + cutWeight W Q := by
  let R := Finset.univ \ (P ∪ Q)
  have hPc : Finset.univ \ P = Q ∪ R := by
    ext x
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    constructor
    · intro hx
      by_cases hq : x ∈ Q
      · exact Or.inl hq
      · exact Or.inr ⟨hx, hq⟩
    · rintro (hq | ⟨hx, _⟩)
      · exact Finset.disjoint_right.mp hdisj hq
      · exact hx
  have hQc : Finset.univ \ Q = P ∪ R := by
    ext x
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    constructor
    · intro hx
      by_cases hp : x ∈ P
      · exact Or.inl hp
      · exact Or.inr ⟨hp, hx⟩
    · rintro (hp | ⟨_, hx⟩)
      · exact Finset.disjoint_left.mp hdisj hp
      · exact hx
  have hQR : Disjoint Q R := by
    rw [Finset.disjoint_left]; intro x hq hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right P hq)
  have hPR : Disjoint P R := by
    rw [Finset.disjoint_left]; intro x hp hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left Q hp)
  have h1 : cutWeight W (P ∪ Q) = crossWeight W P R + crossWeight W Q R := by
    rw [cutWeight_eq_crossWeight, crossWeight_union_left W P Q R hdisj]
  have h2 : cutWeight W P = crossWeight W P Q + crossWeight W P R := by
    rw [cutWeight_eq_crossWeight, hPc, crossWeight_union_right W P Q R hQR]
  have h3 : cutWeight W Q = crossWeight W Q P + crossWeight W Q R := by
    rw [cutWeight_eq_crossWeight, hQc, crossWeight_union_right W Q P R hPR]
  rw [h1, h2, h3, crossWeight_comm hW Q P]
  ring

end ContractionAndCross

/-! ### Disconnected, 2-vertex, and all-trivial (Case A) cactus representations -/

section BaseAndCaseA

/-- Connected-component quotient cactus for any finite multigraph with `minCut W = 0`. -/
theorem exists_cactus_of_minCut_zero {V : Type} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) (hV : 2 ≤ Fintype.card V) (hmc0 : minCut W = 0) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V := by
  classical
  let s : Setoid V := ⟨Relation.EqvGen (fun u v => 0 < W u v),
    Relation.EqvGen.is_equivalence _⟩
  let K := Quotient s
  let φ : V → K := Quotient.mk s
  have hsurj : Function.Surjective φ := Quotient.mk_surjective
  obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hV W
  have hS₀_zero : cutWeight W S₀ = 0 := hS₀_cw.trans hmc0
  have hzero_cross : ∀ S : Finset V, cutWeight W S = 0 →
      ∀ u v : V, 0 < W u v → (u ∈ S ↔ v ∈ S) := by
    intro S hSz u v huv
    constructor
    · intro hu
      by_contra hv
      have hle : W u v ≤ cutWeight W S := by
        rw [cutWeight]
        calc W u v ≤ ∑ y ∈ Finset.univ \ S, W u y :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
          _ ≤ ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, W x y :=
              Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ S, W x y)
                (fun _ _ => Nat.zero_le _) hu
      omega
    · intro hv
      by_contra hu
      have hvu : 0 < W v u := by rw [hW.1 v u]; exact huv
      have hle : W v u ≤ cutWeight W S := by
        rw [cutWeight]
        calc W v u ≤ ∑ y ∈ Finset.univ \ S, W v y :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
          _ ≤ ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, W x y :=
              Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ S, W x y)
                (fun _ _ => Nat.zero_le _) hv
      omega
  have hclosed : ∀ S : Finset V, cutWeight W S = 0 →
      ∀ a b : V, s.r a b → (a ∈ S ↔ b ∈ S) := by
    intro S hSz a b hab
    induction hab with
    | rel x y hxy => exact hzero_cross S hSz x y hxy
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hK2 : 2 ≤ Fintype.card K := by
    obtain ⟨x, hx⟩ := hS₀_nt.1
    have hc_ne : (Finset.univ \ S₀).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hS₀_nt.2 (Finset.eq_univ_of_forall fun z => hsub (Finset.mem_univ z))
    obtain ⟨y, hy⟩ := hc_ne
    have hy' : y ∉ S₀ := (Finset.mem_sdiff.mp hy).2
    have hne : φ x ≠ φ y := by
      intro heq
      have hr : s.r x y := Quotient.exact heq
      exact hy' ((hclosed S₀ hS₀_zero x y hr).mp hx)
    calc 2 = ({φ x, φ y} : Finset K).card := (Finset.card_pair hne).symm
      _ ≤ Fintype.card K := Finset.card_le_card (Finset.subset_univ _)
  have hK_le : Fintype.card K ≤ 2 * Fintype.card V := by
    have h1 := Fintype.card_le_of_surjective φ hsurj
    omega
  refine ⟨K, inferInstance, inferInstance, 0, φ, ⟨Or.inr ⟨hmc0, rfl, hK2⟩, ?_, ?_⟩, hK_le⟩
  · intro T hT
    have hTnt := (isMinCut_zero_iff hK2 T).mp hT
    refine isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hsurj hTnt, ?_⟩
    rw [hmc0, cutWeight]
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    by_contra hnz
    have hpos : 0 < W u v := Nat.pos_of_ne_zero hnz
    have hφ : φ u = φ v := Quotient.sound (Relation.EqvGen.rel u v hpos)
    have hu' : φ u ∈ T := (mem_pullbackCut φ T u).mp hu
    have hv' : φ v ∉ T := fun hm =>
      (Finset.mem_sdiff.mp hv).2 ((mem_pullbackCut φ T v).mpr hm)
    exact hv' (hφ ▸ hu')
  · intro S hS
    obtain ⟨hS_nt, hS_cw⟩ := isMinCut_iff.mp hS
    have hSz : cutWeight W S = 0 := hS_cw.trans hmc0
    let T : Finset K := S.image φ
    have hpb : pullbackCut φ T = S := by
      ext v
      simp only [mem_pullbackCut, T, Finset.mem_image]
      constructor
      · rintro ⟨u, huS, huv⟩
        exact (hclosed S hSz u v (Quotient.exact huv)).mp huS
      · intro hvS; exact ⟨v, hvS, rfl⟩
    exact ⟨T, (isMinCut_zero_iff hK2 T).mpr (isNonTrivialCut_of_pullbackCut φ (hpb ▸ hS_nt)), hpb⟩

/-- 2-vertex weight-`2` bridge cactus for any positive-min-cut multigraph on `|V| = 2`. -/
theorem exists_cactus_card_two {V : Type} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) (hV : Fintype.card V = 2) (hpos : 0 < minCut W) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V := by
  let R : V → V → ℕ := fun u v => if u = v then 0 else 2
  have hm : IsMultigraph R := ⟨fun u v => by by_cases h : u = v <;> simp [R, h, Ne.symm],
    fun u => by simp [R]⟩
  have hR_dkl : IsDKLCactus R := by
    refine ⟨hm, fun u v => by simp only [R]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine SimpleGraph.Connected.mk fun a b => ?_
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl a
      · exact SimpleGraph.Adj.reachable ((underlyingGraph_adj_iff hm a b).mpr (by simp [R, hab]))
    · intro a b hab2
      have hne : a ≠ b := by intro h; subst h; simp [R] at hab2
      rw [SimpleGraph.isBridge_iff]
      intro ⟨p⟩
      cases p with
      | nil => exact hne rfl
      | @cons _ c _ hstep _ =>
        rw [SimpleGraph.deleteEdges_adj] at hstep
        have hac_pos : 0 < R a c := (underlyingGraph_adj_iff hm a c).mp hstep.1
        have hac_ne : a ≠ c := by intro h; subst h; simp [R] at hac_pos
        have hcb : c = b := by
          by_contra hcb
          have h3 : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcb)]
            simp [hne, hac_ne]
          have hle : ({a, b, c} : Finset V).card ≤ Fintype.card V :=
            Finset.card_le_card (Finset.subset_univ _)
          omega
        subst hcb
        exact hstep.2 (by simp)
    · intro a b hab1; simp only [R] at hab1; split_ifs at hab1; omega
  have hmcR : minCut R = 2 := hR_dkl.minCut_eq_two (by omega)
  have hnt_min : ∀ S : Finset V, IsNonTrivialCut S → IsMinCut W S := by
    intro S hS
    obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever (by omega : 2 ≤ Fintype.card V) W
    have hS1 : S.card = 1 := by have := (isNonTrivialCut_iff_card S).mp hS; omega
    have hS₀1 : S₀.card = 1 := by have := (isNonTrivialCut_iff_card S₀).mp hS₀_nt; omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS₀1
    by_cases huv : u = v
    · subst huv; exact isMinCut_iff.mpr ⟨hS, hS₀_cw⟩
    · have hcompl : Finset.univ \ ({v} : Finset V) = {u} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          have hxv : x ≠ v := by simpa using (Finset.mem_sdiff.mp hx).2
          by_contra hxu
          have hxu' : x ≠ u := by simpa using hxu
          have h3 : ({u, v, x} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hxv)]
            simp [huv, Ne.symm hxu']
          have hle := Finset.card_le_card (Finset.subset_univ ({u, v, x} : Finset V))
          rw [Finset.card_univ, hV] at hle
          omega
        · rw [Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Finset.card_singleton, hV]
      refine isMinCut_iff.mpr ⟨hS, ?_⟩
      rw [← hcompl, cutWeight_compl hW, hS₀_cw]
  refine ⟨V, inferInstance, inferInstance, R, id, ⟨Or.inl ⟨hpos, hR_dkl⟩, ?_, ?_⟩, by omega⟩
  · intro T hT
    have hpb : pullbackCut (id : V → V) T = T := by ext x; simp [mem_pullbackCut]
    rw [hpb]
    exact hnt_min T (isMinCut_iff.mp hT).1
  · intro S hS
    have hSnt := (isMinCut_iff.mp hS).1
    have hS1 : S.card = 1 := by have := (isNonTrivialCut_iff_card S).mp hSnt; omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
    refine ⟨{u}, isMinCut_iff.mpr ⟨hSnt, ?_⟩, by ext x; simp [mem_pullbackCut]⟩
    rw [hmcR, cutWeight_singleton hm, rowDeg]
    have hcompl : (Finset.univ \ ({u} : Finset V)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton, hV]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
    have huv : u ≠ v := by
      intro h; subst h
      have : u ∈ Finset.univ \ ({u} : Finset V) := hv.symm ▸ Finset.mem_singleton_self u
      simp at this
    have huniv : (Finset.univ : Finset V) = {u, v} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hx : x = u
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, by simpa using hx⟩))
    rw [huniv, Finset.sum_pair huv]
    simp [R, huv]

/-- Case A1 (`|V| = 3`, all three vertices have degree `minCut W`): 3-cycle of unit edges. -/
private theorem exists_cactus_three_cycle {V : Type} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) (hV : Fintype.card V = 3) (hpos : 0 < minCut W)
    (hdeg : ∀ v : V, rowDeg W v = minCut W) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V - 3 := by
  classical
  let R : V → V → ℕ := fun u v => if u = v then 0 else 1
  have hm : IsMultigraph R := ⟨fun u v => by by_cases h : u = v <;> simp [R, h, Ne.symm],
    fun u => by simp [R]⟩
  let G := underlyingGraph R hm
  have hG_adj : ∀ u v : V, G.Adj u v ↔ u ≠ v := fun u v => by
    rw [underlyingGraph_adj_iff hm]
    by_cases h : u = v <;> simp [R, h]
  have hR_dkl : IsDKLCactus R := by
    refine ⟨hm, fun u v => by simp only [R]; split_ifs <;> omega, ?_, ?_, ?_⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine SimpleGraph.Connected.mk fun a b => ?_
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl a
      · exact ((hG_adj a b).mpr hab).reachable
    · intro a b hab2; simp only [R] at hab2; split_ifs at hab2; omega
    · intro u v huv1
      have huv : u ≠ v := by intro h; subst h; simp [R] at huv1
      have hthird : ∃ w : V, w ≠ u ∧ w ≠ v := by
        have hne : (Finset.univ \ ({u, v} : Finset V)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Finset.card_pair huv, hV]
          omega
        obtain ⟨w, hw⟩ := hne
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2⟩
      obtain ⟨w, hwu, hwv⟩ := hthird
      have h1 : s(u, v) ≠ s(v, w) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact huv h1
        · exact hwu h1.symm
      have h2 : s(u, v) ≠ s(w, u) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact huv h2.symm
        · exact hwv h2.symm
      have h3 : s(v, w) ≠ s(w, u) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwv h1.symm
        · exact huv h1.symm
      have hG_edges_card : G.edgeFinset.card = 3 := by
        have hsub : G.edgeFinset = {s(u, v), s(v, w), s(w, u)} := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hG_adj,
              Finset.mem_insert, Finset.mem_singleton]
            have hmem : ∀ z : V, z = u ∨ z = v ∨ z = w := by
              intro z
              by_contra hnot
              push Not at hnot
              have h4 : ({u, v, w, z} : Finset V).card = 4 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_pair (Ne.symm hnot.2.2)]
                · simp [hwv.symm, Ne.symm hnot.2.1]
                · simp [huv, hwu.symm, Ne.symm hnot.1]
              have hle := Finset.card_le_card (Finset.subset_univ ({u, v, w, z} : Finset V))
              rw [Finset.card_univ, hV] at hle
              omega
            constructor
            · intro hab
              rcases hmem a with rfl | rfl | rfl <;> rcases hmem b with rfl | rfl | rfl
              all_goals first | exact absurd rfl hab | simp [Sym2.eq_swap]
            · rintro (h | h | h) <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals first | assumption | exact Ne.symm ‹_›
        rw [hsub, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
      let p₀ : G.Walk u u :=
        .cons ((hG_adj u v).mpr huv)
          (.cons ((hG_adj v w).mpr (Ne.symm hwv))
            (.cons ((hG_adj w u).mpr hwu) .nil))
      have hp₀_cyc : p₀.IsCycle := by
        refine ⟨⟨?_, by simp [p₀]⟩, ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def]
          simp [p₀, h1, h2, h3]
        · simp [p₀, hwv.symm, huv.symm, hwu]
      refine ⟨G.edgeSet, ⟨u, p₀, hp₀_cyc, by simp [p₀], ?_⟩, ?_⟩
      · have hto : p₀.edges.toFinset = G.edgeFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro e he
            exact SimpleGraph.mem_edgeFinset.mpr
              (p₀.edges_subset_edgeSet (List.mem_toFinset.mp he))
          · rw [List.toFinset_card_of_nodup hp₀_cyc.edges_nodup, SimpleGraph.Walk.length_edges,
              hG_edges_card]
            exact hp₀_cyc.three_le_length
        ext e
        simp only [Set.mem_ofPred_eq, ← SimpleGraph.mem_edgeFinset, ← hto, List.mem_toFinset]
      · rintro E' ⟨x, p, hp, _, rfl⟩
        have hto : p.edges.toFinset = G.edgeFinset := by
          apply Finset.eq_of_subset_of_card_le
          · intro e he
            exact SimpleGraph.mem_edgeFinset.mpr
              (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
          · rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges,
              hG_edges_card]
            exact hp.three_le_length
        ext e
        simp only [Set.mem_ofPred_eq, ← SimpleGraph.mem_edgeFinset, ← hto, List.mem_toFinset]
  have hmcR : minCut R = 2 := hR_dkl.minCut_eq_two (by omega)
  have hrowR : ∀ v : V, rowDeg R v = 2 := by
    intro v
    rw [rowDeg]
    have hsum : ∑ y : V, R v y = (Finset.univ.filter fun y : V => y ≠ v).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : v = y <;> simp [R, h, Ne.symm]
    rw [hsum]
    have hfilt : (Finset.univ.filter fun y : V => y ≠ v) = Finset.univ \ {v} := by
      ext y; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton, hV]
  have hall_min : ∀ S : Finset V, IsNonTrivialCut S → IsMinCut W S ∧ IsMinCut R S := by
    intro S hS
    have hcard := (isNonTrivialCut_iff_card S).mp hS
    have hside : S.card = 1 ∨ (Finset.univ \ S).card = 1 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
      rw [Finset.card_univ, hV] at this
      omega
    rcases hside with h1 | h1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨isMinCut_iff.mpr ⟨hS, by rw [cutWeight_singleton hW, hdeg v]⟩,
        isMinCut_iff.mpr ⟨hS, by rw [cutWeight_singleton hm, hrowR v, hmcR]⟩⟩
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have hSeq : S = Finset.univ \ {v} := by rw [← hv]; ext x; simp
      exact ⟨isMinCut_iff.mpr ⟨hS, by
          rw [hSeq, cutWeight_compl hW, cutWeight_singleton hW, hdeg v]⟩,
        isMinCut_iff.mpr ⟨hS, by
          rw [hSeq, cutWeight_compl hm, cutWeight_singleton hm, hrowR v, hmcR]⟩⟩
  refine ⟨V, inferInstance, inferInstance, R, id, ⟨Or.inl ⟨hpos, hR_dkl⟩, ?_, ?_⟩, by omega⟩
  · intro T hT
    have hpb : pullbackCut (id : V → V) T = T := by ext x; simp [mem_pullbackCut]
    rw [hpb]
    exact (hall_min T (isMinCut_iff.mp hT).1).1
  · intro S hS
    exact ⟨S, (hall_min S (isMinCut_iff.mp hS).1).2, by ext x; simp [mem_pullbackCut]⟩

/-- Case A (general): star or 3-cycle cactus representation for any multigraph (`|V| ≥ 3`,
`minCut W > 0`) whose minimum cuts are all trivial, yielding `|K| ≤ 2 * |V| - 3`. -/
theorem exists_cactus_all_trivial {V : Type} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) (hV : 3 ≤ Fintype.card V) (hpos : 0 < minCut W)
    (htriv : ∀ S : Finset V, IsMinCut W S → IsTrivialMinCut W S) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V - 3 := by
  classical
  let L := { v : V // rowDeg W v = minCut W }
  by_cases h3 : Fintype.card V = 3 ∧ Fintype.card L = 3
  · have hdeg : ∀ v : V, rowDeg W v = minCut W := by
      have hL_eq : (Finset.univ.filter fun v : V => rowDeg W v = minCut W).card =
          (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, h3.1, ← Fintype.card_subtype, h3.2]
      have huniv : (Finset.univ.filter fun v : V => rowDeg W v = minCut W) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hL_eq.symm)
      intro v
      have hv : v ∈ Finset.univ.filter fun u : V => rowDeg W u = minCut W :=
        huniv.symm ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact exists_cactus_three_cycle hW h3.1 hpos hdeg
  · have hL_le : Fintype.card L ≤ Fintype.card V := Fintype.card_subtype_le _
    have hL_nonempty : Nonempty L := by
      obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever (by omega : 2 ≤ Fintype.card V) W
      rcases (isTrivialMinCut_iff.mp (htriv S₀ (isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩))).2 with h1 | h1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        rw [cutWeight_singleton hW] at hS₀_cw
        exact ⟨⟨v, hS₀_cw⟩⟩
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hSeq : S₀ = Finset.univ \ {v} := by rw [← hv]; ext x; simp
        rw [hSeq, cutWeight_compl hW, cutWeight_singleton hW] at hS₀_cw
        exact ⟨⟨v, hS₀_cw⟩⟩
    have hKL : 2 ≤ Fintype.card (Unit ⊕ L) := by
      rw [Fintype.card_sum, Fintype.card_unique]
      have : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr hL_nonempty
      omega
    have hcard_le : Fintype.card (Unit ⊕ L) ≤ 2 * Fintype.card V - 3 := by
      rw [Fintype.card_sum, Fintype.card_unique]
      omega
    let R_star := attachLeaves (fun _ _ : Unit => (0 : ℕ)) (fun _ : L => ())
    let φ_star : V → Unit ⊕ L := fun v =>
      if h : rowDeg W v = minCut W then Sum.inr ⟨v, h⟩ else Sum.inl ()
    have hR_dkl : IsDKLCactus R_star := attachLeaves_isDKLCactus isDKLCactus_unit _
    have hpb_leaf : ∀ ℓ : L, pullbackCut φ_star {Sum.inr ℓ} = {ℓ.1} := by
      intro ℓ
      ext v
      simp only [mem_pullbackCut, Finset.mem_singleton, φ_star]
      split_ifs with hv
      · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h), fun h => by subst h; rfl⟩
      · exact ⟨(fun h => nomatch h), fun h => absurd (h ▸ ℓ.2) hv⟩
    refine ⟨Unit ⊕ L, inferInstance, inferInstance, R_star, φ_star,
      ⟨Or.inl ⟨hpos, hR_dkl⟩, ?_, ?_⟩, hcard_le⟩
    · intro T' hT'
      have hiff := isMinCut_attachLeaves_iff isDKLCactus_unit (fun _ : L => ()) hKL T'
      dsimp only at hiff
      rw [hiff] at hT'
      rcases hT' with ⟨ℓ, rfl | rfl⟩ | ⟨hUnit, _⟩
      · rw [hpb_leaf ℓ]
        exact isMinCut_iff.mpr ⟨isNonTrivialCut_singleton (by omega) ℓ.1, by
          rw [cutWeight_singleton hW, ℓ.2]⟩
      · rw [pullbackCut_compl, hpb_leaf ℓ]
        have hsing := isNonTrivialCut_singleton (by omega : 2 ≤ Fintype.card V) ℓ.1
        exact isMinCut_iff.mpr ⟨isNonTrivialCut_compl hsing, by
          rw [cutWeight_compl hW, cutWeight_singleton hW, ℓ.2]⟩
      · exfalso
        have hcard := (isNonTrivialCut_iff_card _).mp (isMinCut_iff.mp hUnit).1
        rw [Fintype.card_unique] at hcard
        omega
    · intro S hS
      have hScw := (isMinCut_iff.mp hS).2
      rcases (isTrivialMinCut_iff.mp (htriv S hS)).2 with h1 | h1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        rw [cutWeight_singleton hW] at hScw
        let ℓ : L := ⟨v, hScw⟩
        exact ⟨{Sum.inr ℓ}, (isMinCut_attachLeaves_iff isDKLCactus_unit _ hKL _).mpr
          (Or.inl ⟨ℓ, Or.inl rfl⟩), hpb_leaf ℓ⟩
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        have hSeq : S = Finset.univ \ {v} := by rw [← hv]; ext x; simp
        rw [hSeq, cutWeight_compl hW, cutWeight_singleton hW] at hScw
        let ℓ : L := ⟨v, hScw⟩
        refine ⟨Finset.univ \ {Sum.inr ℓ},
          (isMinCut_attachLeaves_iff isDKLCactus_unit _ hKL _).mpr (Or.inl ⟨ℓ, Or.inr rfl⟩), ?_⟩
        rw [pullbackCut_compl, hpb_leaf ℓ, hSeq]

end BaseAndCaseA

/-! ### Wedge sum of two DKL cacti at a shared articulation node (Case B) -/

section WedgeSum

/-- Node type of the wedge sum `R₁ ∨_{N₁ = N₂} R₂`: `K₁` disjointly unioned with `K₂ \ {N₂}`. -/
abbrev WedgeNode (K₁ K₂ : Type*) (N₂ : K₂) : Type _ :=
  K₁ ⊕ { k : K₂ // k ≠ N₂ }

/-- Canonical embedding of `K₂` into `WedgeNode K₁ K₂ N₂`, sending `N₂ ↦ Sum.inl N₁`. -/
def wedgeInr {K₁ K₂ : Type*} [DecidableEq K₂] (N₁ : K₁) (N₂ : K₂) (k : K₂) :
    WedgeNode K₁ K₂ N₂ :=
  if h : k = N₂ then Sum.inl N₁ else Sum.inr ⟨k, h⟩

/-- `wedgeInr N₁ N₂ N₂ = Sum.inl N₁`. -/
theorem wedgeInr_base {K₁ K₂ : Type*} [DecidableEq K₂] (N₁ : K₁) (N₂ : K₂) :
    wedgeInr N₁ N₂ N₂ = Sum.inl N₁ := by
  simp [wedgeInr]

/-- `wedgeInr N₁ N₂ k = Sum.inr ⟨k, hk⟩` when `k ≠ N₂`. -/
theorem wedgeInr_of_ne {K₁ K₂ : Type*} [DecidableEq K₂] (N₁ : K₁) {N₂ k : K₂} (hk : k ≠ N₂) :
    wedgeInr N₁ N₂ k = Sum.inr ⟨k, hk⟩ := by
  simp [wedgeInr, hk]

/-- `wedgeInr N₁ N₂` is injective. -/
theorem wedgeInr_injective {K₁ K₂ : Type*} [DecidableEq K₂] (N₁ : K₁) (N₂ : K₂) :
    Function.Injective (wedgeInr N₁ N₂) := by
  intro a b h
  by_cases ha : a = N₂
  · by_cases hb : b = N₂
    · exact ha.trans hb.symm
    · exfalso; simp [wedgeInr, ha, hb] at h
  · by_cases hb : b = N₂
    · exfalso; simp [wedgeInr, ha, hb] at h
    · simp only [wedgeInr, ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h
      exact h

/-- Weight matrix of the wedge sum `R₁ ∨_{N₁ = N₂} R₂`. -/
def wedgeSum {K₁ K₂ : Type*} [DecidableEq K₁]
    (R₁ : K₁ → K₁ → ℕ) (N₁ : K₁) (R₂ : K₂ → K₂ → ℕ) (N₂ : K₂) :
    WedgeNode K₁ K₂ N₂ → WedgeNode K₁ K₂ N₂ → ℕ
  | .inl x, .inl y => R₁ x y
  | .inr x, .inr y => R₂ x.1 y.1
  | .inl x, .inr y => if x = N₁ then R₂ N₂ y.1 else 0
  | .inr x, .inl y => if y = N₁ then R₂ x.1 N₂ else 0

/-- `wedgeSum` preserves `IsMultigraph`. -/
theorem wedgeSum_isMultigraph {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂) :
    IsMultigraph (wedgeSum R₁ N₁ R₂ N₂) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · cases u <;> cases v <;> simp [wedgeSum, hR₁.1, hR₂.1]
  · cases u <;> simp [wedgeSum, hR₁.2, hR₂.2]

private theorem wedgeSum_apply_inr {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ} (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂)
    (N₁ : K₁) (N₂ : K₂) (a b : K₂) :
    wedgeSum R₁ N₁ R₂ N₂ (wedgeInr N₁ N₂ a) (wedgeInr N₁ N₂ b) = R₂ a b := by
  by_cases ha : a = N₂
  · by_cases hb : b = N₂
    · subst ha hb; simp [wedgeInr, wedgeSum, hR₁.2, hR₂.2]
    · subst ha; simp [wedgeInr, hb, wedgeSum]
  · by_cases hb : b = N₂
    · subst hb; simp [wedgeInr, ha, wedgeSum]
    · simp [wedgeInr, ha, hb, wedgeSum]

private def projWedge₁ {K₁ K₂ : Type*} (N₁ : K₁) {N₂ : K₂} : WedgeNode K₁ K₂ N₂ → K₁
  | .inl x => x
  | .inr _ => N₁

private def projWedge₂ {K₁ K₂ : Type*} {N₂ : K₂} : WedgeNode K₁ K₂ N₂ → K₂
  | .inl _ => N₂
  | .inr y => y.1

private theorem walk_projWedge₁_deleteEdge {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂) {u v : K₁} :
    ∀ {a b : WedgeNode K₁ K₂ N₂},
      ((underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).deleteEdges
        {s(Sum.inl u, Sum.inl v)}).Walk a b →
      ((underlyingGraph R₁ hR₁).deleteEdges {s(u, v)}).Reachable
        (projWedge₁ N₁ a) (projWedge₁ N₁ b)
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | a, _, .cons (v := c) hstep p => by
    have ih := walk_projWedge₁_deleteEdge hR₁ hR₂ N₁ N₂ p
    rw [SimpleGraph.deleteEdges_adj] at hstep
    have hpos : 0 < wedgeSum R₁ N₁ R₂ N₂ a c :=
      (underlyingGraph_adj_iff (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂) a c).mp hstep.1
    cases a with
    | inl x =>
      cases c with
      | inl y =>
        have hxy : 0 < R₁ x y := by simpa [wedgeSum] using hpos
        have hne : s(x, y) ≠ s(u, v) := by
          intro heq; apply hstep.2; simp only [Set.mem_singleton_iff]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact (SimpleGraph.deleteEdges_adj.mpr
          ⟨(underlyingGraph_adj_iff hR₁ x y).mpr hxy, hne⟩).reachable.trans ih
      | inr _ =>
        have hx : x = N₁ := by
          by_cases h : x = N₁
          · exact h
          · simp [wedgeSum, h] at hpos
        simpa [projWedge₁, hx] using ih
    | inr _ =>
      cases c with
      | inl y =>
        have hy : y = N₁ := by
          by_cases h : y = N₁
          · exact h
          · simp [wedgeSum, h] at hpos
        simpa [projWedge₁, hy] using ih
      | inr _ => simpa [projWedge₁] using ih

private theorem walk_projWedge₂_deleteEdge {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂) {u v : K₂} :
    ∀ {a b : WedgeNode K₁ K₂ N₂},
      ((underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).deleteEdges
        {s(wedgeInr N₁ N₂ u, wedgeInr N₁ N₂ v)}).Walk a b →
      ((underlyingGraph R₂ hR₂).deleteEdges {s(u, v)}).Reachable
        (projWedge₂ a) (projWedge₂ b)
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | a, _, .cons (v := c) hstep p => by
    have ih := walk_projWedge₂_deleteEdge hR₁ hR₂ N₁ N₂ p
    rw [SimpleGraph.deleteEdges_adj] at hstep
    have hpos : 0 < wedgeSum R₁ N₁ R₂ N₂ a c :=
      (underlyingGraph_adj_iff (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂) a c).mp hstep.1
    cases a with
    | inl x =>
      cases c with
      | inl _ => simpa [projWedge₂] using ih
      | inr y =>
        have hx : x = N₁ := by
          by_cases h : x = N₁
          · exact h
          · simp [wedgeSum, h] at hpos
        subst x
        have hxy : 0 < R₂ N₂ y.1 := by simpa [wedgeSum] using hpos
        have hne : s(N₂, y.1) ≠ s(u, v) := by
          intro heq; apply hstep.2; simp only [Set.mem_singleton_iff]
          have h1 : wedgeInr N₁ N₂ N₂ = Sum.inl N₁ := by simp [wedgeInr]
          have h2 : wedgeInr N₁ N₂ y.1 = Sum.inr y := by simp [wedgeInr, y.2]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        exact (SimpleGraph.deleteEdges_adj.mpr
          ⟨(underlyingGraph_adj_iff hR₂ N₂ y.1).mpr hxy, hne⟩).reachable.trans ih
    | inr x =>
      cases c with
      | inl y =>
        have hy : y = N₁ := by
          by_cases h : y = N₁
          · exact h
          · simp [wedgeSum, h] at hpos
        subst y
        have hxy : 0 < R₂ x.1 N₂ := by simpa [wedgeSum] using hpos
        have hne : s(x.1, N₂) ≠ s(u, v) := by
          intro heq; apply hstep.2; simp only [Set.mem_singleton_iff]
          have h1 : wedgeInr N₁ N₂ x.1 = Sum.inr x := by simp [wedgeInr, x.2]
          have h2 : wedgeInr N₁ N₂ N₂ = Sum.inl N₁ := by simp [wedgeInr]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        exact (SimpleGraph.deleteEdges_adj.mpr
          ⟨(underlyingGraph_adj_iff hR₂ x.1 N₂).mpr hxy, hne⟩).reachable.trans ih
      | inr y =>
        have hxy : 0 < R₂ x.1 y.1 := by simpa [wedgeSum] using hpos
        have hne : s(x.1, y.1) ≠ s(u, v) := by
          intro heq; apply hstep.2; simp only [Set.mem_singleton_iff]
          have h1 : wedgeInr N₁ N₂ x.1 = Sum.inr x := by simp [wedgeInr, x.2]
          have h2 : wedgeInr N₁ N₂ y.1 = Sum.inr y := by simp [wedgeInr, y.2]
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [h1, h2]
          · rw [h1, h2, Sym2.eq_swap]
        exact (SimpleGraph.deleteEdges_adj.mpr
          ⟨(underlyingGraph_adj_iff hR₂ x.1 y.1).mpr hxy, hne⟩).reachable.trans ih

private theorem wedge_walk_inl_to_inr_hits_hub {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂)
    {a b : WedgeNode K₁ K₂ N₂}
    (p : (underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).Walk a b) :
    (∀ x, a = Sum.inl x → x ≠ N₁ → ∀ y, b = Sum.inr y → Sum.inl N₁ ∈ p.support.tail) ∧
    (∀ y, a = Sum.inr y → ∀ x, b = Sum.inl x → x ≠ N₁ → Sum.inl N₁ ∈ p.support.tail) := by
  induction p with
  | nil =>
    refine ⟨(fun x ha _ y hb => by cases ha.symm.trans hb),
      (fun y ha x hb _ => by cases ha.symm.trans hb)⟩
  | @cons u c v hstep p ih =>
    have hpos : 0 < wedgeSum R₁ N₁ R₂ N₂ u c :=
      (underlyingGraph_adj_iff (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂) u c).mp hstep
    constructor
    · intro x hu hx y hv
      subst hu
      cases c with
      | inr z => simp [wedgeSum, hx] at hpos
      | inl z =>
        by_cases hz : z = N₁
        · subst hz; simp [SimpleGraph.Walk.support_cons]
        · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact List.mem_of_mem_tail (ih.1 z rfl hz y hv)
    · intro y hu x hv hx
      subst hu
      cases c with
      | inl z =>
        have hz : z = N₁ := by
          by_cases h : z = N₁
          · exact h
          · simp [wedgeSum, h] at hpos
        subst hz; simp [SimpleGraph.Walk.support_cons]
      | inr z =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact List.mem_of_mem_tail (ih.2 z rfl x hv hx)

private theorem wedge_cycle_no_mix {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂) {w : WedgeNode K₁ K₂ N₂}
    (p : (underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).Walk w w)
    (hp : p.IsCycle) {x : K₁} (hx : x ≠ N₁) (y : { k : K₂ // k ≠ N₂ }) :
    Sum.inl x ∈ p.support → Sum.inr y ∈ p.support → False := by
  classical
  intro hx_mem hy_mem
  let p' := p.rotate (Sum.inl x) hx_mem
  have hp' : p'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx_mem).mpr hp
  have hy' : Sum.inr y ∈ p'.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff p (Sum.inl x) hx_mem).mpr hy_mem
  let p₁ := p'.takeUntil (Sum.inr y) hy'
  let p₂ := p'.dropUntil (Sum.inr y) hy'
  have h1 : Sum.inl N₁ ∈ p₁.support.tail :=
    (wedge_walk_inl_to_inr_hits_hub hR₁ hR₂ N₁ N₂ p₁).1 x rfl hx y rfl
  have h2 : Sum.inl N₁ ∈ p₂.support.tail :=
    (wedge_walk_inl_to_inr_hits_hub hR₁ hR₂ N₁ N₂ p₂).2 y rfl x rfl hx
  have happ : p₁.append p₂ = p' := SimpleGraph.Walk.take_spec p' hy'
  have hsup : p'.support.tail = p₁.support.tail ++ p₂.support.tail := by
    rw [← happ, SimpleGraph.Walk.support_append,
      List.tail_append_of_ne_nil (SimpleGraph.Walk.support_ne_nil p₁)]
  have hnd := hp'.support_nodup
  rw [hsup, List.nodup_append] at hnd
  exact hnd.2.2 _ h1 _ h2 rfl

private theorem exists_liftWedgeWalk₁ {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂)
    {u v : WedgeNode K₁ K₂ N₂}
    (p : (underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).Walk u v) :
    ∀ {a b : K₁}, u = Sum.inl a → v = Sum.inl b →
      (∀ y : { k : K₂ // k ≠ N₂ }, Sum.inr y ∉ p.support) →
      ∃ q : (underlyingGraph R₁ hR₁).Walk a b,
        p.edges = q.edges.map (Sym2.map Sum.inl) ∧
        p.support = q.support.map Sum.inl := by
  induction p with
  | nil =>
    intro a b ha hb _; subst ha; cases Sum.inl.inj hb; exact ⟨.nil, rfl, rfl⟩
  | @cons u' c v' hstep p ih =>
    intro a b ha hb havoid
    subst ha
    cases c with
    | inr y =>
      exact absurd (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p)) (havoid y)
    | inl z =>
      obtain ⟨q, hedg, hsup⟩ := ih rfl hb (fun y hm => havoid y (List.mem_cons_of_mem _ hm))
      have hadj : (underlyingGraph R₁ hR₁).Adj a z := by
        have hpos := (underlyingGraph_adj_iff (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂) _ _).mp hstep
        exact (underlyingGraph_adj_iff hR₁ a z).mpr (by simpa [wedgeSum] using hpos)
      exact ⟨.cons hadj q, by simp [SimpleGraph.Walk.edges_cons, hedg],
        by simp [SimpleGraph.Walk.support_cons, hsup]⟩

private theorem exists_liftWedgeWalk₂ {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsMultigraph R₁) (hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂)
    {u v : WedgeNode K₁ K₂ N₂}
    (p : (underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂)).Walk u v) :
    ∀ {a b : K₂}, u = wedgeInr N₁ N₂ a → v = wedgeInr N₁ N₂ b →
      (∀ x : K₁, x ≠ N₁ → Sum.inl x ∉ p.support) →
      ∃ q : (underlyingGraph R₂ hR₂).Walk a b,
        p.edges = q.edges.map (Sym2.map (wedgeInr N₁ N₂)) ∧
        p.support = q.support.map (wedgeInr N₁ N₂) := by
  induction p with
  | nil =>
    intro a b ha hb _
    subst ha
    cases wedgeInr_injective N₁ N₂ hb
    exact ⟨.nil, rfl, rfl⟩
  | @cons u' c v' hstep p ih =>
    intro a b ha hb havoid
    subst ha
    have hc_img : ∃ z : K₂, c = wedgeInr N₁ N₂ z := by
      cases c with
      | inl x =>
        by_cases hx : x = N₁
        · subst hx; exact ⟨N₂, by simp [wedgeInr]⟩
        · exact absurd (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p))
            (havoid x hx)
      | inr y => exact ⟨y.1, by simp [wedgeInr, y.2]⟩
    obtain ⟨z, rfl⟩ := hc_img
    obtain ⟨q, hedg, hsup⟩ := ih rfl hb (fun x hx hm => havoid x hx (List.mem_cons_of_mem _ hm))
    have hadj : (underlyingGraph R₂ hR₂).Adj a z := by
      have hpos := (underlyingGraph_adj_iff (wedgeSum_isMultigraph hR₁ hR₂ N₁ N₂) _ _).mp hstep
      rw [wedgeSum_apply_inr hR₁ hR₂] at hpos
      exact (underlyingGraph_adj_iff hR₂ a z).mpr hpos
    exact ⟨.cons hadj q, by simp [SimpleGraph.Walk.edges_cons, hedg],
      by simp [SimpleGraph.Walk.support_cons, hsup]⟩

/-- The wedge sum of two DKL cacti at any pair of vertices `(N₁, N₂)` is a DKL cactus. -/
theorem wedgeSum_isDKLCactus {K₁ K₂ : Type*} [DecidableEq K₁]
    {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (hR₁ : IsDKLCactus R₁) (hR₂ : IsDKLCactus R₂) (N₁ : K₁) (N₂ : K₂) :
    IsDKLCactus (wedgeSum R₁ N₁ R₂ N₂) := by
  classical
  have hm := wedgeSum_isMultigraph hR₁.isMultigraph hR₂.isMultigraph N₁ N₂
  let G₁ := underlyingGraph R₁ hR₁.isMultigraph
  let G₂ := underlyingGraph R₂ hR₂.isMultigraph
  let Gw := underlyingGraph (wedgeSum R₁ N₁ R₂ N₂) hm
  let hom₁ : G₁.Hom Gw := ⟨Sum.inl, fun {u v} h => by
    have hpos := (underlyingGraph_adj_iff hR₁.isMultigraph u v).mp h
    exact (underlyingGraph_adj_iff hm _ _).mpr (by simpa [wedgeSum] using hpos)⟩
  let hom₂ : G₂.Hom Gw := ⟨wedgeInr N₁ N₂, fun {u v} h => by
    have hpos := (underlyingGraph_adj_iff hR₂.isMultigraph u v).mp h
    rw [underlyingGraph_adj_iff hm, wedgeSum_apply_inr hR₁.isMultigraph hR₂.isMultigraph]
    exact hpos⟩
  have hconn : Gw.Connected := by
    have : Nonempty (WedgeNode K₁ K₂ N₂) := ⟨Sum.inl N₁⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto : ∀ z : WedgeNode K₁ K₂ N₂, Gw.Reachable z (Sum.inl N₁) := by
      intro z
      cases z with
      | inl x =>
        obtain ⟨p⟩ := hR₁.connected x N₁
        exact (p.map hom₁).reachable
      | inr y =>
        obtain ⟨p⟩ := hR₂.connected y.1 N₂
        have hr := (p.map hom₂).reachable
        have h1 : hom₂ y.1 = Sum.inr y := by simp [hom₂, wedgeInr, y.2]
        have h2 : hom₂ N₂ = Sum.inl N₁ := by simp [hom₂, wedgeInr]
        rwa [h1, h2] at hr
    exact (hto a).trans (hto b).symm
  refine ⟨hm, ?_, hconn, ?_, ?_⟩
  · intro u v
    cases u <;> cases v
    · exact hR₁.le_two _ _
    · simp only [wedgeSum]
      split_ifs
      · exact hR₂.le_two _ _
      · omega
    · simp only [wedgeSum]
      split_ifs
      · exact hR₂.le_two _ _
      · omega
    · exact hR₂.le_two _ _
  · intro a b hab2
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have hxy2 : R₁ x y = 2 := by simpa [wedgeSum] using hab2
        have hbr := hR₁.weight_two_isBridge x y hxy2
        rw [SimpleGraph.isBridge_iff] at hbr ⊢
        intro ⟨p⟩; exact hbr (walk_projWedge₁_deleteEdge hR₁.isMultigraph hR₂.isMultigraph N₁ N₂ p)
      | inr y =>
        have hx : x = N₁ := by
          by_cases h : x = N₁
          · exact h
          · simp [wedgeSum, h] at hab2
        subst x
        have hy2 : R₂ N₂ y.1 = 2 := by simpa [wedgeSum] using hab2
        have hbr := hR₂.weight_two_isBridge N₂ y.1 hy2
        rw [SimpleGraph.isBridge_iff] at hbr ⊢
        intro ⟨p⟩
        have h1 : Sum.inl N₁ = wedgeInr N₁ N₂ N₂ := by simp [wedgeInr]
        have h2 : Sum.inr y = wedgeInr N₁ N₂ y.1 := by simp [wedgeInr, y.2]
        have hr := walk_projWedge₂_deleteEdge hR₁.isMultigraph hR₂.isMultigraph N₁ N₂
          (h1 ▸ h2 ▸ p)
        exact hbr (by simpa [projWedge₂, wedgeInr, y.2] using hr)
    | inr x =>
      cases b with
      | inl y =>
        have hy : y = N₁ := by
          by_cases h : y = N₁
          · exact h
          · simp [wedgeSum, h] at hab2
        subst y
        have hx2 : R₂ x.1 N₂ = 2 := by simpa [wedgeSum] using hab2
        have hbr := hR₂.weight_two_isBridge x.1 N₂ hx2
        rw [SimpleGraph.isBridge_iff] at hbr ⊢
        intro ⟨p⟩
        have h1 : Sum.inr x = wedgeInr N₁ N₂ x.1 := by simp [wedgeInr, x.2]
        have h2 : Sum.inl N₁ = wedgeInr N₁ N₂ N₂ := by simp [wedgeInr]
        have hr := walk_projWedge₂_deleteEdge hR₁.isMultigraph hR₂.isMultigraph N₁ N₂
          (h1 ▸ h2 ▸ p)
        exact hbr (by simpa [projWedge₂, wedgeInr, x.2] using hr)
      | inr y =>
        have hxy2 : R₂ x.1 y.1 = 2 := by simpa [wedgeSum] using hab2
        have hbr := hR₂.weight_two_isBridge x.1 y.1 hxy2
        rw [SimpleGraph.isBridge_iff] at hbr ⊢
        intro ⟨p⟩
        have h1 : Sum.inr x = wedgeInr N₁ N₂ x.1 := by simp [wedgeInr, x.2]
        have h2 : Sum.inr y = wedgeInr N₁ N₂ y.1 := by simp [wedgeInr, y.2]
        have hr := walk_projWedge₂_deleteEdge hR₁.isMultigraph hR₂.isMultigraph N₁ N₂
          (h1 ▸ h2 ▸ p)
        exact hbr (by simpa [projWedge₂, wedgeInr, x.2, y.2] using hr)
  · intro a b hab1
    have hside2 : ∀ u v : K₂, a = wedgeInr N₁ N₂ u → b = wedgeInr N₁ N₂ v → R₂ u v = 1 →
        ∃! E : Set (Sym2 (WedgeNode K₁ K₂ N₂)),
          ∃ (w : WedgeNode K₁ K₂ N₂) (p : Gw.Walk w w),
            p.IsCycle ∧ s(a, b) ∈ p.edges ∧ E = {e | e ∈ p.edges} := by
      intro u v ha hb huv1
      subst ha hb
      have huv_ne : u ≠ v := by intro h; subst h; rw [hR₂.isMultigraph.2] at huv1; omega
      obtain ⟨E₀, ⟨w₀, p₀, hp₀, hmem₀, hE₀⟩, huniq⟩ := hR₂.weight_one_unique_cycle u v huv1
      refine ⟨(Sym2.map (wedgeInr N₁ N₂)) '' E₀,
        ⟨wedgeInr N₁ N₂ w₀, p₀.map hom₂, hp₀.map (wedgeInr_injective N₁ N₂),
          by rw [SimpleGraph.Walk.edges_map]; exact List.mem_map_of_mem hmem₀, ?_⟩, ?_⟩
      · ext e
        simp only [Set.mem_image, hE₀, Set.mem_ofPred_eq, SimpleGraph.Walk.edges_map, List.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      · rintro E' ⟨w', p', hp', hmem', rfl⟩
        have hy_ex : ∃ y : { k : K₂ // k ≠ N₂ }, Sum.inr y ∈ p'.support := by
          by_cases hu : u = N₂
          · have hv : v ≠ N₂ := fun h => huv_ne (hu.trans h.symm)
            refine ⟨⟨v, hv⟩, ?_⟩
            have hmem := SimpleGraph.Walk.snd_mem_support_of_mem_edges p' hmem'
            simpa [wedgeInr, hv] using hmem
          · refine ⟨⟨u, hu⟩, ?_⟩
            have hmem := SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hmem'
            simpa [wedgeInr, hu] using hmem
        obtain ⟨y₀, hy₀⟩ := hy_ex
        have havoid : ∀ x : K₁, x ≠ N₁ → Sum.inl x ∉ p'.support := fun x hx hxm =>
          wedge_cycle_no_mix hR₁.isMultigraph hR₂.isMultigraph N₁ N₂ p' hp' hx y₀ hxm hy₀
        have hw'_img : ∃ w2 : K₂, w' = wedgeInr N₁ N₂ w2 := by
          cases w' with
          | inl x =>
            by_cases hx : x = N₁
            · subst hx; exact ⟨N₂, by simp [wedgeInr]⟩
            · exact absurd (SimpleGraph.Walk.start_mem_support p') (havoid x hx)
          | inr y => exact ⟨y.1, by simp [wedgeInr, y.2]⟩
        obtain ⟨w2, rfl⟩ := hw'_img
        obtain ⟨q, hedg, hsup⟩ :=
          exists_liftWedgeWalk₂ hR₁.isMultigraph hR₂.isMultigraph N₁ N₂ p' rfl rfl havoid
        have hq_cyc : q.IsCycle := by
          have hq_trail : q.IsTrail := by
            rw [SimpleGraph.Walk.isTrail_def]
            have hnd := hp'.edges_nodup; rw [hedg] at hnd
            exact List.Nodup.of_map _ hnd
          have hq_ne : q ≠ .nil := by
            intro hnil; have h1 : p'.edges = [] := by rw [hedg, hnil]; rfl
            rw [h1] at hmem'; cases hmem'
          have hq_nd : q.support.tail.Nodup := by
            have hnd := hp'.support_nodup
            have ht : p'.support.tail = q.support.tail.map (wedgeInr N₁ N₂) := by
              rw [hsup, List.map_tail]
            rw [ht] at hnd; exact List.Nodup.of_map _ hnd
          exact ⟨⟨hq_trail, hq_ne⟩, hq_nd⟩
        have huv_in_q : s(u, v) ∈ q.edges := by
          rw [hedg, List.mem_map] at hmem'
          obtain ⟨e, he, hmap⟩ := hmem'
          have hinj := Sym2.map.injective (wedgeInr_injective N₁ N₂)
          exact (hinj (hmap.trans (Sym2.map_mk _ _ _).symm)) ▸ he
        have hEq : {e | e ∈ q.edges} = E₀ := huniq _ ⟨w2, q, hq_cyc, huv_in_q, rfl⟩
        ext e; simp only [Set.mem_ofPred_eq, hedg, List.mem_map, Set.mem_image, ← hEq]
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have hxy1 : R₁ x y = 1 := by simpa [wedgeSum] using hab1
        have hxy_ne : x ≠ y := by intro h; subst h; rw [hR₁.isMultigraph.2] at hxy1; omega
        obtain ⟨E₀, ⟨w₀, p₀, hp₀, hmem₀, hE₀⟩, huniq⟩ := hR₁.weight_one_unique_cycle x y hxy1
        refine ⟨(Sym2.map Sum.inl) '' E₀,
          ⟨Sum.inl w₀, p₀.map hom₁, hp₀.map Sum.inl_injective,
            by rw [SimpleGraph.Walk.edges_map]; exact List.mem_map_of_mem hmem₀, ?_⟩, ?_⟩
        · ext e
          simp only [Set.mem_image, hE₀, Set.mem_ofPred_eq, SimpleGraph.Walk.edges_map,
            List.mem_map]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
        · rintro E' ⟨w', p', hp', hmem', rfl⟩
          have hx_ex : ∃ z : K₁, z ≠ N₁ ∧ Sum.inl z ∈ p'.support := by
            by_cases hx : x = N₁
            · exact ⟨y, fun hy => hxy_ne (hx.trans hy.symm),
                SimpleGraph.Walk.snd_mem_support_of_mem_edges p' hmem'⟩
            · exact ⟨x, hx, SimpleGraph.Walk.fst_mem_support_of_mem_edges p' hmem'⟩
          obtain ⟨z₀, hz₀_ne, hz₀_mem⟩ := hx_ex
          have havoid : ∀ y : { k : K₂ // k ≠ N₂ }, Sum.inr y ∉ p'.support := fun y hym =>
            wedge_cycle_no_mix hR₁.isMultigraph hR₂.isMultigraph N₁ N₂ p' hp' hz₀_ne y hz₀_mem hym
          cases w' with
          | inr y => exact absurd (SimpleGraph.Walk.start_mem_support p') (havoid y)
          | inl w1 =>
            obtain ⟨q, hedg, hsup⟩ :=
              exists_liftWedgeWalk₁ hR₁.isMultigraph hR₂.isMultigraph N₁ N₂ p' rfl rfl havoid
            have hq_cyc : q.IsCycle := by
              have hq_trail : q.IsTrail := by
                rw [SimpleGraph.Walk.isTrail_def]
                have hnd := hp'.edges_nodup; rw [hedg] at hnd
                exact List.Nodup.of_map _ hnd
              have hq_ne : q ≠ .nil := by
                intro hnil; have h1 : p'.edges = [] := by rw [hedg, hnil]; rfl
                rw [h1] at hmem'; cases hmem'
              have hq_nd : q.support.tail.Nodup := by
                have hnd := hp'.support_nodup
                have ht : p'.support.tail = q.support.tail.map Sum.inl := by
                  rw [hsup, List.map_tail]
                rw [ht] at hnd; exact List.Nodup.of_map _ hnd
              exact ⟨⟨hq_trail, hq_ne⟩, hq_nd⟩
            have hxy_in_q : s(x, y) ∈ q.edges := by
              rw [hedg, List.mem_map] at hmem'
              obtain ⟨e, he, hmap⟩ := hmem'
              have hinj := Sym2.map.injective (Sum.inl_injective : Function.Injective
                (Sum.inl : K₁ → WedgeNode K₁ K₂ N₂))
              exact (hinj (hmap.trans (Sym2.map_mk _ _ _).symm)) ▸ he
            have hEq : {e | e ∈ q.edges} = E₀ := huniq _ ⟨w1, q, hq_cyc, hxy_in_q, rfl⟩
            ext e; simp only [Set.mem_ofPred_eq, hedg, List.mem_map, Set.mem_image, ← hEq]
      | inr y =>
        have hx : x = N₁ := by
          by_cases h : x = N₁
          · exact h
          · simp [wedgeSum, h] at hab1
        subst x
        exact hside2 N₂ y.1 (by simp [wedgeInr]) (by simp [wedgeInr, y.2])
          (by simpa [wedgeSum] using hab1)
    | inr x =>
      cases b with
      | inl y =>
        have hy : y = N₁ := by
          by_cases h : y = N₁
          · exact h
          · simp [wedgeSum, h] at hab1
        subst y
        exact hside2 x.1 N₂ (by simp [wedgeInr, x.2]) (by simp [wedgeInr])
          (by simpa [wedgeSum] using hab1)
      | inr y =>
        exact hside2 x.1 y.1 (by simp [wedgeInr, x.2]) (by simp [wedgeInr, y.2])
          (by simpa [wedgeSum] using hab1)

/-- Exact additive cut-weight identity for `wedgeSum R₁ N₁ R₂ N₂`. -/
theorem cutWeight_wedgeSum {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] {R₁ : K₁ → K₁ → ℕ} {R₂ : K₂ → K₂ → ℕ}
    (_hR₁ : IsMultigraph R₁) (_hR₂ : IsMultigraph R₂) (N₁ : K₁) (N₂ : K₂)
    (T : Finset (WedgeNode K₁ K₂ N₂)) :
    cutWeight (wedgeSum R₁ N₁ R₂ N₂) T =
      cutWeight R₁ (Finset.univ.filter fun x : K₁ => Sum.inl x ∈ T) +
      cutWeight R₂ (Finset.univ.filter fun y : K₂ => wedgeInr N₁ N₂ y ∈ T) := by
  let T₁ : Finset K₁ := Finset.univ.filter fun x => Sum.inl x ∈ T
  let T₂ : Finset K₂ := Finset.univ.filter fun y => wedgeInr N₁ N₂ y ∈ T
  let T₂' : Finset { k : K₂ // k ≠ N₂ } := Finset.univ.filter fun y => Sum.inr y ∈ T
  let Tc₁ : Finset K₁ := Finset.univ \ T₁
  let Tc₂ : Finset K₂ := Finset.univ \ T₂
  let Tc₂' : Finset { k : K₂ // k ≠ N₂ } := Finset.univ \ T₂'
  have hT_eq : T = T₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ T₂'.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [T₁, T₂']
  have hTc_eq : Finset.univ \ T =
      Tc₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Tc₂'.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [T₁, T₂', Tc₁, Tc₂']
  have hdisj1 : Disjoint (T₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (T₂'.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
  have hdisj2 : Disjoint (Tc₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Tc₂'.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2; cases h
  have hL : cutWeight (wedgeSum R₁ N₁ R₂ N₂) T =
      (∑ x ∈ T₁, ∑ y ∈ Tc₁, R₁ x y) +
      ((∑ x ∈ T₁, ∑ y ∈ Tc₂', if x = N₁ then R₂ N₂ y.1 else 0) +
        ((∑ x ∈ T₂', ∑ y ∈ Tc₁, if y = N₁ then R₂ x.1 N₂ else 0) +
          ∑ x ∈ T₂', ∑ y ∈ Tc₂', R₂ x.1 y.1)) := by
    rw [cutWeight, hTc_eq, hT_eq, Finset.sum_union hdisj1]
    simp_rw [Finset.sum_union hdisj2, Finset.sum_map, Function.Embedding.coeFn_mk, wedgeSum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  have hsum1 : ∑ x ∈ T₁, ∑ y ∈ Tc₁, R₁ x y = cutWeight R₁ T₁ := rfl
  have hsum2 : (∑ x ∈ T₁, ∑ y ∈ Tc₂', if x = N₁ then R₂ N₂ y.1 else 0) +
      ((∑ x ∈ T₂', ∑ y ∈ Tc₁, if y = N₁ then R₂ x.1 N₂ else 0) +
        ∑ x ∈ T₂', ∑ y ∈ Tc₂', R₂ x.1 y.1) = cutWeight R₂ T₂ := by
    let e_val : { k : K₂ // k ≠ N₂ } ↪ K₂ := ⟨Subtype.val, Subtype.val_injective⟩
    have hT2_sub : T₂'.map e_val = T₂.erase N₂ := by
      ext k
      simp only [Finset.mem_map, Finset.mem_erase, T₂', T₂, e_val, Function.Embedding.coeFn_mk,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k', hk'⟩, hm, rfl⟩
        exact ⟨hk', by simpa [wedgeInr, hk'] using hm⟩
      · rintro ⟨hk, hm⟩
        exact ⟨⟨k, hk⟩, by simpa [wedgeInr, hk] using hm, rfl⟩
    have hTc2_sub : Tc₂'.map e_val = Tc₂.erase N₂ := by
      ext k
      simp only [Finset.mem_map, Finset.mem_erase, Tc₂', Tc₂, T₂', T₂, e_val,
        Function.Embedding.coeFn_mk, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k', hk'⟩, hm, rfl⟩
        exact ⟨hk', by simpa [wedgeInr, hk'] using hm⟩
      · rintro ⟨hk, hm⟩
        exact ⟨⟨k, hk⟩, by simpa [wedgeInr, hk] using hm, rfl⟩
    have hmid : ∑ x ∈ T₂', ∑ y ∈ Tc₂', R₂ x.1 y.1 =
        ∑ a ∈ T₂.erase N₂, ∑ b ∈ Tc₂.erase N₂, R₂ a b := by
      rw [← hT2_sub, ← hTc2_sub, Finset.sum_map]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_map]; rfl
    by_cases hhub : Sum.inl N₁ ∈ T
    · have hN1_in : N₁ ∈ T₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhub⟩
      have hN1_not : N₁ ∉ Tc₁ := fun hm => (Finset.mem_sdiff.mp hm).2 hN1_in
      have hN2_in : N₂ ∈ T₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [wedgeInr] using hhub⟩
      have hN2_not : N₂ ∉ Tc₂ := fun hm => (Finset.mem_sdiff.mp hm).2 hN2_in
      have hA : ∑ x ∈ T₁, ∑ y ∈ Tc₂', (if x = N₁ then R₂ N₂ y.1 else 0) =
          ∑ b ∈ Tc₂, R₂ N₂ b := by
        rw [Finset.sum_eq_single N₁ (fun x _ hne => by simp [hne]) (fun h => absurd hN1_in h)]
        simp only [↓reduceIte]
        have : Tc₂.erase N₂ = Tc₂ := Finset.erase_eq_of_notMem hN2_not
        rw [← this, ← hTc2_sub, Finset.sum_map]; rfl
      have hB : ∑ x ∈ T₂', ∑ y ∈ Tc₁, (if y = N₁ then R₂ x.1 N₂ else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => by
          have hne : y ≠ N₁ := fun h => hN1_not (h ▸ hy)
          simp [hne]
      rw [hA, hB, hmid, zero_add, cutWeight, ← Finset.add_sum_erase T₂ _ hN2_in]
      have : Tc₂.erase N₂ = Tc₂ := Finset.erase_eq_of_notMem hN2_not
      rw [this]
    · have hN1_not : N₁ ∉ T₁ := fun hm => hhub (Finset.mem_filter.mp hm).2
      have hN1_in : N₁ ∈ Tc₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hN1_not⟩
      have hN2_not : N₂ ∉ T₂ :=
        fun hm => hhub (by simpa [wedgeInr] using (Finset.mem_filter.mp hm).2)
      have hN2_in : N₂ ∈ Tc₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hN2_not⟩
      have hA : ∑ x ∈ T₁, ∑ y ∈ Tc₂', (if x = N₁ then R₂ N₂ y.1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun _ _ => by
          have hne : x ≠ N₁ := fun h => hN1_not (h ▸ hx)
          simp [hne]
      have hB : ∑ x ∈ T₂', ∑ y ∈ Tc₁, (if y = N₁ then R₂ x.1 N₂ else 0) =
          ∑ a ∈ T₂, R₂ a N₂ := by
        have hinner : ∀ x ∈ T₂',
            ∑ y ∈ Tc₁, (if y = N₁ then R₂ x.1 N₂ else 0) = R₂ x.1 N₂ := fun x _ => by
          rw [Finset.sum_eq_single N₁ (fun y _ hne => by simp [hne]) (fun h => absurd hN1_in h)]
          simp
        rw [Finset.sum_congr rfl hinner]
        have : T₂.erase N₂ = T₂ := Finset.erase_eq_of_notMem hN2_not
        rw [← this, ← hT2_sub, Finset.sum_map]; rfl
      rw [hA, hB, hmid, zero_add, cutWeight]
      have : T₂.erase N₂ = T₂ := Finset.erase_eq_of_notMem hN2_not
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.add_sum_erase Tc₂ _ hN2_in]
  rw [hL, hsum1, hsum2]

end WedgeSum

end Papers.arxiv_2509_05157
