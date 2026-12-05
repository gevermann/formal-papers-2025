module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Lifting for Arbitrary
   Gadgets", arXiv:2503.24351, https://arxiv.org/abs/2503.24351. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_24351.Defs
import CslibFrontier.Computability.Communication.Announce
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.Communication.Equality
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_24351.MainTheorem
import Papers.arxiv_2503_24351.MatrixHelpers
import Papers.arxiv_2503_24351.RankAndCorollary

/-!
# FKNN Direct Sum, Concluding Remarks, and Concrete Instantiations (`arXiv:2503.24351`, §1 & §5)

This module completes the formalization of Siddharth Iyer, *Lifting for Arbitrary Gadgets*
(`arXiv:2503.24351`):
- **FKNN Direct Sum (`thm:direct-sum`, Section 1)**: `direct_sum_fknn` proves unconditionally that
  for all `1 ≤ n` and every finite Boolean function `g : X → Y → Bool`,
  `D(g^n) ≥ log₂ C(g^n) ≥ n · (√D(g) - log₂ log₂(|X| · |Y|) - 1)`.
- **Concluding Remarks, Item 1 (Section 5)**: block-sensitivity lifting
  (`blockSensitivity_lifting_of_rowComplement`, `blockSensitivity_lifting_of_colComplement`) and
  cube-root decision-tree lifting `Ω(DT(f) ^ (1 / 3) · √D(g))` for gadgets with row- or
  column-complement symmetry, together with `indexGadget` and `hasColComplement_indexGadget`.
- **Concluding Remarks, Item 2 (Section 5)**: Anup Rao's `𝔽₂`-rank sensitivity lifting
  (`rao_f2_sensitivity_lifting`), exact `𝔽₂`-rank of the inner product gadget
  (`rank_zmod2_dotProduct_eq`), and concrete `IP_m` sensitivity lifting
  (`innerProd_sensitivity_lifting`).
- **Concrete Non-Vacuous Witnesses**: explicit instantiations of the main theorems on intended
  domain objects (`equality`, `dotProduct`, `indexGadget`, `parity`, `threshold`).
-/

public section

namespace Papers.arxiv_2503_24351

open Cslib Cslib.Communication
open scoped Matrix

/-! ## 1. FKNN Direct Sum Theorem (`thm:direct-sum`, Section 1) -/

/-- Swap the roles of Alice and Bob in a deterministic protocol. -/
private def swapPlayers {X Y Z : Type*} : Protocol X Y Z → Protocol Y X Z
  | .output z => .output z
  | .alice s p₀ p₁ => .bob s (swapPlayers p₀) (swapPlayers p₁)
  | .bob s p₀ p₁ => .alice s (swapPlayers p₀) (swapPlayers p₁)

private theorem swapPlayers_run {X Y Z : Type*} (p : Protocol X Y Z) (y : Y) (x : X) :
    (swapPlayers p).run y x = p.run x y := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [swapPlayers, Protocol.run_bob, Protocol.run_alice]
    cases s x <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [swapPlayers, Protocol.run_alice, Protocol.run_bob]
    cases s y <;> simp [ih₀, ih₁]

private theorem swapPlayers_depth {X Y Z : Type*} (p : Protocol X Y Z) :
    (swapPlayers p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [swapPlayers, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [swapPlayers, ih₀, ih₁]

private theorem ecomplexityFun_swap {X Y Z : Type*} (F : X → Y → Z) :
    Protocol.ecomplexityFun (fun y x ↦ F x y) = Protocol.ecomplexityFun F := by
  apply le_antisymm
  · rw [Protocol.le_ecomplexityFun_iff]
    intro p hp
    refine (Protocol.ecomplexityFun_le_depth (p := swapPlayers p) ?_).trans_eq
      (congrArg Nat.cast (swapPlayers_depth p))
    funext y x
    rw [swapPlayers_run, hp]
  · rw [Protocol.le_ecomplexityFun_iff]
    intro p hp
    refine (Protocol.ecomplexityFun_le_depth (p := swapPlayers p) ?_).trans_eq
      (congrArg Nat.cast (swapPlayers_depth p))
    funext x y
    rw [swapPlayers_run, hp]

/-- Refined Aho–Ullman–Yannakakis / Kushilevitz–Nisan deterministic protocol from a `true`-cover
of size `a ≥ 1` and a `false`-cover of size `b`:
`D(g) ≤ ⌊log₂ b⌋ · (⌈log₂ a⌉ + 2) + 2`. -/
theorem ecomplexityFun_le_cover_protocol {X Y : Type*} {a b : ℕ} (ha : 1 ≤ a)
    (g : X → Y → Bool)
    (A_cov : Fin a → Finset X × Finset Y)
    (hA_mono : ∀ i : Fin a, ∀ x ∈ (A_cov i).1, ∀ y ∈ (A_cov i).2, g x y = true)
    (hA_cov : ∀ x y, g x y = true → ∃ i : Fin a, x ∈ (A_cov i).1 ∧ y ∈ (A_cov i).2)
    (B_cov : Fin b → Finset X × Finset Y)
    (hB_mono : ∀ j : Fin b, ∀ x ∈ (B_cov j).1, ∀ y ∈ (B_cov j).2, g x y = false)
    (hB_cov : ∀ x y, g x y = false → ∃ j : Fin b, x ∈ (B_cov j).1 ∧ y ∈ (B_cov j).2) :
    Protocol.ecomplexityFun g ≤ (Nat.log 2 b * (Nat.clog 2 a + 2) + 2 : ℕ) := by
  classical
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hdisj : ∀ (i : Fin a) (j : Fin b),
      Disjoint (A_cov i).1 (B_cov j).1 ∨ Disjoint (A_cov i).2 (B_cov j).2 := by
    intro i j
    by_contra h
    push Not at h
    rw [Finset.not_disjoint_iff, Finset.not_disjoint_iff] at h
    obtain ⟨⟨x, hxA, hxB⟩, ⟨y, hyA, hyB⟩⟩ := h
    have h1 := hA_mono i x hxA y hyA
    have h0 := hB_mono j x hxB y hyB
    rw [h1] at h0
    cases h0
  have hind : ∀ k : ℕ, ∀ V : Finset (Fin b), V.card < 2 ^ (k + 1) →
      ∃ p : Protocol X Y Bool, p.depth ≤ k * (Nat.clog 2 a + 2) + 2 ∧
        ∀ x y, (g x y = false → ∃ j ∈ V, x ∈ (B_cov j).1 ∧ y ∈ (B_cov j).2) →
          p.run x y = g x y := by
    intro k
    induction k with
    | zero =>
      intro V hV
      have hV1 : V.card ≤ 1 := by simp at hV; omega
      by_cases hVne : V.Nonempty
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (le_antisymm hV1 hVne.card_pos)
        let p : Protocol X Y Bool :=
          .alice (fun x ↦ decide (x ∈ (B_cov j₀).1))
            (.output true)
            (.bob (fun y ↦ decide (y ∈ (B_cov j₀).2)) (.output true) (.output false))
        refine ⟨p, by simp [p], fun x y hcov ↦ ?_⟩
        simp only [p, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
        by_cases hx : x ∈ (B_cov j₀).1
        · by_cases hy : y ∈ (B_cov j₀).2
          · simp [hx, hy, hB_mono j₀ x hx y hy]
          · simp only [hx, decide_true, hy, decide_false]
            cases hxy : g x y
            · obtain ⟨j, hjV, _, hyj⟩ := hcov hxy
              rw [hj₀, Finset.mem_singleton] at hjV
              subst hjV
              exact absurd hyj hy
            · rfl
        · simp only [hx, decide_false]
          cases hxy : g x y
          · obtain ⟨j, hjV, hxj, _⟩ := hcov hxy
            rw [hj₀, Finset.mem_singleton] at hjV
            subst hjV
            exact absurd hxj hx
          · rfl
      · refine ⟨.output true, by simp, fun x y hcov ↦ ?_⟩
        cases hxy : g x y
        · obtain ⟨j, hjV, _⟩ := hcov hxy
          exact absurd ⟨j, hjV⟩ hVne
        · rfl
    | succ k ih =>
      intro V hV
      let rowMeet : Fin a → Finset (Fin b) := fun i ↦
        V.filter fun j ↦ ((A_cov i).1 ∩ (B_cov j).1).Nonempty
      let colMeet : Fin a → Finset (Fin b) := fun i ↦
        V.filter fun j ↦ ((A_cov i).2 ∩ (B_cov j).2).Nonempty
      have hmeet_sum : ∀ i : Fin a, (rowMeet i).card + (colMeet i).card ≤ V.card := by
        intro i
        have hdj : Disjoint (rowMeet i) (colMeet i) := by
          rw [Finset.disjoint_left]
          intro j hjr hjc
          have hr := (Finset.mem_filter.mp hjr).2
          have hc := (Finset.mem_filter.mp hjc).2
          rcases hdisj i j with h1 | h2
          · exact hr.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp h1)
          · exact hc.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp h2)
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      let goodA (x : X) (i : Fin a) : Prop := x ∈ (A_cov i).1 ∧ 2 * (rowMeet i).card ≤ V.card
      let goodB (y : Y) (i : Fin a) : Prop := y ∈ (A_cov i).2 ∧ 2 * (colMeet i).card ≤ V.card
      have hhalf : ∀ m : ℕ, 2 * m ≤ V.card → m < 2 ^ (k + 1) := by
        intro m hm
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
        omega
      let nextA (i : Fin a) : Protocol X Y Bool :=
        if h : (rowMeet i).card < 2 ^ (k + 1) then (ih (rowMeet i) h).choose else .output false
      let nextB (i : Fin a) : Protocol X Y Bool :=
        if h : (colMeet i).card < 2 ^ (k + 1) then (ih (colMeet i) h).choose else .output false
      have hnextA_depth : ∀ i : Fin a, (nextA i).depth ≤ k * (Nat.clog 2 a + 2) + 2 := by
        intro i
        dsimp [nextA]
        split_ifs with h
        · exact (ih (rowMeet i) h).choose_spec.1
        · simp
      have hnextB_depth : ∀ i : Fin a, (nextB i).depth ≤ k * (Nat.clog 2 a + 2) + 2 := by
        intro i
        dsimp [nextB]
        split_ifs with h
        · exact (ih (colMeet i) h).choose_spec.1
        · simp
      let choiceA (x : X) : Fin a := if h : ∃ i, goodA x i then h.choose else ⟨0, ha⟩
      let choiceB (y : Y) : Fin a := if h : ∃ i, goodB y i then h.choose else ⟨0, ha⟩
      obtain ⟨qa, hqa_d, hqa_run⟩ := Protocol.exists_run_eq_left (Y := Y) choiceA
      obtain ⟨qb, hqb_d, hqb_run⟩ := Protocol.exists_run_eq_right (X := X) choiceB
      rw [Fintype.card_fin] at hqa_d hqb_d
      let p : Protocol X Y Bool :=
        .alice (fun x ↦ decide (∃ i, goodA x i))
          (.bob (fun y ↦ decide (∃ i, goodB y i))
            (.output false)
            (qb.bind nextB))
          (qa.bind nextA)
      refine ⟨p, ?_, ?_⟩
      · have hA_br : (qa.bind nextA).depth ≤ Nat.clog 2 a + (k * (Nat.clog 2 a + 2) + 2) :=
          (Protocol.depth_bind_le hnextA_depth).trans (Nat.add_le_add_right hqa_d _)
        have hB_br : (qb.bind nextB).depth ≤ Nat.clog 2 a + (k * (Nat.clog 2 a + 2) + 2) :=
          (Protocol.depth_bind_le hnextB_depth).trans (Nat.add_le_add_right hqb_d _)
        simp only [p, Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output]
        have hrhs : (k + 1) * (Nat.clog 2 a + 2) + 2 =
            (Nat.clog 2 a + (k * (Nat.clog 2 a + 2) + 2)) + 2 := by ring
        omega
      · intro x y hcov
        simp only [p, Protocol.run_alice]
        by_cases hA : ∃ i, goodA x i
        · simp only [hA, decide_true, Protocol.run_bind, hqa_run, choiceA,
            dite_eq_left hA]
          set i := hA.choose
          have hi : goodA x i := hA.choose_spec
          have hlt : (rowMeet i).card < 2 ^ (k + 1) := hhalf _ hi.2
          simp only [nextA, dite_eq_left hlt]
          refine (ih (rowMeet i) hlt).choose_spec.2 x y fun hgf ↦ ?_
          obtain ⟨j, hjV, hxj, hyj⟩ := hcov hgf
          exact ⟨j, Finset.mem_filter.mpr ⟨hjV, ⟨x, Finset.mem_inter.mpr ⟨hi.1, hxj⟩⟩⟩, hxj, hyj⟩
        · simp only [hA, decide_false, Protocol.run_bob]
          by_cases hB : ∃ i, goodB y i
          · simp only [hB, decide_true, Protocol.run_bind, hqb_run, choiceB,
              dite_eq_left hB]
            set i := hB.choose
            have hi : goodB y i := hB.choose_spec
            have hlt : (colMeet i).card < 2 ^ (k + 1) := hhalf _ hi.2
            simp only [nextB, dite_eq_left hlt]
            refine (ih (colMeet i) hlt).choose_spec.2 x y fun hgf ↦ ?_
            obtain ⟨j, hjV, hxj, hyj⟩ := hcov hgf
            exact ⟨j, Finset.mem_filter.mpr ⟨hjV, ⟨y, Finset.mem_inter.mpr ⟨hi.1, hyj⟩⟩⟩,
              hxj, hyj⟩
          · simp only [hB, decide_false, Protocol.run_output]
            cases hxy : g x y
            · rfl
            · exfalso
              obtain ⟨i, hxi, hyi⟩ := hA_cov x y hxy
              have hsum := hmeet_sum i
              have h1 : ¬2 * (rowMeet i).card ≤ V.card := fun h ↦ hA ⟨i, hxi, h⟩
              have h2 : ¬2 * (colMeet i).card ≤ V.card := fun h ↦ hB ⟨i, hyi, h⟩
              omega
  have hlt : (Finset.univ : Finset (Fin b)).card < 2 ^ (Nat.log 2 b + 1) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_pow_succ_log_self (by omega) b
  obtain ⟨p, hp_d, hp_run⟩ := hind (Nat.log 2 b) Finset.univ hlt
  have hrun : p.run = g := by
    funext x y
    exact hp_run x y fun hgf ↦ by
      obtain ⟨j, hxj, hyj⟩ := hB_cov x y hgf
      exact ⟨j, Finset.mem_univ j, hxj, hyj⟩
  exact (Protocol.ecomplexityFun_le_depth hrun).trans (Nat.cast_le.mpr hp_d)

/-- Coordinate-projection averaging: any monochromatic cover of `g^n` of size `C` yields, for
every nonempty `b`-monochromatic set `U ⊆ X × Y`, a `b`-monochromatic rectangle `A × B` covering
at least `|U| · C ^ (-1 / n)` elements of `U`. -/
private theorem exists_dense_monoRect_of_repeatGadget_cover {n : ℕ} (hn : 1 ≤ n)
    {X Y : Type*} [Finite X] [Finite Y] [DecidableEq X] [DecidableEq Y]
    (g : X → Y → Bool) (b : Bool)
    (Cover : Finset (Finset (Fin n → X) × Finset (Fin n → Y)))
    (hcov : ∀ x y, ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (repeatGadget n g) rect.1 rect.2)
    (U : Finset (X × Y)) (hUne : U.Nonempty) (hUb : ∀ p ∈ U, g p.1 p.2 = b) :
    ∃ A : Finset X, ∃ B : Finset Y,
      (∀ x ∈ A, ∀ y ∈ B, g x y = b) ∧
      (U.card : ℝ) * (Cover.card : ℝ) ^ (-(1 : ℝ) / (n : ℝ)) ≤
        (((A ×ˢ B) ∩ U).card : ℝ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hCpos : 1 ≤ Cover.card := by
    obtain ⟨⟨x₀, y₀⟩, _⟩ := hUne
    obtain ⟨rect, hrect, _⟩ := hcov (fun _ ↦ x₀) (fun _ ↦ y₀)
    exact Finset.card_pos.mpr ⟨rect, hrect⟩
  let Un : Finset ((Fin n → X) × (Fin n → Y)) :=
    Finset.univ.filter fun uv ↦ ∀ i : Fin n, (uv.1 i, uv.2 i) ∈ U
  have hUn_card : Un.card = U.card ^ n := by
    let e : (Fin n → U) ≃ Un :=
      { toFun := fun f ↦ ⟨(fun i ↦ (f i).1.1, fun i ↦ (f i).1.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (f i).2⟩⟩
        invFun := fun uv i ↦ ⟨(uv.1.1 i, uv.1.2 i), (Finset.mem_filter.mp uv.2).2 i⟩
        left_inv := fun f ↦ by funext i; ext <;> rfl
        right_inv := fun uv ↦ by ext <;> rfl }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  have hUn_pos : 0 < Un.card := by
    rw [hUn_card]
    exact pow_pos hUne.card_pos n
  obtain ⟨rect, hrect_mem, hrect_max⟩ :=
    Finset.exists_max_image Cover (fun r ↦ ((r.1 ×ˢ r.2) ∩ Un).card)
      (Finset.card_pos.mp hCpos)
  have hUn_sub : Un ⊆ Cover.biUnion fun r ↦ (r.1 ×ˢ r.2) ∩ Un := by
    intro uv huv
    obtain ⟨r, hr, hu, hv⟩ := hcov uv.1 uv.2
    exact Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩
  have hheavy : U.card ^ n ≤ Cover.card * ((rect.1 ×ˢ rect.2) ∩ Un).card := by
    calc
      U.card ^ n = Un.card := hUn_card.symm
      _ ≤ (Cover.biUnion fun r ↦ (r.1 ×ˢ r.2) ∩ Un).card := Finset.card_le_card hUn_sub
      _ ≤ ∑ r ∈ Cover, ((r.1 ×ˢ r.2) ∩ Un).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Cover, ((rect.1 ×ˢ rect.2) ∩ Un).card :=
        Finset.sum_le_sum fun r hr ↦ hrect_max r hr
      _ = Cover.card * ((rect.1 ×ˢ rect.2) ∩ Un).card := by rw [Finset.sum_const, smul_eq_mul]
  let W := (rect.1 ×ˢ rect.2) ∩ Un
  have hW_pos : 0 < W.card := by
    by_contra h0
    have hW0 : W.card = 0 := by omega
    rw [show ((rect.1 ×ˢ rect.2) ∩ Un).card = 0 from hW0, mul_zero] at hheavy
    have : 0 < U.card ^ n := pow_pos hUne.card_pos n
    omega
  obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := Finset.card_pos.mp hW_pos
  have hu₀ : u₀ ∈ rect.1 := (Finset.mem_product.mp (Finset.mem_inter.mp huv₀).1).1
  have hv₀ : v₀ ∈ rect.2 := (Finset.mem_product.mp (Finset.mem_inter.mp huv₀).1).2
  have huv₀U : ∀ i : Fin n, (u₀ i, v₀ i) ∈ U :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp huv₀).2).2
  obtain ⟨c, hc⟩ := hmono rect hrect_mem
  have hc_const : ∀ i : Fin n, c i = b := by
    intro i
    have h1 := congrFun (hc u₀ hu₀ v₀ hv₀) i
    rw [repeatGadget_apply] at h1
    rw [← h1]
    exact hUb (u₀ i, v₀ i) (huv₀U i)
  let A_k (k : Fin n) : Finset X := rect.1.image fun u ↦ u k
  let B_k (k : Fin n) : Finset Y := rect.2.image fun v ↦ v k
  have hmono_k : ∀ k : Fin n, ∀ x ∈ A_k k, ∀ y ∈ B_k k, g x y = b := by
    intro k x hx y hy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have h1 := congrFun (hc u hu v hv) k
    rw [repeatGadget_apply] at h1
    exact h1.trans (hc_const k)
  -- Inject `W` into `∀ k : Fin n, ↥((A_k k ×ˢ B_k k) ∩ U)`.
  let proj : W → ∀ k : Fin n, ↥((A_k k ×ˢ B_k k) ∩ U) := fun w k ↦
    ⟨(w.1.1 k, w.1.2 k), Finset.mem_inter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_inter.mp w.2).1).1,
         Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_inter.mp w.2).1).2⟩,
       (Finset.mem_filter.mp (Finset.mem_inter.mp w.2).2).2 k⟩⟩
  have hproj_inj : Function.Injective proj := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply Prod.ext <;> funext k
    · exact congrArg (fun f ↦ (f k).1.1) h
    · exact congrArg (fun f ↦ (f k).1.2) h
  have hW_le_prod : W.card ≤ ∏ k : Fin n, ((A_k k ×ˢ B_k k) ∩ U).card := by
    have h := Fintype.card_le_of_injective proj hproj_inj
    rw [Fintype.card_coe, Fintype.card_pi] at h
    simpa only [Fintype.card_coe] using h
  obtain ⟨kOpt, _, hkOpt_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun k ↦ ((A_k k ×ˢ B_k k) ∩ U).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hprod_le : (∏ k : Fin n, ((A_k k ×ˢ B_k k) ∩ U).card) ≤
      ((A_k kOpt ×ˢ B_k kOpt) ∩ U).card ^ n := by
    calc
      ∏ k : Fin n, ((A_k k ×ˢ B_k k) ∩ U).card
        ≤ ∏ _k : Fin n, ((A_k kOpt ×ˢ B_k kOpt) ∩ U).card :=
          Finset.prod_le_prod fun k _ ↦ hkOpt_max k (Finset.mem_univ k)
      _ = ((A_k kOpt ×ˢ B_k kOpt) ∩ U).card ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnat : U.card ^ n ≤ Cover.card * ((A_k kOpt ×ˢ B_k kOpt) ∩ U).card ^ n :=
    hheavy.trans (Nat.mul_le_mul_left _ (hW_le_prod.trans hprod_le))
  refine ⟨A_k kOpt, B_k kOpt, hmono_k kOpt, ?_⟩
  have hC_pos : (0 : ℝ) < (Cover.card : ℝ) := by exact_mod_cast hCpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_r : ((U.card : ℝ) * (Cover.card : ℝ) ^ (-(1 : ℝ) / (n : ℝ))) ^ n ≤
      (((A_k kOpt ×ˢ B_k kOpt) ∩ U).card : ℝ) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast ((Cover.card : ℝ) ^ _) n, ← Real.rpow_mul hC_pos.le]
    have hexp : -(1 : ℝ) / (n : ℝ) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one]
    have hnat_r : (U.card : ℝ) ^ n ≤
        (Cover.card : ℝ) * (((A_k kOpt ×ˢ B_k kOpt) ∩ U).card : ℝ) ^ n := by
      exact_mod_cast hnat
    have hinv := mul_le_mul_of_nonneg_right hnat_r (inv_nonneg.mpr hC_pos.le)
    have hcancel : (Cover.card : ℝ) * (((A_k kOpt ×ˢ B_k kOpt) ∩ U).card : ℝ) ^ n *
        (Cover.card : ℝ)⁻¹ = (((A_k kOpt ×ˢ B_k kOpt) ∩ U).card : ℝ) ^ n := by
      field_simp [hC_pos.ne']
    linarith
  exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hn) (Nat.cast_nonneg _) hpow_r

/-- Greedy set cover: if `repeatGadget n g` has a monochromatic cover of size `C`, then the
`b`-inputs of `g` can be covered by at most `⌊C ^ (1 / n) · ln(|X| · |Y|)⌋ + 1` monochromatic
rectangles of color `b`. -/
private theorem exists_color_cover_of_repeatGadget_cover {n : ℕ} (hn : 1 ≤ n)
    {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool) (b : Bool)
    (Cover : Finset (Finset (Fin n → X) × Finset (Fin n → Y)))
    (hcov : ∀ x y, ∃ rect ∈ Cover, x ∈ rect.1 ∧ y ∈ rect.2)
    (hmono : ∀ rect ∈ Cover, IsMonoFinRect (repeatGadget n g) rect.1 rect.2)
    (hXY : 1 ≤ Fintype.card X * Fintype.card Y) :
    let m : ℕ := Nat.floor ((Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
      Real.log ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)) + 1
    ∃ C_b : Fin m → Finset X × Finset Y,
      (∀ i : Fin m, ∀ x ∈ (C_b i).1, ∀ y ∈ (C_b i).2, g x y = b) ∧
      ∀ x y, g x y = b → ∃ i : Fin m, x ∈ (C_b i).1 ∧ y ∈ (C_b i).2 := by
  classical
  intro m
  have hXne : Nonempty X := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right hXY)
  have hYne : Nonempty Y := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left hXY)
  have hCpos : 1 ≤ Cover.card := by
    obtain ⟨rect, hrect, _⟩ := hcov (fun _ ↦ Classical.arbitrary X) (fun _ ↦ Classical.arbitrary Y)
    exact Finset.card_pos.mpr ⟨rect, hrect⟩
  have hC_r : (0 : ℝ) < (Cover.card : ℝ) := by exact_mod_cast hCpos
  let α : ℝ := (Cover.card : ℝ) ^ (-(1 : ℝ) / (n : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hC_r _
  have hα_le1 : α ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hCpos) ?_
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hn_r.le
  -- Greedy induction: after `k` rectangles, at most `(1 - α)^k * |U₀|` elements remain uncovered.
  let U₀ : Finset (X × Y) := Finset.univ.filter fun xy ↦ g xy.1 xy.2 = b
  have hgreedy : ∀ k : ℕ, ∃ (R : Fin k → Finset X × Finset Y) (U : Finset (X × Y)),
      U ⊆ U₀ ∧
      (∀ i : Fin k, ∀ x ∈ (R i).1, ∀ y ∈ (R i).2, g x y = b) ∧
      (∀ xy ∈ U₀ \ U, ∃ i : Fin k, xy.1 ∈ (R i).1 ∧ xy.2 ∈ (R i).2) ∧
      (U.card : ℝ) ≤ (1 - α) ^ k * (U₀.card : ℝ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, U₀, Finset.Subset.rfl, fun i ↦ Fin.elim0 i, ?_, by simp⟩
      intro xy hxy
      simp at hxy
    | succ k ih =>
      obtain ⟨R, U, hUsub, hRmono, hRcov, hUcard⟩ := ih
      by_cases hUne : U.Nonempty
      · have hUb : ∀ p ∈ U, g p.1 p.2 = b := fun p hp ↦ (Finset.mem_filter.mp (hUsub hp)).2
        obtain ⟨A, B, hABmono, hABdense⟩ :=
          exists_dense_monoRect_of_repeatGadget_cover hn g b Cover hcov hmono U hUne hUb
        let R' : Fin (k + 1) → Finset X × Finset Y := Fin.snoc R (A, B)
        let U' : Finset (X × Y) := U \ (A ×ˢ B)
        refine ⟨R', U', Finset.sdiff_subset.trans hUsub, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [R'] using hABmono
          · simpa [R'] using hRmono j
        · intro xy hxy
          have hxyU₀ : xy ∈ U₀ := (Finset.mem_sdiff.mp hxy).1
          have hxyNotU' : xy ∉ U' := (Finset.mem_sdiff.mp hxy).2
          by_cases hxyU : xy ∈ U
          · have hxyAB : xy ∈ A ×ˢ B := by
              by_contra hnot
              exact hxyNotU' (Finset.mem_sdiff.mpr ⟨hxyU, hnot⟩)
            refine ⟨Fin.last k, ?_⟩
            simpa [R'] using Finset.mem_product.mp hxyAB
          · obtain ⟨j, hj⟩ := hRcov xy (Finset.mem_sdiff.mpr ⟨hxyU₀, hxyU⟩)
            exact ⟨j.castSucc, by simpa [R'] using hj⟩
        · have hsplit : U'.card + ((A ×ˢ B) ∩ U).card = U.card := by
            rw [Finset.inter_comm]
            exact Finset.card_sdiff_add_card_inter U (A ×ˢ B)
          have hstep : (U'.card : ℝ) ≤ (1 - α) * (U.card : ℝ) := by
            have hcast : (U'.card : ℝ) + (((A ×ˢ B) ∩ U).card : ℝ) = (U.card : ℝ) := by
              exact_mod_cast hsplit
            linarith
          calc
            (U'.card : ℝ) ≤ (1 - α) * (U.card : ℝ) := hstep
            _ ≤ (1 - α) * ((1 - α) ^ k * (U₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hUcard (by linarith)
            _ = (1 - α) ^ (k + 1) * (U₀.card : ℝ) := by rw [pow_succ']; ring
      · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
        let R' : Fin (k + 1) → Finset X × Finset Y := Fin.snoc R (∅, ∅)
        refine ⟨R', ∅, Finset.empty_subset _, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · intro _ hx; simp [R'] at hx
          · simpa [R'] using hRmono j
        · intro xy hxy
          have hxyU₀ : xy ∈ U₀ := (Finset.mem_sdiff.mp hxy).1
          obtain ⟨j, hj⟩ := hRcov xy (by rw [hUempty]; exact Finset.mem_sdiff.mpr ⟨hxyU₀, by simp⟩)
          exact ⟨j.castSucc, by simpa [R'] using hj⟩
        · simp only [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  obtain ⟨R, U, _, hRmono, hRcov, hUcard⟩ := hgreedy m
  have hU_empty : U = ∅ := by
    have hU0_le : U₀.card ≤ Fintype.card X * Fintype.card Y := by
      calc
        U₀.card ≤ (Finset.univ : Finset (X × Y)).card := Finset.card_le_univ _
        _ = Fintype.card X * Fintype.card Y := by rw [Finset.card_univ, Fintype.card_prod]
    have hXY_r : (1 : ℝ) ≤ ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by exact_mod_cast hXY
    have hα_inv : α⁻¹ = (Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      dsimp [α]
      rw [neg_div, Real.rpow_neg hC_r.le, inv_inv]
    have hm_gt : α⁻¹ * Real.log ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) < (m : ℝ) := by
      dsimp [m]
      rw [hα_inv]
      push_cast
      exact Nat.lt_floor_add_one _
    have hαm_gt : Real.log ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) < α * (m : ℝ) := by
      have h := mul_lt_mul_of_pos_left hm_gt hα_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at h
    have hexp_lt : Real.exp (-(α * (m : ℝ))) *
        ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) < 1 := by
      have hlt := Real.exp_lt_exp.mpr (neg_lt_neg hαm_gt)
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by linarith)] at hlt
      rw [Real.exp_neg]
      have h := mul_lt_mul_of_pos_right hlt (by linarith : (0 : ℝ) <
        ((Fintype.card X * Fintype.card Y : ℕ) : ℝ))
      rwa [inv_mul_cancel₀ (by linarith)] at h
    have h1mα_exp : (1 - α) ^ m ≤ Real.exp (-(α * (m : ℝ))) := by
      have hbase : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
      have hpow : (1 - α) ^ m ≤ (Real.exp (-α)) ^ m :=
        pow_le_pow_left₀ (by linarith) hbase m
      rw [← Real.exp_nat_mul] at hpow
      simpa [mul_comm, mul_neg] using hpow
    have hUlt1 : (U.card : ℝ) < 1 := by
      calc
        (U.card : ℝ) ≤ (1 - α) ^ m * (U₀.card : ℝ) := hUcard
        _ ≤ Real.exp (-(α * (m : ℝ))) * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) :=
          mul_le_mul h1mα_exp (by exact_mod_cast hU0_le) (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ < 1 := hexp_lt
    have hU0 : U.card = 0 := by
      have : U.card < 1 := by exact_mod_cast hUlt1
      omega
    exact Finset.card_eq_zero.mp hU0
  refine ⟨R, hRmono, fun x y hxy ↦ ?_⟩
  refine hRcov (x, y) ?_
  rw [hU_empty]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, by simp⟩

/-- **Theorem `thm:direct-sum` (FKNN Direct Sum)** (`arXiv:2503.24351`, Section 1;
Feder–Kushilevitz–Naor–Nisan 1995): for every `n ≥ 1` and every finite Boolean function
`g : X → Y → Bool`,
`D(g^n) ≥ log₂ C(g^n) ≥ n · (√D(g) - log₂ log₂(|X| · |Y|) - 1)`. -/
theorem direct_sum_fknn {n : ℕ} (hn : 1 ≤ n) {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) :
    (n : ℝ) * (Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) -
        Real.logb 2 (Real.logb 2 ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)) - 1) ≤
      Real.logb 2 ((monoCoverNumber (repeatGadget n g)).toNat : ℝ) ∧
      Real.logb 2 ((monoCoverNumber (repeatGadget n g)).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun (repeatGadget n g)).toNat : ℝ) := by
  classical
  refine ⟨?_, logb_monoCoverNumber_le_ecomplexityFun (repeatGadget n g)⟩
  set d := (Protocol.ecomplexityFun g).toNat
  set C := (monoCoverNumber (repeatGadget n g)).toNat
  set N := Fintype.card X * Fintype.card Y
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Helper: whenever `1 ≤ d`, `g` is non-constant, so `2 ^ n ≤ C` and `2 ≤ N`.
  have hnonconst_bounds : 1 ≤ d → 2 ^ n ≤ C ∧ 2 ≤ N := by
    intro hd1
    have hXne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : Protocol.ecomplexityFun g ≤ (0 : ℕ) :=
        Protocol.ecomplexityFun_le_depth (p := .output false) (funext fun x ↦ (h.false x).elim)
      rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at h0
      have : d = 0 := Nat.le_zero.mp (Nat.cast_le.mp h0)
      omega
    have hYne : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : Protocol.ecomplexityFun g ≤ (0 : ℕ) :=
        Protocol.ecomplexityFun_le_depth (p := .output false)
          (funext fun _ ↦ funext fun y ↦ (h.false y).elim)
      rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at h0
      have : d = 0 := Nat.le_zero.mp (Nat.cast_le.mp h0)
      omega
    have hex_diff : ∃ (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y), g x₁ y₁ = true ∧ g x₂ y₂ = false := by
      by_contra hconst
      have hsame : ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = g x₂ y₂ := by
        intro x₁ y₁ x₂ y₂
        cases h1 : g x₁ y₁ <;> cases h2 : g x₂ y₂
        · rfl
        · exact absurd ⟨x₂, y₂, x₁, y₁, h2, h1⟩ hconst
        · exact absurd ⟨x₁, y₁, x₂, y₂, h1, h2⟩ hconst
        · rfl
      let c := g (Classical.arbitrary X) (Classical.arbitrary Y)
      have h0 : Protocol.ecomplexityFun g ≤ (0 : ℕ) :=
        Protocol.ecomplexityFun_le_depth (p := .output c)
          (funext fun x ↦ funext fun y ↦ hsame _ _ x y)
      rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at h0
      have : d = 0 := Nat.le_zero.mp (Nat.cast_le.mp h0)
      omega
    obtain ⟨x₁, y₁, x₂, y₂, h1, h0⟩ := hex_diff
    constructor
    · obtain ⟨Cover, hCov_card, hCov, hMono⟩ :=
        exists_monoFinRect_cover_of_monoCoverNumber (repeatGadget n g)
      -- Each `z : BitString n` is achieved by a pair `(u_z, v_z)` and needs its own rectangle.
      let uOf (z : BitString n) : Fin n → X := fun i ↦ if z i then x₁ else x₂
      let vOf (z : BitString n) : Fin n → Y := fun i ↦ if z i then y₁ else y₂
      have hval : ∀ z : BitString n, repeatGadget n g (uOf z) (vOf z) = z := by
        intro z; funext i
        rw [repeatGadget_apply]
        dsimp [uOf, vOf]
        cases z i <;> simp [h1, h0]
      let pick (z : BitString n) : Finset (Fin n → X) × Finset (Fin n → Y) :=
        (hCov (uOf z) (vOf z)).choose
      have hpick_mem : ∀ z, pick z ∈ Cover := fun z ↦ (hCov (uOf z) (vOf z)).choose_spec.1
      have hpick_inj : Function.Injective pick := by
        intro z₁ z₂ heq
        have hs₁ := (hCov (uOf z₁) (vOf z₁)).choose_spec
        have hs₂ := (hCov (uOf z₂) (vOf z₂)).choose_spec
        obtain ⟨c, hc⟩ := hMono (pick z₁) hs₁.1
        have h1' := hc (uOf z₁) hs₁.2.1 (vOf z₁) hs₁.2.2
        have h2' := hc (uOf z₂) (heq ▸ hs₂.2.1) (vOf z₂) (heq ▸ hs₂.2.2)
        rw [hval z₁] at h1'
        rw [hval z₂] at h2'
        exact h1'.trans h2'.symm
      have hcard_le : 2 ^ n ≤ Cover.card := by
        have hsub : (Finset.univ : Finset (BitString n)).image pick ⊆ Cover :=
          Finset.image_subset_iff.mpr fun z _ ↦ hpick_mem z
        have h := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, BitString.card] at h
        exact h
      exact hcard_le.trans hCov_card
    · have hne_pair : (x₁, y₁) ≠ (x₂, y₂) := by
        intro h
        have h1' := congrArg (fun p : X × Y ↦ g p.1 p.2) h
        simp [h1, h0] at h1'
      have h2 : 2 ≤ Fintype.card (X × Y) :=
        Fintype.one_lt_card_iff.mpr ⟨(x₁, y₁), (x₂, y₂), hne_pair⟩
      simpa [N, Fintype.card_prod] using h2
  -- Case split on `d = 0`, `1 ≤ d ≤ 9`, and `10 ≤ d`.
  by_cases hd0 : d = 0
  · have hlogC_nn : 0 ≤ Real.logb 2 (C : ℝ) := by
      by_cases hC0 : C = 0
      · simp [hC0]
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hC0)
    have hloglog_nn : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      by_cases hN2 : N < 2
      · interval_cases N <;> simp
      · have hM_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
          have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
          rw [← h1]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ N))
        exact Real.logb_nonneg (by norm_num) hM_ge1
    rw [hd0, Nat.cast_zero, Real.sqrt_zero]
    have hneg : 0 - Real.logb 2 (Real.logb 2 (N : ℝ)) - 1 ≤ 0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hneg).trans hlogC_nn
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  obtain ⟨h2n_le_C, hN_ge2⟩ := hnonconst_bounds hd1
  have hM_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h1]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hN_ge2)
  have hlogM_nn : 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) :=
    Real.logb_nonneg (by norm_num) hM_ge1
  have hC_ge_2n : (2 : ℝ) ^ n ≤ (C : ℝ) := by exact_mod_cast h2n_le_C
  have hlogC_ge_n : (n : ℝ) ≤ Real.logb 2 (C : ℝ) := by
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hC_ge_2n
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    exact hlog
  by_cases hd9 : d ≤ 9
  · by_cases hd_eq1 : d = 1
    · rw [hd_eq1, Nat.cast_one, Real.sqrt_one]
      have hle0 : 1 - Real.logb 2 (Real.logb 2 (N : ℝ)) - 1 ≤ 0 := by linarith
      exact (mul_nonpos_of_nonneg_of_nonpos hn_pos.le hle0).trans (by linarith)
    · have hd2 : 2 ≤ d := by omega
      -- If `d ≥ 2`, then both `|X| ≥ 2` and `|Y| ≥ 2`, hence `N ≥ 4` and `log₂ log₂ N ≥ 1`.
      have hX2 : 2 ≤ Fintype.card X := by
        by_contra hlt
        have hle1 : Fintype.card X ≤ 1 := by omega
        have hcc := Protocol.ecomplexityFun_le_clog_card_succ g
        rw [Nat.clog_of_right_le_one hle1, Nat.cast_zero, zero_add,
          ← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at hcc
        have : d ≤ 1 := by exact_mod_cast hcc
        omega
      have hY2 : 2 ≤ Fintype.card Y := by
        by_contra hlt
        have hle1 : Fintype.card Y ≤ 1 := by omega
        have hcc : Protocol.ecomplexityFun g ≤ (Nat.clog 2 (Fintype.card Y) + 1 : ℕ) := by
          rw [← ecomplexityFun_swap g]
          exact Protocol.ecomplexityFun_le_clog_card_succ (fun y x ↦ g x y)
        rw [Nat.clog_of_right_le_one hle1, zero_add,
          ← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at hcc
        have : d ≤ 1 := by exact_mod_cast hcc
        omega
      have hN4 : 4 ≤ N := by dsimp [N]; nlinarith
      have hM_ge2 : (2 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have h4 : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by norm_num; exact_mod_cast hN4
        have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h4
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
        norm_num at hlog
        exact hlog
      have hlogM_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
        have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
        rw [← h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hM_ge2
      have hsqrt_le3 : Real.sqrt (d : ℝ) ≤ 3 := by
        calc
          Real.sqrt (d : ℝ) ≤ Real.sqrt (3 ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hd9)
          _ = 3 := Real.sqrt_sq (by norm_num)
      have hle1 : Real.sqrt (d : ℝ) - Real.logb 2 (Real.logb 2 (N : ℝ)) - 1 ≤ 1 := by linarith
      calc
        (n : ℝ) * (Real.sqrt (d : ℝ) - Real.logb 2 (Real.logb 2 (N : ℝ)) - 1)
          ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hn_pos.le
        _ = (n : ℝ) := mul_one _
        _ ≤ Real.logb 2 (C : ℝ) := hlogC_ge_n
  · -- Main regime: `d ≥ 10`.
    have hd10 : 10 ≤ d := by omega
    have hX_big : 257 ≤ Fintype.card X := by
      have hcc := Protocol.ecomplexityFun_le_clog_card_succ g
      rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at hcc
      have h9 : 9 ≤ Nat.clog 2 (Fintype.card X) := by
        have : d ≤ Nat.clog 2 (Fintype.card X) + 1 := Nat.cast_le.mp hcc
        omega
      by_contra hlt
      have hle256 : Fintype.card X ≤ 2 ^ 8 := by omega
      have := Nat.clog_le_of_le_pow hle256
      omega
    have hY_big : 257 ≤ Fintype.card Y := by
      have hcc : Protocol.ecomplexityFun g ≤ (Nat.clog 2 (Fintype.card Y) + 1 : ℕ) := by
        rw [← ecomplexityFun_swap g]
        exact Protocol.ecomplexityFun_le_clog_card_succ (fun y x ↦ g x y)
      rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at hcc
      have h9 : 9 ≤ Nat.clog 2 (Fintype.card Y) := by
        have : d ≤ Nat.clog 2 (Fintype.card Y) + 1 := Nat.cast_le.mp hcc
        omega
      by_contra hlt
      have hle256 : Fintype.card Y ≤ 2 ^ 8 := by omega
      have := Nat.clog_le_of_le_pow hle256
      omega
    have hN_big : 2 ^ 16 < N := by dsimp [N]; nlinarith
    have hM_gt16 : (16 : ℝ) < Real.logb 2 (N : ℝ) := by
      have hlt_r : (2 : ℝ) ^ 16 < (N : ℝ) := by exact_mod_cast hN_big
      have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      norm_num at hlog
      exact hlog
    have hlogM_gt4 : (4 : ℝ) < Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      have hlt_r : (2 : ℝ) ^ 4 < Real.logb 2 (N : ℝ) := by norm_num; exact hM_gt16
      have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      norm_num at hlog
      exact hlog
    -- Extract a minimal monochromatic cover of `g^n` of size `≤ C`.
    obtain ⟨Cover, hCov_card, hCov, hMono⟩ :=
      exists_monoFinRect_cover_of_monoCoverNumber (repeatGadget n g)
    obtain ⟨A_cov, hA_mono, hA_cov⟩ :=
      exists_color_cover_of_repeatGadget_cover hn g true Cover hCov hMono (by omega)
    obtain ⟨B_cov, hB_mono, hB_cov⟩ :=
      exists_color_cover_of_repeatGadget_cover hn g false Cover hCov hMono (by omega)
    let m₀ := Nat.floor ((Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
      Real.log ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)) + 1
    have hprot := ecomplexityFun_le_cover_protocol (a := m₀) (b := m₀)
      (by omega) g A_cov hA_mono hA_cov B_cov hB_mono hB_cov
    rw [← ENat.natCast_toNat (ecomplexityFun_ne_top g)] at hprot
    have hd_le_m₀ : d ≤ Nat.log 2 m₀ * (Nat.clog 2 m₀ + 2) + 2 := Nat.cast_le.mp hprot
    -- Compare `m₀` with `m := ⌊Real.log 2 * 2^x⌋ + 1` where `x = log₂ C / n + log₂ log₂ N > 5`.
    set t : ℝ := Real.logb 2 (C : ℝ) / (n : ℝ)
    have ht_ge1 : (1 : ℝ) ≤ t := by
      rw [le_div_iff₀ hn_pos, one_mul]
      exact hlogC_ge_n
    set x : ℝ := t + Real.logb 2 (Real.logb 2 (N : ℝ))
    have hx_gt5 : (5 : ℝ) < x := by linarith
    set m : ℕ := Nat.floor (Real.log 2 * (2 : ℝ) ^ x) + 1
    have hm₀_le_m : m₀ ≤ m := by
      have hC_pos : (0 : ℝ) < (C : ℝ) := by
        have : 1 ≤ C := (Nat.one_le_two_pow).trans h2n_le_C
        exact_mod_cast this
      have harg_le : (Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * Real.log (N : ℝ) ≤
          Real.log 2 * (2 : ℝ) ^ x := by
        have h1 : (Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCov_card) (by positivity)
        have h2 : (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) = (2 : ℝ) ^ t := by
          have hCeq : (C : ℝ) = (2 : ℝ) ^ Real.logb 2 (C : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hC_pos).symm
          conv_lhs => rw [hCeq]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          dsimp [t]
          ring
        have h3 : Real.log (N : ℝ) = Real.log 2 * (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (N : ℝ)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.logb]
          have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hln2]
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        calc
          (Cover.card : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * Real.log (N : ℝ)
            ≤ (C : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hlogN_nn
          _ = (2 : ℝ) ^ t * (Real.log 2 * (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (N : ℝ))) := by
              rw [h2, h3]
          _ = Real.log 2 * ((2 : ℝ) ^ t * (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (N : ℝ))) := by ring
          _ = Real.log 2 * (2 : ℝ) ^ x := by rw [← Real.rpow_add (by norm_num)]
      exact Nat.add_le_add_right (Nat.floor_mono harg_le) 1
    have hd_le_m : d ≤ Nat.log 2 m * (Nat.clog 2 m + 2) + 2 := by
      have h1 : Nat.log 2 m₀ ≤ Nat.log 2 m := Nat.log_mono_right hm₀_le_m
      have h2 : Nat.clog 2 m₀ ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hm₀_le_m
      exact hd_le_m₀.trans (Nat.add_le_add_right (Nat.mul_le_mul h1 (Nat.add_le_add_right h2 2)) 2)
    -- Bound `(d : ℝ) ≤ (x + 1) ^ 2` by splitting on whether `m` is an exact power of 2.
    set k := Nat.log 2 m
    have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hd_le_sq : (d : ℝ) ≤ (x + 1) ^ 2 := by
      by_cases hpow : m = 2 ^ k
      · have hclog_eq : Nat.clog 2 m = k := by
          rw [hpow, Nat.clog_pow 2 k (by omega)]
        have hd_k : (d : ℝ) ≤ ((k : ℝ) + 1) ^ 2 + 1 := by
          rw [hclog_eq] at hd_le_m
          have hcast : (d : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 2) + 2 := by exact_mod_cast hd_le_m
          linarith
        have h2x_ge32 : (32 : ℝ) ≤ (2 : ℝ) ^ x := by
          have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
          rw [h32]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx_gt5.le
        have h2k_le : (2 : ℝ) ^ k ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ x := by
          have hm_le : (m : ℝ) ≤ Real.log 2 * (2 : ℝ) ^ x + 1 := by
            dsimp [m]
            push_cast
            linarith [Nat.floor_le (by positivity : 0 ≤ Real.log 2 * (2 : ℝ) ^ x)]
          have h2k_eq : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
          rw [← h2k_eq, ← hpow]
          nlinarith
        have hk_le : (k : ℝ) ≤ x - 1 / 4 := by
          have h4 := pow_le_pow_left₀ (by positivity) h2k_le 4
          have h81 : ((3 / 4 : ℝ) ^ 4) ≤ (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          have h4_r : (2 : ℝ) ^ (4 * (k : ℝ)) ≤ (2 : ℝ) ^ (4 * x - 1) := by
            calc
              (2 : ℝ) ^ (4 * (k : ℝ)) = ((2 : ℝ) ^ k) ^ 4 := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 4, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
              _ ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ x) ^ 4 := h4
              _ = (3 / 4 : ℝ) ^ 4 * ((2 : ℝ) ^ x) ^ 4 := mul_pow _ _ 4
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ x) ^ 4 :=
                mul_le_mul_of_nonneg_right h81 (by positivity)
              _ = (2 : ℝ) ^ (4 * x - 1) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ x) 4, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_add (by norm_num)]
                congr 1; push_cast; ring
          have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4_r
          rw [Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_rpow (by norm_num) (by norm_num)] at hlog
          linarith
        nlinarith
      · have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
        have hclog_le : Nat.clog 2 m ≤ k + 1 := Nat.clog_le_of_le_pow hm_lt.le
        have hd_k : (d : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 3) + 2 := by
          have hnat : d ≤ k * (k + 3) + 2 :=
            hd_le_m.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 2)
          exact_mod_cast hnat
        have h2k_lt_m : 2 ^ k < m :=
          lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (Ne.symm hpow)
        have h2k_le_floor : 2 ^ k ≤ Nat.floor (Real.log 2 * (2 : ℝ) ^ x) := by omega
        have h2k_le : (2 : ℝ) ^ k ≤ (7 / 10 : ℝ) * (2 : ℝ) ^ x := by
          have h1 : (2 : ℝ) ^ k ≤ Real.log 2 * (2 : ℝ) ^ x :=
            (by exact_mod_cast h2k_le_floor : (2 : ℝ) ^ k ≤
              (Nat.floor (Real.log 2 * (2 : ℝ) ^ x) : ℝ)).trans
              (Nat.floor_le (by positivity))
          have h2 : Real.log 2 * (2 : ℝ) ^ x ≤ (7 / 10 : ℝ) * (2 : ℝ) ^ x :=
            mul_le_mul_of_nonneg_right hlog2_lt.le (by positivity)
          exact h1.trans h2
        have hk_le : (k : ℝ) ≤ x - 1 / 2 := by
          have h2 := pow_le_pow_left₀ (by positivity) h2k_le 2
          have h49 : ((7 / 10 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          have h2_r : (2 : ℝ) ^ (2 * (k : ℝ)) ≤ (2 : ℝ) ^ (2 * x - 1) := by
            calc
              (2 : ℝ) ^ (2 * (k : ℝ)) = ((2 : ℝ) ^ k) ^ 2 := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
              _ ≤ ((7 / 10 : ℝ) * (2 : ℝ) ^ x) ^ 2 := h2
              _ = (7 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ x) ^ 2 := mul_pow _ _ 2
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) * ((2 : ℝ) ^ x) ^ 2 :=
                mul_le_mul_of_nonneg_right h49 (by positivity)
              _ = (2 : ℝ) ^ (2 * x - 1) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ x) 2, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_add (by norm_num)]
                congr 1; push_cast; ring
          have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2_r
          rw [Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_rpow (by norm_num) (by norm_num)] at hlog
          linarith
        nlinarith
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ x + 1 := by
      calc
        Real.sqrt (d : ℝ) ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt hd_le_sq
        _ = x + 1 := Real.sqrt_sq (by linarith)
    have hsub : Real.sqrt (d : ℝ) - Real.logb 2 (Real.logb 2 (N : ℝ)) - 1 ≤ t := by
      dsimp [x] at hsqrt_le; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hn_pos.le
    have hrhs : (n : ℝ) * t = Real.logb 2 (C : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
    linarith

/-! ## 2. Concluding Remarks, Item 1: Block-Sensitivity Lifting & Index Gadget -/

/-- A gadget `g : X → Y → Bool` has row-complement symmetry if for every row `x` there exists a
row `x'` whose entries are the bitwise negation of row `x`. -/
def HasRowComplement {X Y : Type*} (g : X → Y → Bool) : Prop :=
  ∀ x : X, ∃ x' : X, ∀ y : Y, g x' y = !g x y

/-- A gadget `g : X → Y → Bool` has column-complement symmetry if for every column `y` there
exists a column `y'` whose entries are the bitwise negation of column `y`. -/
def HasColComplement {X Y : Type*} (g : X → Y → Bool) : Prop :=
  ∀ y : Y, ∃ y' : Y, ∀ x : X, g x y' = !g x y

/-- The `m`-bit index gadget `IND_m(x, y) = y_x` on `Fin m × BitString m`. -/
@[expose] def indexGadget (m : ℕ) (x : Fin m) (y : BitString m) : Bool :=
  y x

/-- The index gadget satisfies column-complement symmetry (complementing Bob's string `y` negates
every entry). -/
theorem hasColComplement_indexGadget (m : ℕ) : HasColComplement (indexGadget m) :=
  fun y ↦ ⟨fun i ↦ !y i, fun _ ↦ rfl⟩

/-- Reduction from a sensitive-block family of size `bs(f)` to a `bs(f)`-bit function `h` whose
lifted problem `h ∘ g` reduces with zero communication to `f ∘ g` whenever `g` has row-complement
symmetry and takes both Boolean values. -/
private theorem exists_blockSensitivity_reduction {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} (g : X → Y → Bool)
    (hrow : HasRowComplement g) (hval : ∀ b : Bool, ∃ x y, g x y = b) :
    ∃ h : BooleanFunction (QueryComplexity.blockSensitivity f),
      BitString.sensitivity h = QueryComplexity.blockSensitivity f ∧
      monoCoverNumber (composeGadget h g) ≤ monoCoverNumber (composeGadget f g) ∧
      Protocol.ecomplexityFun (composeGadget h g) ≤
        Protocol.ecomplexityFun (composeGadget f g) := by
  classical
  set k := QueryComplexity.blockSensitivity f
  obtain ⟨x₀, _, hx₀_bs⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (BitString n)) Finset.univ_nonempty (QueryComplexity.blockSensitivityAt f)
  have hsf_ne : (QueryComplexity.sensitiveFamilies f x₀).Nonempty :=
    ⟨∅, QueryComplexity.mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩
  obtain ⟨F, hF_mem, hF_card⟩ := Finset.exists_mem_eq_sup
    (QueryComplexity.sensitiveFamilies f x₀) hsf_ne Finset.card
  have hF_sens : QueryComplexity.IsSensitiveFamily f x₀ F :=
    QueryComplexity.mem_sensitiveFamilies.mp hF_mem
  have hFk : F.card = k := hF_card.symm.trans hx₀_bs.symm
  let eF : Fin k ≃ F := (finCongr hFk.symm).trans F.equivFin.symm
  let B (j : Fin k) : QueryComplexity.Block n := (eF j).1
  have hB_sens : ∀ j : Fin k, QueryComplexity.IsSensitiveBlock f x₀ (B j) :=
    fun j ↦ hF_sens.1 (B j) (eF j).2
  have hB_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    exact hF_sens.2 (eF j₁).2 (eF j₂).2 fun h ↦ hne (eF.injective (Subtype.ext h))
  let mapBits (w : BitString k) : BitString n := fun i ↦
    if h : ∃ j : Fin k, i ∈ B j then xor (w h.choose) (x₀ i) else x₀ i
  let h : BooleanFunction k := fun w ↦ f (mapBits w)
  have hmap_zero : mapBits (fun _ ↦ false) = x₀ := by
    funext i
    dsimp [mapBits]
    split_ifs <;> simp
  have hmap_single : ∀ j : Fin k,
      mapBits (Function.update (fun _ ↦ false) j true) = BitString.flipBlock (B j) x₀ := by
    intro j
    funext i
    dsimp [mapBits]
    by_cases hi : i ∈ B j
    · have hex : ∃ j' : Fin k, i ∈ B j' := ⟨j, hi⟩
      have huniq : hex.choose = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hB_disj hex.choose j hne) hex.choose_spec hi
      rw [dite_eq_left hex, huniq, Function.update_self, BitString.flipBlock_apply_of_mem hi]
      cases x₀ i <;> rfl
    · rw [BitString.flipBlock_apply_of_notMem hi]
      split_ifs with hex
      · have hne : hex.choose ≠ j := fun heq ↦ hi (heq ▸ hex.choose_spec)
        rw [Function.update_of_ne hne]
        simp
      · rfl
  have hsens : BitString.sensitivity h = k := by
    apply le_antisymm (BitString.sensitivity_le_card h)
    have hcard := BitString.card_le_sensitivity_of_forall_isSensitiveCoord
      (f := h) (x := fun _ ↦ false) (S := Finset.univ) fun j _ ↦ by
        change f (mapBits (Function.update (fun _ ↦ false) j (!false))) ≠ f (mapBits fun _ ↦ false)
        simp only [Bool.not_false, hmap_single j, hmap_zero]
        exact hB_sens j
    simpa using hcard
  -- Build zero-communication input maps `mapX` and `mapY`.
  let compX (x : X) : X := (hrow x).choose
  have hcompX : ∀ x y, g (compX x) y = !g x y := fun x y ↦ (hrow x).choose_spec y
  let xConst (b : Bool) : X := (hval b).choose
  let yConst (b : Bool) : Y := (hval b).choose_spec.choose
  have hconst_spec : ∀ b : Bool, g (xConst b) (yConst b) = b :=
    fun b ↦ (hval b).choose_spec.choose_spec
  let mapX (u : Fin k → X) : Fin n → X := fun i ↦
    if hex : ∃ j : Fin k, i ∈ B j then
      if x₀ i then compX (u hex.choose) else u hex.choose
    else xConst (x₀ i)
  let mapY (v : Fin k → Y) : Fin n → Y := fun i ↦
    if hex : ∃ j : Fin k, i ∈ B j then v hex.choose else yConst (x₀ i)
  have hreduce : (fun u v ↦ composeGadget f g (mapX u) (mapY v)) = composeGadget h g := by
    funext u v
    rw [composeGadget_apply, composeGadget_apply]
    dsimp [h, mapBits, mapX, mapY]
    congr 1
    funext i
    split_ifs with hex hx0
    · rw [hcompX, hx0]
      cases g (u hex.choose) (v hex.choose) <;> rfl
    · have hxf : x₀ i = false := Bool.eq_false_iff.mpr hx0
      rw [hxf]
      cases g (u hex.choose) (v hex.choose) <;> rfl
    · exact hconst_spec (x₀ i)
  refine ⟨h, hsens, ?_, ?_⟩
  · have hcov := monoCoverNumber_comap_le (composeGadget f g) mapX mapY
    rwa [hreduce] at hcov
  · have hcc := Protocol.ecomplexityFun_comap_le (composeGadget f g) mapX mapY
    rwa [hreduce] at hcc

/-- **Concluding Remarks, Item 1 (row-complement form)** (`arXiv:2503.24351`, Section 5):
for any gadget `g` with row-complement symmetry and `2 ≤ rk_R(g)` over any field `R`, sensitivity
lifting strengthens to **block-sensitivity lifting**:
`bs(f) · ((1 / 376) · D(g) / log₂ rk_R(g) - log₂ rk_R(g)) ≤ log₂ C(f ∘ g) ≤ D(f ∘ g)`. -/
theorem blockSensitivity_lifting_of_rowComplement (R : Type*) [Field R] {n : ℕ}
    (f : BooleanFunction n) {X Y : Type*} [Finite X] [Fintype Y] (g : X → Y → Bool)
    (hrow : HasRowComplement g) (hr2 : 2 ≤ (communicationMatrix R g).rank) :
    (QueryComplexity.blockSensitivity f : ℝ) *
        ((1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) /
            Real.logb 2 ((communicationMatrix R g).rank : ℝ) -
          Real.logb 2 ((communicationMatrix R g).rank : ℝ)) ≤
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ∧
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  have hval : ∀ b : Bool, ∃ x y, g x y = b := by
    obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y, g x y = true := by
      by_contra h0
      push Not at h0
      have hM0 : communicationMatrix R g = 0 := by
        ext x y
        have : g x y = false := Bool.eq_false_iff.mpr (h0 x y)
        simp [this]
      rw [hM0, Matrix.rank_zero] at hr2
      omega
    intro b
    cases b
    · obtain ⟨x', hx'⟩ := hrow x₀
      exact ⟨x', y₀, by rw [hx' y₀, hxy₀]; rfl⟩
    · exact ⟨x₀, y₀, hxy₀⟩
  obtain ⟨h, hsens, hcov_le, _⟩ := exists_blockSensitivity_reduction f g hrow hval
  have hmain := sensitivity_lifting_field R h g hr2
  rw [hsens] at hmain
  have hC_le : (monoCoverNumber (composeGadget h g)).toNat ≤
      (monoCoverNumber (composeGadget f g)).toNat := by
    have hle := hcov_le
    rw [← ENat.natCast_toNat (monoCoverNumber_ne_top (composeGadget h g)),
      ← ENat.natCast_toNat (monoCoverNumber_ne_top (composeGadget f g))] at hle
    exact Nat.cast_le.mp hle
  have hCh_pos : (0 : ℝ) < ((monoCoverNumber (composeGadget h g)).toNat : ℝ) := by
    have hXne : Nonempty X := ⟨(hval true).choose⟩
    have hYne : Nonempty Y := ⟨(hval true).choose_spec.choose⟩
    have h1 := one_le_monoCoverNumber (composeGadget h g)
    rw [← ENat.natCast_toNat (monoCoverNumber_ne_top _)] at h1
    exact_mod_cast Nat.cast_le.mp h1
  have hlog_mono : Real.logb 2 ((monoCoverNumber (composeGadget h g)).toNat : ℝ) ≤
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hCh_pos (by exact_mod_cast hC_le)
  exact ⟨hmain.1.trans hlog_mono, logb_monoCoverNumber_le_ecomplexityFun (composeGadget f g)⟩

/-- **Concluding Remarks, Item 1 (column-complement form)** (`arXiv:2503.24351`, Section 5):
symmetric block-sensitivity lifting for any gadget `g` with column-complement symmetry (including
`indexGadget m`). -/
theorem blockSensitivity_lifting_of_colComplement (R : Type*) [Field R] {n : ℕ}
    (f : BooleanFunction n) {X Y : Type*} [Finite X] [Fintype Y] (g : X → Y → Bool)
    (hcol : HasColComplement g) (hr2 : 2 ≤ (communicationMatrix R g).rank) :
    (QueryComplexity.blockSensitivity f : ℝ) *
        ((1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) /
            Real.logb 2 ((communicationMatrix R g).rank : ℝ) -
          Real.logb 2 ((communicationMatrix R g).rank : ℝ)) ≤
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ∧
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  let := Fintype.ofFinite X
  let gT : Y → X → Bool := fun y x ↦ g x y
  have hrkT : (communicationMatrix R gT).rank = (communicationMatrix R g).rank := by
    have hT : communicationMatrix R gT = (communicationMatrix R g)ᵀ := by ext y x; rfl
    rw [hT, Matrix.rank_transpose]
  have hDT : Protocol.ecomplexityFun gT = Protocol.ecomplexityFun g := ecomplexityFun_swap g
  have hCT : monoCoverNumber (composeGadget f gT) = monoCoverNumber (composeGadget f g) := by
    apply le_antisymm
    · rw [le_monoCoverNumber_iff]
      intro r C hC
      have hC' : IsMonoCover (composeGadget f gT) (fun i : Fin r ↦ ((C i).2, (C i).1)) := by
        refine ⟨fun i ↦ ?_, fun y x ↦ ?_⟩
        · obtain ⟨z, hz⟩ := hC.1 i
          exact ⟨z, fun y hy x hx ↦ hz x hx y hy⟩
        · obtain ⟨i, hx, hy⟩ := hC.2 x y
          exact ⟨i, hy, hx⟩
      simpa using hC'.monoCoverNumber_le
    · rw [le_monoCoverNumber_iff]
      intro r C hC
      have hC' : IsMonoCover (composeGadget f g) (fun i : Fin r ↦ ((C i).2, (C i).1)) := by
        refine ⟨fun i ↦ ?_, fun x y ↦ ?_⟩
        · obtain ⟨z, hz⟩ := hC.1 i
          exact ⟨z, fun x hx y hy ↦ hz y hy x hx⟩
        · obtain ⟨i, hy, hx⟩ := hC.2 y x
          exact ⟨i, hx, hy⟩
      simpa using hC'.monoCoverNumber_le
  have hres := blockSensitivity_lifting_of_rowComplement R f gT hcol (hrkT ▸ hr2)
  rw [hrkT, hDT, hCT] at hres
  exact ⟨hres.1, logb_monoCoverNumber_le_ecomplexityFun (composeGadget f g)⟩

/-- **Concluding Remarks, Item 1 (cube-root decision-tree lifting)** (`arXiv:2503.24351`,
Section 5): for any gadget `g` with row-complement (or symmetrically column-complement) symmetry
and `D(g) ≥ 5`, combining block-sensitivity lifting with Yang's rank lifting, `DT(f) ≤ bs(f)³`,
and `DT(f) ≤ 2 deg(f)³` improves the query exponent from `1/6` to `1/3`:
`D(f ∘ g) ≥ (1 / 564) · (DT(f) / 2) ^ (1 / 3) · √D(g)`. -/
theorem decisionTree_cube_root_lifting_of_rowComplement {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Finite Y] (g : X → Y → Bool)
    (hrow : HasRowComplement g) (hD : (5 : ℕ∞) ≤ Protocol.ecomplexityFun g) :
    (1 / 564 : ℝ) * (((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 3 : ℝ)) *
        Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  let := Fintype.ofFinite Y
  set bs := QueryComplexity.blockSensitivity f
  set d := QueryComplexity.degree f
  set r := (communicationMatrix ℝ g).rank
  set Dg := ((Protocol.ecomplexityFun g).toNat : ℝ)
  set Dfg := ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ)
  have hmin_dt : ((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 3 : ℝ) ≤ (min bs d : ℝ) := by
    refine le_min ?_ ?_
    · have hbs3 : (DecisionTree.complexity f : ℝ) ≤ (bs : ℝ) ^ 3 := by
        exact_mod_cast DecisionTree.complexity_le_blockSensitivity_pow_three f
      have hdiv : (DecisionTree.complexity f : ℝ) / 2 ≤ (bs : ℝ) ^ 3 := by linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hrhs : ((bs : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (bs : ℝ) := by
        rw [← Real.rpow_natCast (bs : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rwa [hrhs] at hpow
    · have hd3 : (DecisionTree.complexity f : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by
        exact_mod_cast DecisionTree.complexity_le_two_mul_degree_pow_three f
      have hdiv : (DecisionTree.complexity f : ℝ) / 2 ≤ (d : ℝ) ^ 3 := by linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hrhs : ((d : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (d : ℝ) := by
        rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rwa [hrhs] at hpow
  have hmin_bound : (1 / 564 : ℝ) * (min bs d : ℝ) * Real.sqrt Dg ≤ Dfg := by
    by_cases hm0 : min bs d = 0
    · rw [← Nat.cast_min, hm0]
      simp [Dfg]
    have hbs_pos : 1 ≤ bs := by omega
    have hd_pos : 1 ≤ d := by omega
    have hr4 : 4 ≤ r := by
      have h := hD.trans (ecomplexityFun_le_rank_add_one ℝ g)
      have hnat : 5 ≤ r + 1 := by exact_mod_cast h
      omega
    have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
      have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      rw [← h1]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ r))
    have hL_pos : 0 < Real.logb 2 (r : ℝ) := by linarith
    have hbs_b := blockSensitivity_lifting_of_rowComplement ℝ f g hrow (by omega)
    have hbound1 : (bs : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) - Real.logb 2 (r : ℝ)) ≤
        Dfg := hbs_b.1.trans hbs_b.2
    have hbound2 : (d : ℝ) * Real.logb 2 ((r - 1 : ℕ) : ℝ) ≤ Dfg :=
      yang_degree_cc_lifting f hd_pos g (by omega)
    have hr_poly : (r : ℝ) ^ 3 ≤ ((r - 1 : ℕ) : ℝ) ^ 4 := by
      have hnat : r ^ 3 ≤ (r - 1) ^ 4 := by
        obtain ⟨t, ht⟩ : ∃ t, r = t + 4 := ⟨r - 4, by omega⟩
        rw [ht]
        have hsub : t + 4 - 1 = t + 3 := by omega
        rw [hsub]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
      exact_mod_cast hnat
    have hlog_rm1 : (3 / 4 : ℝ) * Real.logb 2 (r : ℝ) ≤ Real.logb 2 ((r - 1 : ℕ) : ℝ) := by
      have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := by
        have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        positivity
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr3_pos hr_poly
      rw [Real.logb_pow, Real.logb_pow] at hlog
      push_cast at hlog
      linarith
    have hbs_r : (0 : ℝ) < (bs : ℝ) := by exact_mod_cast hbs_pos
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdenom_pos : (0 : ℝ) < 2 * (bs : ℝ) + (d : ℝ) := by positivity
    have hbound2' : (3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) ≤ Dfg := by
      have := mul_le_mul_of_nonneg_left hlog_rm1 hd_r.le
      linarith
    have hcor : (((bs : ℝ) * (d : ℝ)) / (2 * (bs : ℝ) + (d : ℝ))) *
        ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ))) ≤ Dfg := by
      have hcomb : (bs : ℝ) * (d : ℝ) *
          ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ))) ≤
          (2 * (bs : ℝ) + (d : ℝ)) * Dfg := by
        have h1 := mul_le_mul_of_nonneg_left hbound1 hd_r.le
        have h2 := mul_le_mul_of_nonneg_left hbound2' (by positivity : (0 : ℝ) ≤ 2 * (bs : ℝ))
        have hsd_L : (0 : ℝ) ≤ (bs : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by positivity
        have h1_rew : (d : ℝ) * ((bs : ℝ) * ((1 / 376 : ℝ) * Dg / Real.logb 2 (r : ℝ) -
            Real.logb 2 (r : ℝ))) =
            (bs : ℝ) * (d : ℝ) * ((1 / 376 : ℝ) * (Dg / Real.logb 2 (r : ℝ))) -
              (bs : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ) := by ring
        have h2_rew : 2 * (bs : ℝ) * ((3 / 4 : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) =
            (3 / 2 : ℝ) * ((bs : ℝ) * (d : ℝ) * Real.logb 2 (r : ℝ)) := by ring
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      linarith
    have hamgm : 2 * Real.sqrt Dg ≤ Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ) := by
      have hsq : 0 ≤ (Real.sqrt Dg - Real.logb 2 (r : ℝ)) ^ 2 := sq_nonneg _
      have hsq_exp : 2 * Real.sqrt Dg * Real.logb 2 (r : ℝ) ≤ Dg + Real.logb 2 (r : ℝ) ^ 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg _ : (0 : ℝ) ≤ Dg)]
      have hrew : Real.logb 2 (r : ℝ) * (Dg / Real.logb 2 (r : ℝ) + Real.logb 2 (r : ℝ)) =
          Dg + Real.logb 2 (r : ℝ) ^ 2 := by
        field_simp [hL_pos.ne']
      nlinarith
    have hharm : (1 / 3 : ℝ) * (min bs d : ℝ) ≤
        ((bs : ℝ) * (d : ℝ)) / (2 * (bs : ℝ) + (d : ℝ)) := by
      rw [le_div_iff₀ hdenom_pos]
      have hms : min (bs : ℝ) (d : ℝ) ≤ (bs : ℝ) := min_le_left _ _
      have hmd : min (bs : ℝ) (d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      nlinarith
    have hmul := mul_le_mul hharm
      (mul_le_mul_of_nonneg_left hamgm (by norm_num : (0 : ℝ) ≤ 1 / 376))
      (by positivity) (by positivity)
    linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin_dt (by norm_num : (0 : ℝ) ≤ 1 / 564))
    (Real.sqrt_nonneg _)).trans hmin_bound

/-- Cube-root decision-tree lifting for gadgets with column-complement symmetry (including
`indexGadget m`). -/
theorem decisionTree_cube_root_lifting_of_colComplement {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Finite Y] (g : X → Y → Bool)
    (hcol : HasColComplement g) (hD : (5 : ℕ∞) ≤ Protocol.ecomplexityFun g) :
    (1 / 564 : ℝ) * (((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 3 : ℝ)) *
        Real.sqrt ((Protocol.ecomplexityFun g).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) := by
  let gT : Y → X → Bool := fun y x ↦ g x y
  have hDT : Protocol.ecomplexityFun gT = Protocol.ecomplexityFun g := ecomplexityFun_swap g
  have hDfg : Protocol.ecomplexityFun (composeGadget f gT) =
      Protocol.ecomplexityFun (composeGadget f g) := ecomplexityFun_swap (composeGadget f g)
  have hres := decisionTree_cube_root_lifting_of_rowComplement f gT hcol (hDT.symm ▸ hD)
  rwa [hDT, hDfg] at hres

/-! ## 3. Concluding Remarks, Item 2: Anup Rao's `𝔽₂`-Rank Lifting & Inner Product -/

/-- **Concluding Remarks, Item 2 (Anup Rao's `𝔽₂`-rank lifting)** (`arXiv:2503.24351`, Section 5):
Theorem 1 holds with `rk_ℝ(g)` replaced by `rk_{𝔽₂}(g)`. -/
theorem rao_f2_sensitivity_lifting {n : ℕ} (f : BooleanFunction n)
    {X Y : Type*} [Finite X] [Fintype Y] (g : X → Y → Bool)
    (hr2 : 2 ≤ (communicationMatrix (ZMod 2) g).rank) :
    (BitString.sensitivity f : ℝ) *
        ((1 / 376 : ℝ) * ((Protocol.ecomplexityFun g).toNat : ℝ) /
            Real.logb 2 ((communicationMatrix (ZMod 2) g).rank : ℝ) -
          Real.logb 2 ((communicationMatrix (ZMod 2) g).rank : ℝ)) ≤
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ∧
      Real.logb 2 ((monoCoverNumber (composeGadget f g)).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun (composeGadget f g)).toNat : ℝ) :=
  sensitivity_lifting_field (ZMod 2) f g hr2

/-- Ring homomorphism sending `Bool` (`BooleanRing`) to `ZMod 2`. -/
private def boolToZMod2Hom : Bool →+* ZMod 2 where
  toFun b := if b then 1 else 0
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_zero' := rfl
  map_add' a b := by cases a <;> cases b <;> decide

/-- Exact `𝔽₂`-rank of the `m`-bit inner product gadget: `rk_{𝔽₂}(IP_m) = m`. -/
theorem rank_zmod2_dotProduct_eq (m : ℕ) :
    (communicationMatrix (ZMod 2) (fun x y : BitString m ↦ x ⬝ᵥ y)).rank = m := by
  set M := communicationMatrix (ZMod 2) (fun x y : BitString m ↦ x ⬝ᵥ y)
  let U : Matrix (BitString m) (Fin m) (ZMod 2) := fun x i ↦ boolToZMod2Hom (x i)
  have hM_eq : M = U * Uᵀ := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [M, communicationMatrix_apply, U]
    change boolToZMod2Hom (∑ i : Fin m, x i * y i) =
      ∑ i : Fin m, boolToZMod2Hom (x i) * boolToZMod2Hom (y i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_mul boolToZMod2Hom (x i) (y i)
  apply le_antisymm
  · rw [hM_eq]
    exact (Matrix.rank_mul_le_left U Uᵀ).trans ((Matrix.rank_le_card_width U).trans_eq
      (Fintype.card_fin m))
  · let e : Fin m → BitString m := fun i j ↦ decide (j = i)
    have hpull := rank_pullback_le (ZMod 2) M e e
    have hid : (Matrix.of fun i j : Fin m ↦ M (e i) (e j)) =
        (1 : Matrix (Fin m) (Fin m) (ZMod 2)) := by
      ext i j
      rw [Matrix.of_apply, hM_eq, Matrix.mul_apply, Matrix.one_apply]
      have hterm : ∀ k : Fin m, U (e i) k * Uᵀ k (e j) =
          if k = i ∧ k = j then (1 : ZMod 2) else 0 := by
        intro k
        rw [Matrix.transpose_apply]
        dsimp only [U, e, boolToZMod2Hom]
        simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
      simp_rw [hterm]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
    rw [hid] at hpull
    have hrk1 : (1 : Matrix (Fin m) (Fin m) (ZMod 2)).rank = m := by
      rw [Matrix.rank_of_isUnit _ isUnit_one, Fintype.card_fin]
    rwa [hrk1] at hpull

/-- **Concluding Remarks, Item 2 (inner-product sensitivity lifting)** (`arXiv:2503.24351`,
Section 5): combining `rao_f2_sensitivity_lifting`, `rank_zmod2_dotProduct_eq` (`rk_{𝔽₂}(IP_m) =
m`), and `Cslib.Communication.ecomplexity_dotProduct` (`D(IP_m) = m + 1`) yields for all `m ≥ 2`:
`s(f) · ((1 / 376) · (m + 1) / log₂ m - log₂ m) ≤ log₂ C(f ∘ IP_m) ≤ D(f ∘ IP_m)`. -/
theorem innerProd_sensitivity_lifting {n m : ℕ} (hm : 2 ≤ m) (f : BooleanFunction n) :
    (BitString.sensitivity f : ℝ) *
        ((1 / 376 : ℝ) * ((m + 1 : ℕ) : ℝ) / Real.logb 2 (m : ℝ) - Real.logb 2 (m : ℝ)) ≤
      Real.logb 2
        ((monoCoverNumber (composeGadget f (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) ∧
      Real.logb 2
        ((monoCoverNumber (composeGadget f (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun
          (composeGadget f (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) := by
  have hrk := rank_zmod2_dotProduct_eq m
  have hD : Protocol.ecomplexityFun (fun x y : BitString m ↦ x ⬝ᵥ y) = (m + 1 : ℕ) := by
    have h := ecomplexity_dotProduct (by omega : 0 < m)
    change Protocol.ecomplexityFun (fun x y : BitString m ↦ x ⬝ᵥ y) = (m : ℕ∞) + 1 at h
    exact h.trans (Nat.cast_add m 1).symm
  have h := rao_f2_sensitivity_lifting f (fun x y : BitString m ↦ x ⬝ᵥ y) (hrk.symm ▸ hm)
  rw [hrk, hD, ENat.toNat_natCast] at h
  exact h

/-! ## 4. Concrete Non-Vacuous Instantiations on Intended Domain Objects -/

/-- Non-vacuous witness of `main_theorem`, `cor_sensitivity_degree_lifting`,
`rank_independent_lifting`, and `or_lifting` on the 5-bit equality gadget (`D(EQ_5) = 6 ≥ 5`):
`D(OR_n ∘ EQ_5) ≥ (1 / 564) · n · √6`. -/
theorem witness_or_equality_lifting (n : ℕ) :
    (1 / 564 : ℝ) * (n : ℝ) * Real.sqrt (6 : ℝ) ≤
      ((Protocol.ecomplexityFun
        (composeGadget (threshold n 1)
          (equality : BitString 5 → BitString 5 → Bool))).toNat : ℝ) := by
  have hD : Protocol.ecomplexityFun (equality : BitString 5 → BitString 5 → Bool) = (6 : ℕ) := by
    have h := ecomplexity_equality (n := 5) (by omega)
    change Protocol.ecomplexityFun (equality : BitString 5 → BitString 5 → Bool) =
      (5 : ℕ∞) + 1 at h
    exact h.trans (by norm_num)
  have h := or_lifting n (equality : BitString 5 → BitString 5 → Bool) (by rw [hD]; norm_num)
  rw [hD, ENat.toNat_natCast] at h
  exact h

/-- Non-vacuous witness of `innerProd_sensitivity_lifting` on `parity n ∘ IP_m` (`m ≥ 2`):
`n · ((1 / 376) · (m + 1) / log₂ m - log₂ m) ≤ log₂ C(⊕_n ∘ IP_m) ≤ D(⊕_n ∘ IP_m)`. -/
theorem witness_parity_innerProd_lifting {n m : ℕ} (hm : 2 ≤ m) :
    (n : ℝ) * ((1 / 376 : ℝ) * ((m + 1 : ℕ) : ℝ) / Real.logb 2 (m : ℝ) - Real.logb 2 (m : ℝ)) ≤
      Real.logb 2
        ((monoCoverNumber
          (composeGadget (parity n) (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) ∧
      Real.logb 2
        ((monoCoverNumber
          (composeGadget (parity n) (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) ≤
        ((Protocol.ecomplexityFun
          (composeGadget (parity n) (fun x y : BitString m ↦ x ⬝ᵥ y))).toNat : ℝ) := by
  simpa [BitString.sensitivity_parity] using innerProd_sensitivity_lifting hm (parity n)

/-- Non-vacuous witness of `decisionTree_cube_root_lifting_of_colComplement` on `indexGadget 16`
(since `indexGadget 16` embeds `equality` on `Fin 16`, so `D(IND_16) ≥ 5`). -/
theorem witness_indexGadget_cube_root_lifting {n : ℕ} (f : BooleanFunction n) :
    (1 / 564 : ℝ) * (((DecisionTree.complexity f : ℝ) / 2) ^ (1 / 3 : ℝ)) *
        Real.sqrt ((Protocol.ecomplexityFun (indexGadget 16)).toNat : ℝ) ≤
      ((Protocol.ecomplexityFun (composeGadget f (indexGadget 16))).toNat : ℝ) := by
  have hD5 : (5 : ℕ∞) ≤ Protocol.ecomplexityFun (indexGadget 16) := by
    have heq : (fun x y : Fin 16 ↦ indexGadget 16 x (fun i ↦ decide (i = y))) = equality := by
      funext x y; rfl
    have hle := Protocol.ecomplexityFun_comap_le (indexGadget 16) (fun x : Fin 16 ↦ x)
      (fun y : Fin 16 ↦ fun i : Fin 16 ↦ decide (i = y))
    rw [heq, ecomplexityFun_equality (by simp : 1 < Fintype.card (Fin 16))] at hle
    have h5 : (5 : ℕ∞) ≤ (Nat.clog 2 (Fintype.card (Fin 16)) + 1 : ℕ) := by
      simp only [Fintype.card_fin]
      have : Nat.clog 2 16 = 4 := by
        simpa using Nat.clog_pow 2 4 (by omega)
      rw [this]
      norm_num
    exact h5.trans hle
  exact decisionTree_cube_root_lifting_of_colComplement f (indexGadget 16)
    (hasColComplement_indexGadget 16) hD5

end Papers.arxiv_2503_24351
