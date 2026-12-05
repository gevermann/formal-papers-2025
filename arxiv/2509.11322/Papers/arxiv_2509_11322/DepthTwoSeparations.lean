module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.BilinearLowerBounds
public import Papers.arxiv_2509_11322.DepthTwoSuperconcentrator
public import Papers.arxiv_2509_11322.FormulaBuilder

import Papers.arxiv_2509_11322.BilinearSeparations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-2 Superconcentrator Formula Separations

Proves `Claim smallformula`, `Corollary cor:separation2`, and `Corollary lemma:f-and-ro`
(`ro-planar-circuits.tex:77-121`, `intro.tex:86-90`): small bilinear formulas from depth-2
superconcentrators and explicit degree-`≤ 4` formula/circuit separations against read-once planar
circuits.

## Main results

* `exists_small_bilinear_formula_totallyRegular` (`Claim smallformula`,
  `ro-planar-circuits.tex:101-107`).
* `explicit_deg4_formula_and_circuit_vs_ro_planar_separation` (`Corollary cor:separation2` and
  `Corollary lemma:f-and-ro`, `ro-planar-circuits.tex:77-95, 110-121`).
-/

public section

namespace Papers.arxiv_2509_11322

open MvPolynomial Matrix Finset

/-! ### 5. Depth-2 Superconcentrator Formulas (`Claim smallformula`, `cor:separation2`,
  `lemma:f-and-ro`) -/

section DepthTwoFormulas

variable {F : Type*} [Field F]

/-- Converting a `Finset.toList.map` sum back to a `Finset` sum. -/
private lemma sum_map_toList {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Directed edges strictly increase `Superconcentrator.vertexDepth` by at least `1`. -/
private lemma vertexDepth_add_one_le {n : ℕ} (G : Superconcentrator n) {u v : Fin G.numVerts}
    (h : v ∈ G.outEdges u) : G.vertexDepth u + 1 ≤ G.vertexDepth v := by
  rw [G.vertexDepth_eq v]
  exact Finset.le_sup
    (f := fun x : {x // x ∈ Finset.univ.filter fun x => v ∈ G.outEdges x} =>
      G.vertexDepth x.1 + 1)
    (Finset.mem_attach _ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

/-- Depth-2 factorization of `G.transferMatrix w` into direct input→output edges plus rank-1
middle-vertex products. -/
private lemma transferMatrix_depth_two_decomp {R : Type*} [CommRing R] {n : ℕ}
    (G : Superconcentrator n) (hdepth : G.depth ≤ 2)
    (w : Fin G.numVerts → Fin G.numVerts → R) (i j : Fin n) :
    let Mid : Finset (Fin G.numVerts) := Finset.univ.filter fun u =>
      (∀ k : Fin n, G.inputs k ≠ u) ∧ (∀ k : Fin n, G.outputs k ≠ u)
    G.transferMatrix w i j =
      (if G.outputs i ∈ G.outEdges (G.inputs j) then w (G.inputs j) (G.outputs i) else 0) +
      ∑ m ∈ Mid,
        (if G.outputs i ∈ G.outEdges m then w m (G.outputs i) else 0) *
        (if m ∈ G.outEdges (G.inputs j) then w (G.inputs j) m else 0) := by
  classical
  intro Mid
  rw [G.transferMatrix_apply, G.evalLinear_output]
  have hdisj_in : ∀ u ∈ G.inEdges (G.outputs i),
      (∃ k : Fin n, G.inputs k = u) ∨ u ∈ Mid := by
    intro u hu
    by_cases hi : ∃ k : Fin n, G.inputs k = u
    · exact Or.inl hi
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hi ⟨k, hk⟩, fun k hk => ?_⟩
      have hout := G.outputs_outdeg_zero k
      have hadj : G.outputs i ∈ G.outEdges u := G.mem_inEdges_iff.mp hu
      rw [← hk, hout] at hadj; exact Finset.notMem_empty _ hadj
  -- For any `m ∈ Mid` with `G.outputs i ∈ G.outEdges m`, `G.vertexDepth m ≤ 1`, so any `a ∈ inEdges
  -- m`
  -- has `inEdges a = ∅`, hence `evalLinear w a j` is `1` iff `a = G.inputs j`!
  have hmid_eval : ∀ m ∈ Mid, G.outputs i ∈ G.outEdges m →
      G.evalLinear w m j = if m ∈ G.outEdges (G.inputs j) then w (G.inputs j) m else 0 := by
    intro m hm hmo
    have hni : ∀ k, G.inputs k ≠ m := (Finset.mem_filter.mp hm).2.1
    rw [G.evalLinear_not_input w hni j]
    have hvd_m : G.vertexDepth m ≤ 1 := by
      have hvd_o : G.vertexDepth (G.outputs i) ≤ 2 := (G.depth_le_iff 2).mp hdepth (G.outputs i)
      have hge : G.vertexDepth m + 1 ≤ G.vertexDepth (G.outputs i) :=
        vertexDepth_add_one_le G hmo
      omega
    have ha_eval : ∀ a ∈ G.inEdges m, G.evalLinear w a j = if a = G.inputs j then 1 else 0 := by
      intro a ha
      by_cases hai : ∃ k, G.inputs k = a
      · obtain ⟨k, rfl⟩ := hai
        rw [G.evalLinear_input]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : G.inputs k ≠ G.inputs j := fun h => hjk (G.inputs.injective h.symm)
          simp [hjk, hne]
      · have hna : ∀ k, G.inputs k ≠ a := fun k hk => hai ⟨k, hk⟩
        have hemp : G.inEdges a = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          have hge1 : G.vertexDepth b + 1 ≤ G.vertexDepth a :=
            vertexDepth_add_one_le G (G.mem_inEdges_iff.mp hb)
          have hge2 : G.vertexDepth a + 1 ≤ G.vertexDepth m :=
            vertexDepth_add_one_le G (G.mem_inEdges_iff.mp ha)
          omega
        rw [G.evalLinear_not_input w hna j, hemp, Finset.sum_empty,
          ite_eq_right (fun h => hna j h.symm)]
    have hsum_eq : ∑ a ∈ G.inEdges m, w a m * G.evalLinear w a j =
        ∑ a ∈ G.inEdges m, if a = G.inputs j then w a m else 0 :=
      Finset.sum_congr rfl fun a ha => by rw [ha_eval a ha]; split_ifs <;> simp
    simp only [hsum_eq, Finset.sum_ite_eq', G.mem_inEdges_iff]
  -- Split `G.inEdges (G.outputs i)` into inputs and `Mid`.
  let S_in := (G.inEdges (G.outputs i)).filter fun u => ∃ k : Fin n, G.inputs k = u
  let S_mid := (G.inEdges (G.outputs i)).filter fun u => ¬ ∃ k : Fin n, G.inputs k = u
  have hunion : G.inEdges (G.outputs i) = S_in ∪ S_mid := by
    ext u; simp only [S_in, S_mid, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_in S_mid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · have hterm : ∀ u ∈ S_in, w u (G.outputs i) * G.evalLinear w u j =
        if u = G.inputs j then w u (G.outputs i) else 0 := fun u hu => by
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hu).2
      rw [G.evalLinear_input]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : G.inputs k ≠ G.inputs j := fun h => hjk (G.inputs.injective h.symm)
        simp [hjk, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : G.inputs j ∈ S_in ↔ G.outputs i ∈ G.outEdges (G.inputs j) := by
      simp [S_in, G.mem_inEdges_iff]
    by_cases h : G.outputs i ∈ G.outEdges (G.inputs j)
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hm => h (hmem.mp hm)), ite_eq_right h]
  · have hsub : S_mid ⊆ Mid := fun u hu => by
      rcases hdisj_in u (Finset.mem_filter.mp hu).1 with h | h
      · exact absurd h (Finset.mem_filter.mp hu).2
      · exact h
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmo : G.outputs i ∈ G.outEdges m := G.mem_inEdges_iff.mp (Finset.mem_filter.mp hm).1
      rw [ite_eq_left hmo, hmid_eval m (hsub hm) hmo]
    · intro m hm hnot
      have hno : G.outputs i ∉ G.outEdges m := fun hmo =>
        hnot (Finset.mem_filter.mpr ⟨G.mem_inEdges_iff.mpr hmo, fun ⟨k,
          hk⟩ => (Finset.mem_filter.mp hm).2.1 k hk⟩)
      rw [ite_eq_right hno, zero_mul]

/-- **`Claim smallformula` (`ro-planar-circuits.tex:101-107`, Nisan–Wigderson)**: over any infinite
field `F`, there exists a family of totally regular matrices `{A_n}` with
`L(yᵀ A_n x) ≤ L^b(yᵀ A_n x) = O(n (log n + 2)²)`. -/
theorem exists_small_bilinear_formula_totallyRegular [Infinite F] :
    ∃ C : ℕ, ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) F,
      IsTotallyRegular A ∧
      formulaSize (bilinearForm A) ≤ bilinearFormulaSize (bilinearForm A) ∧
      bilinearFormulaSize (bilinearForm A) ≤ C * n * (Nat.log 2 n + 2) ^ 2 + 2 := by
  classical
  refine ⟨640, fun n => ?_⟩
  obtain ⟨G, hdepth, hE⟩ := exists_depth_two_superconcentrator n
  obtain ⟨w, hTR⟩ := exists_totallyRegular_weight_of_superconcentrator (F := F) G
  let A := G.transferMatrix w
  let Mid : Finset (Fin G.numVerts) := Finset.univ.filter fun u =>
    (∀ k : Fin n, G.inputs k ≠ u) ∧ (∀ k : Fin n, G.outputs k ≠ u)
  let MidAct : Finset (Fin G.numVerts) := Mid.filter fun m =>
    (Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).Nonempty ∧
    (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).Nonempty
  let dirEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => G.outputs p.1 ∈ G.outEdges (G.inputs p.2)
  let xExpr (m : Fin G.numVerts) : ArithExpr F (Fin n ⊕ Fin n) :=
    ArithExpr.sumList ((Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).toList.map
      fun j => (w (G.inputs j) m, .var (.inl j)))
  let yExpr (m : Fin G.numVerts) : ArithExpr F (Fin n ⊕ Fin n) :=
    ArithExpr.sumList ((Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).toList.map
      fun i => (w m (G.outputs i), .var (.inr i)))
  let midTerms : List (F × ArithExpr F (Fin n ⊕ Fin n)) :=
    MidAct.toList.map fun m => (1, .mul 1 1 (xExpr m) (yExpr m))
  let dirTerms : List (F × ArithExpr F (Fin n ⊕ Fin n)) :=
    dirEdges.toList.map fun p => (w (G.inputs p.2) (G.outputs p.1),
      .mul 1 1 (.var (.inl p.2)) (.var (.inr p.1)))
  let expr : ArithExpr F (Fin n ⊕ Fin n) := ArithExpr.sumList (dirTerms ++ midTerms)
  have hx_eval : ∀ m, (xExpr m).eval =
      ∑ j : Fin n, C (if m ∈ G.outEdges (G.inputs j) then w (G.inputs j) m else 0) * X (.inl j) :=
        fun m => by
    rw [ArithExpr.eval_sumList, List.map_map, sum_map_toList, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp [Function.comp_def]; split_ifs <;> simp
  have hy_eval : ∀ m, (yExpr m).eval =
      ∑ i : Fin n, C (if G.outputs i ∈ G.outEdges m then w m (G.outputs i) else 0) * X (.inr i) :=
        fun m => by
    rw [ArithExpr.eval_sumList, List.map_map, sum_map_toList, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp [Function.comp_def]; split_ifs <;> simp
  have hexpr_eval : expr.eval = bilinearForm A := by
    rw [ArithExpr.eval_sumList, List.map_append, List.sum_append]
    have hdir_sum : (dirTerms.map fun p => C p.1 * p.2.eval).sum =
        ∑ i : Fin n, ∑ j : Fin n,
          C (if G.outputs i ∈ G.outEdges (G.inputs j) then w (G.inputs j) (G.outputs i) else 0) *
            (X (.inr i) * X (.inl j)) := by
      dsimp only [dirTerms]
      rw [List.map_map, sum_map_toList, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [Function.comp_def]
      split_ifs <;> simp [mul_comm]
    have hmid_sum : (midTerms.map fun p => C p.1 * p.2.eval).sum =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ m ∈ Mid, C ((if G.outputs i ∈ G.outEdges m then w m (G.outputs i) else 0) *
            (if m ∈ G.outEdges (G.inputs j) then w (G.inputs j) m else 0))) *
            (X (.inr i) * X (.inl j)) := by
      dsimp only [midTerms]; rw [List.map_map, sum_map_toList]
      have hterm : ∀ m ∈ MidAct,
          ((fun p : F × ArithExpr F (Fin n ⊕ Fin n) => C p.1 * p.2.eval) ∘
            fun m => (1, ArithExpr.mul 1 1 (xExpr m) (yExpr m))) m =
          ∑ i : Fin n, ∑ j : Fin n,
            C ((if G.outputs i ∈ G.outEdges m then w m (G.outputs i) else 0) *
              (if m ∈ G.outEdges (G.inputs j) then w (G.inputs j) m else 0)) *
              (X (.inr i) * X (.inl j)) := fun m _ => by
        dsimp only [Function.comp_def]
        rw [ArithExpr.eval_mul, hx_eval m, hy_eval m, map_one, one_mul, one_mul, one_mul,
          Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      have hfail : ¬ ((Finset.univ.filter fun j' : Fin n => m ∈ G.outEdges (G.inputs j')).Nonempty ∧
          (Finset.univ.filter fun i' : Fin n => G.outputs i' ∈ G.outEdges m).Nonempty) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
      by_cases h1' : m ∈ G.outEdges (G.inputs j)
      · by_cases h2' : G.outputs i ∈ G.outEdges m
        · exact absurd ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩,
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩⟩ hfail
        · simp [h2']
      · simp [h1']
    rw [hdir_sum, hmid_sum]
    dsimp only [A]
    rw [bilinearForm_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transferMatrix_depth_two_decomp G hdepth w i j, map_add, map_sum, add_mul]
    ring
  have hexpr_bil : expr.IsBilinear := by
    apply ArithExpr.isBilinear_sumList
    intro p hp
    rcases List.mem_append.mp hp with hd | hm
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
      refine ⟨trivial, trivial, ?_, ?_⟩
      · exact (isXLinearForm_iff _).mpr ⟨fun j => if j = q.2 then 1 else 0, by simp⟩
      · exact (isYLinearForm_iff _).mpr ⟨fun i => if i = q.1 then 1 else 0, by simp⟩
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
      refine ⟨ArithExpr.isBilinear_sumList _ (fun q hq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; trivial),
        ArithExpr.isBilinear_sumList _ (fun q hq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; trivial),
        ?_, ?_⟩
      · rw [hx_eval m]; exact (isXLinearForm_iff _).mpr ⟨_, rfl⟩
      · rw [hy_eval m]; exact (isYLinearForm_iff _).mpr ⟨_, rfl⟩
  have hexpr_sz : expr.size ≤ 8 * G.edgeCount + 2 := by
    rw [ArithExpr.size_sumList, List.map_append, List.sum_append]
    have hdir_sz : (dirTerms.map fun p => p.2.size + 1).sum = 4 * dirEdges.card := by
      dsimp only [dirTerms]
      rw [List.map_map, sum_map_toList]
      simp [mul_comm]
    have hmid_sz : (midTerms.map fun p => p.2.size + 1).sum ≤
        4 * ∑ m ∈ MidAct,
          ((Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).card +
           (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).card) := by
      dsimp only [midTerms]; rw [List.map_map, sum_map_toList, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      dsimp only [Function.comp_def]
      have hxs : (xExpr m).size =
        2 * (Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).card + 1 := by
        dsimp only [xExpr]; rw [ArithExpr.size_sumList, List.map_map, sum_map_toList]
        simp; ring
      have hys : (yExpr m).size =
        2 * (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).card + 1 := by
        dsimp only [yExpr]; rw [ArithExpr.size_sumList, List.map_map, sum_map_toList]
        simp; ring
      have hne := (Finset.mem_filter.mp hm).2
      have hc1 : 1 ≤ (Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).card :=
        Finset.card_pos.mpr hne.1
      have hc2 : 1 ≤ (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).card :=
        Finset.card_pos.mpr hne.2
      rw [ArithExpr.size_mul]; omega
    -- Count disjoint edges in `G`:
    -- 1. `E_dir` = edges `inputs j → outputs i` (`card = dirEdges.card`)
    -- 2. `E_in` = edges `inputs j → m` (`m ∈ MidAct`)
    -- 3. `E_out` = edges `m → outputs i` (`m ∈ MidAct`)
    -- These three edge sets are pairwise disjoint subsets of `E(G)`!
    let E_all : Finset (Fin G.numVerts × Fin G.numVerts) :=
      Finset.univ.filter fun p => p.2 ∈ G.outEdges p.1
    have hE_card : E_all.card = G.edgeCount := by
      rw [G.edgeCount_eq]
      have : E_all = Finset.univ.biUnion fun u => (G.outEdges u).image fun v => (u, v) := by
        ext ⟨u, v⟩; simp [E_all]
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hab ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    let E1 := dirEdges.image fun p : Fin n × Fin n => (G.inputs p.2, G.outputs p.1)
    let E2 := MidAct.biUnion fun m =>
      (Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).image fun j => (G.inputs j,
        m)
    let E3 := MidAct.biUnion fun m =>
      (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).image fun i => (m,
        G.outputs i)
    have hE1_card : E1.card = dirEdges.card :=
      Finset.card_image_of_injective _ fun a b h =>
        Prod.ext (G.outputs.injective (Prod.mk.inj h).2) (G.inputs.injective (Prod.mk.inj h).1)
    have hE2_card : E2.card = ∑ m ∈ MidAct,
        (Finset.univ.filter fun j : Fin n => m ∈ G.outEdges (G.inputs j)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ =>
          Finset.card_image_of_injective _ (fun a b h => G.inputs.injective (Prod.mk.inj h).1)
      · intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    have hE3_card : E3.card = ∑ m ∈ MidAct,
        (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges m).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun m _ =>
          Finset.card_image_of_injective _ (fun a b h => G.outputs.injective (Prod.mk.inj h).2)
      · intro m₁ _ m₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    have hE_sub : E1 ∪ E2 ∪ E3 ⊆ E_all := by
      intro p hp
      rcases Finset.mem_union.mp hp with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.mp h3
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hd12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hm'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.2 q.1 (Prod.mk.inj heq).2.symm
    have hd13 : Disjoint E1 E3 := by
      rw [Finset.disjoint_left]; intro p h1 h3
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hm'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 q.2 (Prod.mk.inj heq).1.symm
    have hd23 : Disjoint E2 E3 := by
      rw [Finset.disjoint_left]; intro p h2 h3
      obtain ⟨_, _, hm2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm2
      obtain ⟨m3, hm3, hm3'⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hm3'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm3).1).2.1 j (Prod.mk.inj heq).1.symm
    have hsum_le_E : dirEdges.card + (E2.card + E3.card) ≤ G.edgeCount := by
      have hcard_u : (E1 ∪ E2 ∪ E3).card = E1.card + E2.card + E3.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
      have hle := Finset.card_le_card hE_sub
      rw [hcard_u, hE_card, hE1_card] at hle; omega
    rw [Finset.sum_add_distrib, ← hE2_card, ← hE3_card] at hmid_sz
    omega
  have hLb : bilinearFormulaSize (bilinearForm A) ≤ 640 * n * (Nat.log 2 n + 2) ^ 2 + 2 := by
    calc bilinearFormulaSize (bilinearForm A) = bilinearFormulaSize expr.eval := by rw [hexpr_eval]
      _ ≤ expr.size := expr.bilinearFormulaSize_le hexpr_bil
      _ ≤ 8 * G.edgeCount + 2 := hexpr_sz
      _ ≤ 640 * n * (Nat.log 2 n + 2) ^ 2 + 2 := by nlinarith
  have hL_le_Lb : formulaSize (bilinearForm A) ≤ bilinearFormulaSize (bilinearForm A) := by
    let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsBilinearFormula ∧ Φ.Computes (bilinearForm A)}
    have hne : S.Nonempty := by
      obtain ⟨Φ, hsz, hfi, hout, _, hev, hmul⟩ := expr.exists_formula
      have hF := isFormula_of_outdeg_le_one Φ hout
      have hBC : Φ.IsBilinearCircuit := (Φ.isBilinearCircuit_iff).mpr fun v hv => by
        obtain ⟨a, b, hab, hin, w₁, w₂, e₁, e₂, ha, hb, hP⟩ := hmul v hv
        have hm := hP ArithExpr.IsBilinear (fun _ _ _ _ h => h) (fun _ _ _ _ h => ⟨h.1,
          h.2.1⟩) hexpr_bil
        exact ⟨a, b, hab, hin, ha ▸ hm.2.2.1, hb ▸ hm.2.2.2⟩
      exact ⟨Φ.size, Φ, rfl, hfi, (Φ.isBilinearFormula_iff).mpr ⟨hF, hBC⟩,
        (Φ.computes_iff _).mpr
          ⟨⟨Φ.size - 1, by have := expr.size_pos; omega⟩, hev.trans hexpr_eval⟩⟩
    obtain ⟨Φ, hsz, hfi, hBF, hcomp⟩ := Nat.sInf_mem hne
    have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin n ⊕ Fin n),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsFormula ∧ Ψ.Computes (bilinearForm A)} :=
      ⟨Φ, rfl, hfi, ((Φ.isBilinearFormula_iff).mp hBF).1, hcomp⟩
    exact (Nat.sInf_le hmem).trans (le_of_eq hsz)
  exact ⟨A, hTR, hL_le_Lb, hLb⟩

/-- Specializing variables in `β` to constants `val : β → F` preserves circuit size, fan-in-2,
planarity, and read-once-ness. -/
private lemma specialize_circuit {α β : Type*} (Φ : ArithCircuit F (α ⊕ β)) (val : β → F) :
    ∃ Ψ : ArithCircuit F α,
      Ψ.size = Φ.size ∧
      (Φ.IsFanInTwo → Ψ.IsFanInTwo) ∧
      (Φ.IsPlanar → Ψ.IsPlanar) ∧
      (Φ.IsReadOnce → Ψ.IsReadOnce) ∧
      (∀ (v : Fin Φ.size) (hv : v.val < Ψ.size),
        Ψ.gatePoly ⟨v.val, hv⟩ = MvPolynomial.eval₂ C (Sum.elim X (C ∘ val)) (Φ.gatePoly v)) := by
  let Ψ : ArithCircuit F α :=
    { size := Φ.size
      gate := fun v => match Φ.gate v with
        | .var (.inl a) => .var a
        | .var (.inr b) => .const (val b)
        | .const c => .const c
        | .add => .add
        | .mul => .mul
      inEdges := Φ.inEdges
      wireWeight := Φ.wireWeight
      acyclic := Φ.acyclic
      input_inEdges_empty := fun v hv => by
        apply Φ.input_inEdges_empty v
        cases hgv : Φ.gate v with
        | var z => exact Or.inl ⟨z, rfl⟩
        | const c => exact Or.inr ⟨c, rfl⟩
        | add => simp [hgv] at hv
        | mul => simp [hgv] at hv }
  have hG : Ψ.underlyingGraph = Φ.underlyingGraph := by
    ext u v; rw [Ψ.underlyingGraph_adj_iff, Φ.underlyingGraph_adj_iff]
  have hP : Φ.IsPlanar → Ψ.IsPlanar := fun h => by
    rw [Ψ.isPlanar_iff, hG]; exact Φ.isPlanar_iff.mp h
  have hro : Φ.IsReadOnce → Ψ.IsReadOnce := fun h => by
    rw [Ψ.isReadOnce_iff]
    intro a u v hu hv
    have hparse : ∀ w, Ψ.gate w = .var a → Φ.gate w = .var (.inl a) := fun w hw => by
      dsimp only [Ψ] at hw
      cases hgw : Φ.gate w with
      | var z =>
        cases z with
        | inl a' => rw [hgw] at hw; cases hw; rfl
        | inr b => rw [hgw] at hw; cases hw
      | _ => simp [hgw] at hw
    exact Φ.isReadOnce_iff.mp h (.inl a) u v (hparse u hu) (hparse v hv)
  have hpoly : ∀ k (v : Fin Φ.size), v.val < k →
      Ψ.gatePoly v = MvPolynomial.eval₂ C (Sum.elim X (C ∘ val)) (Φ.gatePoly v) := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      cases hgv : Φ.gate v with
      | var z =>
        cases z with
        | inl a =>
          rw [Φ.gatePoly_var hgv, eval₂_X, Sum.elim_inl]
          exact Ψ.gatePoly_var (by dsimp [Ψ]; rw [hgv])
        | inr b =>
          rw [Φ.gatePoly_var hgv, eval₂_X, Sum.elim_inr]
          exact Ψ.gatePoly_const (by dsimp [Ψ]; rw [hgv])
      | const c =>
        rw [Φ.gatePoly_const hgv, eval₂_C]
        exact Ψ.gatePoly_const (by dsimp [Ψ]; rw [hgv])
      | add =>
        rw [Φ.gatePoly_add hgv, Ψ.gatePoly_add (by dsimp [Ψ]; rw [hgv]), MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [MvPolynomial.eval₂_mul, eval₂_C,
          ih u (by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega)]
      | mul =>
        rw [Φ.gatePoly_mul hgv, Ψ.gatePoly_mul (by dsimp [Ψ]; rw [hgv]), MvPolynomial.eval₂_prod]
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [MvPolynomial.eval₂_mul, eval₂_C,
          ih u (by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega)]
  exact ⟨Ψ, rfl, fun h => (Ψ.isFanInTwo_iff).mpr ((Φ.isFanInTwo_iff).mp h), hP, hro,
    fun v _ => hpoly Φ.size v v.isLt⟩

/-- Renaming variables along an equivalence `α ≃ β` preserves circuit size, fan-in-2, formula,
planarity, and read-once properties. -/
private lemma rename_circuit {α β : Type*} (eqv : α ≃ β) (Φ : ArithCircuit F α) :
    ∃ Ψ : ArithCircuit F β, Ψ.size = Φ.size ∧
      (Φ.IsFanInTwo → Ψ.IsFanInTwo) ∧ (Φ.IsFormula → Ψ.IsFormula) ∧
      (Φ.IsPlanar → Ψ.IsPlanar) ∧ (Φ.IsReadOnce → Ψ.IsReadOnce) ∧
      (∀ (v : Fin Φ.size) (hv : v.val < Ψ.size),
        Ψ.gatePoly ⟨v.val, hv⟩ = MvPolynomial.rename eqv (Φ.gatePoly v)) := by
  let Ψ : ArithCircuit F β :=
    { size := Φ.size
      gate := fun v => match Φ.gate v with
        | .var a => .var (eqv a)
        | .const c => .const c
        | .add => .add
        | .mul => .mul
      inEdges := Φ.inEdges
      wireWeight := Φ.wireWeight
      acyclic := Φ.acyclic
      input_inEdges_empty := fun v hv => by
        apply Φ.input_inEdges_empty v
        cases hgv : Φ.gate v with
        | var a => exact Or.inl ⟨a, rfl⟩
        | const c => exact Or.inr ⟨c, rfl⟩
        | add => simp [hgv] at hv
        | mul => simp [hgv] at hv }
  have hG : Ψ.underlyingGraph = Φ.underlyingGraph := by
    ext u v; rw [Ψ.underlyingGraph_adj_iff, Φ.underlyingGraph_adj_iff]
  have hro : Φ.IsReadOnce → Ψ.IsReadOnce := fun h => by
    rw [Ψ.isReadOnce_iff]; intro b u v hu hv
    have hp : ∀ w, Ψ.gate w = .var b → Φ.gate w = .var (eqv.symm b) := fun w hw => by
      dsimp only [Ψ] at hw
      cases hgw : Φ.gate w with
      | var a => rw [hgw] at hw; cases hw; simp
      | _ => simp [hgw] at hw
    exact Φ.isReadOnce_iff.mp h (eqv.symm b) u v (hp u hu) (hp v hv)
  have hpoly : ∀ k (v : Fin Φ.size), v.val < k →
      Ψ.gatePoly v = MvPolynomial.rename eqv (Φ.gatePoly v) := by
    intro k; induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      cases hgv : Φ.gate v with
      | var a =>
        rw [Φ.gatePoly_var hgv, rename_X]; exact Ψ.gatePoly_var (by dsimp [Ψ]; rw [hgv])
      | const c =>
        rw [Φ.gatePoly_const hgv, rename_C]; exact Ψ.gatePoly_const (by dsimp [Ψ]; rw [hgv])
      | add =>
        rw [Φ.gatePoly_add hgv, Ψ.gatePoly_add (by dsimp [Ψ]; rw [hgv]), map_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [map_mul, rename_C, ih u (by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega)]
      | mul =>
        rw [Φ.gatePoly_mul hgv, Ψ.gatePoly_mul (by dsimp [Ψ]; rw [hgv]), map_prod]
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [map_mul, rename_C, ih u (by have := Fin.lt_def.mp (Φ.acyclic v u hu); omega)]
  exact ⟨Ψ, rfl, fun h => (Ψ.isFanInTwo_iff).mpr ((Φ.isFanInTwo_iff).mp h),
    fun h => by rw [Ψ.isFormula_iff, hG]; exact Φ.isFormula_iff.mp h,
    fun h => by rw [Ψ.isPlanar_iff, hG]; exact Φ.isPlanar_iff.mp h, hro,
    fun v _ => hpoly Φ.size v v.isLt⟩

/-- **`Corollary cor:separation2` & `Corollary lemma:f-and-ro`** (`ro-planar-circuits.tex:77-95`,
`ro-planar-circuits.tex:110-121`, `intro.tex:86-90`): over any infinite field `F`, using the
depth-2 superconcentrator `G_n` with one edge variable per edge (Ben-Or construction), there
exists an explicit family of polynomials `f_n` in `m_n = O(n (log n + 2)²)` variables of
`totalDegree ≤ 4` such that `C(f_n) ≤ L(f_n) = O(n (log n + 2)²)` while `C_p^r(f_n) = Ω(n²)`. -/
theorem explicit_deg4_formula_and_circuit_vs_ro_planar_separation [Infinite F] :
    ∃ (C_v C_s : ℕ) (c : ℝ), 0 < c ∧ ∀ n : ℕ,
      ∃ (m : ℕ) (f : MvPolynomial (Fin m) F),
        m ≤ C_v * n * (Nat.log 2 n + 2) ^ 2 + 2 * n ∧
        f.totalDegree ≤ 4 ∧
        circuitSize f ≤ formulaSize f ∧
        formulaSize f ≤ C_s * n * (Nat.log 2 n + 2) ^ 2 + 2 ∧
        c * (n : ℝ) ^ 2 ≤ (readOncePlanarCircuitSize f : ℝ) := by
  classical
  obtain ⟨c_ro, hc_ro, hlb_ro⟩ := ro_planar_circuit_lower_bound (F := F)
  refine ⟨80, 1600, c_ro, hc_ro, fun n => ?_⟩
  obtain ⟨G, hdepth, hE⟩ := exists_depth_two_superconcentrator n
  -- Edge index set `E_all` of cardinality `G.edgeCount`.
  let E_all : Finset (Fin G.numVerts × Fin G.numVerts) :=
    Finset.univ.filter fun p => p.2 ∈ G.outEdges p.1
  have hE_card : E_all.card = G.edgeCount := by
    rw [G.edgeCount_eq]
    have : E_all = Finset.univ.biUnion fun u => (G.outEdges u).image fun v => (u, v) := by
      ext ⟨u, v⟩; simp [E_all]
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ =>
        Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hab ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  let eEquiv : E_all ≃ Fin G.edgeCount := Fintype.equivFinOfCardEq (by simp [hE_card])
  -- Variable type `V := (Fin n ⊕ Fin n) ⊕ Fin G.edgeCount`, equivalent to `Fin (2 * n +
  -- G.edgeCount)`.
  let V := (Fin n ⊕ Fin n) ⊕ Fin G.edgeCount
  let m := 2 * n + G.edgeCount
  let vEquiv : V ≃ Fin m :=
    (Equiv.sumCongr (finSumFinEquiv (m := n) (n := n)) (Equiv.refl _)).trans
      ((finSumFinEquiv (m := n + n) (n := G.edgeCount)).trans (finCongr (by dsimp [m]; omega)))
  let edgeVar (u v : Fin G.numVerts) : MvPolynomial V F :=
    if h : v ∈ G.outEdges u then X (.inr (eEquiv ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h⟩⟩))
    else 0
  let edgeExpr (u v : Fin G.numVerts) : ArithExpr F V :=
    if h : v ∈ G.outEdges u then .var (.inr (eEquiv ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
    else .const 0
  let M_sym : Matrix (Fin n) (Fin n) (MvPolynomial V F) := G.transferMatrix edgeVar
  let fV : MvPolynomial V F :=
    ∑ i : Fin n, ∑ j : Fin n, M_sym i j * (X (.inl (.inr i)) * X (.inl (.inl j)))
  -- Build a formula `expr : ArithExpr F V` computing `fV` of size `≤ 20 * G.edgeCount + 2`!
  let Mid : Finset (Fin G.numVerts) := Finset.univ.filter fun u =>
    (∀ k : Fin n, G.inputs k ≠ u) ∧ (∀ k : Fin n, G.outputs k ≠ u)
  let MidAct : Finset (Fin G.numVerts) := Mid.filter fun u =>
    (Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).Nonempty ∧
    (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).Nonempty
  let dirEdges : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => G.outputs p.1 ∈ G.outEdges (G.inputs p.2)
  let xExpr (u : Fin G.numVerts) : ArithExpr F V :=
    ArithExpr.sumList ((Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).toList.map
      fun j => (1, .mul 1 1 (edgeExpr (G.inputs j) u) (.var (.inl (.inl j)))))
  let yExpr (u : Fin G.numVerts) : ArithExpr F V :=
    ArithExpr.sumList ((Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).toList.map
      fun i => (1, .mul 1 1 (edgeExpr u (G.outputs i)) (.var (.inl (.inr i)))))
  let midTerms : List (F × ArithExpr F V) :=
    MidAct.toList.map fun u => (1, .mul 1 1 (xExpr u) (yExpr u))
  let dirTerms : List (F × ArithExpr F V) :=
    dirEdges.toList.map fun p => (1, .mul 1 1 (edgeExpr (G.inputs p.2) (G.outputs p.1))
      (.mul 1 1 (.var (.inl (.inr p.1))) (.var (.inl (.inl p.2)))))
  let expr : ArithExpr F V := ArithExpr.sumList (dirTerms ++ midTerms)
  have hedge_eval : ∀ u v, (edgeExpr u v).eval = edgeVar u v := fun u v => by
    dsimp only [edgeExpr, edgeVar]; split_ifs <;> simp
  have hx_eval : ∀ u, (xExpr u).eval =
      ∑ j : Fin n, (if u ∈ G.outEdges (G.inputs j) then edgeVar (G.inputs j) u else 0) *
        X (.inl (.inl j)) := fun u => by
    rw [ArithExpr.eval_sumList, List.map_map, sum_map_toList, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by
      dsimp [Function.comp_def]; split_ifs <;> simp [hedge_eval]
  have hy_eval : ∀ u, (yExpr u).eval =
      ∑ i : Fin n, (if G.outputs i ∈ G.outEdges u then edgeVar u (G.outputs i) else 0) *
        X (.inl (.inr i)) := fun u => by
    rw [ArithExpr.eval_sumList, List.map_map, sum_map_toList, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp [Function.comp_def]; split_ifs <;> simp [hedge_eval]
  have hexpr_eval : expr.eval = fV := by
    rw [ArithExpr.eval_sumList, List.map_append, List.sum_append]
    have hdir_sum : (dirTerms.map fun p => C p.1 * p.2.eval).sum =
        ∑ i : Fin n, ∑ j : Fin n,
          (if G.outputs i ∈ G.outEdges (G.inputs j) then edgeVar (G.inputs j)
            (G.outputs i) else 0) *
            (X (.inl (.inr i)) * X (.inl (.inl j))) := by
      dsimp only [dirTerms]
      rw [List.map_map, sum_map_toList, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp [Function.comp_def]; split_ifs <;> simp [hedge_eval]
    have hmid_sum : (midTerms.map fun p => C p.1 * p.2.eval).sum =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ u ∈ Mid,
            (if G.outputs i ∈ G.outEdges u then edgeVar u (G.outputs i) else 0) *
            (if u ∈ G.outEdges (G.inputs j) then edgeVar (G.inputs j) u else 0)) *
            (X (.inl (.inr i)) * X (.inl (.inl j))) := by
      dsimp only [midTerms]; rw [List.map_map, sum_map_toList]
      have hterm : ∀ u ∈ MidAct,
          ((fun p : F × ArithExpr F V => C p.1 * p.2.eval) ∘
            fun u => (1, ArithExpr.mul 1 1 (xExpr u) (yExpr u))) u =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if G.outputs i ∈ G.outEdges u then edgeVar u (G.outputs i) else 0) *
             (if u ∈ G.outEdges (G.inputs j) then edgeVar (G.inputs j) u else 0)) *
            (X (.inl (.inr i)) * X (.inl (.inl j))) := fun u _ => by
        dsimp only [Function.comp_def]
        rw [ArithExpr.eval_mul, hx_eval u, hy_eval u, map_one, one_mul, one_mul, one_mul,
          Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
      have hfail : ¬ ((Finset.univ.filter fun j' : Fin n => u ∈ G.outEdges (G.inputs j')).Nonempty ∧
          (Finset.univ.filter fun i' : Fin n => G.outputs i' ∈ G.outEdges u).Nonempty) :=
        fun h => hnot (Finset.mem_filter.mpr ⟨hu, h⟩)
      by_cases h1' : u ∈ G.outEdges (G.inputs j)
      · by_cases h2' : G.outputs i ∈ G.outEdges u
        · exact absurd ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩,
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩⟩⟩ hfail
        · simp [h2']
      · simp [h1']
    rw [hdir_sum, hmid_sum]
    dsimp only [fV, M_sym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [transferMatrix_depth_two_decomp G hdepth edgeVar i j, add_mul]
  -- Bound `fV.totalDegree ≤ 4`:
  have hdeg : fV.totalDegree ≤ 4 := by
    have hdeg_ev : ∀ u v, (edgeVar u v).totalDegree ≤ 1 := fun u v => by
      dsimp only [edgeVar]; split_ifs
      · exact (totalDegree_X _).le
      · simp
    have hdeg_M : ∀ i j, (M_sym i j).totalDegree ≤ 2 := fun i j => by
      dsimp only [M_sym]
      rw [transferMatrix_depth_two_decomp G hdepth edgeVar i j]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · split_ifs
        · exact (hdeg_ev _ _).trans (by decide)
        · simp
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (if G.outputs i ∈ G.outEdges u then edgeVar u (G.outputs i) else 0).totalDegree ≤
          1 := by
          split_ifs
          · exact hdeg_ev _ _
          · simp
        have h2 : (if u ∈ G.outEdges (G.inputs j) then edgeVar (G.inputs j) u else 0).totalDegree ≤
          1 := by
          split_ifs
          · exact hdeg_ev _ _
          · simp
        omega
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    have h1 := totalDegree_mul (M_sym i j) (X (.inl (.inr i)) * X (.inl (.inl j)))
    have h2 := totalDegree_mul (X (.inl (.inr i)) : MvPolynomial V F) (X (.inl (.inl j)))
    have h3 := hdeg_M i j
    have hx1 : (X (.inl (.inr i)) : MvPolynomial V F).totalDegree ≤ 1 := (totalDegree_X _).le
    have hx2 : (X (.inl (.inl j)) : MvPolynomial V F).totalDegree ≤ 1 := (totalDegree_X _).le
    omega
  -- Bound `expr.size ≤ 20 * G.edgeCount + 2`:
  have hexpr_sz : expr.size ≤ 20 * G.edgeCount + 2 := by
    rw [ArithExpr.size_sumList, List.map_append, List.sum_append]
    have hdir_sz : (dirTerms.map fun p => p.2.size + 1).sum = 6 * dirEdges.card := by
      dsimp only [dirTerms]; rw [List.map_map, sum_map_toList]
      have hterm : ∀ p ∈ dirEdges,
          ((fun q : F × ArithExpr F V => q.2.size + 1) ∘ fun p : Fin n × Fin n => (1,
            ArithExpr.mul 1 1 (edgeExpr (G.inputs p.2) (G.outputs p.1))
              (.mul 1 1 (.var (.inl (.inr p.1))) (.var (.inl (.inl p.2)))))) p = 6 := fun p _ => by
        dsimp [Function.comp_def, edgeExpr]; split_ifs <;> rfl
      rw [Finset.sum_congr rfl hterm]; simp [mul_comm]
    have hmid_sz : (midTerms.map fun p => p.2.size + 1).sum ≤
        6 * ∑ u ∈ MidAct,
          ((Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).card +
           (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).card) := by
      dsimp only [midTerms]; rw [List.map_map, sum_map_toList, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      dsimp only [Function.comp_def]
      have hxs : (xExpr u).size =
        4 * (Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).card + 1 := by
        dsimp only [xExpr]; rw [ArithExpr.size_sumList, List.map_map, sum_map_toList]
        have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => u ∈ G.outEdges (G.inputs j)),
            ((fun q : F × ArithExpr F V => q.2.size + 1) ∘ fun j : Fin n => (1,
              ArithExpr.mul 1 1 (edgeExpr (G.inputs j) u) (.var (.inl (.inl j))))) j = 4 :=
          fun j _ => by dsimp [Function.comp_def, edgeExpr]; split_ifs <;> rfl
        rw [Finset.sum_congr rfl hterm]; simp; ring
      have hys : (yExpr u).size =
        4 * (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).card + 1 := by
        dsimp only [yExpr]; rw [ArithExpr.size_sumList, List.map_map, sum_map_toList]
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => G.outputs i ∈ G.outEdges u),
            ((fun q : F × ArithExpr F V => q.2.size + 1) ∘ fun i : Fin n => (1,
              ArithExpr.mul 1 1 (edgeExpr u (G.outputs i)) (.var (.inl (.inr i))))) i = 4 :=
          fun i _ => by dsimp [Function.comp_def, edgeExpr]; split_ifs <;> rfl
        rw [Finset.sum_congr rfl hterm]; simp; ring
      have hne := (Finset.mem_filter.mp hu).2
      have hc1 : 1 ≤ (Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).card :=
        Finset.card_pos.mpr hne.1
      have hc2 : 1 ≤ (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).card :=
        Finset.card_pos.mpr hne.2
      rw [ArithExpr.size_mul]; omega
    -- Same disjoint edge-count bound `dirEdges.card + E2.card + E3.card ≤ G.edgeCount`:
    let E1 := dirEdges.image fun p : Fin n × Fin n => (G.inputs p.2, G.outputs p.1)
    let E2 := MidAct.biUnion fun u =>
      (Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).image fun j => (G.inputs j,
        u)
    let E3 := MidAct.biUnion fun u =>
      (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).image fun i => (u,
        G.outputs i)
    have hE1_card : E1.card = dirEdges.card :=
      Finset.card_image_of_injective _ fun a b h =>
        Prod.ext (G.outputs.injective (Prod.mk.inj h).2) (G.inputs.injective (Prod.mk.inj h).1)
    have hE2_card : E2.card = ∑ u ∈ MidAct,
        (Finset.univ.filter fun j : Fin n => u ∈ G.outEdges (G.inputs j)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          Finset.card_image_of_injective _ (fun a b h => G.inputs.injective (Prod.mk.inj h).1)
      · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    have hE3_card : E3.card = ∑ u ∈ MidAct,
        (Finset.univ.filter fun i : Fin n => G.outputs i ∈ G.outEdges u).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          Finset.card_image_of_injective _ (fun a b h => G.outputs.injective (Prod.mk.inj h).2)
      · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    have hE_sub : E1 ∪ E2 ∪ E3 ⊆ E_all := by
      intro p hp
      rcases Finset.mem_union.mp hp with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h3
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    have hd12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u, hu, hu'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hu'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2 q.1 (Prod.mk.inj heq).2.symm
    have hd13 : Disjoint E1 E3 := by
      rw [Finset.disjoint_left]; intro p h1 h3
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u, hu, hu'⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hu'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1 q.2 (Prod.mk.inj heq).1.symm
    have hd23 : Disjoint E2 E3 := by
      rw [Finset.disjoint_left]; intro p h2 h3
      obtain ⟨_, _, hu2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨u3, hu3, hu3'⟩ := Finset.mem_biUnion.mp h3
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hu3'
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu3).1).2.1 j (Prod.mk.inj heq).1.symm
    have hsum_le_E : dirEdges.card + (E2.card + E3.card) ≤ G.edgeCount := by
      have hcard_u : (E1 ∪ E2 ∪ E3).card = E1.card + E2.card + E3.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
      have hle := Finset.card_le_card hE_sub
      rw [hcard_u, hE_card, hE1_card] at hle; omega
    rw [Finset.sum_add_distrib, ← hE2_card, ← hE3_card] at hmid_sz
    omega
  -- Transport `fV` along `vEquiv : V ≃ Fin m`:
  let f : MvPolynomial (Fin m) F := MvPolynomial.rename vEquiv fV
  have hf_deg : f.totalDegree ≤ 4 := (totalDegree_rename_le vEquiv fV).trans hdeg
  obtain ⟨Φexpr, hsz_e, hfi_e, hout_e, _, hev_e, _⟩ := expr.exists_formula
  have hF_e : Φexpr.IsFormula := isFormula_of_outdeg_le_one Φexpr hout_e
  obtain ⟨Φf, hsz_f, hfi_f, hF_f, _, _, hpoly_f⟩ := rename_circuit vEquiv Φexpr
  have hcomp_f : Φf.Computes f := (Φf.computes_iff _).mpr
    ⟨⟨Φexpr.size - 1, by have := expr.size_pos; omega⟩, by
      rw [hpoly_f ⟨Φexpr.size - 1, by have := expr.size_pos; omega⟩
        (by have := expr.size_pos; omega), hev_e, hexpr_eval]⟩
  have hLf : formulaSize f ≤ 1600 * n * (Nat.log 2 n + 2) ^ 2 + 2 := by
    have hmem : Φf.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin m),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.IsFormula ∧ Ψ.Computes f} :=
      ⟨Φf, rfl, hfi_f hfi_e, hF_f hF_e, hcomp_f⟩
    calc formulaSize f ≤ Φf.size := Nat.sInf_le hmem
      _ = expr.size := hsz_f.trans hsz_e
      _ ≤ 20 * G.edgeCount + 2 := hexpr_sz
      _ ≤ 1600 * n * (Nat.log 2 n + 2) ^ 2 + 2 := by nlinarith
  have hCf_le_Lf : circuitSize f ≤ formulaSize f := by
    let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin m),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsFormula ∧ Φ.Computes f}
    have hne : S.Nonempty := ⟨Φf.size, Φf, rfl, hfi_f hfi_e, hF_f hF_e, hcomp_f⟩
    obtain ⟨Φ, hsz, hfi, _, hcomp⟩ := Nat.sInf_mem hne
    have hmem : Φ.size ∈ {s : ℕ | ∃ Ψ : ArithCircuit F (Fin m),
        Ψ.size = s ∧ Ψ.IsFanInTwo ∧ Ψ.Computes f} := ⟨Φ, rfl, hfi, hcomp⟩
    exact (Nat.sInf_le hmem).trans (le_of_eq hsz)
  -- Read-once planar lower bound `c_ro * n² ≤ C_p^r(f)` by specializing `z_e ↦ w(e)`:
  obtain ⟨w, hTR⟩ := exists_totallyRegular_weight_of_superconcentrator (F := F) G
  have hro_f : c_ro * (n : ℝ) ^ 2 ≤ (readOncePlanarCircuitSize f : ℝ) := by
    -- Any read-once planar circuit for `f` yields one of the same size for `bilinearForm
    -- (G.transferMatrix w)`.
    have hro_exists : ∃ Φ : ArithCircuit F (Fin m),
        Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes f := by
      obtain ⟨Φro, hsz_ro, hfi_ro, hro_ro, hcomp_ro⟩ := circuit_to_readOnce Φf (hfi_f hfi_e)
      obtain ⟨o, ho⟩ := (Φf.computes_iff f).mp hcomp_f
      have hro_c : Φro.Computes f :=
        (Φro.computes_iff f).mpr ⟨⟨m + o.val, by omega⟩, (hcomp_ro o (by omega)).trans ho⟩
      obtain ⟨Φp, _, hfi_p, hP_p, hro_p, hcomp_p⟩ := lemma_planarization Φro hfi_ro hro_c
      exact ⟨Φp, hfi_p, (Φp.isReadOncePlanar_iff).mpr ⟨hP_p, hro_p hro_ro⟩, hcomp_p⟩
    let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin m),
      Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsReadOncePlanar ∧ Φ.Computes f}
    have hne : S.Nonempty := by
      obtain ⟨Φ, h1, h2, h3⟩ := hro_exists; exact ⟨Φ.size, Φ, rfl, h1, h2, h3⟩
    obtain ⟨Φ, hΦsz, hΦfi, hΦroP, hΦcomp⟩ := Nat.sInf_mem hne
    obtain ⟨ΦV, hszV, hfiV, _, hPV, hroV, hpolyV⟩ := rename_circuit vEquiv.symm Φ
    let val : Fin G.edgeCount → F := fun k => w (eEquiv.symm k).1.1 (eEquiv.symm k).1.2
    obtain ⟨Ψ, hszΨ, hfiΨ, hPΨ, hroΨ, hpolyΨ⟩ := specialize_circuit ΦV val
    obtain ⟨o, ho⟩ := (Φ.computes_iff f).mp hΦcomp
    have hev_edge : ∀ u v, MvPolynomial.eval₂ C (Sum.elim X (C ∘ val)) (edgeVar u v) =
        if v ∈ G.outEdges u then C (w u v) else 0 := fun u v => by
      dsimp only [edgeVar]; split_ifs with h
      · rw [eval₂_X, Sum.elim_inr]; dsimp [val]; simp
      · simp
    have hev_lin : ∀ k (v : Fin G.numVerts), v.val < k → ∀ j : Fin n,
        MvPolynomial.eval₂ C (Sum.elim X (C ∘ val)) (G.evalLinear edgeVar v j) =
          C (G.evalLinear w v j) := by
      intro k; induction k with
      | zero => intro v hv; omega
      | succ k ih =>
        intro v hv j
        by_cases hi : ∃ j₀, G.inputs j₀ = v
        · obtain ⟨j₀, rfl⟩ := hi
          rw [G.evalLinear_input, G.evalLinear_input]; split_ifs <;> simp
        · have hni : ∀ j₀, G.inputs j₀ ≠ v := fun j₀ h => hi ⟨j₀, h⟩
          rw [G.evalLinear_not_input edgeVar hni j, G.evalLinear_not_input w hni j,
            MvPolynomial.eval₂_sum, map_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [MvPolynomial.eval₂_mul, map_mul, hev_edge u v, ite_eq_left (G.mem_inEdges_iff.mp hu),
            ih u (by have := Fin.lt_def.mp (G.acyclic u v (G.mem_inEdges_iff.mp hu)); omega)]
    have hcompΨ : Ψ.Computes (bilinearForm (G.transferMatrix w)) := by
      rw [Ψ.computes_iff]
      refine ⟨⟨o.val, by omega⟩, ?_⟩
      rw [hpolyΨ ⟨o.val, by omega⟩ (by omega), hpolyV o (by omega), ho]
      have hren_id : MvPolynomial.rename vEquiv.symm f = fV := by
        dsimp only [f]; rw [rename_rename]
        have : (vEquiv.symm ∘ vEquiv) = id := funext vEquiv.symm_apply_apply
        rw [this, rename_id]; rfl
      rw [hren_id]
      dsimp only [fV, M_sym]
      rw [MvPolynomial.eval₂_sum, bilinearForm_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.eval₂_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, eval₂_X, eval₂_X, Sum.elim_inl,
        Sum.elim_inl, G.transferMatrix_apply, G.transferMatrix_apply,
        hev_lin G.numVerts _ (G.outputs i).isLt j]; ring
    have hmem : Ψ.size ∈ {s : ℕ | ∃ Γ : ArithCircuit F (Fin n ⊕ Fin n),
        Γ.size = s ∧ Γ.IsFanInTwo ∧ Γ.IsReadOncePlanar ∧
        Γ.Computes (bilinearForm (G.transferMatrix w))} :=
      ⟨Ψ, rfl, hfiΨ (hfiV hΦfi),
        (Ψ.isReadOncePlanar_iff).mpr
          ⟨hPΨ (hPV ((Φ.isReadOncePlanar_iff).mp hΦroP).1),
           hroΨ (hroV ((Φ.isReadOncePlanar_iff).mp hΦroP).2)⟩, hcompΨ⟩
    have hle_nat : readOncePlanarCircuitSize (bilinearForm (G.transferMatrix w)) ≤
        readOncePlanarCircuitSize f := by
      rw [readOncePlanarCircuitSize, readOncePlanarCircuitSize]
      exact (Nat.sInf_le hmem).trans (by rw [hszΨ, hszV, hΦsz])
    exact (hlb_ro n _ hTR).trans (by exact_mod_cast hle_nat)
  exact ⟨m, f, by dsimp [m]; omega, hf_deg, hCf_le_Lf, hLf, hro_f⟩

end DepthTwoFormulas

end Papers.arxiv_2509_11322
