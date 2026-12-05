module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23989.MonoRectangle

/-!
# An Inverse Theorem for MaxCut (Section 8 and Theorem 1.7)

This module formalizes Section 8 and Theorem 1.7 of Balla, Hambardzumyan, and Tomon
(`arXiv:2506.23989`):

* `lemma_surplus_sum` (**Lemma 8.2**, `lemma:surplus_sum`): superadditivity of MaxCut surplus over
  pairwise disjoint vertex subsets.
* `lemma_surp_n` (**Lemma 8.3**, `lemma:surp_n`, Erdős–Gyárfás–Kohayakawa 1997): every `n`-vertex
  graph with no isolated vertices satisfies `cutSurplus G ≥ n / 6`.
* `lemma_surplus_energy` (**Lemma 8.4**, `lemma:surplus_energy`): Goemans–Williamson hyperplane
  rounding lower bound `cutSurplus G ≥ graphEnergy G / 40`.
* `thm_main_maxcut` (**Theorem 8.1**, `thm:main_maxcut`): every finite simple graph `G` with `m`
  edges and `cutSurplus G ≤ α * √m` (`α > 0`) contains a clique of size at least
  `2^{-C α^9} * √m`.
* `thm_main_MaxCut` (**Theorem 1.7**, `thm:main_MaxCut`): every finite simple graph `G` with `m`
  edges containing no cut of size larger than `m / 2 + α * √m` (`α > 0`) contains a clique of size
  at least `2^{-C α^9} * √m`.
-/

public section

open scoped BigOperators
open PaperLib PaperLib.Matrix PaperLib.SimpleGraph

namespace Papers.arxiv_2506_23989

variable {V ι : Type*}

/-! ### Lemmas 8.2, 8.3, and 8.4: Surplus properties and graph energy bound -/

/-- **Lemma 8.2 (`lemma:surplus_sum`)**: for any finite family of pairwise disjoint vertex subsets
`S : ι → Finset V` of a finite simple graph `G`,
`∑ i, cutSurplus (G.induce (S i)) ≤ cutSurplus G`. -/
theorem lemma_surplus_sum [Fintype V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    (∑ i : ι, cutSurplus (G.induce (S i : Set V))) ≤ cutSurplus G :=
  sum_cutSurplus_induce_le G S hdisj

/-- **Lemma 8.3 (`lemma:surp_n`, Erdős–Gyárfás–Kohayakawa 1997)**: every finite simple graph `G`
on `n` vertices with no isolated vertices satisfies `n / 6 ≤ cutSurplus G`. -/
theorem lemma_surp_n [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnoiso : ∀ v : V, 0 < G.degree v) :
    (Fintype.card V : ℝ) / 6 ≤ cutSurplus G :=
  card_div_six_le_cutSurplus G hnoiso

/-- **Lemma 8.4 (`lemma:surplus_energy`)**: every finite simple graph `G` satisfies
`graphEnergy G / 40 ≤ cutSurplus G` (so `cutSurplus G = Ω(𝓔(G))` with explicit absolute constant
`1 / 40`). -/
theorem lemma_surplus_energy [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphEnergy G / 40 ≤ cutSurplus G :=
  graphEnergy_div_forty_le_cutSurplus G

/-! ### Helper: Complete bipartite subgraph + small surplus forces dense parts -/

/-- If `X, Y ⊆ V` are disjoint `t`-element subsets with every edge between `X` and `Y` present in
`G`, then the complement `(G.induce X)ᶜ` has at most `2 * cutSurplus G` edges. -/
private theorem card_compl_edges_le_two_mul_cutSurplus [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} {t : ℕ}
    (hdisj : Disjoint X Y) (hXc : X.card = t) (hYc : Y.card = t)
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ((G.induce (X : Set V))ᶜ.edgeFinset.card : ℝ) ≤ 2 * cutSurplus G := by
  classical
  let U : Finset V := X ∪ Y
  let H : SimpleGraph U := G.induce (U : Set V)
  have hH_sp : cutSurplus H ≤ cutSurplus G := by
    have h := sum_cutSurplus_induce_le G (fun _ : Unit ↦ U) (fun _ _ hne ↦ (hne rfl).elim)
    simpa [H] using h
  let side : U → Bool := fun z ↦ decide (z.1 ∈ X)
  have hmc : 2 * (cutCard H side : ℝ) - (H.edgeFinset.card : ℝ) ≤ 2 * cutSurplus H :=
    (two_mul_cutCard_sub_card_edges H side).trans_le (le_two_mul_cutSurplus_of_side H side)
  -- Partition `H.edgeFinset` into cross-edges `E_cross` (card `t ^ 2`, all cut by `side`),
  -- `E_X` (card `e(G[X])`, none cut), and `E_Y` (card `e(G[Y])`, none cut).
  have hxU : ∀ x ∈ X, x ∈ U := fun x hx ↦ Finset.mem_union_left Y hx
  have hyU : ∀ y ∈ Y, y ∈ U := fun y hy ↦ Finset.mem_union_right X hy
  let E_cross : Finset (Sym2 U) :=
    (X.attach ×ˢ Y.attach).image fun p ↦ s(⟨p.1.1, hxU _ p.1.2⟩, ⟨p.2.1, hyU _ p.2.2⟩)
  let embX : X → U := fun x ↦ ⟨x.1, hxU x.1 x.2⟩
  let embY : Y → U := fun y ↦ ⟨y.1, hyU y.1 y.2⟩
  have hinjX : Function.Injective embX := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)
  have hinjY : Function.Injective embY := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)
  let E_X : Finset (Sym2 U) := (G.induce (X : Set V)).edgeFinset.image (Sym2.map embX)
  let E_Y : Finset (Sym2 U) := (G.induce (Y : Set V)).edgeFinset.image (Sym2.map embY)
  have hcross_card : E_cross.card = t * t := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_attach, Finset.card_attach,
      hXc, hYc]
    intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Subtype.ext (congrArg (Subtype.val : U → V) h1))
        (Subtype.ext (congrArg (Subtype.val : U → V) h2))
    · have hxy : x₁.1 = y₂.1 := congrArg (Subtype.val : U → V) h1
      exact (Finset.disjoint_left.mp hdisj x₁.2 (hxy ▸ y₂.2)).elim
  have hcut_ge : (t : ℝ) ^ 2 ≤ (cutCard H side : ℝ) := by
    let X' : Finset U := X.attach.image embX
    have hmemX' : ∀ z : U, z ∈ X' ↔ z.1 ∈ X := fun z ↦
      ⟨fun h ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h; exact a.2,
       fun h ↦ Finset.mem_image.mpr ⟨⟨z.1, h⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hside_eq : side = fun z ↦ decide (z ∈ X') :=
      funext fun z ↦ decide_eq_decide.mpr (hmemX' z).symm
    let P_cross : Finset (U × U) := (X.attach ×ˢ Y.attach).image fun p ↦ (embX p.1, embY p.2)
    have hPsub : P_cross ⊆ (X' ×ˢ X'ᶜ).filter fun p : U × U ↦ H.Adj p.1 p.2 := by
      intro p hp
      obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hp
      have hyX : y.1 ∉ X := Finset.disjoint_right.mp hdisj y.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hmemX' _).mpr x.2, Finset.mem_compl.mpr ((hmemX' _).not.mpr hyX)⟩,
        hcomp x.1 x.2 y.1 y.2⟩
    have hPcard : P_cross.card = t * t := by
      rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_attach,
        Finset.card_attach, hXc, hYc]
      exact fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hinjX (congrArg Prod.fst h))
        (hinjY (congrArg Prod.snd h))
    have hnat : t * t ≤ cutCard H side := by
      rw [hside_eq, cutCard_decide_mem, ← hPcard]
      exact Finset.card_le_card hPsub
    rw [sq]; exact_mod_cast hnat
  have hH_sub : H.edgeFinset ⊆ (E_cross ∪ E_X) ∪ E_Y := by
    intro e he
    refine Sym2.inductionOn e (fun a b hab ↦ ?_) he
    have hadj : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hab
    simp only [Finset.mem_union]
    rcases Finset.mem_union.mp a.2 with haX | haY <;>
      rcases Finset.mem_union.mp b.2 with hbX | hbY
    · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨s(⟨a.1, haX⟩, ⟨b.1, hbX⟩),
        SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩))
    · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(⟨a.1, haX⟩, ⟨b.1, hbY⟩),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩))
    · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(⟨b.1, hbX⟩, ⟨a.1, haY⟩),
        Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, Sym2.eq_swap⟩))
    · exact Or.inr (Finset.mem_image.mpr ⟨s(⟨a.1, haY⟩, ⟨b.1, hbY⟩),
        SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
  have hH_card : H.edgeFinset.card ≤
      t * t + (G.induce (X : Set V)).edgeFinset.card + (G.induce (Y : Set V)).edgeFinset.card := by
    calc H.edgeFinset.card ≤ ((E_cross ∪ E_X) ∪ E_Y).card := Finset.card_le_card hH_sub
      _ ≤ (E_cross ∪ E_X).card + E_Y.card := Finset.card_union_le _ _
      _ ≤ E_cross.card + E_X.card + E_Y.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = t * t + (G.induce (X : Set V)).edgeFinset.card +
            (G.induce (Y : Set V)).edgeFinset.card := by
          rw [hcross_card, Finset.card_image_of_injective _ (Sym2.map.injective hinjX),
            Finset.card_image_of_injective _ (Sym2.map.injective hinjY)]
  -- For any simple graph `K` on `t` vertices, `2 * (|E(K)| + |E(Kᶜ)|) = t * (t - 1) ≤ t * t`.
  have hcompl_sum : ∀ (S : Finset V), S.card = t →
      2 * ((G.induce (S : Set V)).edgeFinset.card + (G.induce (S : Set V))ᶜ.edgeFinset.card) ≤
        t * t := fun S hSc ↦ by
    let K := G.induce (S : Set V)
    have hdisjK : Disjoint K.edgeFinset Kᶜ.edgeFinset :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦
        Sym2.inductionOn e (fun a b h1 h2 ↦
          (SimpleGraph.mem_edgeFinset.mp h2).2 (SimpleGraph.mem_edgeFinset.mp h1)) h1 h2
    have hunion : K.edgeFinset ∪ Kᶜ.edgeFinset = (⊤ : SimpleGraph S).edgeFinset := by
      ext e; refine Sym2.inductionOn e fun a b ↦ ?_
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      by_cases hab : a = b
      · subst hab; simp
      · by_cases h : K.Adj a b <;> simp [hab, h]
    have hdeg := (⊤ : SimpleGraph S).sum_degrees_eq_twice_card_edges
    rw [← Finset.card_union_of_disjoint hdisjK, hunion, ← hdeg]
    calc ∑ x : S, (⊤ : SimpleGraph S).degree x ≤ ∑ _x : S, t :=
          Finset.sum_le_sum fun x _ ↦ (SimpleGraph.degree_lt_card_verts x).le.trans (by simp [hSc])
      _ = t * t := by simp [hSc]
  have hXsum : 2 * (((G.induce (X : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (X : Set V))ᶜ.edgeFinset.card : ℝ)) ≤ (t : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hcompl_sum X hXc
  have hYle : 2 * ((G.induce (Y : Set V)).edgeFinset.card : ℝ) ≤ (t : ℝ) ^ 2 := by
    have : 2 * (G.induce (Y : Set V)).edgeFinset.card ≤ t * t :=
      le_trans (by omega) (hcompl_sum Y hYc)
    rw [sq]; exact_mod_cast this
  have hH_card' : (H.edgeFinset.card : ℝ) ≤ (t : ℝ) ^ 2 +
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (Y : Set V)).edgeFinset.card : ℝ) := by
    rw [sq]; exact_mod_cast hH_card
  linarith

/-! ### Theorem 8.1 and Theorem 1.7: The Inverse Theorem for MaxCut -/

/-- Explicit universal constant `C_mc > 0` in Theorem 8.1 (`thm:main_maxcut`) and Theorem 1.7
(`thm:main_MaxCut`). -/
noncomputable def maxCutInverseConst : ℝ :=
  2 * (allZeroConst * (5885 : ℝ) ^ 3 + 403000000 * sparsifyingConst) + 20000000

/-- Positivity of `maxCutInverseConst`. -/
theorem maxCutInverseConst_pos : 0 < maxCutInverseConst := by
  unfold maxCutInverseConst
  have h1 := allZeroConst_pos
  have h2 := sparsifyingConst_pos
  positivity

/-- Helper for Theorem 8.1: from a graph `G` with `m > 0` edges and `cutSurplus G ≤ α * √m`
(`α > 0`), extract disjoint `t`-element subsets `X, Y` forming a complete bipartite subgraph in `G`
with `1 / 5 ≤ α`, `2^{-C₁ α^9} * √m ≤ t`, and `t ≤ 6 * α * √m`. -/
private theorem exists_complete_bipartite_of_cutSurplus_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hm0 : G.edgeFinset.card ≠ 0) (hsp : cutSurplus G ≤ α * √(G.edgeFinset.card : ℝ)) :
    (1 : ℝ) / 5 ≤ α ∧
    ∃ (X Y : Finset V) (t : ℕ),
      Disjoint X Y ∧ X.card = t ∧ Y.card = t ∧
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∧
      (2 : ℝ) ^ (-((allZeroConst * (5885 : ℝ) ^ 3 + 403000000 * sparsifyingConst) * α ^ 9)) *
        √(G.edgeFinset.card : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ 6 * α * √(G.edgeFinset.card : ℝ) := by
  classical
  set m : ℕ := G.edgeFinset.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hsqrtm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  -- Step 1: Drop isolated vertices to obtain `G₀` on `V₀` with `m` edges and identical surplus.
  let V₀ : Finset V := Finset.univ.filter fun v ↦ 0 < G.degree v
  let G₀ : SimpleGraph V₀ := G.induce (V₀ : Set V)
  have hiso : ∀ v : V, v ∉ V₀ → G.degree v = 0 := fun v hv ↦
    Nat.eq_zero_of_not_pos (by simpa [V₀] using hv)
  have hsp₀ : cutSurplus G₀ = cutSurplus G :=
    cutSurplus_induce_eq_of_forall_notMem_degree_zero G V₀ hiso
  have hnoiso₀ : ∀ x : V₀, 0 < G₀.degree x := fun x ↦ by
    have hcard : 0 < (G.neighborFinset x.1).card := by
      rw [G.card_neighborFinset_eq_degree x.1]; exact (Finset.mem_filter.mp x.2).2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    have hxy := (SimpleGraph.mem_neighborFinset G x.1 y).mp hy
    have hyV₀ : y ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
      rw [← G.card_neighborFinset_eq_degree y]
      exact Finset.card_pos.mpr ⟨x.1, (SimpleGraph.mem_neighborFinset G y x.1).mpr hxy.symm⟩⟩
    rw [← G₀.card_neighborFinset_eq_degree x]
    exact Finset.card_pos.mpr ⟨⟨y, hyV₀⟩, (SimpleGraph.mem_neighborFinset G₀ x ⟨y, hyV₀⟩).mpr hxy⟩
  have hedges₀ : G₀.edgeFinset.card = m := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e)
      (fun e he ↦ Sym2.inductionOn e (fun a b hab ↦ by
        have h' : G.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hab
        exact SimpleGraph.mem_edgeFinset.mpr h') he)
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)
      (fun e he ↦ Sym2.inductionOn e (fun a b hab ↦ by
        have h' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
        have ha : a ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, by
          rw [← G.card_neighborFinset_eq_degree a]
          exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr h'⟩⟩
        have hb : b ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by
          rw [← G.card_neighborFinset_eq_degree b]
          exact Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr h'.symm⟩⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), SimpleGraph.mem_edgeFinset.mpr h', rfl⟩) he)
  set n : ℕ := V₀.card
  let A₀ : Matrix V₀ V₀ ℝ := G₀.adjMatrix ℝ
  have hA₀_bool : IsBooleanMatrix A₀ := fun i j ↦ by
    simp only [A₀, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hA₀_ones : oneCount A₀ = 2 * (m : ℝ) := by
    have h1 : oneCount A₀ = ∑ x : V₀, (G₀.degree x : ℝ) :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp only [A₀, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 2; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, ← hedges₀]; exact_mod_cast G₀.sum_degrees_eq_twice_card_edges
  have h2m_le_nsq : 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq, ← hA₀_ones]
    calc oneCount A₀ ≤ ∑ _i : V₀, ∑ _j : V₀, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA₀_bool.le_one i j
      _ = (n : ℝ) * n := by simp [n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h; have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    nlinarith
  have hn_le : (n : ℝ) ≤ 6 * α * √(m : ℝ) := by
    have h6 := lemma_surp_n G₀ hnoiso₀
    rw [Fintype.card_coe, hsp₀] at h6
    linarith
  have hnsq_le : (n : ℝ) ^ 2 ≤ 36 * α ^ 2 * (m : ℝ) := by
    calc (n : ℝ) ^ 2 ≤ (6 * α * √(m : ℝ)) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      _ = 36 * α ^ 2 * (√(m : ℝ) ^ 2) := by ring
      _ = 36 * α ^ 2 * (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
  have hα2_ge : (1 : ℝ) / 18 ≤ α ^ 2 := by
    have : 2 * (m : ℝ) ≤ 36 * α ^ 2 * (m : ℝ) := h2m_le_nsq.trans hnsq_le
    have := le_of_mul_le_mul_right (show (2 : ℝ) * m ≤ (36 * α ^ 2) * m by linarith) hm_pos
    linarith
  have hα_ge : (1 : ℝ) / 5 ≤ α := by nlinarith
  have hsqrtm_le_n : √(m : ℝ) ≤ (n : ℝ) := by
    rw [← Real.sqrt_sq hn_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
  -- Step 2: Energy bound + Lemma 5.1 with `ε = 1 / (144 * α ^ 2)`.
  have htrA₀ : traceNorm A₀ ≤ (40 * α) * √((Fintype.card V₀ : ℝ) * Fintype.card V₀) := by
    have hen := lemma_surplus_energy G₀
    rw [hsp₀] at hen
    have h1 : traceNorm A₀ ≤ 40 * α * √(m : ℝ) := by
      rw [traceNorm_eq_sum_abs_eigenvalues (isHermitian_adjMatrix_real G₀),
        ← graphEnergy_eq_sum_abs_eigenvalues G₀]
      linarith
    have h2 : √((Fintype.card V₀ : ℝ) * Fintype.card V₀) = (n : ℝ) := by
      rw [Fintype.card_coe, ← sq, Real.sqrt_sq hn_pos.le]
    rw [h2]; nlinarith
  let ε : ℝ := 1 / (144 * α ^ 2)
  have hε0 : 0 < ε := by positivity
  have hε8 : ε ≤ 1 / 8 := by
    simp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨U₁, U₂, hU₁c, hU₂c, hγB⟩ :=
    lemma_trace_to_gamma A₀ (by positivity) hε0 (by linarith) htrA₀
  rw [Fintype.card_coe] at hU₁c hU₂c
  have hγB' : gamma2 (A₀.submatrix (fun i : U₁ ↦ i.1) (fun j : U₂ ↦ j.1)) ≤ 5760 * α ^ 3 :=
    hγB.trans (le_of_eq (by simp only [ε]; field_simp [hα.ne']; ring))
  have hU₁_sqrtm : √(m : ℝ) ≤ (U₁.card : ℝ) := by
    have h78 : (7 / 8 : ℝ) * n ≤ U₁.card := by nlinarith
    have hsq : (m : ℝ) ≤ ((7 / 8 : ℝ) * n) ^ 2 := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans h78
  have hU₂_sqrtm : √(m : ℝ) ≤ (U₂.card : ℝ) := by
    have h78 : (7 / 8 : ℝ) * n ≤ U₂.card := by nlinarith
    have hsq : (m : ℝ) ≤ ((7 / 8 : ℝ) * n) ^ 2 := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans h78
  have hU₁_pos : (0 : ℝ) < U₁.card := hsqrtm.trans_le hU₁_sqrtm
  have hU₂_pos : (0 : ℝ) < U₂.card := hsqrtm.trans_le hU₂_sqrtm
  -- Count remaining `1`-entries in `A₀[U₁ × U₂]`: deleting `≤ ε n` rows & `≤ ε n` cols removes
  -- at most `2 ε n ^ 2 ≤ m / 2` ones, leaving at least `(3 / 2) m ≥ m` ones!
  have hrect_ge : (m : ℝ) ≤ rectSum A₀ U₁ U₂ := by
    let R₁ : Finset V₀ := Finset.univ \ U₁
    let R₂ : Finset V₀ := Finset.univ \ U₂
    have hR₁c : (R₁.card : ℝ) ≤ ε * n := by
      have : (R₁.card : ℝ) + U₁.card = n := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U₁)
        rw [Finset.card_univ, Fintype.card_coe] at h; exact_mod_cast h
      linarith
    have hR₂c : (R₂.card : ℝ) ≤ ε * n := by
      have : (R₂.card : ℝ) + U₂.card = n := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U₂)
        rw [Finset.card_univ, Fintype.card_coe] at h; exact_mod_cast h
      linarith
    have hsplit1 : oneCount A₀ = rectSum A₀ U₁ Finset.univ + rectSum A₀ R₁ Finset.univ := by
      have hu : U₁ ∪ R₁ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U₁)
      simp only [oneCount_eq_sum, rectSum_eq_sum]
      rw [← Finset.sum_union Finset.disjoint_sdiff, hu]
    have hsplit2 : rectSum A₀ U₁ Finset.univ = rectSum A₀ U₁ U₂ + rectSum A₀ U₁ R₂ := by
      have hu : U₂ ∪ R₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U₂)
      simp only [rectSum_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_union Finset.disjoint_sdiff, hu]
    have hdel1 : rectSum A₀ R₁ Finset.univ ≤ ε * (n : ℝ) ^ 2 := by
      calc rectSum A₀ R₁ Finset.univ ≤ ∑ _i ∈ R₁, ∑ _j : V₀, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA₀_bool.le_one i j
        _ = (R₁.card : ℝ) * n := by simp [n]
        _ ≤ (ε * n) * n := mul_le_mul_of_nonneg_right hR₁c hn_pos.le
        _ = ε * (n : ℝ) ^ 2 := by ring
    have hdel2 : rectSum A₀ U₁ R₂ ≤ ε * (n : ℝ) ^ 2 := by
      calc rectSum A₀ U₁ R₂ ≤ ∑ _i ∈ U₁, ∑ _j ∈ R₂, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA₀_bool.le_one i j
        _ = (U₁.card : ℝ) * R₂.card := by simp
        _ ≤ (n : ℝ) * (ε * n) := mul_le_mul
            (by exact_mod_cast (Finset.card_le_univ U₁).trans_eq (Fintype.card_coe V₀))
            hR₂c (Nat.cast_nonneg _) hn_pos.le
        _ = ε * (n : ℝ) ^ 2 := by ring
    have h2εn : 2 * (ε * (n : ℝ) ^ 2) ≤ (m : ℝ) / 2 := by
      calc 2 * (ε * (n : ℝ) ^ 2) ≤ 2 * (ε * (36 * α ^ 2 * m)) := by
            nlinarith [mul_le_mul_of_nonneg_left hnsq_le hε0.le]
        _ = (m : ℝ) / 2 := by simp only [ε]; field_simp [hα.ne']; ring
    linarith
  -- Step 3: Sparsify `N = J - A₀[U₁ × U₂]` and apply `thm_all_zero_rect` to get `K_{t, t}` in `G`.
  let N : Matrix U₁ U₂ ℝ := onesMatrix U₁ U₂ - A₀.submatrix (fun i : U₁ ↦ i.1) (fun j : U₂ ↦ j.1)
  have hN_bool : IsBooleanMatrix N := fun i j ↦ by
    rcases hA₀_bool i.1 j.1 with h | h <;> simp [N, h]
  set γ : ℝ := 5885 * α ^ 3
  have hγ_pos : 0 < γ := by positivity
  have hγN : gamma2 N ≤ γ := by
    have h1 : (1 : ℝ) ≤ 125 * α ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) hα_ge 3; linarith
    have heqJ : onesMatrix U₁ U₂ = Matrix.of fun _ _ ↦ (1 : ℝ) := by ext; simp
    have hJ : gamma2 (onesMatrix U₁ U₂) ≤ 1 := heqJ ▸ gamma2_ones_le_one
    have hsub := gamma2_sub_le (onesMatrix U₁ U₂)
      (A₀.submatrix (fun i : U₁ ↦ i.1) (fun j : U₂ ↦ j.1))
    simp only [γ]; linarith
  let ε' : ℝ := 1 / (37 * α ^ 2)
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 / 2 := by
    simp only [ε']; rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  have hpN : matrixDensity N ≤ 1 - ε' := by
    have hone : oneCount N = (U₁.card : ℝ) * U₂.card - rectSum A₀ U₁ U₂ := by
      simp only [oneCount_eq_sum, N, Matrix.sub_apply, onesMatrix_apply, Matrix.submatrix_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_one, rectSum_eq_sum]
      congr 1
      rw [Finset.sum_coe_sort U₁ (fun x ↦ ∑ y : U₂, A₀ x y)]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_coe_sort U₂ (fun y ↦ A₀ x y)
    have hprod_le : (U₁.card : ℝ) * U₂.card ≤ 36 * α ^ 2 * (m : ℝ) := by
      have h1 : (U₁.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_univ U₁).trans_eq (Fintype.card_coe V₀)
      have h2 : (U₂.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_univ U₂).trans_eq (Fintype.card_coe V₀)
      exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) hn_pos.le).trans (by rwa [← sq])
    have hdens_ge : ε' ≤ rectSum A₀ U₁ U₂ / ((U₁.card : ℝ) * U₂.card) := by
      rw [le_div_iff₀ (mul_pos hU₁_pos hU₂_pos)]
      calc ε' * ((U₁.card : ℝ) * U₂.card) ≤ ε' * (36 * α ^ 2 * m) :=
            mul_le_mul_of_nonneg_left hprod_le hε'0.le
        _ = (36 / 37 : ℝ) * m := by simp only [ε']; field_simp [hα.ne']
        _ ≤ (m : ℝ) := by linarith
        _ ≤ rectSum A₀ U₁ U₂ := hrect_ge
    rw [matrixDensity_eq_div, Fintype.card_coe, Fintype.card_coe, hone, sub_div,
      div_self (mul_pos hU₁_pos hU₂_pos).ne']
    linarith
  obtain ⟨S₁, T₁, hS₁c, hT₁c, hrow₁, _⟩ :=
    lemma_sparsifying hN_bool hγ_pos hε'0 hε'1 (δ := 1 / 4) (by norm_num) (by norm_num) hγN hpN
  rw [Fintype.card_coe] at hS₁c hT₁c
  have hS₁pos : (0 : ℝ) < S₁.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hU₁_pos) hS₁c
  have hT₁pos : (0 : ℝ) < T₁.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hU₂_pos) hT₁c
  have hp₁ : matrixDensity (N.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1)) ≤ 1 / 2 := by
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
      div_le_iff₀ (mul_pos hS₁pos hT₁pos)]
    have h1 : rectSum N S₁ T₁ ≤ (S₁.card : ℝ) * ((1 / 4 : ℝ) * T₁.card) := by
      simpa [rectSum_eq_sum] using Finset.sum_le_card_nsmul S₁ (fun i ↦ ∑ j ∈ T₁, N i j) _ hrow₁
    linarith [mul_pos hS₁pos hT₁pos]
  obtain ⟨A₂, B₂, hA₂c, hB₂c, hzero⟩ :=
    thm_all_zero_rect (hN_bool.submatrix _ _) ((gamma2_submatrix_le N _ _).trans hγN) hp₁
  rw [Fintype.card_coe] at hA₂c hB₂c
  let fX : S₁ → V := fun x ↦ x.1.1.1
  let fY : T₁ → V := fun y ↦ y.1.1.1
  have hfX : Function.Injective fX := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.ext h))
  have hfY : Function.Injective fY := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.ext h))
  let X₀ : Finset V := A₂.image fX
  let Y₀ : Finset V := B₂.image fY
  have hadj₀ : ∀ x ∈ X₀, ∀ y ∈ Y₀, G.Adj x y := fun x hx y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have h0 : N a.1 b.1 = 0 := hzero a ha b hb
    simp only [N, A₀, Matrix.sub_apply, onesMatrix_apply, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply] at h0
    by_contra hnadj
    have hnadj₀ : ¬ G₀.Adj a.1.1 b.1.1 := hnadj
    simp [hnadj₀] at h0
  let t : ℕ := min X₀.card Y₀.card
  obtain ⟨X, hXX₀, hXc⟩ := Finset.exists_subset_card_eq (min_le_left X₀.card Y₀.card)
  obtain ⟨Y, hYY₀, hYc⟩ := Finset.exists_subset_card_eq (min_le_right X₀.card Y₀.card)
  have hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := fun x hx y hy ↦ hadj₀ x (hXX₀ hx) y (hYY₀ hy)
  have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy ↦
    G.loopless.irrefl x (hcomp x hx x hy)
  set C₁ : ℝ := allZeroConst * (5885 : ℝ) ^ 3 + 403000000 * sparsifyingConst
  have ht_ge : (2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ) ≤ (t : ℝ) := by
    have hpow : (2 : ℝ) ^ (-(C₁ * α ^ 9)) ≤
        (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (1 / 4 : ℝ) ^ (sparsifyingConst * γ / ε' ^ 2) := by
      have h4 : (1 / 4 : ℝ) ^ (sparsifyingConst * γ / ε' ^ 2) =
          (2 : ℝ) ^ (-(2 * sparsifyingConst * 5885 * 37 ^ 2 * α ^ 7)) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num, ← Real.rpow_mul two_pos.le]
        congr 1; simp only [γ, ε']; field_simp [hα.ne']
      rw [h4, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hα79 : α ^ 7 ≤ 25 * α ^ 9 := by
        have h25 : (1 : ℝ) ≤ 25 * α ^ 2 := by linarith [hα2_ge]
        calc α ^ 7 = 1 * α ^ 7 := (one_mul _).symm
          _ ≤ (25 * α ^ 2) * α ^ 7 := mul_le_mul_of_nonneg_right h25 (pow_nonneg hα.le 7)
          _ = 25 * α ^ 9 := by ring
      have hsp_le : 2 * sparsifyingConst * 5885 * 37 ^ 2 * α ^ 7 ≤
          403000000 * sparsifyingConst * α ^ 9 := by
        have hCsp : 0 ≤ sparsifyingConst := sparsifyingConst_pos.le
        calc 2 * sparsifyingConst * 5885 * 37 ^ 2 * α ^ 7
            = (16113130 * sparsifyingConst) * α ^ 7 := by ring
          _ ≤ (16113130 * sparsifyingConst) * (25 * α ^ 9) :=
              mul_le_mul_of_nonneg_left hα79 (mul_nonneg (by norm_num) hCsp)
          _ = 402828250 * sparsifyingConst * α ^ 9 := by ring
          _ ≤ 403000000 * sparsifyingConst * α ^ 9 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hCsp) (pow_nonneg hα.le 9)
      have hγ3 : allZeroConst * γ ^ 3 = allZeroConst * (5885 : ℝ) ^ 3 * α ^ 9 := by
        simp only [γ]; ring
      have hsum_le : allZeroConst * γ ^ 3 + 2 * sparsifyingConst * 5885 * 37 ^ 2 * α ^ 7 ≤
          C₁ * α ^ 9 := by
        rw [hγ3, show C₁ * α ^ 9 = allZeroConst * (5885 : ℝ) ^ 3 * α ^ 9 +
          403000000 * sparsifyingConst * α ^ 9 by simp only [C₁]; ring]
        exact add_le_add_right hsp_le _
      linarith
    have hX₀ : (2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ) ≤ (X₀.card : ℝ) := by
      rw [Finset.card_image_of_injective _ hfX]
      calc (2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ)
          ≤ (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) *
              ((1 / 4 : ℝ) ^ (sparsifyingConst * γ / ε' ^ 2) * (U₁.card : ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul hpow hU₁_sqrtm hsqrtm.le (by positivity)
        _ ≤ (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (S₁.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS₁c (by positivity)
        _ ≤ (A₂.card : ℝ) := hA₂c
    have hY₀ : (2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ) ≤ (Y₀.card : ℝ) := by
      rw [Finset.card_image_of_injective _ hfY]
      calc (2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ)
          ≤ (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) *
              ((1 / 4 : ℝ) ^ (sparsifyingConst * γ / ε' ^ 2) * (U₂.card : ℝ)) := by
            rw [← mul_assoc]; exact mul_le_mul hpow hU₂_sqrtm hsqrtm.le (by positivity)
        _ ≤ (2 : ℝ) ^ (-(allZeroConst * γ ^ 3)) * (T₁.card : ℝ) :=
            mul_le_mul_of_nonneg_left hT₁c (by positivity)
        _ ≤ (B₂.card : ℝ) := hB₂c
    simp only [t, Nat.cast_min]; exact le_min hX₀ hY₀
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_ge
  have ht_le : (t : ℝ) ≤ 6 * α * √(m : ℝ) := by
    have hXV₀ : X ⊆ V₀ := fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hXX₀ hx); exact a.1.1.2
    exact (show (t : ℝ) ≤ (n : ℝ) by exact_mod_cast hXc ▸ Finset.card_le_card hXV₀).trans hn_le
  exact ⟨hα_ge, X, Y, t, hdisj, hXc, hYc, hcomp, ht_ge, ht_le⟩

/-- **Theorem 8.1 (`thm:main_maxcut`, Inverse Theorem for MaxCut — surplus form)**: there exists an
absolute constant `C > 0` (`maxCutInverseConst`) such that for every `α > 0` and every finite simple
graph `G` with `m = |E(G)|` edges satisfying `cutSurplus G ≤ α * √m`, `G` contains a clique `K` of
size at least `2^{-C α^9} * √m`. -/
theorem thm_main_maxcut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 0 < α) (hsp : cutSurplus G ≤ α * √(G.edgeFinset.card : ℝ)) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧
      (2 : ℝ) ^ (-(maxCutInverseConst * α ^ 9)) * √(G.edgeFinset.card : ℝ) ≤ (K.card : ℝ) := by
  classical
  set m : ℕ := G.edgeFinset.card
  by_cases hm0 : m = 0
  · exact ⟨∅, by simp, by simp [hm0]⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hsqrtm : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set C₁ : ℝ := allZeroConst * (5885 : ℝ) ^ 3 + 403000000 * sparsifyingConst
  obtain ⟨hα_ge, X, Y, t, hdisj, hXc, hYc, hcomp, ht_ge, ht_le⟩ :=
    exists_complete_bipartite_of_cutSurplus_le G hα hm0 hsp
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by positivity) ht_ge
  -- Bound complement edges in `G[X]` by `2 * α * √m` and apply Turán's theorem (Thm 3.1)!
  have hcompl_le : ((G.induce (X : Set V))ᶜ.edgeFinset.card : ℝ) ≤ 2 * α * √(m : ℝ) :=
    (card_compl_edges_le_two_mul_cutSurplus G hdisj hXc hYc hcomp).trans (by linarith)
  let d : ℝ := 4 * α * √(m : ℝ) / (t : ℝ)
  have havg : 2 * ((G.induce (X : Set V))ᶜ.edgeFinset.card : ℝ) ≤ d * (Fintype.card X : ℝ) := by
    rw [Fintype.card_coe, hXc]; simp only [d]
    rw [div_mul_cancel₀ _ ht_pos.ne']; linarith
  obtain ⟨K₀, hK₀_cliq, hK₀_card⟩ := thm_turan (G.induce (X : Set V)) (by positivity) havg
  let K : Finset V := K₀.image Subtype.val
  refine ⟨K, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hK₀_cliq ha hb fun h ↦ hxy (congrArg Subtype.val h)
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hK₀_card' : (t : ℝ) / (d + 1) ≤ (K₀.card : ℝ) := by simpa [hXc] using hK₀_card
    have hturan_eq : (t : ℝ) / (d + 1) = (t : ℝ) ^ 2 / (4 * α * √(m : ℝ) + (t : ℝ)) := by
      simp only [d]; field_simp [ht_pos.ne']
    have hdenom : 4 * α * √(m : ℝ) + (t : ℝ) ≤ 10 * α * √(m : ℝ) := by linarith
    have h10α : 10 * α ≤ (2 : ℝ) ^ (20000000 * α ^ 9) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at h; linarith
      have hα19 : α ≤ 390625 * α ^ 9 := by
        have h8 : (1 : ℝ) / 390625 ≤ α ^ 8 :=
          (show (1 : ℝ) / 390625 = ((1 : ℝ) / 5) ^ 8 by norm_num) ▸
            pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) hα_ge 8
        calc α = 1 * α := (one_mul _).symm
          _ ≤ (390625 * α ^ 8) * α := mul_le_mul_of_nonneg_right (by linarith) hα.le
          _ = 390625 * α ^ 9 := by ring
      have hle : 10 * α ≤ 20000000 * α ^ 9 * Real.log 2 := by
        calc 10 * α ≤ 10 * (390625 * α ^ 9) := mul_le_mul_of_nonneg_left hα19 (by norm_num)
          _ ≤ 20000000 * α ^ 9 * (1 / 2) := by
              have := pow_nonneg hα.le 9; linarith
          _ ≤ 20000000 * α ^ 9 * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2 (by positivity)
      calc 10 * α ≤ Real.exp (20000000 * α ^ 9 * Real.log 2) := by
            linarith [Real.add_one_le_exp (20000000 * α ^ 9 * Real.log 2)]
        _ = (2 : ℝ) ^ (20000000 * α ^ 9) := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
    have hinv : (2 : ℝ) ^ (-(20000000 * α ^ 9)) ≤ 1 / (10 * α) := by
      rw [Real.rpow_neg two_pos.le, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h10α
    calc (2 : ℝ) ^ (-(maxCutInverseConst * α ^ 9)) * √(m : ℝ)
        = ((2 : ℝ) ^ (-(C₁ * α ^ 9)) * √(m : ℝ)) ^ 2 *
            ((2 : ℝ) ^ (-(20000000 * α ^ 9)) / √(m : ℝ)) := by
          have hrw : (2 : ℝ) ^ (-(maxCutInverseConst * α ^ 9)) =
              ((2 : ℝ) ^ (-(C₁ * α ^ 9))) ^ 2 * (2 : ℝ) ^ (-(20000000 * α ^ 9)) := by
            rw [sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; unfold maxCutInverseConst; simp only [C₁]; ring
          rw [hrw, mul_pow, Real.sq_sqrt hm_pos.le]
          have hsq := Real.sq_sqrt hm_pos.le
          field_simp [hsqrtm.ne']; linarith
      _ ≤ (t : ℝ) ^ 2 * ((1 / (10 * α)) / √(m : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) ht_ge 2)
            (div_le_div_of_nonneg_right hinv hsqrtm.le) (by positivity) (sq_nonneg _)
      _ = (t : ℝ) ^ 2 / (10 * α * √(m : ℝ)) := by field_simp [hα.ne', hsqrtm.ne']
      _ ≤ (t : ℝ) ^ 2 / (4 * α * √(m : ℝ) + (t : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hdenom
      _ = (t : ℝ) / (d + 1) := hturan_eq.symm
      _ ≤ (K₀.card : ℝ) := hK₀_card'

/-- **Theorem 1.7 (`thm:main_MaxCut`, Inverse Theorem for MaxCut)**: there exists an absolute
constant `C > 0` (`maxCutInverseConst`) such that for every `α > 0` and every finite simple graph
`G` with `m = |E(G)|` edges containing no cut `S ⊆ V` of size larger than `m / 2 + α * √m`, `G`
contains a clique `K` of size at least `2^{-C α^9} * √m`. -/
theorem thm_main_MaxCut [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 0 < α)
    (hnocut : ∀ (S : Finset V) [DecidablePred (· ∈ S)],
      (cutCard G (fun v ↦ decide (v ∈ S)) : ℝ) ≤
        (G.edgeFinset.card : ℝ) / 2 + α * √(G.edgeFinset.card : ℝ)) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧
      (2 : ℝ) ^ (-(maxCutInverseConst * α ^ 9)) * √(G.edgeFinset.card : ℝ) ≤ (K.card : ℝ) := by
  classical
  refine thm_main_maxcut G hα ?_
  obtain ⟨side, hside⟩ := exists_side_sum_edgeCutSign_eq G
  rw [← two_mul_cutCard_sub_card_edges] at hside
  let S : Finset V := Finset.univ.filter fun v ↦ side v = true
  have hS : (fun v ↦ decide (v ∈ S)) = side := funext fun v ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; cases side v <;> rfl
  have hle := hnocut S
  rw [hS] at hle
  linarith

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Joint non-vacuity of `thm_mono_rectangle` (Theorem 1.1) on the non-constant `4 × 4` block
Boolean matrix `(i.1 < 2 ∧ j.1 < 2)`, which has both `0` and `1` entries and `γ₂ ≤ 1`. -/
theorem nonvacuity_thm_mono_rectangle :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      IsBooleanMatrix M ∧ (∃ i j, M i j = 0) ∧ (∃ i j, M i j = 1) ∧ gamma2 M ≤ 1 ∧
      ∃ (A B : Finset (Fin 4)) (b : ℝ),
        (b = 0 ∨ b = 1) ∧
        (2 : ℝ) ^ (-(monoRectConst * (1 : ℝ) ^ 3)) * 4 ≤ (A.card : ℝ) ∧
        (2 : ℝ) ^ (-(monoRectConst * (1 : ℝ) ^ 3)) * 4 ≤ (B.card : ℝ) ∧
        ∀ i ∈ A, ∀ j ∈ B, M i j = b := by
  let u : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 < 2 then 1 else 0
  let v : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦ if j.1 < 2 then 1 else 0
  let M : Matrix (Fin 4) (Fin 4) ℝ := u * v
  have hbool : IsBooleanMatrix M := fun i j ↦ by
    simp only [M, u, v, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply]
    split_ifs <;> simp
  have hγ : gamma2 M ≤ 1 := by
    have hu : rowL2Norm u ≤ 1 := (rowL2Norm_le_iff zero_le_one).mpr fun i ↦ by
      simp only [u, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
      split_ifs <;> simp
    have hv : colL2Norm v ≤ 1 := (colL2Norm_le_iff zero_le_one).mpr fun j ↦ by
      simp only [v, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
      split_ifs <;> simp
    exact (gamma2_le_of_factorization u v rfl).trans
      ((mul_le_mul hu hv (colL2Norm_nonneg v) zero_le_one).trans_eq (one_mul 1))
  obtain ⟨A, B, hAc, hBc, hmono⟩ := thm_mono_rectangle hbool hγ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hAc hBc
  rcases hmono with h0 | h1
  · refine ⟨M, hbool, ⟨0, 2, ?_⟩, ⟨0, 1, ?_⟩, hγ, A, B, 0, Or.inl rfl, hAc, hBc, h0⟩ <;>
      simp [M, u, v, Matrix.mul_apply]
  · refine ⟨M, hbool, ⟨0, 2, ?_⟩, ⟨0, 1, ?_⟩, hγ, A, B, 1, Or.inr rfl, hAc, hBc, h1⟩ <;>
      simp [M, u, v, Matrix.mul_apply]

/-- Joint non-vacuity of `thm_main_MaxCut` (Theorem 1.7) and `thm_main_maxcut` (Theorem 8.1) on the
complete graph `K_4` (4 vertices, 6 edges, maximum cut 4, surplus `1 ≤ √6`), extracting a positive-
sized clique under standard Lean axioms. -/
theorem nonvacuity_thm_main_MaxCut :
    let G : SimpleGraph (Fin 4) := ⊤
    0 < G.edgeFinset.card ∧
    (∀ (S : Finset (Fin 4)) [DecidablePred (· ∈ S)],
      (cutCard G (fun v ↦ decide (v ∈ S)) : ℝ) ≤
        (G.edgeFinset.card : ℝ) / 2 + 1 * √(G.edgeFinset.card : ℝ)) ∧
    ∃ K : Finset (Fin 4), G.IsClique (K : Set (Fin 4)) ∧
      (2 : ℝ) ^ (-(maxCutInverseConst * (1 : ℝ) ^ 9)) * √(G.edgeFinset.card : ℝ) ≤
        (K.card : ℝ) := by
  intro G
  have hm : G.edgeFinset.card = 6 := by decide
  have hcut : ∀ (S : Finset (Fin 4)) [DecidablePred (· ∈ S)],
      (cutCard G (fun v ↦ decide (v ∈ S)) : ℝ) ≤
        (G.edgeFinset.card : ℝ) / 2 + 1 * √(G.edgeFinset.card : ℝ) := by
    intro S _
    classical
    have hconvert : cutCard G (fun v ↦ decide (v ∈ S)) =
        ((S ×ˢ Sᶜ).filter fun p : Fin 4 × Fin 4 ↦ G.Adj p.1 p.2).card := by
      convert cutCard_decide_mem G S
    have hle4 : cutCard G (fun v ↦ decide (v ∈ S)) ≤ 4 := by
      rw [hconvert]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
      have : S.card ≤ 4 := S.card_le_univ.trans_eq (Fintype.card_fin 4)
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 by omega) with
        h | h | h | h | h <;> rw [h] <;> omega
    have h4 : (cutCard G (fun v ↦ decide (v ∈ S)) : ℝ) ≤ 4 := by exact_mod_cast hle4
    have hsqrt6 : (2 : ℝ) ≤ √(6 : ℝ) := by
      rw [← Real.sqrt_sq two_pos.le]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [hm]; push_cast; linarith
  exact ⟨by omega, hcut, thm_main_MaxCut G one_pos hcut⟩

/-- Joint non-vacuity of `thm_main_maxcut` (Theorem 8.1) on a non-clique 4-vertex graph (the
4-cycle `C_4`, with 4 edges, non-adjacent pairs, and surplus `2 = 1 * √4`). -/
theorem nonvacuity_thm_main_maxcut_nonclique :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      0 < G.edgeFinset.card ∧ (∃ u v : Fin 4, u ≠ v ∧ ¬ G.Adj u v) ∧
      cutSurplus G ≤ 1 * √(G.edgeFinset.card : ℝ) ∧
      ∃ K : Finset (Fin 4), G.IsClique (K : Set (Fin 4)) ∧ 1 ≤ K.card ∧
        (2 : ℝ) ^ (-(maxCutInverseConst * (1 : ℝ) ^ 9)) * √(G.edgeFinset.card : ℝ) ≤
          (K.card : ℝ) := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v ↦ (u.1 + 1) % 4 = v.1
  classical
  have hm : G.edgeFinset.card = 4 := by
    have h2 := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ u : Fin 4, G.degree u = 2 := by
      intro u; rw [← G.card_neighborFinset_eq_degree u]
      fin_cases u <;>
        exact (show (G.neighborFinset _).card = 2 by
          rw [show G.neighborFinset _ = _ from rfl]; decide)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hsp : cutSurplus G ≤ 1 * √(G.edgeFinset.card : ℝ) := by
    obtain ⟨side, hside⟩ := exists_side_sum_edgeCutSign_eq G
    have hle : (∑ e ∈ G.edgeFinset, edgeCutSign side e) ≤ (G.edgeFinset.card : ℝ) := by
      simpa using Finset.sum_le_card_nsmul G.edgeFinset (edgeCutSign side) (1 : ℝ) fun e _ ↦
        Sym2.inductionOn e fun u v ↦ by simp only [edgeCutSign_mk]; split_ifs <;> norm_num
    rw [hm] at hle ⊢
    have hs4 : √((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    rw [hs4]; push_cast at hle; linarith
  obtain ⟨K, hKcliq, hKcard⟩ := thm_main_maxcut G one_pos hsp
  have hKpos : 0 < (K.card : ℝ) := lt_of_lt_of_le (by rw [hm]; positivity) hKcard
  have hK1 : 1 ≤ K.card := Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at hKpos
  refine ⟨G, inferInstance, by omega, ⟨0, 2, by decide, ?_⟩, hsp, K, hKcliq, hK1, hKcard⟩
  simp [G, SimpleGraph.fromRel_adj]

end Papers.arxiv_2506_23989
