module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_21367.CleanupHelpers
public import Papers.arxiv_2505_21367.DegreeToBroom
public import Papers.arxiv_2505_21367.LovaszLocalLemma
public import Papers.arxiv_2505_21367.TypedBroom

import Mathlib.Tactic

/-!
# High-In-Degree Broom Subdigraphs and the Section 2 Clean-Up Lemma (Lemmas 2.6 and 2.11)

This module proves the probabilistic root-refinement lemma (**Lemma 2.6**, `main.tex` L186–L214)
and combines it with **Lemma 2.10**
(`exists_typed_broomDigraph_subgraph`) to establish the culminating clean-up statement of Section 2
(**Lemma 2.11**, `main.tex` L248–L253):

1. **Lemma 2.6** (`exists_highInDegree_broomDigraph_subgraph`): for `k ≥ 1` and
   `max ((4 * k) ^ 6) (5 * 10 ^ 12) ≤ d`, every finite `(k, d)`-broom digraph `(D, R)` contains a
   `(k, ⌊d^{1/(7k)}⌋)`-broom subdigraph `(D', R')` with `R' ⊆ R` such that every `r ∈ R'` satisfies
   `d^{1/10} ≤ D.inDegree r`.
2. **Lemma 2.11** (`exists_typed_highInDegree_broomDigraph_subgraph`): for `k ≥ 1` and
   `10 ^ (13 * k ^ 3) ≤ d`, every finite `(k, d)`-broom digraph `(D, R)` contains a `k`-typed
   `(k, ⌈d^{1/(8k)}⌉)`-broom subdigraph `(D', R')` with `R' ⊆ R` such that every `r ∈ R'` satisfies
   `d^{1/10} ≤ D.inDegree r`.

## Main declarations

- `Papers.arxiv_2505_21367.exists_highInDegree_broomDigraph_subgraph`
- `Papers.arxiv_2505_21367.exists_typed_highInDegree_broomDigraph_subgraph`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Lemma `\label{lem: lovasz trick}` (L186–L214).
  - Lemma `\label{Clean-up}` (L248–L253).

## Formalization Notes

- In the proof of Lemma 2.6 (`main.tex` L208–L209), applying Lemma 2.5 directly to `S_r` implicitly
  assumes `r ∉ L_r` so that `d_{S_r}^+(r) ≥ d'`. When `r ∈ L_r`, `V(S_r) = {r}` has
  `d_{S_r}^+(r) = 0`, which is handled directly in `exists_highInDegree_broomDigraph_subgraph` by
  selecting a height-`1` star of `m` out-neighbors of `r` in `R' \ {r}`; the statement of Lemma 2.6
  holds unchanged.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Relation

namespace Papers.arxiv_2505_21367

section HighInDegreeAndCleanup

/-- **Lemma 2.6** (`\label{lem: lovasz trick}`, `main.tex` L186–L214): Let `k, d ≥ 1` satisfy
`max ((4 * k) ^ 6) (5 * 10 ^ 12) ≤ d`, and let `D` be a finite `(k, d)`-broom digraph with root set
`R`. Then there exist a subdigraph `D' : D.Subgraph` and a root subset `R' ⊆ R` (`R' ⊆ D'.verts`)
such that `(D'.coe, {x : D'.verts | x.1 ∈ R'})` is a `(k, ⌊d^{1/(7k)}⌋)`-broom digraph and every
`r ∈ R'` satisfies `d^{1/10} ≤ D.inDegree r`. -/
theorem exists_highInDegree_broomDigraph_subgraph {V : Type*} [Fintype V] {D : Digraph V}
    {R : Set V} {k d : ℕ} (hk : 1 ≤ k) (hd : max ((4 * k) ^ 6) (5 * 10 ^ 12) ≤ d)
    (hBD : IsBroomDigraph D R k d) :
    ∃ D' : D.Subgraph, ∃ R' : Set V,
      R' ⊆ R ∧ R' ⊆ D'.verts ∧
      IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R'} k
        ⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊ ∧
      ∀ r ∈ R', (d : ℝ) ^ (1 / 10 : ℝ) ≤ (D.inDegree r : ℝ) := by
  classical
  have hd_5e12 : 5 * 10 ^ 12 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : 1 ≤ d := by omega
  -- Unpack structural facts about `(D, R)`: looplessness, `δ^+(D) ≥ 1`, indegree `≤ 1` outside `R`,
  -- and incoming arcs to `R` start in `U := {u | D.outDegree u = d}`!
  let U : Set V := {u : V | D.outDegree u = d}
  let W : Set V := {w : V | w ∈ R ∧ (D.inDegree w : ℝ) < (d : ℝ) ^ (1 / 10 : ℝ)}
  have hR_sub_U : R ⊆ U := fun r hr ↦
    hBD.outDegree_eq_of_arrowWalk_le hr (TauCeti.ArrowWalk.nil r) (Nat.zero_le k)
  have hadj_R_mem_U : ∀ {u v : V}, D.Adj u v → v ∈ R → u ∈ U := fun huv hvR ↦
    hBD.outDegree_eq_of_arrowWalk_le hvR
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _) ⟨huv⟩) hk
  have hR_ne : R.Nonempty := (isBroomDigraph_iff.mp hBD).1
  have hloop_D : D.IsLoopless := hBD.isLoopless
  have hout_pos_D : ∀ x : V, 1 ≤ D.outDegree x := by
    intro x
    have hns : ¬ D.IsSink x := hBD.not_isSink x
    rw [Digraph.isSink_iff] at hns; push Not at hns
    obtain ⟨y, hxy⟩ := hns
    rw [Digraph.outDegree_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hxy⟩
  have hin_sub_outside_R : ∀ v : V, v ∉ R → (D.inNeighborSet v).Subsingleton :=
    fun v ↦ hBD.inNeighborSet_subsingleton_of_notMem
  -- Step 1: Set up the product Bernoulli space on `E := {e : V × V // e.1 ∈ U ∧ D.Adj e.1 e.2}`
  -- with probability `q := d^{-2/3}` and apply Lemma 2.4 (`lovasz_local_lemma`)!
  let E := {e : V × V // e.1 ∈ U ∧ D.Adj e.1 e.2}
  let q : ℝ := (d : ℝ) ^ (-2 / 3 : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd_pos) (by norm_num)
  let μ := bernoulliProdMeasure E q
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliProdMeasure hq0 hq1
  let Idx := {u : V // u ∈ U} ⊕ {w : V // w ∈ W}
  let nIdx : ℕ := Fintype.card Idx
  let eIdx : Fin nIdx ≃ Idx := (Fintype.equivFin Idx).symm
  let coords : Idx → Finset E := fun idx ↦ match idx with
    | .inl u => Finset.univ.filter fun e : E ↦ e.1.1 = u.1
    | .inr w => Finset.univ.filter fun e : E ↦ e.1.2 = w.1
  have hcoords_inl_card : ∀ u : {u : V // u ∈ U}, (coords (.inl u)).card = d := by
    intro u
    have hbij : (coords (.inl u)).card = (D.outNeighborSet u.1).toFinset.card := by
      refine Finset.card_bij (fun e _ ↦ e.1.2)
        (fun e he ↦ by
          have he' := (Finset.mem_filter.mp he).2
          exact Set.mem_toFinset.mpr (he' ▸ e.2.2))
        (fun e₁ he₁ e₂ he₂ h2 ↦ by
          have h11 : e₁.1.1 = u.1 := (Finset.mem_filter.mp he₁).2
          have h12 : e₂.1.1 = u.1 := (Finset.mem_filter.mp he₂).2
          exact Subtype.ext (Prod.ext (h11.trans h12.symm) h2))
        (fun y hy ↦ ⟨⟨(u.1, y), u.2, Set.mem_toFinset.mp hy⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hbij, ← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def, u.2]
  have hcoords_inr_card : ∀ w : {w : V // w ∈ W}, (coords (.inr w)).card = D.inDegree w.1 := by
    intro w
    have hbij : (coords (.inr w)).card = (D.inNeighborSet w.1).toFinset.card := by
      refine Finset.card_bij (fun e _ ↦ e.1.1)
        (fun e he ↦ by
          have he' := (Finset.mem_filter.mp he).2
          exact Set.mem_toFinset.mpr (he' ▸ e.2.2))
        (fun e₁ he₁ e₂ he₂ h1 ↦ by
          have h21 : e₁.1.2 = w.1 := (Finset.mem_filter.mp he₁).2
          have h22 : e₂.1.2 = w.1 := (Finset.mem_filter.mp he₂).2
          exact Subtype.ext (Prod.ext h1 (h21.trans h22.symm)))
        (fun x hx ↦ by
          have hxw : D.Adj x w.1 := Set.mem_toFinset.mp hx
          exact ⟨⟨(x, w.1), hadj_R_mem_U hxw w.2.1, hxw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hbij, ← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.inDegree_def]
  let badIdx : Idx → Set (E → Bool) := fun idx ↦ match idx with
    | .inl u =>
      {ω : E → Bool |
        (((coords (.inl u)).filter fun e ↦ ω e = true).card : ℝ) ≤ (d : ℝ) * q / 2}
    | .inr w =>
      {ω : E → Bool | 2 ≤ ((coords (.inr w)).filter fun e ↦ ω e = true).card}
  have hdep_badIdx : ∀ idx : Idx, dependsOnlyOn (coords idx) (badIdx idx) := by
    rintro (u | w) <;> rw [dependsOnlyOn_iff] <;> intro ω₁ ω₂ hω
    · have hfeq : (coords (.inl u)).filter (fun e ↦ ω₁ e = true) =
          (coords (.inl u)).filter (fun e ↦ ω₂ e = true) :=
        Finset.filter_congr fun e he ↦ by rw [hω e he]
      simp only [badIdx, Set.mem_ofPred_eq, hfeq]
    · have hfeq : (coords (.inr w)).filter (fun e ↦ ω₁ e = true) =
          (coords (.inr w)).filter (fun e ↦ ω₂ e = true) :=
        Finset.filter_congr fun e he ↦ by rw [hω e he]
      simp only [badIdx, Set.mem_ofPred_eq, hfeq]
  let A : Fin nIdx → Set (E → Bool) := fun i ↦ badIdx (eIdx i)
  let G_dep : SimpleGraph (Fin nIdx) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ Disjoint (coords (eIdx i)) (coords (eIdx j))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd' ↦ h.2 hd'.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- Maximum degree of `G_dep` is at most `d`!
  have hG_dep_deg : ∀ i : Fin nIdx, G_dep.degree i ≤ d := by
    intro i
    rw [← G_dep.card_neighborFinset_eq_degree]
    have hshare : ∀ j : {j : Fin nIdx // j ∈ G_dep.neighborFinset i},
        ∃ e : E, e ∈ coords (eIdx i) ∧ e ∈ coords (eIdx j.1) := fun j ↦
      Finset.not_disjoint_iff.mp ((G_dep.mem_neighborFinset i j.1).mp j.2).2
    let toCoord : {j : Fin nIdx // j ∈ G_dep.neighborFinset i} →
        {e : E // e ∈ coords (eIdx i)} :=
      fun j ↦ ⟨(hshare j).choose, (hshare j).choose_spec.1⟩
    have hinj : Function.Injective toCoord := by
      intro j₁ j₂ heq
      have hne₁ : i ≠ j₁.1 := ((G_dep.mem_neighborFinset i j₁.1).mp j₁.2).1
      have hne₂ : i ≠ j₂.1 := ((G_dep.mem_neighborFinset i j₂.1).mp j₂.2).1
      let e := (toCoord j₁).1
      have hei : e ∈ coords (eIdx i) := (toCoord j₁).2
      have he₁ : e ∈ coords (eIdx j₁.1) := (hshare j₁).choose_spec.2
      have he₂ : e ∈ coords (eIdx j₂.1) := by
        have hv : (hshare j₁).choose = (hshare j₂).choose := congrArg Subtype.val heq
        dsimp only [e, toCoord]
        rw [hv]
        exact (hshare j₂).choose_spec.2
      apply Subtype.ext; apply eIdx.injective
      rcases hi : eIdx i with u₀ | w₀
      · rw [hi] at hei
        have hu₀ : e.1.1 = u₀.1 := (Finset.mem_filter.mp hei).2
        rcases hj₁ : eIdx j₁.1 with u₁ | w₁
        · exfalso; rw [hj₁] at he₁
          have hu₁ : u₁ = u₀ := Subtype.ext ((Finset.mem_filter.mp he₁).2.symm.trans hu₀)
          exact hne₁ (eIdx.injective (hi.trans (hu₁ ▸ hj₁.symm)))
        · rcases hj₂ : eIdx j₂.1 with u₂ | w₂
          · exfalso; rw [hj₂] at he₂
            have hu₂ : u₂ = u₀ := Subtype.ext ((Finset.mem_filter.mp he₂).2.symm.trans hu₀)
            exact hne₂ (eIdx.injective (hi.trans (hu₂ ▸ hj₂.symm)))
          · rw [hj₁] at he₁; rw [hj₂] at he₂
            have hw₁ : e.1.2 = w₁.1 := (Finset.mem_filter.mp he₁).2
            have hw₂ : e.1.2 = w₂.1 := (Finset.mem_filter.mp he₂).2
            exact congrArg Sum.inr (Subtype.ext (hw₁.symm.trans hw₂))
      · rw [hi] at hei
        have hw₀ : e.1.2 = w₀.1 := (Finset.mem_filter.mp hei).2
        rcases hj₁ : eIdx j₁.1 with u₁ | w₁
        · rcases hj₂ : eIdx j₂.1 with u₂ | w₂
          · rw [hj₁] at he₁; rw [hj₂] at he₂
            have hu₁ : e.1.1 = u₁.1 := (Finset.mem_filter.mp he₁).2
            have hu₂ : e.1.1 = u₂.1 := (Finset.mem_filter.mp he₂).2
            exact congrArg Sum.inl (Subtype.ext (hu₁.symm.trans hu₂))
          · exfalso; rw [hj₂] at he₂
            have hw₂ : w₂ = w₀ := Subtype.ext ((Finset.mem_filter.mp he₂).2.symm.trans hw₀)
            exact hne₂ (eIdx.injective (hi.trans (hw₂ ▸ hj₂.symm)))
        · exfalso; rw [hj₁] at he₁
          have hw₁ : w₁ = w₀ := Subtype.ext ((Finset.mem_filter.mp he₁).2.symm.trans hw₀)
          exact hne₁ (eIdx.injective (hi.trans (hw₁ ▸ hj₁.symm)))
    have hle_coord : (G_dep.neighborFinset i).card ≤ (coords (eIdx i)).card := by
      have h := Fintype.card_le_of_injective toCoord hinj
      rwa [Fintype.card_coe, Fintype.card_coe] at h
    refine hle_coord.trans ?_
    rcases hi : eIdx i with u | w
    · rw [hcoords_inl_card u]
    · rw [hcoords_inr_card w]
      have hlt_d : (D.inDegree w.1 : ℝ) ≤ (d : ℝ) :=
        (le_of_lt w.2.2).trans
          (Real.rpow_le_self_of_one_le (by exact_mod_cast hd_pos) (by norm_num))
      exact_mod_cast hlt_d
  let p : ℝ := 1 / (Real.exp 1 * (d : ℝ))
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hdq_eq : (d : ℝ) * q = (d : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [q]
    nth_rw 1 [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd_pos_real]
    congr 1; norm_num
  have hprob : ∀ i : Fin nIdx, (μ (A i)).toReal ≤ p := by
    intro i
    have hden_pos : (0 : ℝ) < Real.exp 1 * (d : ℝ) := by positivity
    dsimp only [A, p]
    rcases eIdx i with u | w
    · dsimp only [badIdx]
      have hcard_u : ((coords (.inl u)).card : ℝ) = (d : ℝ) := by
        exact_mod_cast hcoords_inl_card u
      rw [← hcard_u]
      have hch := bernoulliProdMeasure_count_le_half_le hq0 hq1 (coords (.inl u))
      refine hch.trans ?_
      rw [hcard_u, le_div_iff₀ hden_pos]
      have hexp_eq : -(d : ℝ) * q / 8 = -(d : ℝ) ^ (1 / 3 : ℝ) / 8 := by linarith [hdq_eq]
      rw [hexp_eq]
      have h1 := lll_exp_term_le_one hd_5e12
      linarith
    · dsimp only [badIdx]
      have hpair := bernoulliProdMeasure_two_le_count_le hq0 hq1 (coords (.inr w))
      refine hpair.trans ?_
      rw [hcoords_inr_card w, le_div_iff₀ hden_pos]
      have h1 := lll_pair_term_le_one hd_5e12 w.2.2
      dsimp only [q]
      linarith
  have hindep : ∀ i : Fin nIdx, Indep (MeasurableSpace.generateFrom {A i})
      (⨆ j ∈ {j : Fin nIdx | j ≠ i ∧ ¬ G_dep.Adj i j}, MeasurableSpace.generateFrom {A j}) μ := by
    intro i
    let J : Finset E :=
      (Finset.univ.filter fun j : Fin nIdx ↦ j ≠ i ∧ ¬ G_dep.Adj i j).biUnion
        (fun j ↦ coords (eIdx j))
    have hdisj : Disjoint (coords (eIdx i)) J := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      obtain ⟨_, ⟨hne, hna⟩⟩ := Finset.mem_filter.mp hj
      by_contra hnd
      exact hna ⟨hne.symm, hnd⟩
    have hm₁ : MeasurableSpace.generateFrom {A i} ≤ mDepends (coords (eIdx i)) :=
      generateFrom_le_mDepends (hdep_badIdx (eIdx i))
    have hm₂ : (⨆ j ∈ {j : Fin nIdx | j ≠ i ∧ ¬ G_dep.Adj i j},
        MeasurableSpace.generateFrom {A j}) ≤ mDepends J := by
      refine iSup₂_le fun j hj ↦ (generateFrom_le_mDepends (hdep_badIdx (eIdx j))).trans ?_
      exact mDepends_mono (Finset.subset_biUnion_of_mem (fun k ↦ coords (eIdx k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    have hind_m := indep_mDepends_bernoulliProdMeasure hq0 hq1 hdisj
    rw [Indep_iff] at hind_m ⊢
    exact fun s₁ s₂ hs₁ hs₂ ↦ hind_m s₁ s₂ (hm₁ s₁ hs₁) (hm₂ s₂ hs₂)
  have hepd : Real.exp 1 * p * (d : ℝ) ≤ 1 := by
    dsimp only [p]
    have hne_e : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hne_d : (d : ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have hpos_lll : 0 < μ (⋂ i : Fin nIdx, (A i)ᶜ) :=
    lovasz_local_lemma μ hd_pos A (fun i ↦ (Set.toFinite (A i)).measurableSet) G_dep
      hG_dep_deg hprob hindep hepd
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero (ne_of_gt hpos_lll)
  have hgood : ∀ idx : Idx, ω₀ ∉ badIdx idx := by
    intro idx hbad
    have hi := Set.mem_iInter.mp hω₀ (eIdx.symm idx)
    exact hi (by simpa [A] using hbad)
  -- Step 2: Instantiate the deterministic subdigraph `H ≤ D` (`main.tex` L194–L198)!
  let H : Digraph V :=
    { Adj := fun u v ↦ ∃ huv : D.Adj u v, ∀ hu : u ∈ U, ω₀ ⟨(u, v), hu, huv⟩ = true }
  have hH_le : H ≤ D := fun _ _ ⟨huv, _⟩ ↦ huv
  have hloop_H : H.IsLoopless := fun v ⟨hvv, _⟩ ↦ hloop_D v hvv
  have hout_H_U : ∀ u : V, u ∈ U → (d : ℝ) ^ (1 / 3 : ℝ) / 2 < (H.outDegree u : ℝ) := by
    intro u hu
    have hnot_bad := hgood (.inl ⟨u, hu⟩)
    simp only [badIdx, Set.mem_ofPred_eq, not_le] at hnot_bad
    have hcard_eq : ((coords (.inl ⟨u, hu⟩)).filter fun e ↦ ω₀ e = true).card = H.outDegree u := by
      have hnc : H.outDegree u = (H.outNeighborSet u).toFinset.card := by
        rw [Digraph.outDegree_def, ← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [hnc]
      refine Finset.card_bij (fun e _ ↦ e.1.2)
        (fun e he ↦ by
          obtain ⟨he_c, hw⟩ := Finset.mem_filter.mp he
          have heu : e.1.1 = u := (Finset.mem_filter.mp he_c).2
          refine Set.mem_toFinset.mpr ⟨heu ▸ e.2.2, fun hu' ↦ ?_⟩
          convert hw using 2
          ext <;> simp [heu])
        (fun e₁ he₁ e₂ he₂ h2 ↦ by
          have h11 : e₁.1.1 = u := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
          have h12 : e₂.1.1 = u := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
          exact Subtype.ext (Prod.ext (h11.trans h12.symm) h2))
        (fun y hy ↦ by
          obtain ⟨huy, hw⟩ := Set.mem_toFinset.mp hy
          exact ⟨⟨(u, y), hu, huy⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hw hu⟩, rfl⟩)
    rw [hcard_eq, hdq_eq] at hnot_bad
    exact hnot_bad
  have hout_H_pos : ∀ x : V, 1 ≤ H.outDegree x := by
    intro x
    by_cases hxU : x ∈ U
    · have hgt := hout_H_U x hxU
      have hpos : (0 : ℝ) < (H.outDegree x : ℝ) := lt_trans (by positivity) hgt
      have hpos_nat : 0 < H.outDegree x := by exact_mod_cast hpos
      omega
    · have heq : H.outNeighborSet x = D.outNeighborSet x := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, H]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hxU' ↦ (hxU hxU').elim⟩⟩
      rw [Digraph.outDegree_def, heq, ← Digraph.outDegree_def]
      exact hout_pos_D x
  have hin_H_W : ∀ w : V, w ∈ W → H.inDegree w ≤ 1 := by
    intro w hw
    have hnot_bad := hgood (.inr ⟨w, hw⟩)
    simp only [badIdx, Set.mem_ofPred_eq, not_le] at hnot_bad
    have hcard_eq : ((coords (.inr ⟨w, hw⟩)).filter fun e ↦ ω₀ e = true).card = H.inDegree w := by
      have hnc : H.inDegree w = (H.inNeighborSet w).toFinset.card := by
        rw [Digraph.inDegree_def, ← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [hnc]
      refine Finset.card_bij (fun e _ ↦ e.1.1)
        (fun e he ↦ by
          obtain ⟨he_c, hω⟩ := Finset.mem_filter.mp he
          have hew : e.1.2 = w := (Finset.mem_filter.mp he_c).2
          refine Set.mem_toFinset.mpr ⟨hew ▸ e.2.2, fun hxU ↦ ?_⟩
          convert hω using 2
          ext <;> simp [hew])
        (fun e₁ he₁ e₂ he₂ h1 ↦ by
          have h21 : e₁.1.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
          have h22 : e₂.1.2 = w := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
          exact Subtype.ext (Prod.ext h1 (h21.trans h22.symm)))
        (fun x hx ↦ by
          obtain ⟨hxw, hω⟩ := Set.mem_toFinset.mp hx
          have hxU : x ∈ U := hadj_R_mem_U hxw hw.1
          exact ⟨⟨(x, w), hxU, hxw⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hω hxU⟩, rfl⟩)
    omega
  -- Step 3: High-in-degree root set `R'` in `H` (`main.tex` L196–L199)!
  let R' : Set V := {v : V | 2 ≤ H.inDegree v}
  have hR'_sub_RW : R' ⊆ R \ W := by
    intro v hv
    have hv_ge2 : 2 ≤ H.inDegree v := hv
    refine ⟨?_, fun hvW ↦ by have := hin_H_W v hvW; omega⟩
    by_contra hvR
    have hsub : (H.inNeighborSet v).Subsingleton := fun a₁ ha₁ a₂ ha₂ ↦
      hin_sub_outside_R v hvR (hH_le ha₁) (hH_le ha₂)
    have hle1 : H.inDegree v ≤ 1 := by
      rw [Digraph.inDegree_def]
      by_contra hgt
      have h1lt : 1 < (H.inNeighborSet v).ncard := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h1lt
      exact hab (hsub ha hb)
    omega
  have hR'_sub_R : R' ⊆ R := fun _ hv ↦ (hR'_sub_RW hv).1
  have hR'_high : ∀ r ∈ R', (d : ℝ) ^ (1 / 10 : ℝ) ≤ (D.inDegree r : ℝ) := by
    intro r hr
    have hr_notW : r ∉ W := (hR'_sub_RW hr).2
    have hrR : r ∈ R := (hR'_sub_RW hr).1
    by_contra hlt
    push Not at hlt
    exact hr_notW ⟨hrR, hlt⟩
  have hR'_ne : R'.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hin_le1 : ∀ v : V, H.inDegree v ≤ 1 := by
      intro v
      by_contra hgt
      have hv : v ∈ R' := by dsimp [R']; omega
      rw [hemp] at hv; exact hv
    obtain ⟨r₀, hr₀⟩ := hR_ne
    have hr₀_gt : (2 : ℝ) < (H.outDegree r₀ : ℝ) := by
      have hd_cube : (4 : ℝ) ^ 3 < (d : ℝ) := by
        have hnat : 4 ^ 3 < 5 * 10 ^ 12 := by norm_num
        exact_mod_cast hnat.trans_le hd_5e12
      have hd13 : (4 : ℝ) < (d : ℝ) ^ (1 / 3 : ℝ) := by
        by_contra hle; push Not at hle
        have hp := pow_le_pow_left₀ (by positivity) hle 3
        have h3 : ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (d : ℝ) := by
          simpa using rpow_inv_nat_pow (x := (d : ℝ)) (by positivity) (n := 3) (by norm_num)
        rw [h3] at hp
        linarith
      linarith [hout_H_U r₀ (hR_sub_U hr₀)]
    have hr₀_ge2 : 2 ≤ H.outDegree r₀ := by
      have hlt : 2 < H.outDegree r₀ := by exact_mod_cast hr₀_gt
      omega
    have hsum_in : ∑ v : V, H.inDegree v ≤ Fintype.card V := by
      calc ∑ v : V, H.inDegree v ≤ ∑ _ : V, 1 := Finset.sum_le_sum fun v _ ↦ hin_le1 v
        _ = Fintype.card V := by simp
    have hsum_out : Fintype.card V + 1 ≤ ∑ v : V, H.outDegree v := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      have herase : (Finset.univ.erase r₀).card ≤ ∑ v ∈ Finset.univ.erase r₀, H.outDegree v := by
        calc (Finset.univ.erase r₀).card
            = ∑ _ ∈ Finset.univ.erase r₀, 1 := by simp
          _ ≤ ∑ v ∈ Finset.univ.erase r₀, H.outDegree v :=
              Finset.sum_le_sum fun v _ ↦ hout_H_pos v
      have hcard_er : (Finset.univ.erase r₀).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ]
      have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
      omega
    have heq_sum := sum_outDegree_eq_sum_inDegree H
    omega
  have hin_sub_notR' : ∀ b : V, b ∉ R' → (H.inNeighborSet b).Subsingleton := by
    intro b hbR' a₁ ha₁ a₂ ha₂
    by_contra hne
    have hsub_fin : ({a₁, a₂} : Finset V) ⊆ (H.inNeighborSet b).toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₂
      · exact Set.mem_toFinset.mpr ha₁
      · rw [Finset.mem_singleton.mp hx₂]; exact Set.mem_toFinset.mpr ha₂
    have hge2 : 2 ≤ H.inDegree b := by
      have hnc : H.inDegree b = (H.inNeighborSet b).toFinset.card := by
        rw [Digraph.inDegree_def, ← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [hnc]
      have hc := Finset.card_le_card hsub_fin
      rwa [Finset.card_pair hne] at hc
    exact hbR' hge2
  -- Step 4: Construct pairwise-interior-disjoint `(k, m)`-brooms `T_r` for each `r : R'`!
  let m : ℕ := ⌊(d : ℝ) ^ (1 / (7 * k : ℝ))⌋₊
  have hm_pos : 1 ≤ m := by
    dsimp only [m]
    rw [Nat.one_le_floor_iff]
    exact Real.one_le_rpow (by exact_mod_cast hd_pos) (by positivity)
  let d' : ℕ := ⌈(d : ℝ) ^ (1 / 3 : ℝ) / 4⌉₊
  have hd'_pos : 1 ≤ d' := Nat.ceil_pos.mpr (by positivity)
  let treeAdj : R' → V → V → Prop := fun r x y ↦ H.Adj x y ∧ y ∉ R'
  let U_r : R' → Set V := fun r ↦ {v : V | ReflTransGen (treeAdj r) r.1 v}
  have hUr_notR' : ∀ (r : R') {v : V}, v ∈ U_r r → v = r.1 ∨ v ∉ R' := by
    intro r v hv
    rcases ReflTransGen.cases_tail hv with rfl | ⟨_, _, _, hvR'⟩
    · exact .inl rfl
    · exact .inr hvR'
  have hUr_disj : ∀ r₁ r₂ : R', r₁ ≠ r₂ → Disjoint (U_r r₁) (U_r r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro v hv₁
    induction hv₁ with
    | refl =>
      intro hr₁₂
      rcases hUr_notR' r₂ hr₁₂ with heq | hnot
      · exact hne (Subtype.ext heq)
      · exact hnot r₁.2
    | @tail a b _ hab ih =>
      intro hb₂
      rcases ReflTransGen.cases_tail hb₂ with heq | ⟨a', hr₂a', ha'b⟩
      · exact hab.2 (heq ▸ r₂.2)
      · have ha'_eq : a' = a := hin_sub_notR' b hab.2 ha'b.1 hab.1
        subst ha'_eq
        exact ih hr₂a'
  have hex_Tr : ∀ r : R',
      ∃ (Tr : H.Subgraph) (hrT : r.1 ∈ Tr.verts),
        IsBroom Tr.coe ⟨r.1, hrT⟩ k m ∧
        (∀ x : V, ∀ hx : x ∈ Tr.verts, Tr.coe.IsSink ⟨x, hx⟩ → x ∈ R') ∧
        (∀ x : V, ∀ hx : x ∈ Tr.verts, x ≠ r.1 → ¬ Tr.coe.IsSink ⟨x, hx⟩ → x ∉ R') ∧
        Tr.verts \ R' ⊆ U_r r := by
    intro r
    let Dr : H.Subgraph :=
      { verts := U_r r
        Adj := fun x y ↦ x ∈ U_r r ∧ treeAdj r x y
        adj_sub := fun h ↦ h.2.1
        head_vert := fun h ↦ h.1
        tail_vert := fun h ↦ h.1.tail h.2 }
    have hDr_arb : IsOutArborescence Dr.coe ⟨r.1, .refl⟩ := by
      apply isOutArborescence_of_isSource_of_inNeighborSet_subsingleton
      · intro a har; exact har.2.2 r.2
      · intro v a₁ ha₁ a₂ ha₂
        exact Subtype.ext (hin_sub_notR' v.1 ha₁.2.2 ha₁.2.1 ha₂.2.1)
      · intro ⟨v, hv⟩
        induction hv with
        | refl => exact .refl
        | @tail a b hra hab ih => exact ih.tail ⟨hra, hab⟩
    have hDr_out : ∀ u : Dr.verts,
        Dr.coe.outDegree u = (H.outNeighborSet u.1 \ R').ncard := by
      intro u
      rw [Digraph.outDegree_def]
      have himg : Subtype.val '' (Dr.coe.outNeighborSet u) = H.outNeighborSet u.1 \ R' := by
        ext y
        simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists, Set.mem_sdiff]
        constructor
        · rintro ⟨_, _, ⟨_, huy, hyR'⟩, rfl⟩
          exact ⟨huy, hyR'⟩
        · rintro ⟨huy, hyR'⟩
          exact ⟨y, u.2.tail ⟨huy, hyR'⟩, ⟨u.2, huy, hyR'⟩, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hH_split : ∀ u : Dr.verts,
        H.outDegree u.1 = Dr.coe.outDegree u + (H.outNeighborSet u.1 ∩ R').ncard := by
      intro u
      rw [Digraph.outDegree_def, hDr_out u]
      have hunion : H.outNeighborSet u.1 \ R' ∪ (H.outNeighborSet u.1 ∩ R') =
          H.outNeighborSet u.1 := Set.sdiff_union_inter _ _
      have hdisj_s : Disjoint (H.outNeighborSet u.1 \ R') (H.outNeighborSet u.1 ∩ R') :=
        Set.disjoint_sdiff_left.mono_right Set.inter_subset_right
      rw [← Set.ncard_union_eq hdisj_s (Set.toFinite _) (Set.toFinite _), hunion]
    let Lr : Set Dr.verts := {u : Dr.verts | 2 * Dr.coe.outDegree u ≤ H.outDegree u.1}
    have hLr_R : ∀ u : Dr.verts, u ∈ Lr → ∃ z ∈ R, D.Adj u.1 z := by
      intro u huL
      have h2 : 2 * Dr.coe.outDegree u ≤ H.outDegree u.1 := huL
      have hposH := hout_H_pos u.1
      have hsplit := hH_split u
      have hnc_pos : 1 ≤ (H.outNeighborSet u.1 ∩ R').ncard := by omega
      obtain ⟨z, hzH, hzR'⟩ := (Set.ncard_pos (Set.toFinite _)).mp hnc_pos
      exact ⟨z, hR'_sub_R hzR', hH_le hzH⟩
    have hLr_ext : ∀ u : Dr.verts, u ∈ Lr → u.1 ∈ U →
        m ^ (k + 1) ≤ (H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard := by
      intro u huL huU
      have h2 : 2 * Dr.coe.outDegree u ≤ H.outDegree u.1 := huL
      have hsplit := hH_split u
      have hsub_ins : H.outNeighborSet u.1 ∩ R' ⊆
          insert r.1 (H.outNeighborSet u.1 ∩ (R' \ {r.1})) := by
        intro y ⟨huy, hyR'⟩
        rcases eq_or_ne y r.1 with rfl | hne
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨huy, hyR', hne⟩
      have hnc_ins : (H.outNeighborSet u.1 ∩ R').ncard ≤
          (H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard + 1 :=
        (Set.ncard_le_ncard hsub_ins (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      have hgt_U := hout_H_U u.1 huU
      have h2_inter : H.outDegree u.1 ≤ 2 * (H.outNeighborSet u.1 ∩ R').ncard := by omega
      have hgt_real : (d : ℝ) ^ (1 / 3 : ℝ) / 4 - 1 <
          ((H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard : ℝ) := by
        have hc1 : (H.outDegree u.1 : ℝ) ≤ 2 * ((H.outNeighborSet u.1 ∩ R').ncard : ℝ) := by
          exact_mod_cast h2_inter
        have hc2 : ((H.outNeighborSet u.1 ∩ R').ncard : ℝ) ≤
            ((H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard : ℝ) + 1 := by
          exact_mod_cast hnc_ins
        linarith
      have hleaf := leaf_extension_bound hk hd_5e12
      have hlt_mk : ((m ^ (k + 1) : ℕ) : ℝ) <
          ((H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard : ℝ) := by
        dsimp only [m]
        linarith
      have hlt_nat : m ^ (k + 1) < (H.outNeighborSet u.1 ∩ (R' \ {r.1})).ncard := by
        exact_mod_cast hlt_mk
      omega
    -- Split on whether the root `⟨r.1, .refl⟩` itself lies in `Lr`!
    by_cases hrL : (⟨r.1, .refl⟩ : Dr.verts) ∈ Lr
    · -- Case A: `⟨r.1, .refl⟩ ∈ Lr`: build a height-1 `m`-star directly on `R' \ {r.1}`!
      have hm_le_pool : m ≤ ((H.outNeighborSet r.1 ∩ (R' \ {r.1})).toFinset).card := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        have hmk : m ≤ m ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right hm_pos (by omega : 1 ≤ k + 1)
        exact hmk.trans (hLr_ext ⟨r.1, .refl⟩ hrL (hR_sub_U (hR'_sub_R r.2)))
      obtain ⟨M₀, hM₀_sub, hM₀_card⟩ := Finset.exists_subset_card_eq hm_le_pool
      have hM₀_prop : ∀ y ∈ (M₀ : Set V), H.Adj r.1 y ∧ y ∈ R' ∧ y ≠ r.1 := by
        intro y hy
        have h := Set.mem_toFinset.mp (hM₀_sub hy)
        exact ⟨h.1, h.2.1, h.2.2⟩
      let Tr : H.Subgraph :=
        { verts := {r.1} ∪ (M₀ : Set V)
          Adj := fun x y ↦ x = r.1 ∧ y ∈ (M₀ : Set V)
          adj_sub := fun ⟨hx, hy⟩ ↦ hx ▸ (hM₀_prop _ hy).1
          head_vert := fun ⟨hx, _⟩ ↦ .inl hx
          tail_vert := fun ⟨_, hy⟩ ↦ .inr hy }
      have hrT : r.1 ∈ Tr.verts := .inl rfl
      have hTr_arb : IsOutArborescence Tr.coe ⟨r.1, hrT⟩ := by
        apply isOutArborescence_of_isSource_of_inNeighborSet_subsingleton
        · intro a ⟨_, hrM⟩; exact (hM₀_prop r.1 hrM).2.2 rfl
        · intro v a₁ ⟨h₁, _⟩ a₂ ⟨h₂, _⟩; exact Subtype.ext (h₁.trans h₂.symm)
        · rintro ⟨v, hvr | hvM⟩
          · have hveq : (⟨v, .inl hvr⟩ : Tr.verts) = ⟨r.1, hrT⟩ := Subtype.ext hvr
            rw [hveq]
          · exact ReflTransGen.single ⟨rfl, hvM⟩
      have hTr_bal : IsBalancedOutArborescence Tr.coe ⟨r.1, hrT⟩ 1 m := by
        rw [isBalancedOutArborescence_iff]
        refine ⟨hTr_arb, fun v hsv ↦ ?_, fun v hnsv ↦ ?_⟩
        · rcases v.2 with hvr | hvM
          · exfalso
            obtain ⟨y, hyM⟩ := Finset.card_pos.mp (hM₀_card ▸ hm_pos)
            exact hsv ⟨y, .inr hyM⟩ ⟨hvr, hyM⟩
          · have hadj : Tr.coe.Adj ⟨r.1, hrT⟩ v := ⟨rfl, hvM⟩
            rw [hTr_arb.arborDepth_of_adj hadj, arborDepth_self hTr_arb.isRootedTree.isAcyclic]
        · rcases v.2 with hvr | hvM
          · have hveq : v = ⟨r.1, hrT⟩ := Subtype.ext hvr
            rw [hveq]
            have himg : Subtype.val '' (Tr.coe.outNeighborSet ⟨r.1, hrT⟩) = (M₀ : Set V) := by
              ext y
              simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists]
              constructor
              · rintro ⟨_, _, ⟨_, hy⟩, rfl⟩
                exact hy
              · intro hy
                exact ⟨y, .inr hy, ⟨rfl, hy⟩, rfl⟩
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
              Set.ncard_coe_finset, hM₀_card]
          · exact (hnsv fun w ⟨hvr, _⟩ ↦ (hM₀_prop v.1 hvM).2.2 hvr).elim
      refine ⟨Tr, hrT, ?_, ?_, ?_, ?_⟩
      · rw [isBroom_iff]
        exact ⟨hm_pos, hTr_arb, .inl ⟨1, le_rfl, hk, hTr_bal⟩⟩
      · intro x hx hsx
        rcases hx with hxr | hxM
        · exact (Set.mem_singleton_iff.mp hxr) ▸ r.2
        · exact (hM₀_prop x hxM).2.1
      · intro x hx hne hnsx _
        rcases hx with hxr | hxM
        · exact (hne hxr).elim
        · exact hnsx fun w ⟨hxr, _⟩ ↦ (hM₀_prop x hxM).2.2 hxr
      · intro x ⟨hx, hxR'⟩
        rcases hx with hxr | hxM
        · exact (hxR' ((Set.mem_singleton_iff.mp hxr) ▸ r.2)).elim
        · exact (hxR' (hM₀_prop x hxM).2.1).elim
    · -- Case B: `⟨r.1, .refl⟩ ∉ Lr`: prune `S_r` via Lemma 2.5 and extend via `extendBroomAtSinks`!
      let sAdj : Dr.verts → Dr.verts → Prop := fun a b ↦ a ∉ Lr ∧ Dr.coe.Adj a b
      let V_Sr : Set Dr.verts := {z : Dr.verts | ReflTransGen sAdj ⟨r.1, .refl⟩ z}
      let Sr : Dr.coe.Subgraph :=
        { verts := V_Sr
          Adj := fun a b ↦ a ∈ V_Sr ∧ sAdj a b
          adj_sub := fun h ↦ h.2.2
          head_vert := fun h ↦ h.1
          tail_vert := fun h ↦ h.1.tail h.2 }
      have hrSr : (⟨r.1, .refl⟩ : Dr.verts) ∈ Sr.verts := .refl
      have hSr_arb : IsOutArborescence Sr.coe ⟨⟨r.1, .refl⟩, hrSr⟩ := by
        apply hDr_arb.of_subgraph_reflTransGen hrSr
        intro ⟨z, hz⟩
        induction hz with
        | refl => exact .refl
        | @tail a b hra hab ih => exact ih.tail ⟨hra, hab⟩
      have hSr_out_notL : ∀ z : Sr.verts, z.1 ∉ Lr →
          Sr.coe.outDegree z = Dr.coe.outDegree z.1 := by
        intro z hzL
        rw [Digraph.outDegree_def, Digraph.outDegree_def]
        have himg : Subtype.val '' (Sr.coe.outNeighborSet z) = Dr.coe.outNeighborSet z.1 := by
          ext w
          simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff]
          constructor
          · rintro ⟨u, hzu, rfl⟩
            exact hzu.2.2
          · intro hzw
            exact ⟨⟨w, z.2.tail ⟨hzL, hzw⟩⟩, ⟨z.2, hzL, hzw⟩, rfl⟩
        rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      have hSr_sink_iff : ∀ z : Sr.verts, Sr.coe.IsSink z ↔ z.1 ∈ Lr := by
        intro z
        refine ⟨fun hsz ↦ ?_, fun hzL w hzw ↦ hzw.2.1 hzL⟩
        by_contra hzL
        have hlt2 : H.outDegree z.1.1 < 2 * Dr.coe.outDegree z.1 := Nat.lt_of_not_ge hzL
        have hposH := hout_H_pos z.1.1
        have hdeg_eq := hSr_out_notL z hzL
        have hzero := Digraph.isSink_iff_outDegree_eq_zero.mp hsz
        omega
      have hd'_le_of_notL_U : ∀ z : Sr.verts, z.1 ∉ Lr → z.1.1 ∈ U →
          d' ≤ Sr.coe.outDegree z := by
        intro z hzL hzU
        rw [hSr_out_notL z hzL]
        have hlt2 : H.outDegree z.1.1 < 2 * Dr.coe.outDegree z.1 := Nat.lt_of_not_ge hzL
        have hgtU := hout_H_U z.1.1 hzU
        have hlt_real : (H.outDegree z.1.1 : ℝ) < 2 * (Dr.coe.outDegree z.1 : ℝ) := by
          exact_mod_cast hlt2
        exact Nat.ceil_le.mpr (by linarith)
      have hSr_walk_U : ∀ (z l : Sr.verts) (w₂ : TauCeti.ArrowWalk Sr.coe.AdjHom z l),
          Sr.coe.IsSink l → TauCeti.ArrowWalk.length w₂ ≤ k - 1 → z.1.1 ∈ U := by
        intro z l w₂ hsl hlen
        obtain ⟨zR, hzR, hlzR⟩ := hLr_R l.1 ((hSr_sink_iff l).mp hsl)
        let liftD : ∀ {a b : Sr.verts},
            TauCeti.ArrowWalk Sr.coe.AdjHom a b → TauCeti.ArrowWalk D.AdjHom a.1.1 b.1.1 := by
          intro a b q; induction q with
          | nil => exact TauCeti.ArrowWalk.nil a.1.1
          | cons q' e ih => exact TauCeti.ArrowWalk.cons ih ⟨hH_le (Dr.adj_sub (Sr.adj_sub e.down))⟩
        have hlenD : ∀ {a b : Sr.verts} (q : TauCeti.ArrowWalk Sr.coe.AdjHom a b),
            TauCeti.ArrowWalk.length (liftD q) = TauCeti.ArrowWalk.length q := by
          intro a b q; induction q with
          | nil => rfl
          | cons _ _ ih => exact congrArg Nat.succ ih
        let wtot : TauCeti.ArrowWalk D.AdjHom z.1.1 zR :=
          TauCeti.ArrowWalk.cons (liftD w₂) ⟨hlzR⟩
        have hwtot_len : TauCeti.ArrowWalk.length wtot ≤ k := by
          change TauCeti.ArrowWalk.length (liftD w₂) + 1 ≤ k
          rw [hlenD]; omega
        exact hBD.outDegree_eq_of_arrowWalk_le hzR wtot hwtot_len
      have hrSr_deg : d' ≤ Sr.coe.outDegree ⟨⟨r.1, .refl⟩, hrSr⟩ :=
        hd'_le_of_notL_U ⟨⟨r.1, .refl⟩, hrSr⟩ hrL (hR_sub_U (hR'_sub_R r.2))
      obtain ⟨B₀, hrB₀, hB₀_broom, hB₀_sink⟩ :=
        exists_broom_subgraph_of_outDegree_ge hk hd'_pos hSr_arb hrSr_deg
          (fun z l w₂ hsl hpos hle ↦ by
            have hzL : z.1 ∉ Lr := fun hzL ↦ by
              have hsz : Sr.coe.IsSink z := (hSr_sink_iff z).mpr hzL
              have hrt : ReflTransGen Sr.coe.Adj z l :=
                Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨w₂⟩
              have hlz : l = z := hsz.eq_of_reflTransGen hrt
              subst hlz
              have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
                hSr_arb.isRootedTree.isAcyclic l w₂
              omega
            exact hd'_le_of_notL_U z hzL (hSr_walk_U z l w₂ hsl hle))
      obtain ⟨B₁, hrB₁, hB₁_broom, hB₁_sink⟩ :=
        hB₀_broom.exists_subgraph_of_le hm_pos (m_le_ceil_div_k hk hd)
      -- Push `B₁` down to `Gr : H.Subgraph`!
      let Gr : H.Subgraph :=
        { verts := {x : V | ∃ (hxD : x ∈ U_r r) (hxS : ⟨x, hxD⟩ ∈ V_Sr)
            (hxB₀ : ⟨⟨x, hxD⟩, hxS⟩ ∈ B₀.verts), ⟨⟨⟨x, hxD⟩, hxS⟩, hxB₀⟩ ∈ B₁.verts}
          Adj := fun x y ↦
            ∃ (hxD : x ∈ U_r r) (hxS : ⟨x, hxD⟩ ∈ V_Sr) (hxB₀ : ⟨⟨x, hxD⟩, hxS⟩ ∈ B₀.verts)
              (hyD : y ∈ U_r r) (hyS : ⟨y, hyD⟩ ∈ V_Sr) (hyB₀ : ⟨⟨y, hyD⟩, hyS⟩ ∈ B₀.verts),
              B₁.Adj ⟨⟨⟨x, hxD⟩, hxS⟩, hxB₀⟩ ⟨⟨⟨y, hyD⟩, hyS⟩, hyB₀⟩
          adj_sub := @fun _ _ h ↦ by
            rcases h with ⟨_, _, _, _, _, _, h⟩
            exact Dr.adj_sub (Sr.adj_sub (B₀.adj_sub (B₁.adj_sub h)))
          head_vert := @fun _ _ h ↦ by
            rcases h with ⟨hxD, hxS, hxB₀, _, _, _, h⟩
            exact ⟨hxD, hxS, hxB₀, B₁.head_vert h⟩
          tail_vert := @fun _ _ h ↦ by
            rcases h with ⟨_, _, _, hyD, hyS, hyB₀, h⟩
            exact ⟨hyD, hyS, hyB₀, B₁.tail_vert h⟩ }
      have hrGr : r.1 ∈ Gr.verts := ⟨.refl, hrSr, hrB₀, hrB₁⟩
      let isoGr : Gr.coe.Iso B₁.coe :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨⟨⟨z.1, z.2.choose⟩, z.2.choose_spec.choose⟩,
                z.2.choose_spec.choose_spec.choose⟩,
                z.2.choose_spec.choose_spec.choose_spec⟩
              invFun := fun w ↦ ⟨w.1.1.1.1, w.1.1.1.2, w.1.1.2, w.1.2, w.2⟩
              left_inv := fun z ↦ by ext; rfl
              right_inv := fun w ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦ ⟨a.2.choose, a.2.choose_spec.choose,
                a.2.choose_spec.choose_spec.choose, b.2.choose, b.2.choose_spec.choose,
                b.2.choose_spec.choose_spec.choose, h⟩,
              fun h ↦ by rcases h with ⟨_, _, _, _, _, _, h⟩; exact h⟩ }
      have hroot_isoGr :
          isoGr ⟨r.1, hrGr⟩ = ⟨⟨⟨⟨r.1, .refl⟩, hrSr⟩, hrB₀⟩, hrB₁⟩ := by ext; rfl
      have hGr_broom : IsBroom Gr.coe ⟨r.1, hrGr⟩ (k - 1) m := by
        apply IsBroom.of_iso isoGr
        rwa [hroot_isoGr]
      have hGr_sub_Ur : Gr.verts ⊆ U_r r := fun _ hx ↦ hx.choose
      have hGr_sink_Sr : ∀ s : {s : Gr.verts // Gr.coe.IsSink s},
          m ^ (k + 1) ≤ (H.outNeighborSet s.1.1 ∩ (R' \ {r.1})).ncard := by
        intro s
        let zB₁ := isoGr s.1
        have hsB₁ : B₁.coe.IsSink zB₁ := fun w hw ↦
          s.2 (isoGr.symm w) ⟨s.1.2.choose, s.1.2.choose_spec.choose,
            s.1.2.choose_spec.choose_spec.choose, w.1.1.1.2, w.1.1.2, w.1.2, hw⟩
        have hsB₀ : B₀.coe.IsSink zB₁.1 := hB₁_sink zB₁.1 zB₁.2 hsB₁
        have hsSr : Sr.coe.IsSink zB₁.1.1 := hB₀_sink zB₁.1.1 zB₁.1.2 hsB₀
        have hzU : zB₁.1.1.1.1 ∈ U :=
          hSr_walk_U zB₁.1.1 zB₁.1.1 (TauCeti.ArrowWalk.nil _) hsSr (Nat.zero_le _)
        exact hLr_ext zB₁.1.1.1 ((hSr_sink_iff zB₁.1.1).mp hsSr) hzU
      -- Greedily pick pairwise-disjoint `m`-subsets in `R' \ {r.1}` for all sinks of `Gr.coe`!
      let ι := {s : Gr.verts // Gr.coe.IsSink s}
      have hι_card : Fintype.card ι ≤ m ^ k := by
        have hnc := hGr_broom.ncard_sinks_le
        have hk1 : (k - 1) + 1 = k := by omega
        rw [hk1] at hnc
        have heq_c : ({v : Gr.verts | Gr.coe.IsSink v}).ncard = Fintype.card ι := by
          rw [Set.ncard_eq_toFinset_card']
          simp [ι, Fintype.card_subtype]
        omega
      let pool : ι → Finset V := fun s ↦ (H.outNeighborSet s.1.1 ∩ (R' \ {r.1})).toFinset
      have hpool_card : ∀ s : ι, Fintype.card ι * m ≤ (pool s).card := by
        intro s
        have h1 : Fintype.card ι * m ≤ m ^ (k + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul_right m hι_card
        have h2 : (pool s).card = (H.outNeighborSet s.1.1 ∩ (R' \ {r.1})).ncard := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        rw [h2]
        exact h1.trans (hGr_sink_Sr s)
      obtain ⟨M_fin, hM_card, hM_disj⟩ := exists_pairwiseDisjoint_subsets_card_eq m pool hpool_card
      let M : ι → Set V := fun s ↦ (M_fin s : Set V)
      have hM_sub : ∀ s : ι, M s ⊆ H.outNeighborSet s.1.1 ∩ (R' \ {r.1}) := by
        intro s y hy
        exact Set.mem_toFinset.mp ((hM_card s).1 hy)
      have hM_disjG : ∀ s : ι, Disjoint (M s) Gr.verts := by
        intro s
        rw [Set.disjoint_left]
        intro y hyM hyG
        obtain ⟨_, hyR', hy_ne⟩ := hM_sub s hyM
        rcases hUr_notR' r (hGr_sub_Ur hyG) with rfl | hnotR'
        · exact hy_ne rfl
        · exact hnotR' hyR'
      obtain ⟨Tr, hrT, hTr_verts, hTr_broom, hTr_sink_iff⟩ :=
        extendBroomAtSinks hrGr hk hm_pos hGr_broom M
          (fun s y hy ↦ (hM_sub s hy).1)
          hM_disjG
          (fun s ↦ by rw [Set.ncard_coe_finset, (hM_card s).2])
          (fun _ ↦ Finset.finite_toSet _)
          (fun s₁ s₂ hne ↦ Finset.disjoint_coe.mpr (hM_disj hne))
      refine ⟨Tr, hrT, hTr_broom, ?_, ?_, ?_⟩
      · intro x hx hsx
        obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp ((hTr_sink_iff x hx).mp hsx)
        exact (hM_sub s hxs).2.1
      · intro x hx hne hnsx hxR'
        have hx_notM : x ∉ ⋃ s, M s := fun hxM ↦ hnsx ((hTr_sink_iff x hx).mpr hxM)
        have hxG : x ∈ Gr.verts := by
          rw [hTr_verts] at hx
          exact hx.resolve_right hx_notM
        rcases hUr_notR' r (hGr_sub_Ur hxG) with heq | hnotR'
        · exact hne heq
        · exact hnotR' hxR'
      · intro x ⟨hx, hxR'⟩
        rw [hTr_verts] at hx
        rcases hx with hxG | hxM
        · exact hGr_sub_Ur hxG
        · obtain ⟨s, hxs⟩ := Set.mem_iUnion.mp hxM
          exact (hxR' (hM_sub s hxs).2.1).elim
  choose Tr hrT hTr_broom hTr_sink hTr_int hTr_sub_Ur using hex_Tr
  -- Step 5: Assemble the union `D' : D.Subgraph` of `(Tr r)_{r : R'}`!
  let D' : D.Subgraph :=
    { verts := ⋃ r : R', (Tr r).verts
      Adj := fun x y ↦ ∃ r : R', (Tr r).Adj x y
      adj_sub := fun ⟨r, h⟩ ↦ hH_le ((Tr r).adj_sub h)
      head_vert := fun ⟨r, h⟩ ↦ Set.mem_iUnion.mpr ⟨r, (Tr r).head_vert h⟩
      tail_vert := fun ⟨r, h⟩ ↦ Set.mem_iUnion.mpr ⟨r, (Tr r).tail_vert h⟩ }
  have hR'_D' : R' ⊆ D'.verts := fun x hxR' ↦ Set.mem_iUnion.mpr ⟨⟨x, hxR'⟩, hrT ⟨x, hxR'⟩⟩
  let R'_sub : Set D'.verts := {x : D'.verts | x.1 ∈ R'}
  obtain ⟨r₀', hr₀'⟩ := hR'_ne
  have hR'_sub_ne : R'_sub.Nonempty := ⟨⟨r₀', hR'_D' hr₀'⟩, hr₀'⟩
  let T'_sub : R'_sub → D'.coe.Subgraph := fun r ↦
    let rR : R' := ⟨r.1.1, r.2⟩
    { verts := {x : D'.verts | x.1 ∈ (Tr rR).verts}
      Adj := fun x y ↦ (Tr rR).Adj x.1 y.1
      adj_sub := fun h ↦ ⟨rR, h⟩
      head_vert := fun h ↦ (Tr rR).head_vert h
      tail_vert := fun h ↦ (Tr rR).tail_vert h }
  refine ⟨D', R', hR'_sub_R, hR'_D', ?_, hR'_high⟩
  rw [isBroomDigraph_iff]
  refine ⟨hR'_sub_ne, T'_sub, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨fun ⟨r, h⟩ ↦ ⟨⟨⟨r.1, hR'_D' r.2⟩, r.2⟩, h⟩, fun ⟨r, h⟩ ↦ ⟨⟨r.1.1, r.2⟩, h⟩⟩
  · intro x
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp x.2
    exact ⟨⟨⟨r.1, hR'_D' r.2⟩, r.2⟩, hxr⟩
  · intro r
    let rR : R' := ⟨r.1.1, r.2⟩
    have hr_mem : r.1 ∈ (T'_sub r).verts := hrT rR
    let ψ : (T'_sub r).coe.Iso (Tr rR).coe :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨z.1.1, z.2⟩
            invFun := fun w ↦ ⟨⟨w.1, Set.mem_iUnion.mpr ⟨rR, w.2⟩⟩, w.2⟩
            left_inv := fun z ↦ by ext; rfl
            right_inv := fun w ↦ by ext; rfl }
        map_rel_iff' := Iff.rfl }
    have hroot_ψ : ψ ⟨r.1, hr_mem⟩ = ⟨rR.1, hrT rR⟩ := by ext; rfl
    refine ⟨hr_mem, ?_, ?_, ?_⟩
    · apply IsBroom.of_iso ψ
      rw [hroot_ψ]
      exact hTr_broom rR
    · intro x hx hsx
      have hsTr : (Tr rR).coe.IsSink ⟨x.1, hx⟩ := fun w hw ↦
        hsx (ψ.symm w) hw
      exact hTr_sink rR x.1 hx hsTr
    · intro x hx hne hnsx hxR'
      have hne_val : x.1 ≠ rR.1 := fun h ↦ hne (Subtype.ext h)
      have hnsTr : ¬ (Tr rR).coe.IsSink ⟨x.1, hx⟩ := fun hsTr ↦
        hnsx fun w hw ↦ hsTr (ψ w) hw
      exact hTr_int rR x.1 hx hne_val hnsTr hxR'
  · intro r₁ r₂ hne x ⟨hx₁, hx₂⟩
    by_contra hxR'
    have hneR' : (⟨r₁.1.1, r₁.2⟩ : R') ≠ ⟨r₂.1.1, r₂.2⟩ := fun h ↦ by
      have hv : r₁.1.1 = r₂.1.1 := congrArg (fun z : R' ↦ z.1) h
      exact hne (Subtype.ext (Subtype.ext hv))
    exact Set.disjoint_left.mp (hUr_disj _ _ hneR')
      (hTr_sub_Ur ⟨r₁.1.1, r₁.2⟩ ⟨hx₁, hxR'⟩)
      (hTr_sub_Ur ⟨r₂.1.1, r₂.2⟩ ⟨hx₂, hxR'⟩)

/-- **Lemma 2.11 (Clean-up Lemma)** (`\label{Clean-up}`, `main.tex` L248–L253): Let `k, d ≥ 1`
satisfy `10 ^ (13 * k ^ 3) ≤ d`, and let `D` be a finite `(k, d)`-broom digraph with root set `R`.
Then there exist a subdigraph `D' : D.Subgraph` and a root subset `R' ⊆ R` (`R' ⊆ D'.verts`) such
that `(D'.coe, {x : D'.verts | x.1 ∈ R'})` is a `k`-typed `(k, ⌈d^{1/(8k)}⌉)`-broom digraph and
every `r ∈ R'` satisfies `d^{1/10} ≤ D.inDegree r`. -/
theorem exists_typed_highInDegree_broomDigraph_subgraph {V : Type*} [Fintype V]
    {D : Digraph V} {R : Set V} {k d : ℕ} (hk : 1 ≤ k) (hd : 10 ^ (13 * k ^ 3) ≤ d)
    (hBD : IsBroomDigraph D R k d) :
    ∃ D' : D.Subgraph, ∃ R' : Set V,
      R' ⊆ R ∧ R' ⊆ D'.verts ∧
      IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R'} k
        ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊ ∧
      IsTyped D'.coe {x : D'.verts | x.1 ∈ R'} k ∧
      ∀ r ∈ R', (d : ℝ) ^ (1 / 10 : ℝ) ≤ (D.inDegree r : ℝ) := by
  classical
  obtain ⟨D₁, R', hR'_R, hR'_D₁, hBD₁, hhigh⟩ :=
    exists_highInDegree_broomDigraph_subgraph hk (cleanup_max_le hk hd) hBD
  let R₁ : Set D₁.verts := {x : D₁.verts | x.1 ∈ R'}
  obtain ⟨D₂, hR₁_D₂, hBD₂, hTyp₂⟩ :=
    exists_typed_broomDigraph_subgraph (le_rfl : k ≤ k) hBD₁
  let R₂ : Set D₂.verts := {x : D₂.verts | x.1 ∈ R₁}
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by
    have h1 : 0 < 10 ^ (13 * k ^ 3) := by positivity
    exact_mod_cast h1.trans_le hd
  have hd_target_pos : 1 ≤ ⌈(d : ℝ) ^ (1 / (8 * k : ℝ))⌉₊ :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hd_pos_real _)
  obtain ⟨D₃, hR₂_D₃, hBD₃⟩ :=
    hBD₂.exists_subgraph_of_le hd_target_pos (cleanup_degree_bound hk hd)
  let R₃ : Set D₃.verts := {x : D₃.verts | x.1 ∈ R₂}
  have hTyp₃ : IsTyped D₃.coe R₃ k := by
    rw [isTyped_iff] at hTyp₂ ⊢
    intro u
    obtain ⟨a, ha⟩ := hTyp₂ u.1
    exact ⟨a, ha.of_subgraph D₃ u.2⟩
  let D' : D.Subgraph :=
    { verts := {x : V | ∃ (hx₁ : x ∈ D₁.verts) (hx₂ : ⟨x, hx₁⟩ ∈ D₂.verts),
        ⟨⟨x, hx₁⟩, hx₂⟩ ∈ D₃.verts}
      Adj := fun x y ↦
        ∃ (hx₁ : x ∈ D₁.verts) (hx₂ : ⟨x, hx₁⟩ ∈ D₂.verts)
          (hy₁ : y ∈ D₁.verts) (hy₂ : ⟨y, hy₁⟩ ∈ D₂.verts),
          D₃.Adj ⟨⟨x, hx₁⟩, hx₂⟩ ⟨⟨y, hy₁⟩, hy₂⟩
      adj_sub := @fun _ _ h ↦ by
        rcases h with ⟨_, _, _, _, h⟩
        exact D₁.adj_sub (D₂.adj_sub (D₃.adj_sub h))
      head_vert := @fun _ _ h ↦ by
        rcases h with ⟨hx₁, hx₂, _, _, h⟩
        exact ⟨hx₁, hx₂, D₃.head_vert h⟩
      tail_vert := @fun _ _ h ↦ by
        rcases h with ⟨_, _, hy₁, hy₂, h⟩
        exact ⟨hy₁, hy₂, D₃.tail_vert h⟩ }
  have hR'_D' : R' ⊆ D'.verts := fun x hxR' ↦
    ⟨hR'_D₁ hxR', hR₁_D₂ hxR', hR₂_D₃ hxR'⟩
  let φ : D₃.coe.Iso D'.coe :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨w.1.1.1, w.1.1.2, w.1.2, w.2⟩
          invFun := fun z ↦ ⟨⟨⟨z.1, z.2.choose⟩, z.2.choose_spec.choose⟩,
            z.2.choose_spec.choose_spec⟩
          left_inv := fun w ↦ by ext; rfl
          right_inv := fun z ↦ by ext; rfl }
      map_rel_iff' := by
        intro a b
        exact ⟨fun h ↦ by rcases h with ⟨_, _, _, _, h⟩; exact h,
          fun h ↦ ⟨a.1.1.2, a.1.2, b.1.1.2, b.1.2, h⟩⟩ }
  have hR_img : φ '' R₃ = {x : D'.verts | x.1 ∈ R'} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, R₃, R₂, R₁]
    exact ⟨fun ⟨w, hwR, hwz⟩ ↦ hwz ▸ hwR,
      fun hzR ↦ ⟨⟨⟨⟨z.1, z.2.choose⟩, z.2.choose_spec.choose⟩,
        z.2.choose_spec.choose_spec⟩, hzR, by ext; rfl⟩⟩
  refine ⟨D', R', hR'_R, hR'_D', ?_, ?_, hhigh⟩
  · rw [← hR_img]; exact hBD₃.map_iso φ
  · rw [← hR_img]; exact hTyp₃.map_iso φ

end HighInDegreeAndCleanup

end Papers.arxiv_2505_21367
