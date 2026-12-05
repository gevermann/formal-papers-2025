module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_15473.ConcreteModels
public import Papers.arxiv_2510_15473.MainResults
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessCoupling
public import Papers.arxiv_2510_15473.RandomAsyncModels
public import Papers.arxiv_2510_15473.SpectralModels

import Mathlib.MeasureTheory.Measure.Real

/-!
# Concrete Models and Joint Non-Vacuity Witnesses

Constructs concrete non-degenerate probability spaces (`Measure.infinitePi`) and matching sequences
showing that all standing and theorem hypotheses hold jointly:
1. Small finite `C₄` (`Fin 4`) graph witness (`cycleFourGraph`) with `symSpectralParam < 1` and
   `matrixSpectralParam < 1` (`Δ = 2`).
2. Periodic single-edge balancing circuit (`bcEdgeCycle`) on arbitrary connected graphs with
   `0 < |E|`, yielding joint witnesses of `IsBalancingCircuitModel`, `matrixSpectralParam < 1`,
   `IsGoodMatchingSeq`, `IsFairStandardCoinProcess`, `IsFairCoinProcess`, `corBC_standard`, and
   `corBC_hs` on `(⊤ : SimpleGraph (Fin N))` for all `N ≥ n₀` and all integer discrepancies
   `K ≥ 1`.
3. Asynchronous single-edge uniform random matching (`asyncMatching`) on `Measure.infinitePi`
   product spaces, yielding joint witnesses of `IsAsyncModel`, `IsRandomMatchingModel`,
   `symSpectralParam < 1`, `IsFairStandardCoinProcess`, `IsFairCoinProcess`, `corAsync_standard`,
   and `corAsync_hs` on `(⊤ : SimpleGraph (Fin N))` for all `N ≥ n₀` and all integer
   discrepancies `K ≥ 1`.

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section SingleEdgeMatchings

/-- Single-edge subgraph associated with an edge `e : Sym2 V` satisfying `e ∈ G.edgeSet`. -/
def singleEdgeOfSym2 {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) : Subgraph G where
  verts := {a | a ∈ e}
  Adj a b := s(a, b) = e
  adj_sub hab := G.mem_edgeSet.mp (hab.symm ▸ he)
  edge_vert hab := hab ▸ Sym2.mem_mk_left _ _
  symm := ⟨fun {_ _} hab ↦ Sym2.eq_swap.trans hab⟩

/-- Adjacency characterization for `singleEdgeOfSym2`. -/
@[simp]
theorem singleEdgeOfSym2_adj_iff {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) (a b : V) : (singleEdgeOfSym2 G e he).Adj a b ↔ s(a, b) = e := by rfl

/-- Every `singleEdgeOfSym2` is a matching. -/
theorem singleEdgeOfSym2_isMatching {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) : (singleEdgeOfSym2 G e he).IsMatching := by
  refine Sym2.inductionOn e (fun u v huv a ha ↦ ?_) he
  have hne : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp huv)
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · refine ⟨v, rfl, fun b hb ↦ ?_⟩
    rcases Sym2.eq_iff.mp hb with ⟨_, rfl⟩ | ⟨hba, _⟩
    · rfl
    · exact absurd hba hne
  · refine ⟨u, Sym2.eq_swap, fun b hb ↦ ?_⟩
    rcases Sym2.eq_iff.mp hb with ⟨hba, _⟩ | ⟨_, rfl⟩
    · exact absurd hba hne.symm
    · rfl

/-- Every `singleEdgeOfSym2` has edge cardinality `1`. -/
theorem singleEdgeOfSym2_edgeSet_ncard {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) : (singleEdgeOfSym2 G e he).edgeSet.ncard = 1 := by
  have heq : (singleEdgeOfSym2 G e he).edgeSet = {e} := by
    ext e'
    refine Sym2.inductionOn e' fun a b ↦ ?_
    simp [singleEdgeOfSym2]
  rw [heq, Set.ncard_singleton]

end SingleEdgeMatchings

section CycleFourWitness

/-- The `4`-cycle graph `C₄` on `Fin 4`. -/
def cycleFourGraph : SimpleGraph (Fin 4) where
  Adj a b := (a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a ha ↦ by fin_cases a <;> simp at ha⟩

instance : DecidableRel cycleFourGraph.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a.1 + 1) % 4 = b.1 ∨ (b.1 + 1) % 4 = a.1))

/-- `cycleFourGraph` is connected. -/
theorem cycleFourGraph_connected : cycleFourGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : cycleFourGraph.Adj 0 1 := by decide
  have h12 : cycleFourGraph.Adj 1 2 := by decide
  have h23 : cycleFourGraph.Adj 2 3 := by decide
  have h0 : ∀ w : Fin 4, cycleFourGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  exact (h0 u).symm.trans (h0 v)

/-- Alternating `1`-factors on `C₄`: `{ {0, 1}, {2, 3} }` and `{ {1, 2}, {3, 0} }`. -/
def cycleFourMatching : ℕ → Subgraph cycleFourGraph
  | n => if n % 2 = 1 then
      { verts := Set.univ
        Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
        adj_sub := by
          rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
        edge_vert := fun _ ↦ trivial
        symm := ⟨fun {a b} hab ↦ by rcases hab with h | h | h | h <;> simp [h]⟩ }
    else
      { verts := Set.univ
        Adj a b := (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)
        adj_sub := by
          rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
        edge_vert := fun _ ↦ trivial
        symm := ⟨fun {a b} hab ↦ by rcases hab with h | h | h | h <;> simp [h]⟩ }

/-- `cycleFourMatching` is a `2`-periodic balancing circuit covering `C₄` with spectral gaps
`< 1`. -/
theorem cycleFour_spectral_witness :
    cycleFourGraph.Connected ∧
    symSpectralParam (diffusionMatrix cycleFourGraph 2) < 1 ∧
    IsBalancingCircuitModel cycleFourMatching 2 ∧
    matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (cycleFourMatching s)) 1 2) < 1 := by
  have hdeg : ∀ u : Fin 4, cycleFourGraph.degree u ≤ 2 := fun u ↦ by
    fin_cases u <;> decide
  have hM : ∀ t, (cycleFourMatching t).IsMatching := fun t a _ ↦ by
    dsimp [cycleFourMatching]
    split_ifs
    · fin_cases a
      · exact ⟨1, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
    · fin_cases a
      · exact ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨2, Or.inl ⟨rfl, rfl⟩, fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
      · exact ⟨0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun b hb ↦ by
          rcases hb with h | h | h | h <;> simp_all⟩
  have hBC : IsBalancingCircuitModel cycleFourMatching 2 :=
    (isBalancingCircuitModel_iff _ _).mpr ⟨by decide, hM, fun s _ ↦ by simp [cycleFourMatching]⟩
  have hcov : ∀ u v : Fin 4, cycleFourGraph.Adj u v →
      ∃ s ∈ Finset.Icc 1 2, (cycleFourMatching s).Adj u v := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> dsimp at huv ⊢
    · exact absurd huv (by decide)
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
    · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, by simp [cycleFourMatching]⟩
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
    · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
    · exact absurd huv (by decide)
    · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, by simp [cycleFourMatching]⟩
    · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, by simp [cycleFourMatching]⟩
    · exact absurd huv (by decide)
  exact ⟨cycleFourGraph_connected,
    (symSpectralParam_diffusionMatrix_lt_one cycleFourGraph_connected (by decide) hdeg).2,
    hBC, matrixSpectralParam_covering_lt_one cycleFourGraph_connected (by decide)
      cycleFourMatching hM 2 hcov⟩

end CycleFourWitness

section BalancingCircuitWitnesses

private lemma isProbabilityMeasure_infinitePi_of_prob {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (i₀ : ι) :
    IsProbabilityMeasure (Measure.infinitePi μ) := by
  refine ⟨?_⟩
  have hmap := @Measure.infinitePi_map_eval _ _ _ μ hμ i₀
  rw [show (Measure.infinitePi μ) Set.univ =
      ((Measure.infinitePi μ).map (fun f : ∀ i, α i ↦ f i₀)) Set.univ from by
    rw [Measure.map_apply (measurable_pi_apply i₀) MeasurableSet.univ, Set.preimage_univ], hmap]
  exact (hμ i₀).measure_univ

/-- Periodic balancing circuit cycling through all edges of `G` (`Δ = G.edgeFinset.card`). -/
noncomputable def bcEdgeCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) (s : ℕ) : Subgraph G :=
  let e := G.edgeFinset.equivFin.symm ⟨(s - 1) % G.edgeFinset.card, Nat.mod_lt _ hE⟩
  singleEdgeOfSym2 G e.1 ((G.mem_edgeFinset).mp e.2)

/-- Every round of `bcEdgeCycle G hE` is a matching. -/
theorem bcEdgeCycle_isMatching {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) (t : ℕ) : (bcEdgeCycle G hE t).IsMatching := by
  dsimp only [bcEdgeCycle]
  exact singleEdgeOfSym2_isMatching _ _ _

/-- `bcEdgeCycle G hE` is a balancing circuit model of period `G.edgeFinset.card`. -/
theorem bcEdgeCycle_isBalancingCircuitModel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    IsBalancingCircuitModel (bcEdgeCycle G hE) G.edgeFinset.card := by
  refine (isBalancingCircuitModel_iff _ _).mpr ⟨hE, bcEdgeCycle_isMatching G hE, fun s _ ↦ ?_⟩
  simp only [bcEdgeCycle]
  have hmod : (s + G.edgeFinset.card - 1) % G.edgeFinset.card = (s - 1) % G.edgeFinset.card := by
    rw [show s + G.edgeFinset.card - 1 = (s - 1) + G.edgeFinset.card by omega, Nat.add_mod_right]
  simp only [hmod]

/-- When `G` is connected and `2 ≤ |V|`, `bcEdgeCycle` has spectral parameter `< 1`. -/
theorem bcEdgeCycle_matrixSpectralParam_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hE : 0 < G.edgeFinset.card) :
    matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (bcEdgeCycle G hE s)) 1
      G.edgeFinset.card) < 1 := by
  refine matrixSpectralParam_covering_lt_one hconn hn (bcEdgeCycle G hE)
    (bcEdgeCycle_isMatching G hE) G.edgeFinset.card fun u v huv ↦ ?_
  let idx : Fin G.edgeFinset.card := G.edgeFinset.equivFin ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩
  refine ⟨idx.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, idx.2⟩, ?_⟩
  dsimp only [bcEdgeCycle]
  rw [singleEdgeOfSym2_adj_iff]
  have hmod : ((idx.1 + 1 - 1) % G.edgeFinset.card) = idx.1 := by
    rw [Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt idx.2
  have heq : (⟨(idx.1 + 1 - 1) % G.edgeFinset.card,
      Nat.mod_lt _ hE⟩ : Fin G.edgeFinset.card) = idx := Fin.ext hmod
  rw [heq]
  exact (congrArg Subtype.val
    (G.edgeFinset.equivFin.symm_apply_apply ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩)).symm

/-- Canonical per-round per-edge standard coin extraction on `fairStdCoinPi V`. -/
def stdCoinProj {V : Type*} (t : ℕ) (e : Sym2 V) (ω : ℕ × Sym2 V → Bool) : Bool := ω (t, e)

/-- Canonical per-round per-edge height-sensitive coin extraction on `fairCoinPi V`. -/
def hsCoinProj {V : Type*} (t : ℕ) (e : Sym2 V) (h : ℕ) (ω : ℕ × Sym2 V × ℕ → Bool) : Bool :=
  ω (t, e, h)

/-- `stdCoinProj` under `fairStdCoinPi V` is a fair standard coin process for any deterministic
matching sequence `M`. -/
theorem stdCoinProj_isFairStandardCoinProcess {V : Type*} {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Subgraph G) :
    IsFairStandardCoinProcess (fun s _ ↦ M s) (stdCoinProj (V := V)) (fairStdCoinPi V) := by
  refine (isFairStandardCoinProcess_iff _ _ _).mpr
    ⟨fun t e ↦ measurable_pi_apply (t, e), fun t e ↦ ?_, ?_, indepFun_const_left _ _⟩
  · have hprob : ∀ _ : ℕ × Sym2 V, IsProbabilityMeasure fairCoinHalf := fun _ ↦ inferInstance
    have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairCoinHalf) hprob (t, e)
    rw [Measure.real_def,
      show {ω : ℕ × Sym2 V → Bool | stdCoinProj t e ω = true} =
        (fun ω : ℕ × Sym2 V → Bool ↦ ω (t, e)) ⁻¹' ({true} : Set Bool) from rfl,
      ← Measure.map_apply (measurable_pi_apply (t, e)) (MeasurableSet.singleton true),
      fairStdCoinPi_def, hmap, fairCoinHalf_singleton, ENNReal.toReal_inv]
    norm_num
  · rw [show (fun p : ℕ × Sym2 V ↦ stdCoinProj p.1 p.2) =
        (fun p (ω : ℕ × Sym2 V → Bool) ↦ id (ω p)) from rfl, fairStdCoinPi_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

/-- `hsCoinProj` under `fairCoinPi V` is a fair height-sensitive coin process for any
deterministic matching sequence `M`. -/
theorem hsCoinProj_isFairCoinProcess {V : Type*} {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Subgraph G) :
    IsFairCoinProcess (fun s _ ↦ M s) (hsCoinProj (V := V)) (fairCoinPi V) := by
  refine (isFairCoinProcess_iff _ _ _).mpr
    ⟨fun t e h ↦ measurable_pi_apply (t, e, h), fun t e h ↦ ?_, ?_, indepFun_const_left _ _⟩
  · have hprob : ∀ _ : ℕ × Sym2 V × ℕ, IsProbabilityMeasure fairCoinHalf := fun _ ↦ inferInstance
    have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairCoinHalf) hprob (t, e, h)
    rw [Measure.real_def,
      show {ω : ℕ × Sym2 V × ℕ → Bool | hsCoinProj t e h ω = true} =
        (fun ω : ℕ × Sym2 V × ℕ → Bool ↦ ω (t, e, h)) ⁻¹' ({true} : Set Bool) from rfl,
      ← Measure.map_apply (measurable_pi_apply (t, e, h)) (MeasurableSet.singleton true),
      fairCoinPi_def, hmap, fairCoinHalf_singleton, ENNReal.toReal_inv]
    norm_num
  · rw [show (fun p : ℕ × Sym2 V × ℕ ↦ hsCoinProj p.1 p.2.1 p.2.2) =
        (fun p (ω : ℕ × Sym2 V × ℕ → Bool) ↦ id (ω p)) from rfl, fairCoinPi_def]
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

private lemma natDiscr_spike {N : ℕ} (hN2 : 2 ≤ N) (K : ℕ) :
    natDiscr (fun v : Fin N ↦ if v.1 = 0 then K else 0) = (K : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
  rw [natDiscr_def, discr_eq_sup'_sub_inf']
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun v : Fin N ↦ (x₀ v : ℝ)) = K := by
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by
      dsimp [x₀]; split_ifs <;> simp) ?_
    exact (Finset.le_sup' (fun v : Fin N ↦ (x₀ v : ℝ))
      (Finset.mem_univ ⟨0, by omega⟩)).trans_eq' (by simp [x₀])
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun v : Fin N ↦ (x₀ v : ℝ)) = 0 := by
    refine le_antisymm ((Finset.inf'_le (fun v : Fin N ↦ (x₀ v : ℝ))
      (Finset.mem_univ ⟨1, by omega⟩)).trans_eq (by simp [x₀]))
      (Finset.le_inf' _ _ fun v _ ↦ Nat.cast_nonneg _)
  rw [hsup, hinf, sub_zero]

private lemma top_edgeFinset_pos {N : ℕ} (h2 : 2 ≤ N) :
    0 < (⊤ : SimpleGraph (Fin N)).edgeFinset.card := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp
    (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin N))
  exact Finset.card_pos.mpr ⟨s(u, v), ((⊤ : SimpleGraph (Fin N)).mem_edgeFinset).mpr huv⟩

private lemma top_witness_facts {n₀ N : ℕ} (hn₀ : 16 ≤ n₀) (hN : n₀ ≤ N) :
    Nonempty (Fin N) ∧ 2 ≤ N ∧ 0 < (⊤ : SimpleGraph (Fin N)).edgeFinset.card ∧
      (⊤ : SimpleGraph (Fin N)).Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact ⟨this, by omega, top_edgeFinset_pos (by omega), SimpleGraph.connected_top⟩

private lemma top_deg_le {N : ℕ} (u : Fin N) :
    (⊤ : SimpleGraph (Fin N)).degree u ≤ N - 1 := by
  have hlt := (⊤ : SimpleGraph (Fin N)).degree_lt_card_verts u
  simp only [Fintype.card_fin] at hlt
  omega

/-- Joint non-vacuity witness for the Balancing Circuit model (`corBC_standard` and
`exists_corBC_standard`) on arbitrarily large connected graphs `(⊤ : SimpleGraph (Fin N))` and
arbitrary integer discrepancy `K ≥ 1`. -/
theorem balancingCircuit_joint_witness_standard {c : ℝ} (hc0 : 0 < c) (K : ℕ) (hK1 : 1 ≤ K) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N →
      let G := (⊤ : SimpleGraph (Fin N))
      let _ : MeasurableSpace (Subgraph G) := ⊤
      let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
      ∃ (M : ℕ → Subgraph G) (Δ : ℕ) (hM_match : ∀ t, (M t).IsMatching),
        G.Connected ∧
        IsBalancingCircuitModel M Δ ∧
        matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1 ∧
        IsFairStandardCoinProcess (fun s _ ↦ M s) stdCoinProj (fairStdCoinPi (Fin N)) ∧
        natDiscr x₀ = (K : ℝ) ∧
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log ((K : ℝ) * N) /
            (1 - matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ))) ∧
          (fairStdCoinPi (Fin N)).real {ω |
              natDiscr (standardRun M hM_match (fun s e ↦ stdCoinProj s e ω) x₀ τ) ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log N / Real.log (Real.log N))) ∧
          (fairStdCoinPi (Fin N)).real {ω |
              natDiscr (standardRun M hM_match (fun s e ↦ stdCoinProj s e ω) x₀ τ) ≤ 3} ≥
            1 - Real.exp (-(Real.log N) ^ (1 - c)) := by
  obtain ⟨C, hC0, n₀, hn₀, hBC⟩ := exists_corBC_standard hc0
  refine ⟨C, hC0, n₀, hn₀, fun N hN ↦ ?_⟩
  obtain ⟨_, h2, hE, hconn⟩ := top_witness_facts hn₀ hN
  let _ : MeasurableSpace (Subgraph (⊤ : SimpleGraph (Fin N))) := ⊤
  have : MeasurableSingletonClass (Subgraph (⊤ : SimpleGraph (Fin N))) := ⟨fun _ ↦ trivial⟩
  let M := bcEdgeCycle (⊤ : SimpleGraph (Fin N)) hE
  have hM := bcEdgeCycle_isBalancingCircuitModel (⊤ : SimpleGraph (Fin N)) hE
  have hlam := bcEdgeCycle_matrixSpectralParam_lt_one hconn (by rw [Fintype.card_fin]; exact h2) hE
  have hs := stdCoinProj_isFairStandardCoinProcess (V := Fin N) M
  have hdiscr := natDiscr_spike h2 K
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ := hBC hM hlam hs _ (by exact_mod_cast hK1) hdiscr.le
    (by rw [Fintype.card_fin]; exact hN)
  rw [Fintype.card_fin] at hτ_bd h4 h3_p
  exact ⟨M, _, bcEdgeCycle_isMatching _ hE, hconn, hM, hlam, hs, hdiscr, τ, hτ_bd, h4, h3_p⟩

/-- Joint non-vacuity witness for the height-sensitive Balancing Circuit model (`corBC_hs` and
`exists_corBC_hs`) on arbitrarily large connected graphs `(⊤ : SimpleGraph (Fin N))` and
arbitrary integer discrepancy `K ≥ 1`. -/
theorem balancingCircuit_joint_witness_hs {c : ℝ} (hc0 : 0 < c) (K : ℕ) (hK1 : 1 ≤ K) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N →
      let G := (⊤ : SimpleGraph (Fin N))
      let _ : MeasurableSpace (Subgraph G) := ⊤
      let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
      let cfg₀ := canonicalInitConfig x₀
      ∃ (M : ℕ → Subgraph G) (Δ : ℕ) (hM_match : ∀ t, (M t).IsMatching),
        G.Connected ∧
        IsBalancingCircuitModel M Δ ∧
        matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1 ∧
        IsFairCoinProcess (fun s _ ↦ M s) hsCoinProj (fairCoinPi (Fin N)) ∧
        IsValidConfig cfg₀ ∧
        natDiscr cfg₀.load = (K : ℝ) ∧
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log ((K : ℝ) * N) /
            (1 - matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ))) ∧
          (fairCoinPi (Fin N)).real {ω |
              natDiscr (hsRun M hM_match (fun s e h ↦ hsCoinProj s e h ω) cfg₀ τ).load ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log N / Real.log (Real.log N))) ∧
          (fairCoinPi (Fin N)).real {ω |
              natDiscr (hsRun M hM_match (fun s e h ↦ hsCoinProj s e h ω) cfg₀ τ).load ≤ 3} ≥
            1 - Real.exp (-(Real.log N) ^ (1 - c)) := by
  obtain ⟨C, hC0, n₀, hn₀, hBC⟩ := exists_corBC_hs hc0
  refine ⟨C, hC0, n₀, hn₀, fun N hN ↦ ?_⟩
  obtain ⟨_, h2, hE, hconn⟩ := top_witness_facts hn₀ hN
  let _ : MeasurableSpace (Subgraph (⊤ : SimpleGraph (Fin N))) := ⊤
  have : MeasurableSingletonClass (Subgraph (⊤ : SimpleGraph (Fin N))) := ⟨fun _ ↦ trivial⟩
  let M := bcEdgeCycle (⊤ : SimpleGraph (Fin N)) hE
  have hM := bcEdgeCycle_isBalancingCircuitModel (⊤ : SimpleGraph (Fin N)) hE
  have hlam := bcEdgeCycle_matrixSpectralParam_lt_one hconn (by rw [Fintype.card_fin]; exact h2) hE
  have hc := hsCoinProj_isFairCoinProcess (V := Fin N) M
  let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
  have hvalid := isValidConfig_canonicalInitConfig x₀
  have hdiscr : natDiscr (canonicalInitConfig x₀).load = (K : ℝ) := by
    rw [show (canonicalInitConfig x₀).load = x₀ from funext (canonicalInitConfig_load x₀)]
    exact natDiscr_spike h2 K
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ := hBC hM hlam hc hvalid (by exact_mod_cast hK1) hdiscr.le
    (by rw [Fintype.card_fin]; exact hN)
  rw [Fintype.card_fin] at hτ_bd h4 h3_p
  exact ⟨M, _, bcEdgeCycle_isMatching _ hE, hconn, hM, hlam, hc, hvalid, hdiscr, τ, hτ_bd, h4,
    h3_p⟩

end BalancingCircuitWitnesses

section AsyncAndRandomMatchingWitnesses

/-- Uniform probability measure on `Fin m` for `0 < m`. -/
noncomputable def asyncEdgeUniform (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

/-- `asyncEdgeUniform m` is a probability measure whenever `0 < m`. -/
theorem isProbabilityMeasure_asyncEdgeUniform {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (asyncEdgeUniform m) := by
  refine ⟨?_⟩
  rw [asyncEdgeUniform, smul_apply, smul_eq_mul, ← Finset.coe_univ,
    Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)

/-- Product probability measure for the asynchronous/random matching model paired with standard
per-round per-edge coins on `V`. -/
noncomputable def asyncStdMeasure (V : Type*) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Measure ((ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V → Bool)) :=
  (Measure.infinitePi fun _ ↦ asyncEdgeUniform G.edgeFinset.card).prod (fairStdCoinPi V)

/-- `asyncStdMeasure V G` is a probability measure whenever `0 < G.edgeFinset.card`. -/
theorem isProbabilityMeasure_asyncStdMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    IsProbabilityMeasure (asyncStdMeasure V G) := by
  have hprob : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ asyncEdgeUniform G.edgeFinset.card) :=
    isProbabilityMeasure_infinitePi_of_prob
      (fun _ ↦ isProbabilityMeasure_asyncEdgeUniform hE) 0
  rw [asyncStdMeasure]
  exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hprob inferInstance

/-- Product probability measure for the asynchronous/random matching model paired with
height-sensitive coins on `V`. -/
noncomputable def asyncHsMeasure (V : Type*) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Measure ((ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V × ℕ → Bool)) :=
  (Measure.infinitePi fun _ ↦ asyncEdgeUniform G.edgeFinset.card).prod (fairCoinPi V)

/-- `asyncHsMeasure V G` is a probability measure whenever `0 < G.edgeFinset.card`. -/
theorem isProbabilityMeasure_asyncHsMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : 0 < G.edgeFinset.card) :
    IsProbabilityMeasure (asyncHsMeasure V G) := by
  have hprob : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ asyncEdgeUniform G.edgeFinset.card) :=
    isProbabilityMeasure_infinitePi_of_prob
      (fun _ ↦ isProbabilityMeasure_asyncEdgeUniform hE) 0
  rw [asyncHsMeasure]
  exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ hprob inferInstance

/-- Single-edge matching picked in round `t` from the infinite edge-index coordinate `ω.1 t`. -/
noncomputable def asyncMatching {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} (t : ℕ) (p : (ℕ → Fin G.edgeFinset.card) × α) : Subgraph G :=
  let e := G.edgeFinset.equivFin.symm (p.1 t)
  singleEdgeOfSym2 G e.1 ((G.mem_edgeFinset).mp e.2)

/-- Every `asyncMatching G t p` is a valid matching. -/
theorem asyncMatching_isMatching {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : Type*} (t : ℕ) (p : (ℕ → Fin G.edgeFinset.card) × α) :
    (asyncMatching G t p).IsMatching := by
  dsimp only [asyncMatching]
  exact singleEdgeOfSym2_isMatching _ _ _

/-- For any product probability measure `π.prod ν` where `π = Measure.infinitePi
(asyncEdgeUniform)`, `asyncMatching` satisfies `IsAsyncModel`. -/
theorem asyncMatching_isAsyncModel {V α : Type*} [Fintype V] [MeasurableSpace α]
    (G : SimpleGraph V) [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)]
    (hE : 0 < G.edgeFinset.card) (ν : Measure α) [IsProbabilityMeasure ν] :
    IsAsyncModel (asyncMatching G (α := α))
      ((Measure.infinitePi fun _ ↦ asyncEdgeUniform G.edgeFinset.card).prod ν) := by
  classical
  have hμ : ∀ _ : ℕ, IsProbabilityMeasure (asyncEdgeUniform G.edgeFinset.card) :=
    fun _ ↦ isProbabilityMeasure_asyncEdgeUniform hE
  let π : Measure (ℕ → Fin G.edgeFinset.card) :=
    Measure.infinitePi fun _ ↦ asyncEdgeUniform G.edgeFinset.card
  let φ : Fin G.edgeFinset.card → Subgraph G := fun k ↦
    let e := G.edgeFinset.equivFin.symm k
    singleEdgeOfSym2 G e.1 ((G.mem_edgeFinset).mp e.2)
  have hφ : Measurable φ := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hm : ∀ t, Measurable (asyncMatching G (α := α) t) := fun t ↦
    hφ.comp ((measurable_pi_apply t).comp measurable_fst)
  have hind_eval : iIndepFun (fun t (p : (ℕ → Fin G.edgeFinset.card) × α) ↦ p.1 t) (π.prod ν) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hS
    have hsplit : (⋂ t ∈ S, (fun p : (ℕ → Fin G.edgeFinset.card) × α ↦ p.1 t) ⁻¹' sets t) =
        (⋂ t ∈ S, (fun f : ℕ → Fin G.edgeFinset.card ↦ f t) ⁻¹' sets t) ×ˢ Set.univ := by
      ext ⟨f, a⟩; simp
    have hprod_eq : ∏ t ∈ S, (π.prod ν)
          ((fun p : (ℕ → Fin G.edgeFinset.card) × α ↦ p.1 t) ⁻¹' sets t) =
        ∏ t ∈ S, π ((fun f : ℕ → Fin G.edgeFinset.card ↦ f t) ⁻¹' sets t) :=
      Finset.prod_congr rfl fun t _ ↦ by
        rw [show (fun p : (ℕ → Fin G.edgeFinset.card) × α ↦ p.1 t) ⁻¹' sets t =
            ((fun f : ℕ → Fin G.edgeFinset.card ↦ f t) ⁻¹' sets t) ×ˢ Set.univ by ext; simp,
          Measure.prod_prod, measure_univ, mul_one]
    rw [hsplit, Measure.prod_prod, measure_univ, mul_one, hprod_eq]
    have hi := @ProbabilityTheory.iIndepFun_infinitePi _ _ _ _ _
      (fun _ : ℕ ↦ asyncEdgeUniform G.edgeFinset.card) hμ
      (fun _ (x : Fin G.edgeFinset.card) ↦ x) (fun _ ↦ measurable_id)
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi S hS)
  have hind : iIndepFun (asyncMatching G (α := α)) (π.prod ν) :=
    hind_eval.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  refine (isAsyncModel_iff _ _).mpr ⟨asyncMatching_isMatching G, hm, hind,
    fun t p ↦ ?_, fun t {u v} huv ↦ ?_⟩
  · dsimp only [asyncMatching]
    exact singleEdgeOfSym2_edgeSet_ncard _ _ _
  let bij := G.edgeFinset.equivFin
  let k₀ : Fin G.edgeFinset.card := bij ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩
  have hset : {p : (ℕ → Fin G.edgeFinset.card) × α | (asyncMatching G t p).Adj u v} =
      ({f : ℕ → Fin G.edgeFinset.card | f t = k₀} ×ˢ Set.univ) := by
    ext ⟨f, a⟩
    simp only [asyncMatching, Set.mem_ofPred_eq, singleEdgeOfSym2_adj_iff, Set.mem_prod,
      Set.mem_univ, and_true]
    constructor
    · intro heq
      have he_eq : bij.symm (f t) = ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩ :=
        Subtype.ext heq.symm
      exact (bij.apply_symm_apply (f t)).symm.trans (congrArg bij he_eq)
    · intro hft
      rw [hft, show bij.symm k₀ = ⟨s(u, v), (G.mem_edgeFinset).mpr huv⟩ from
        bij.symm_apply_apply _]
  rw [Measure.real_def, hset, Measure.prod_prod, measure_univ, mul_one,
    show {f : ℕ → Fin G.edgeFinset.card | f t = k₀} =
      (fun f : ℕ → Fin G.edgeFinset.card ↦ f t) ⁻¹' ({k₀} : Set (Fin G.edgeFinset.card)) from rfl,
    ← Measure.map_apply (measurable_pi_apply t) (MeasurableSet.singleton k₀),
    @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ asyncEdgeUniform G.edgeFinset.card) hμ t,
    asyncEdgeUniform, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma asyncStd_isFairStandardCoinProcess {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)] (hE : 0 < G.edgeFinset.card) :
    IsFairStandardCoinProcess (asyncMatching G (α := ℕ × Sym2 V → Bool))
      (fun t e p ↦ stdCoinProj t e p.2) (asyncStdMeasure V G) := by
  have hprob_pi : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ asyncEdgeUniform G.edgeFinset.card) :=
    isProbabilityMeasure_infinitePi_of_prob (fun _ ↦ isProbabilityMeasure_asyncEdgeUniform hE) 0
  refine (isFairStandardCoinProcess_iff _ _ _).mpr
    ⟨fun t e ↦ (measurable_pi_apply (t, e)).comp measurable_snd, fun t e ↦ ?_, ?_, ?_⟩
  · have hfair : ∀ _ : ℕ × Sym2 V, IsProbabilityMeasure fairCoinHalf := fun _ ↦ inferInstance
    have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairCoinHalf) hfair (t, e)
    have hpre : {p : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V → Bool) |
          stdCoinProj t e p.2 = true} =
        Set.univ ×ˢ ((fun g : ℕ × Sym2 V → Bool ↦ g (t, e)) ⁻¹' {true}) := by
      ext ⟨f, g⟩; simp [stdCoinProj]
    rw [Measure.real_def, hpre, asyncStdMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply (t, e)) (MeasurableSet.singleton true),
      fairStdCoinPi_def, hmap, fairCoinHalf_singleton, ENNReal.toReal_inv]
    norm_num
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hS
    have hsplit : (⋂ p ∈ S, (fun ω : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V → Bool) ↦
          stdCoinProj p.1 p.2 ω.2) ⁻¹' sets p) =
        Set.univ ×ˢ (⋂ p ∈ S, (fun g : ℕ × Sym2 V → Bool ↦ g p) ⁻¹' sets p) := by
      ext ⟨f, g⟩; simp [stdCoinProj]
    have hprod_eq : ∏ p ∈ S, (asyncStdMeasure V G)
          ((fun ω ↦ stdCoinProj p.1 p.2 ω.2) ⁻¹' sets p) =
        ∏ p ∈ S, (fairStdCoinPi V) ((fun g : ℕ × Sym2 V → Bool ↦ g p) ⁻¹' sets p) :=
      Finset.prod_congr rfl fun p _ ↦ by
        rw [show (fun ω : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V → Bool) ↦
            stdCoinProj p.1 p.2 ω.2) ⁻¹' sets p =
            Set.univ ×ˢ ((fun g : ℕ × Sym2 V → Bool ↦ g p) ⁻¹' sets p) by
          ext ⟨f, g⟩; simp [stdCoinProj],
          asyncStdMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul]
    rw [hsplit, hprod_eq, asyncStdMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul,
      fairStdCoinPi_def]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Sym2 V ↦ fairCoinHalf)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)) S hS)
  · let ψ : Fin G.edgeFinset.card → Subgraph G := fun k ↦
      let e := G.edgeFinset.equivFin.symm k
      singleEdgeOfSym2 G e.1 ((G.mem_edgeFinset).mp e.2)
    have hψ : Measurable ψ := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hf : Measurable (fun f : ℕ → Fin G.edgeFinset.card ↦ fun t ↦ ψ (f t)) :=
      measurable_pi_iff.2 fun t ↦ hψ.comp (measurable_pi_apply t)
    have hg : Measurable (fun (g : ℕ × Sym2 V → Bool) t e ↦ g (t, e)) :=
      measurable_pi_iff.2 fun t ↦ measurable_pi_iff.2 fun e ↦ measurable_pi_apply (t, e)
    exact (indepFun_prod hf hg : IndepFun _ _ (asyncStdMeasure V G))

private lemma asyncHs_isFairCoinProcess {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [MeasurableSpace (Subgraph G)] (hE : 0 < G.edgeFinset.card) :
    IsFairCoinProcess (asyncMatching G (α := ℕ × Sym2 V × ℕ → Bool))
      (fun t e h p ↦ hsCoinProj t e h p.2) (asyncHsMeasure V G) := by
  have hprob_pi : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ asyncEdgeUniform G.edgeFinset.card) :=
    isProbabilityMeasure_infinitePi_of_prob (fun _ ↦ isProbabilityMeasure_asyncEdgeUniform hE) 0
  refine (isFairCoinProcess_iff _ _ _).mpr
    ⟨fun t e h ↦ (measurable_pi_apply (t, e, h)).comp measurable_snd, fun t e h ↦ ?_, ?_, ?_⟩
  · have hfair : ∀ _ : ℕ × Sym2 V × ℕ, IsProbabilityMeasure fairCoinHalf := fun _ ↦ inferInstance
    have hmap := @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ fairCoinHalf) hfair (t, e, h)
    have hpre : {p : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V × ℕ → Bool) |
          hsCoinProj t e h p.2 = true} =
        Set.univ ×ˢ ((fun g : ℕ × Sym2 V × ℕ → Bool ↦ g (t, e, h)) ⁻¹' {true}) := by
      ext ⟨f, g⟩; simp [hsCoinProj]
    rw [Measure.real_def, hpre, asyncHsMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply (t, e, h)) (MeasurableSet.singleton true),
      fairCoinPi_def, hmap, fairCoinHalf_singleton, ENNReal.toReal_inv]
    norm_num
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hS
    have hsplit : (⋂ p ∈ S,
          (fun ω : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V × ℕ → Bool) ↦
            hsCoinProj p.1 p.2.1 p.2.2 ω.2) ⁻¹' sets p) =
        Set.univ ×ˢ (⋂ p ∈ S, (fun g : ℕ × Sym2 V × ℕ → Bool ↦ g p) ⁻¹' sets p) := by
      ext ⟨f, g⟩; simp [hsCoinProj]
    have hprod_eq : ∏ p ∈ S, (asyncHsMeasure V G)
          ((fun ω ↦ hsCoinProj p.1 p.2.1 p.2.2 ω.2) ⁻¹' sets p) =
        ∏ p ∈ S, (fairCoinPi V) ((fun g : ℕ × Sym2 V × ℕ → Bool ↦ g p) ⁻¹' sets p) :=
      Finset.prod_congr rfl fun p _ ↦ by
        rw [show (fun ω : (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 V × ℕ → Bool) ↦
            hsCoinProj p.1 p.2.1 p.2.2 ω.2) ⁻¹' sets p =
            Set.univ ×ˢ ((fun g : ℕ × Sym2 V × ℕ → Bool ↦ g p) ⁻¹' sets p) by
          ext ⟨f, g⟩; simp [hsCoinProj],
          asyncHsMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul]
    rw [hsplit, hprod_eq, asyncHsMeasure, Measure.prod_prod, hprob_pi.measure_univ, one_mul,
      fairCoinPi_def]
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Sym2 V × ℕ ↦ fairCoinHalf)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)) S hS)
  · let ψ : Fin G.edgeFinset.card → Subgraph G := fun k ↦
      let e := G.edgeFinset.equivFin.symm k
      singleEdgeOfSym2 G e.1 ((G.mem_edgeFinset).mp e.2)
    have hψ : Measurable ψ := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hf : Measurable (fun f : ℕ → Fin G.edgeFinset.card ↦ fun t ↦ ψ (f t)) :=
      measurable_pi_iff.2 fun t ↦ hψ.comp (measurable_pi_apply t)
    have hg : Measurable (fun (g : ℕ × Sym2 V × ℕ → Bool) t e h ↦ g (t, e, h)) :=
      measurable_pi_iff.2 fun t ↦ measurable_pi_iff.2 fun e ↦
        measurable_pi_iff.2 fun h ↦ measurable_pi_apply (t, e, h)
    exact (indepFun_prod hf hg : IndepFun _ _ (asyncHsMeasure V G))

/-- Joint non-vacuity witness for the Asynchronous and Random Matching models (`corAsync_standard`,
`corRM_standard`, `exists_corAsync_standard`, `exists_corRM_standard`) on arbitrarily large
connected graphs `(⊤ : SimpleGraph (Fin N))` and arbitrary integer discrepancy `K ≥ 1`. -/
theorem async_joint_witness_standard {c : ℝ} (hc0 : 0 < c) (K : ℕ) (hK1 : 1 ≤ K) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N →
      let G := (⊤ : SimpleGraph (Fin N))
      let _ : MeasurableSpace (Subgraph G) := ⊤
      let P := asyncStdMeasure (Fin N) G
      let M := asyncMatching G (α := ℕ × Sym2 (Fin N) → Bool)
      let hM_match : ∀ t ω, (M t ω).IsMatching := asyncMatching_isMatching G
      let sCoins : ℕ → Sym2 (Fin N) →
          (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 (Fin N) → Bool) → Bool :=
        fun t e p ↦ stdCoinProj t e p.2
      let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
      G.Connected ∧
      IsProbabilityMeasure P ∧
      IsAsyncModel M P ∧
      IsRandomMatchingModel M (G.edgeFinset.card : ℝ)⁻¹ P ∧
      symSpectralParam (diffusionMatrix G (N - 1)) < 1 ∧
      IsFairStandardCoinProcess M sCoins P ∧
      natDiscr x₀ = (K : ℝ) ∧
      ∃ τ : ℕ,
        (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / ((N - 1 : ℕ) : ℝ)) * Real.log ((K : ℝ) * N) /
          (1 - symSpectralParam (diffusionMatrix G (N - 1)))) ∧
        P.real {ω | natDiscr (standardRun (fun s ↦ M s ω) (fun s ↦ hM_match s ω)
            (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
          1 - Real.exp (-(1 / 200 : ℝ) * (Real.log N / Real.log (Real.log N))) ∧
        P.real {ω | natDiscr (standardRun (fun s ↦ M s ω) (fun s ↦ hM_match s ω)
            (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
          1 - Real.exp (-(Real.log N) ^ (1 - c)) := by
  obtain ⟨C, hC0, n₀, hn₀, hAsync⟩ := exists_corAsync_standard hc0
  refine ⟨C, hC0, n₀, hn₀, fun N hN ↦ ?_⟩
  obtain ⟨_, h2, hE, hconn⟩ := top_witness_facts hn₀ hN
  let G := (⊤ : SimpleGraph (Fin N))
  let _ : MeasurableSpace (Subgraph G) := ⊤
  have : MeasurableSingletonClass (Subgraph G) := ⟨fun _ ↦ trivial⟩
  have hprob := isProbabilityMeasure_asyncStdMeasure G hE
  have hM : IsAsyncModel (asyncMatching G (α := ℕ × Sym2 (Fin N) → Bool))
      (asyncStdMeasure (Fin N) G) := asyncMatching_isAsyncModel G hE (fairStdCoinPi (Fin N))
  have hRM := hM.isRandomMatchingModel hE
  have hlam := (symSpectralParam_diffusionMatrix_lt_one hconn
    (by rw [Fintype.card_fin]; exact h2) top_deg_le).2
  have hs := asyncStd_isFairStandardCoinProcess G hE
  have hdiscr := natDiscr_spike h2 K
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ := hAsync hconn hM top_deg_le hs _ (by exact_mod_cast hK1) hdiscr.le
    (by rw [Fintype.card_fin]; exact hN)
  rw [Fintype.card_fin] at hτ_bd h4 h3_p
  exact ⟨hconn, hprob, hM, hRM, hlam, hs, hdiscr, τ, hτ_bd, h4, h3_p⟩

/-- Joint non-vacuity witness for the height-sensitive Asynchronous and Random Matching models
(`corAsync_hs`, `corRM_hs`, `exists_corAsync_hs`, `exists_corRM_hs`) on arbitrarily large connected
graphs `(⊤ : SimpleGraph (Fin N))` and arbitrary integer discrepancy `K ≥ 1`. -/
theorem async_joint_witness_hs {c : ℝ} (hc0 : 0 < c) (K : ℕ) (hK1 : 1 ≤ K) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧ ∀ N : ℕ, n₀ ≤ N →
      let G := (⊤ : SimpleGraph (Fin N))
      let _ : MeasurableSpace (Subgraph G) := ⊤
      let P := asyncHsMeasure (Fin N) G
      let M := asyncMatching G (α := ℕ × Sym2 (Fin N) × ℕ → Bool)
      let hM_match : ∀ t ω, (M t ω).IsMatching := asyncMatching_isMatching G
      let coins : ℕ → Sym2 (Fin N) → ℕ →
          (ℕ → Fin G.edgeFinset.card) × (ℕ × Sym2 (Fin N) × ℕ → Bool) → Bool :=
        fun t e h p ↦ hsCoinProj t e h p.2
      let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
      let cfg₀ := canonicalInitConfig x₀
      G.Connected ∧
      IsProbabilityMeasure P ∧
      IsAsyncModel M P ∧
      IsRandomMatchingModel M (G.edgeFinset.card : ℝ)⁻¹ P ∧
      symSpectralParam (diffusionMatrix G (N - 1)) < 1 ∧
      IsFairCoinProcess M coins P ∧
      IsValidConfig cfg₀ ∧
      natDiscr cfg₀.load = (K : ℝ) ∧
      ∃ τ : ℕ,
        (τ : ℝ) ≤ C * (((G.edgeFinset.card : ℝ) / ((N - 1 : ℕ) : ℝ)) * Real.log ((K : ℝ) * N) /
          (1 - symSpectralParam (diffusionMatrix G (N - 1)))) ∧
        P.real {ω | natDiscr (hsRun (fun s ↦ M s ω) (fun s ↦ hM_match s ω)
            (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
          1 - Real.exp (-(1 / 200 : ℝ) * (Real.log N / Real.log (Real.log N))) ∧
        P.real {ω | natDiscr (hsRun (fun s ↦ M s ω) (fun s ↦ hM_match s ω)
            (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
          1 - Real.exp (-(Real.log N) ^ (1 - c)) := by
  obtain ⟨C, hC0, n₀, hn₀, hAsync⟩ := exists_corAsync_hs hc0
  refine ⟨C, hC0, n₀, hn₀, fun N hN ↦ ?_⟩
  obtain ⟨_, h2, hE, hconn⟩ := top_witness_facts hn₀ hN
  let G := (⊤ : SimpleGraph (Fin N))
  let _ : MeasurableSpace (Subgraph G) := ⊤
  have : MeasurableSingletonClass (Subgraph G) := ⟨fun _ ↦ trivial⟩
  have hprob := isProbabilityMeasure_asyncHsMeasure G hE
  have hM : IsAsyncModel (asyncMatching G (α := ℕ × Sym2 (Fin N) × ℕ → Bool))
      (asyncHsMeasure (Fin N) G) := asyncMatching_isAsyncModel G hE (fairCoinPi (Fin N))
  have hRM := hM.isRandomMatchingModel hE
  have hlam := (symSpectralParam_diffusionMatrix_lt_one hconn
    (by rw [Fintype.card_fin]; exact h2) top_deg_le).2
  have hc := asyncHs_isFairCoinProcess G hE
  let x₀ : Fin N → ℕ := fun v ↦ if v.1 = 0 then K else 0
  have hvalid := isValidConfig_canonicalInitConfig x₀
  have hdiscr : natDiscr (canonicalInitConfig x₀).load = (K : ℝ) := by
    rw [show (canonicalInitConfig x₀).load = x₀ from funext (canonicalInitConfig_load x₀)]
    exact natDiscr_spike h2 K
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ := hAsync hconn hM top_deg_le hc hvalid
    (by exact_mod_cast hK1) hdiscr.le (by rw [Fintype.card_fin]; exact hN)
  rw [Fintype.card_fin] at hτ_bd h4 h3_p
  exact ⟨hconn, hprob, hM, hRM, hlam, hc, hvalid, hdiscr, τ, hτ_bd, h4, h3_p⟩

end AsyncAndRandomMatchingWitnesses

end Papers.arxiv_2510_15473
