module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden

import Papers.arxiv_2512_14886.ForbiddenBip
import Mathlib.Tactic.FinCases

/-!
# Basic Non-Separable Properties and Configurations `Z₁`, `Z₂`

Formalizes the non-separable canonical-ordering lemma and the two
auxiliary-configuration elimination lemmas
from Section 3 of Huang and Ye (`arXiv:2512.14886`).

## Main declarations

- `basic_non_sep`: the five basic properties of an isolate-free non-separable bigraph equipped
  with a canonical ordering.
- `nonseparableZ1`: any isolate-free non-separable signed bigraph with no signed simplicial edges
  containing `Z₁` at universal `X`-vertices contains one of `F₂, F₃, F₄, F₅`.
- `nonseparableZ2`: any isolate-free non-separable signed bigraph with no signed simplicial edges
  containing `Z₂` at universal `X`-vertices contains one of `F₃, F₄, F₅, F₆`.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section BasicAndHelpers

/-- Bundled basic properties of a canonical ordering `(x, y)` on an isolate-free non-separable
bigraph: universality of `x₀` and `N(y₀)`, simpliciality of edges at `y₀`, non-separability under
simplicial-edge deletion, and non-adjacency witness indices `(k > i, l < j)` for non-simplicial
edges. -/
theorem basic_non_sep {V : Type*} {G : SimpleGraph V} {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hns : G.IsNonSeparableBigraph)
    (hord : G.IsCanonicalOrdering x y) (hiso : ∀ v : V, ¬ G.IsIsolated v)
    (hα : 0 < α) (hβ : 0 < β) :
    G.neighborSet (x ⟨0, hα⟩).val = Y ∧
    (∀ i : Fin α, G.Adj (x i).val (y ⟨0, hβ⟩).val → G.neighborSet (x i).val = Y) ∧
    ((∀ i : Fin α, G.Adj (x i).val (y ⟨0, hβ⟩).val →
        G.IsSimplicialAdj (x i).val (y ⟨0, hβ⟩).val) ∧
      G.IsSimplicialAdj (x ⟨0, hα⟩).val (y ⟨0, hβ⟩).val) ∧
    (∀ (i : Fin α) (j : Fin β), G.IsSimplicialAdj (x i).val (y j).val →
      (G.deleteEdges {s((x i).val, (y j).val)}).IsNonSeparableBigraph) ∧
    (∀ (i : Fin α) (j : Fin β), G.Adj (x i).val (y j).val →
      ¬ G.IsSimplicialAdj (x i).val (y j).val →
      ∃ (k : Fin α) (l : Fin β), i < k ∧ l < j ∧
        G.Adj (x k).val (y j).val ∧ G.Adj (x i).val (y l).val ∧
        ¬ G.Adj (x k).val (y l).val) :=
  ⟨hord.neighborSet_zero_eq hiso hα,
   fun _ hadj ↦ hord.neighborSet_eq_of_adj_zero hβ hadj,
   ⟨fun _ hadj ↦ hord.isSimplicialAdj_of_adj_zero hβ hadj,
    hord.isSimplicialAdj_zero_zero hiso hα hβ⟩,
   fun _ _ hsim ↦ hns.deleteEdges_singleton_of_isSimplicialAdj hsim,
   fun _ _ hadj hnsim ↦ hord.exists_nonadj_of_not_isSimplicialAdj hadj hnsim⟩

/-- When an edge `(x i, y j)` in a canonical ordering is simplicial in `G.toSimpleGraph` yet not
signed simplicial in `G`, its edge neighborhood contains a negative edge `(x a, y b)` with `a ≠ i`
and `b ≠ j`. -/
theorem exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj {V : Type*}
    {G : SignedSimpleGraph V} {X Y : Set V} {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hord : G.toSimpleGraph.IsCanonicalOrdering x y) {i : Fin α} {j : Fin β}
    (hsim : G.toSimpleGraph.IsSimplicialAdj (x i).1 (y j).1)
    (hnosim : ¬ G.IsSignedSimplicialAdj (x i).1 (y j).1) :
    ∃ (a : Fin α) (b : Fin β), a ≠ i ∧ b ≠ j ∧
      G.Adj (x a).1 (y j).1 ∧ G.Adj (x i).1 (y b).1 ∧ G.NegAdj (x a).1 (y b).1 := by
  rw [SignedSimpleGraph.isSignedSimplicialAdj_iff] at hnosim
  push Not at hnosim
  obtain ⟨u, hu, w, hw, hnpos⟩ := hnosim hsim.adj
  let a : Fin α := x.symm ⟨u, hord.1.mem_of_mem_adj' (y j).2 hu.1.symm⟩
  let b : Fin β := y.symm ⟨w, hord.1.mem_of_mem_adj (x i).2 hw.1⟩
  have hua : (x a).1 = u := by simp [a]
  have hwb : (y b).1 = w := by simp [b]
  have hai : a ≠ i := fun h ↦ hu.2 (hua.symm.trans (congrArg (fun t ↦ (x t).1) h))
  have hbj : b ≠ j := fun h ↦ hw.2 (hwb.symm.trans (congrArg (fun t ↦ (y t).1) h))
  exact ⟨a, b, hai, hbj, hua ▸ hu.1.symm, hwb ▸ hw.1,
    ⟨hua ▸ hwb ▸ hsim.2 hu hw, fun hp ↦ hnpos (hua ▸ hwb ▸ hp)⟩⟩

private lemma coe_equiv_ne {V : Type*} {S : Set V} {n : ℕ} {e : Fin n ≃ S}
    {i j : Fin n} (h : i ≠ j) : (e i).1 ≠ (e j).1 :=
  Subtype.coe_ne_coe.mpr (e.injective.ne h)

private lemma lt_right_of_adj_not_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    {u : V} {j₁ j₂ : Fin β} (h₁ : G.Adj u (y j₁).1) (h₂ : ¬ G.Adj u (y j₂).1) : j₂ < j₁ := by
  by_contra hle; push Not at hle; exact h₂ ((hord.2.2.2 hle h₁.symm).symm)

private lemma lt_left_of_adj_not_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    {i₁ i₂ : Fin α} {w : V} (h₁ : G.Adj (x i₁).1 w) (h₂ : ¬ G.Adj (x i₂).1 w) : i₁ < i₂ := by
  by_contra hle; push Not at hle; exact h₂ (hord.2.2.1 hle h₁)

private def bipMatchBool {n : ℕ} (edges nonEdges : List (Fin n × Fin n))
    (part : Fin n → Fin 2) : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    (!(pairSym edges u v) || (part u != part v)) &&
    (!((u < v) && (part u != part v) && !(pairSym edges u v)) || pairSym nonEdges u v)

private lemma forall_pairSym {n : ℕ} {P : Fin n → Fin n → Prop}
    (hsym : ∀ u v, P u v → P v u) (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, P p.1 p.2) : ∀ u v, pairSym L u v = true → P u v := by
  intro u v huv
  rw [pairSym_def] at huv
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
  rcases huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hL p hp
  · exact hsym _ _ (hL p hp)

private lemma matchesTemplate_of_bip_list {V : Type*} {n : ℕ} {G : SignedSimpleGraph V}
    {T : Template (Fin n)} {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (edges negEdges nonEdges : List (Fin n × Fin n))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hposT : ∀ u v, ¬ T.reqPos.Adj u v)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (part : Fin n → Fin 2) (hchk : bipMatchBool edges nonEdges part = true)
    (φ : Fin n → V)
    (hmem : ∀ u : Fin n, if part u = 0 then φ u ∈ X else φ u ∈ Y)
    (hinj : ∀ u v : Fin n, u < v → part u = part v → φ u ≠ φ v)
    (hadj : ∀ p ∈ edges, G.Adj (φ p.1) (φ p.2))
    (hnadj : ∀ p ∈ nonEdges, ¬ G.Adj (φ p.1) (φ p.2))
    (hneg : ∀ p ∈ negEdges, G.NegAdj (φ p.1) (φ p.2)) :
    G.MatchesTemplate T φ := by
  have hmemX : ∀ u, part u = 0 → φ u ∈ X := fun u hu ↦ by simpa [hu] using hmem u
  have hmemY : ∀ u, part u = 1 → φ u ∈ Y := fun u hu ↦ by simpa [hu] using hmem u
  have fin2_cases : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
  have hpart_edges : ∀ u v : Fin n, pairSym edges u v = true → part u ≠ part v := by
    intro u v huv heq
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk u (List.mem_finRange u))
      v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h2
    rcases h2.1 with hnot | hne
    · exact Bool.false_ne_true (hnot.symm.trans huv)
    · exact hne heq
  have hadj_sym : ∀ u v : Fin n, pairSym edges u v = true → G.Adj (φ u) (φ v) :=
    forall_pairSym (fun _ _ h ↦ h.symm) edges hadj
  have hnadj_sym : ∀ u v : Fin n, pairSym nonEdges u v = true → ¬ G.Adj (φ u) (φ v) :=
    forall_pairSym (fun _ _ h ha ↦ h ha.symm) nonEdges hnadj
  have hnadj_lt : ∀ u v : Fin n, u < v → part u ≠ part v → pairSym edges u v = false →
      ¬ G.Adj (φ u) (φ v) := by
    intro u v huv hne hfalse
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk u (List.mem_finRange u))
      v (List.mem_finRange v)
    have htrue : (decide (u < v) && part u != part v && !pairSym edges u v) = true := by
      simp [huv, hne, hfalse]
    simp only [Bool.and_eq_true, htrue, Bool.not_true, Bool.false_or] at h2
    exact hnadj_sym u v h2.2
  have hdisj : ∀ u v : Fin n, part u ≠ part v → φ u ≠ φ v := fun u v hne heq ↦ by
    rcases fin2_cases (part u) with hu | hu <;> rcases fin2_cases (part v) with hv | hv
    · exact hne (hu.trans hv.symm)
    · exact Set.disjoint_left.mp hXY.disjoint (hmemX u hu) (heq ▸ hmemY v hv)
    · exact Set.disjoint_left.mp hXY.disjoint (heq ▸ hmemX v hv) (hmemY u hu)
    · exact hne (hu.trans hv.symm)
  have hsame : ∀ u v : Fin n, part u = part v → ¬ G.Adj (φ u) (φ v) := fun u v heq had ↦ by
    rcases fin2_cases (part u) with hu | hu
    · exact Set.disjoint_left.mp hXY.disjoint (hmemX v (heq.symm.trans hu))
        (hXY.mem_of_mem_adj (hmemX u hu) had)
    · exact Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' (hmemY u hu) had.symm)
        (hmemY v (heq.symm.trans hu))
  refine ⟨fun u v heq ↦ ?_, fun u v ↦ ?_, fun u v h ↦ False.elim (hposT u v h), fun u v hn ↦ ?_⟩
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · by_cases hp : part u = part v
      exacts [absurd heq (hinj u v huv hp), absurd heq (hdisj u v hp)]
    · rfl
    · by_cases hp : part v = part u
      exacts [absurd heq.symm (hinj v u hvu hp), absurd heq.symm (hdisj v u hp)]
  · rw [hadjT u v]
    rcases lt_trichotomy u v with huv | rfl | hvu
    · by_cases hp : part u = part v
      · exact ⟨fun h ↦ absurd hp (hpart_edges u v h), fun h ↦ absurd h (hsame u v hp)⟩
      · cases hpair : pairSym edges u v
        · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h (hnadj_lt u v huv hp hpair)⟩
        · exact ⟨fun _ ↦ hadj_sym u v hpair, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd (T.toSimpleGraph.loopless.irrefl u ((hadjT u u).mpr h)) id,
        fun h ↦ absurd h (G.not_adj_self (φ u))⟩
    · rw [pairSym_comm, G.adj_comm]
      by_cases hp : part v = part u
      · exact ⟨fun h ↦ absurd hp (hpart_edges v u h), fun h ↦ absurd h (hsame v u hp)⟩
      · cases hpair : pairSym edges v u
        · exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h (hnadj_lt v u hvu hp hpair)⟩
        · exact ⟨fun _ ↦ hadj_sym v u hpair, fun _ ↦ rfl⟩
  · exact forall_pairSym (P := fun u v ↦ G.NegAdj (φ u) (φ v))
      (fun _ _ h ↦ h.symm) negEdges hneg u v ((hnegT u v).mp hn)

private def partZ1 : Fin 5 → Fin 2 | 0 | 1 => 0 | 2 | 3 | 4 => 1
private def partZ2 : Fin 6 → Fin 2 | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1

/-- Construct a `MatchesTemplate Z1` witness in a signed bigraph `(X, Y)`. -/
theorem matchesTemplate_Z1_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {yl yr xi xj xk : V}
    (hyl : yl ∈ Y) (hyr : yr ∈ Y) (hxi : xi ∈ X) (hxj : xj ∈ X) (hxk : xk ∈ X)
    (hy : yl ≠ yr) (hij : xi ≠ xj) (hik : xi ≠ xk) (hjk : xj ≠ xk)
    (hnkl : ¬ G.Adj xk yl) (hri : G.NegAdj yr xi) (hrj : G.NegAdj yr xj)
    (hli : G.Adj yl xi) (hlj : G.Adj yl xj) (hrk : G.Adj yr xk) :
    G.MatchesTemplate Z1 ![yl, yr, xi, xj, xk] :=
  matchesTemplate_of_bip_list hXY.symm edgesZ1 negZ1 [(0, 4)]
    Z1_adj_iff Z1_reqPos_adj Z1_reqNeg_adj partZ1 (by rw [edgesZ1_def]; decide)
    ![yl, yr, xi, xj, xk]
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [partZ1])
    (by rw [edgesZ1_def]; simp [hli, hlj, hri.adj, hrj.adj, hrk])
    (fun _ hp ↦ by simp only [List.mem_singleton] at hp; subst hp; exact fun h ↦ hnkl h.symm)
    (by rw [negZ1_def]; simp [hri, hrj])

/-- Construct a `MatchesTemplate Z2` witness in a signed bigraph `(X, Y)`. -/
theorem matchesTemplate_Z2_of {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {yl yq yr xi xj xk : V}
    (hyl : yl ∈ Y) (hyq : yq ∈ Y) (hyr : yr ∈ Y) (hxi : xi ∈ X) (hxj : xj ∈ X) (hxk : xk ∈ X)
    (hylq : yl ≠ yq) (hylr : yl ≠ yr) (hyqr : yq ≠ yr)
    (hij : xi ≠ xj) (hik : xi ≠ xk) (hjk : xj ≠ xk)
    (hnkl : ¬ G.Adj xk yl) (hnkq : ¬ G.Adj xk yq)
    (hli : G.NegAdj yl xi) (hqi : G.NegAdj yq xi) (hrj : G.NegAdj yr xj)
    (hlj : G.Adj yl xj) (hqj : G.Adj yq xj) (hri : G.Adj yr xi) (hrk : G.Adj yr xk) :
    G.MatchesTemplate Z2 ![yl, yq, yr, xi, xj, xk] :=
  matchesTemplate_of_bip_list hXY.symm edgesZ2 negZ2 [(0, 5), (1, 5)]
    Z2_adj_iff Z2_reqPos_adj Z2_reqNeg_adj partZ2 (by rw [edgesZ2_def]; decide)
    ![yl, yq, yr, xi, xj, xk]
    (fun u ↦ by fin_cases u <;> assumption)
    (fun u v huv heq ↦ by fin_cases u <;> fin_cases v <;> simp_all [partZ2])
    (by rw [edgesZ2_def]; simp [hli.adj, hlj, hqi.adj, hqj, hri, hrj.adj, hrk])
    (fun _ hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [fun h ↦ hnkl h.symm, fun h ↦ hnkq h.symm])
    (by rw [negZ2_def]; simp [hli, hqi, hrj])

end BasicAndHelpers

section LemmaZ1

/-- If an isolate-free non-separable signed bigraph without signed simplicial edges contains the
auxiliary configuration `Z₁` with `xᵢ, xⱼ ∈ N(y₀)`, then it contains `F₂`, `F₃`, `F₄`, or `F₅`. -/
theorem nonseparableZ1 {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v)
    (hβ : 0 < β) (hno_sim : ∀ u v, G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {i j k : Fin α} {l r : Fin β}
    (hi0 : G.Adj (x i).1 (y ⟨0, hβ⟩).1) (hj0 : G.Adj (x j).1 (y ⟨0, hβ⟩).1)
    (hm : G.MatchesTemplate Z1 ![(y l).1, (y r).1, (x i).1, (x j).1, (x k).1]) :
    G.ContainsTemplate F2 ∨ G.ContainsTemplate F3 ∨
      G.ContainsTemplate F4 ∨ G.ContainsTemplate F5 := by
  classical
  let P : Fin α → Prop := fun k' ↦ ∃ (i' j' : Fin α) (l' r' : Fin β),
    G.Adj (x i').1 (y ⟨0, hβ⟩).1 ∧ G.Adj (x j').1 (y ⟨0, hβ⟩).1 ∧
    G.MatchesTemplate Z1 ![(y l').1, (y r').1, (x i').1, (x j').1, (x k').1]
  let S : Finset (Fin α) := Finset.univ.filter P
  have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, j, l, r, hi0, hj0, hm⟩⟩
  obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S Fin.val hSne
  obtain ⟨i, j, l, r, hi0, hj0, hm⟩ := (Finset.mem_filter.mp hkS).2
  have hk_le : ∀ {k' : Fin α}, P k' → k' ≤ k := fun hk' ↦
    Fin.le_def.mpr (hk_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩))
  have ne_lr : l ≠ r := fun h ↦ (hm.1.ne (by decide : (0 : Fin 5) ≠ 1)) (by simp [h])
  have ne_ij : i ≠ j := fun h ↦ (hm.1.ne (by decide : (2 : Fin 5) ≠ 3)) (by simp [h])
  have ne_ik : i ≠ k := fun h ↦ (hm.1.ne (by decide : (2 : Fin 5) ≠ 4)) (by simp [h])
  have ne_jk : j ≠ k := fun h ↦ (hm.1.ne (by decide : (3 : Fin 5) ≠ 4)) (by simp [h])
  have nadj_kl : ¬ G.Adj (x k).1 (y l).1 :=
    fun h ↦ ((hm.2.1 0 4).not.mp (by rw [Z1_adj_iff, edgesZ1_def]; decide)) h.symm
  have neg_ir : G.NegAdj (x i).1 (y r).1 :=
    ((hm.2.2.2 1 2) (by rw [Z1_reqNeg_adj, negZ1_def]; decide)).symm
  have neg_jr : G.NegAdj (x j).1 (y r).1 :=
    ((hm.2.2.2 1 3) (by rw [Z1_reqNeg_adj, negZ1_def]; decide)).symm
  have adj_kr : G.Adj (x k).1 (y r).1 :=
    ((hm.2.1 1 4).mp (by rw [Z1_adj_iff, edgesZ1_def]; decide)).symm
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos k) hβ
  have hi_all : ∀ q : Fin β, G.Adj (x i).1 (y q).1 := fun q ↦
    (hbasic.2.1 i hi0).symm.subset (y q).2
  have hj_all : ∀ q : Fin β, G.Adj (x j).1 (y q).1 := fun q ↦
    (hbasic.2.1 j hj0).symm.subset (y q).2
  have hsim_kr : G.toSimpleGraph.IsSimplicialAdj (x k).1 (y r).1 := by
    by_contra hnsim
    obtain ⟨k', l', hkk', hl'r, hk'r, _, hnk'l'⟩ := hbasic.2.2.2.2 k r adj_kr hnsim
    have hk'i : i ≠ k' := fun h ↦ hnk'l' (h ▸ hi_all l')
    have hk'j : j ≠ k' := fun h ↦ hnk'l' (h ▸ hj_all l')
    have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l').2 (y r).2 (x i).2 (x j).2 (x k').2
      (coe_equiv_ne hl'r.ne) (coe_equiv_ne ne_ij)
      (coe_equiv_ne hk'i) (coe_equiv_ne hk'j)
      hnk'l' neg_ir.symm neg_jr.symm (hi_all l').symm (hj_all l').symm hk'r.symm
    exact hkk'.not_ge (hk_le ⟨i, j, l', r, hi0, hj0, hm'⟩)
  obtain ⟨a, b, hak, hbr, har, hkb, hab⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_kr
      (hno_sim _ _ adj_kr)
  have hbl : b ≠ l := fun h ↦ nadj_kl (h ▸ hkb)
  by_cases hal : G.Adj (x a).1 (y l).1
  · right; right; right
    by_cases hai : a ≠ i
    · exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x i).2 (x a).2 (y r).2 (y b).2 (y l).2
        (coe_equiv_ne ne_ik.symm) (coe_equiv_ne hak.symm) (coe_equiv_ne hai.symm)
        (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hbl)
        nadj_kl neg_ir hab adj_kr hkb (hi_all b) (hi_all l) har hal
    · push Not at hai
      have haj : a ≠ j := hai ▸ ne_ij
      exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2
        (coe_equiv_ne ne_jk.symm) (coe_equiv_ne hak.symm) (coe_equiv_ne haj.symm)
        (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hbl)
        nadj_kl neg_jr hab adj_kr hkb (hj_all b) (hj_all l) har hal
  · have hai : a ≠ i := fun h ↦ hal (h ▸ hi_all l)
    have haj : a ≠ j := fun h ↦ hal (h ▸ hj_all l)
    by_cases hsim_ar : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y r).1
    · obtain ⟨c, d, hca, hdr, hcr, had, hcd⟩ :=
        exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ar
          (hno_sim _ _ har)
      have hcb : G.Adj (x c).1 (y b).1 := by
        by_contra hncb
        have hkc : k < c := lt_left_of_adj_not_adj hXY_ord hkb hncb
        have hncl : ¬ G.Adj (x c).1 (y l).1 :=
          fun h ↦ nadj_kl (hXY_ord.2.2.1 hkc.le h)
        have hci : i ≠ c := fun h ↦ hncl (h ▸ hi_all l)
        have hcj : j ≠ c := fun h ↦ hncl (h ▸ hj_all l)
        have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l).2 (y r).2 (x i).2 (x j).2 (x c).2
          (coe_equiv_ne ne_lr) (coe_equiv_ne ne_ij)
          (coe_equiv_ne hci) (coe_equiv_ne hcj)
          hncl neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hcr.symm
        exact hkc.not_ge (hk_le ⟨i, j, l, r, hi0, hj0, hm'⟩)
      by_cases hdb : d = b
      · by_cases hci : c = i
        · left
          exact containsTemplate_F2_of hXY_ord.1.symm (y r).2 (y b).2 (x j).2 (x i).2 (x a).2
            (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_ij.symm)
            (coe_equiv_ne haj.symm) (coe_equiv_ne hai.symm)
            neg_jr.symm neg_ir.symm (hdb ▸ hci ▸ hcd).symm hab.symm
            har.symm (hj_all b).symm
        · by_cases hcj : c = j
          · left
            exact containsTemplate_F2_of hXY_ord.1.symm (y r).2 (y b).2 (x i).2 (x j).2 (x a).2
              (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_ij)
              (coe_equiv_ne hai.symm) (coe_equiv_ne haj.symm)
              neg_ir.symm neg_jr.symm (hdb ▸ hcj ▸ hcd).symm hab.symm
              har.symm (hi_all b).symm
          · right; left
            exact containsTemplate_F3_of hXY_ord.1.symm (y r).2 (y b).2
              (x i).2 (x j).2 (x c).2 (x a).2
              (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_ij)
              (coe_equiv_ne (Ne.symm hci)) (coe_equiv_ne hai.symm)
              (coe_equiv_ne (Ne.symm hcj)) (coe_equiv_ne haj.symm) (coe_equiv_ne hca)
              neg_ir.symm neg_jr.symm (hdb ▸ hcd).symm hab.symm
              hcr.symm har.symm (hi_all b).symm (hj_all b).symm
      · right; right; left
        by_cases hci : c ≠ i
        · exact containsTemplate_F4_of hXY_ord.1 (x i).2 (x c).2 (x a).2 (y r).2 (y d).2 (y b).2
            (coe_equiv_ne hci.symm) (coe_equiv_ne hai.symm) (coe_equiv_ne hca)
            (coe_equiv_ne hdr.symm) (coe_equiv_ne hbr.symm) (coe_equiv_ne hdb)
            neg_ir hcd hab (hi_all d) (hi_all b) hcr hcb har had
        · push Not at hci
          have hcj : c ≠ j := hci ▸ ne_ij
          exact containsTemplate_F4_of hXY_ord.1 (x j).2 (x c).2 (x a).2 (y r).2 (y d).2 (y b).2
            (coe_equiv_ne hcj.symm) (coe_equiv_ne haj.symm) (coe_equiv_ne hca)
            (coe_equiv_ne hdr.symm) (coe_equiv_ne hbr.symm) (coe_equiv_ne hdb)
            neg_jr hcd hab (hj_all d) (hj_all b) hcr hcb har had
    · right; right; right
      obtain ⟨c, d, hac, hdr, hcr, had, hncd⟩ := hbasic.2.2.2.2 a r har hsim_ar
      have hck : c ≤ k := by
        by_contra hkc; push Not at hkc
        have hncl : ¬ G.Adj (x c).1 (y l).1 :=
          fun h ↦ nadj_kl (hXY_ord.2.2.1 hkc.le h)
        have hci : i ≠ c := fun h ↦ hncl (h ▸ hi_all l)
        have hcj : j ≠ c := fun h ↦ hncl (h ▸ hj_all l)
        have hm' := matchesTemplate_Z1_of hXY_ord.1 (y l).2 (y r).2 (x i).2 (x j).2 (x c).2
          (coe_equiv_ne ne_lr) (coe_equiv_ne ne_ij)
          (coe_equiv_ne hci) (coe_equiv_ne hcj)
          hncl neg_ir.symm neg_jr.symm (hi_all l).symm (hj_all l).symm hcr.symm
        exact hkc.not_ge (hk_le ⟨i, j, l, r, hi0, hj0, hm'⟩)
      have hcb : G.Adj (x c).1 (y b).1 := hXY_ord.2.2.1 hck hkb
      have hcj : c ≠ j := fun h ↦ hncd (h ▸ hj_all d)
      have hdb : d ≠ b := fun h ↦ hncd (h ▸ hcb)
      exact containsTemplate_F5_of hXY_ord.1 (x c).2 (x j).2 (x a).2 (y r).2 (y b).2 (y d).2
        (coe_equiv_ne hcj) (coe_equiv_ne hac.ne') (coe_equiv_ne haj.symm)
        (coe_equiv_ne hbr.symm) (coe_equiv_ne hdr.ne') (coe_equiv_ne hdb.symm)
        hncd neg_jr hab hcr hcb (hj_all b) (hj_all d) har had

end LemmaZ1

section LemmaZ2

/-- If an isolate-free non-separable signed bigraph without signed simplicial edges contains the
auxiliary configuration `Z₂` with `xᵢ, xⱼ ∈ N(y₀)`, then it contains `F₃`, `F₄`, `F₅`, or `F₆`. -/
theorem nonseparableZ2 {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hns : G.IsNonSeparableBigraph)
    (hXY_ord : G.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.toSimpleGraph.IsIsolated v)
    (hβ : 0 < β) (hno_sim : ∀ u v, G.Adj u v → ¬ G.IsSignedSimplicialAdj u v)
    {i j k : Fin α} {l q r : Fin β}
    (hi0 : G.Adj (x i).1 (y ⟨0, hβ⟩).1) (hj0 : G.Adj (x j).1 (y ⟨0, hβ⟩).1)
    (hm : G.MatchesTemplate Z2 ![(y l).1, (y q).1, (y r).1, (x i).1, (x j).1, (x k).1]) :
    G.ContainsTemplate F3 ∨ G.ContainsTemplate F4 ∨
      G.ContainsTemplate F5 ∨ G.ContainsTemplate F6 := by
  classical
  let P : Fin α → Prop := fun k' ↦ ∃ (i' j' : Fin α) (l' q' r' : Fin β),
    G.Adj (x i').1 (y ⟨0, hβ⟩).1 ∧ G.Adj (x j').1 (y ⟨0, hβ⟩).1 ∧
    G.MatchesTemplate Z2 ![(y l').1, (y q').1, (y r').1, (x i').1, (x j').1, (x k').1]
  let S : Finset (Fin α) := Finset.univ.filter P
  have hSne : S.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, j, l, q, r, hi0, hj0, hm⟩⟩
  obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S Fin.val hSne
  obtain ⟨i, j, l, q, r, hi0, hj0, hm⟩ := (Finset.mem_filter.mp hkS).2
  have hk_le : ∀ {k' : Fin α}, P k' → k' ≤ k := fun hk' ↦
    Fin.le_def.mpr (hk_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩))
  have ne_lq : l ≠ q := fun h ↦ (hm.1.ne (by decide : (0 : Fin 6) ≠ 1)) (by simp [h])
  have ne_lr : l ≠ r := fun h ↦ (hm.1.ne (by decide : (0 : Fin 6) ≠ 2)) (by simp [h])
  have ne_qr : q ≠ r := fun h ↦ (hm.1.ne (by decide : (1 : Fin 6) ≠ 2)) (by simp [h])
  have ne_ij : i ≠ j := fun h ↦ (hm.1.ne (by decide : (3 : Fin 6) ≠ 4)) (by simp [h])
  have ne_jk : j ≠ k := fun h ↦ (hm.1.ne (by decide : (4 : Fin 6) ≠ 5)) (by simp [h])
  have nadj_kl : ¬ G.Adj (x k).1 (y l).1 :=
    fun h ↦ ((hm.2.1 0 5).not.mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)) h.symm
  have nadj_kq : ¬ G.Adj (x k).1 (y q).1 :=
    fun h ↦ ((hm.2.1 1 5).not.mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)) h.symm
  have neg_il : G.NegAdj (x i).1 (y l).1 :=
    ((hm.2.2.2 0 3) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have neg_iq : G.NegAdj (x i).1 (y q).1 :=
    ((hm.2.2.2 1 3) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have neg_jr : G.NegAdj (x j).1 (y r).1 :=
    ((hm.2.2.2 2 4) (by rw [Z2_reqNeg_adj, negZ2_def]; decide)).symm
  have adj_jl : G.Adj (x j).1 (y l).1 :=
    ((hm.2.1 0 4).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_jq : G.Adj (x j).1 (y q).1 :=
    ((hm.2.1 1 4).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_ir : G.Adj (x i).1 (y r).1 :=
    ((hm.2.1 2 3).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have adj_kr : G.Adj (x k).1 (y r).1 :=
    ((hm.2.1 2 5).mp (by rw [Z2_adj_iff, edgesZ2_def]; decide)).symm
  have hbasic := basic_non_sep hns hXY_ord hiso (Fin.pos k) hβ
  have hi_all : ∀ p : Fin β, G.Adj (x i).1 (y p).1 := fun p ↦
    (hbasic.2.1 i hi0).symm.subset (y p).2
  have hj_all : ∀ p : Fin β, G.Adj (x j).1 (y p).1 := fun p ↦
    (hbasic.2.1 j hj0).symm.subset (y p).2
  have hsim_kr : G.toSimpleGraph.IsSimplicialAdj (x k).1 (y r).1 := by
    by_contra hnsim
    obtain ⟨a, b, hka, _, har, hkb, hnab⟩ := hbasic.2.2.2.2 k r adj_kr hnsim
    have hlb : l < b := lt_right_of_adj_not_adj hXY_ord hkb (show ¬ G.Adj _ _ from nadj_kl)
    have hqb : q < b := lt_right_of_adj_not_adj hXY_ord hkb (show ¬ G.Adj _ _ from nadj_kq)
    have hnal : ¬ G.Adj (x a).1 (y l).1 :=
      fun h ↦ hnab ((hXY_ord.2.2.2 hlb.le h.symm).symm)
    have hnaq : ¬ G.Adj (x a).1 (y q).1 :=
      fun h ↦ hnab ((hXY_ord.2.2.2 hqb.le h.symm).symm)
    have hai : i ≠ a := fun h ↦ hnal (h ▸ hi_all l)
    have haj : j ≠ a := fun h ↦ hnal (h ▸ hj_all l)
    have hm' := matchesTemplate_Z2_of hXY_ord.1 (y l).2 (y q).2 (y r).2 (x i).2 (x j).2 (x a).2
      (coe_equiv_ne ne_lq) (coe_equiv_ne ne_lr) (coe_equiv_ne ne_qr)
      (coe_equiv_ne ne_ij) (coe_equiv_ne hai) (coe_equiv_ne haj)
      hnal hnaq neg_il.symm neg_iq.symm neg_jr.symm
      adj_jl.symm adj_jq.symm adj_ir.symm har.symm
    exact hka.not_ge (hk_le ⟨i, j, l, q, r, hi0, hj0, hm'⟩)
  obtain ⟨a, b, hak, hbr, har, hkb, hab⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_kr
      (hno_sim _ _ adj_kr)
  have hbl : b ≠ l := fun h ↦ nadj_kl (h ▸ hkb)
  have hbq : b ≠ q := fun h ↦ nadj_kq (h ▸ hkb)
  by_cases hai : a = i
  · right; right; left
    exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2
      (coe_equiv_ne ne_jk.symm) (coe_equiv_ne hak.symm) (coe_equiv_ne (hai ▸ ne_ij.symm))
      (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hbl)
      nadj_kl neg_jr hab adj_kr hkb (hj_all b) adj_jl har (hai ▸ neg_il.adj)
  · by_cases haj : a = j
    · left
      exact containsTemplate_F3_of hXY_ord.1 (x i).2 (x j).2 (y l).2 (y q).2 (y b).2 (y r).2
        (coe_equiv_ne ne_ij) (coe_equiv_ne ne_lq) (coe_equiv_ne hbl.symm)
        (coe_equiv_ne ne_lr) (coe_equiv_ne hbq.symm) (coe_equiv_ne ne_qr)
        (coe_equiv_ne hbr) neg_il neg_iq (haj ▸ hab) neg_jr (hi_all b) adj_ir
        adj_jl adj_jq
    · by_cases haq : G.Adj (x a).1 (y q).1
      · right; right; left
        exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y q).2
          (coe_equiv_ne ne_jk.symm) (coe_equiv_ne hak.symm) (coe_equiv_ne (Ne.symm haj))
          (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_qr.symm) (coe_equiv_ne hbq)
          nadj_kq neg_jr hab adj_kr hkb (hj_all b) adj_jq har haq
      · by_cases hal : G.Adj (x a).1 (y l).1
        · right; right; left
          exact containsTemplate_F5_of hXY_ord.1 (x k).2 (x j).2 (x a).2 (y r).2 (y b).2 (y l).2
            (coe_equiv_ne ne_jk.symm) (coe_equiv_ne hak.symm) (coe_equiv_ne (Ne.symm haj))
            (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hbl)
            nadj_kl neg_jr hab adj_kr hkb (hj_all b) adj_jl har hal
        · have max_of_adj_r : ∀ {c : Fin α}, c ≠ i → c ≠ j → G.Adj (x c).1 (y r).1 →
              G.Adj (x c).1 (y b).1 := by
            intro c hci hcj hcr
            by_contra hncb
            have hkc : k < c := lt_left_of_adj_not_adj hXY_ord hkb hncb
            have hncl : ¬ G.Adj (x c).1 (y l).1 :=
              fun h ↦ nadj_kl (hXY_ord.2.2.1 hkc.le h)
            have hncq : ¬ G.Adj (x c).1 (y q).1 :=
              fun h ↦ nadj_kq (hXY_ord.2.2.1 hkc.le h)
            have hm' := matchesTemplate_Z2_of hXY_ord.1 (y l).2 (y q).2 (y r).2
              (x i).2 (x j).2 (x c).2
              (coe_equiv_ne ne_lq) (coe_equiv_ne ne_lr) (coe_equiv_ne ne_qr)
              (coe_equiv_ne ne_ij) (coe_equiv_ne hci.symm) (coe_equiv_ne hcj.symm)
              hncl hncq neg_il.symm neg_iq.symm neg_jr.symm
              adj_jl.symm adj_jq.symm adj_ir.symm hcr.symm
            exact hkc.not_ge (hk_le ⟨i, j, l, q, r, hi0, hj0, hm'⟩)
          by_cases hsim_ar : G.toSimpleGraph.IsSimplicialAdj (x a).1 (y r).1
          · obtain ⟨c, d, hca, hdr, hcr, had, hcd⟩ :=
              exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hXY_ord hsim_ar
                (hno_sim _ _ har)
            have hdl : d ≠ l := fun h ↦ hal (h ▸ had)
            have hdq : d ≠ q := fun h ↦ haq (h ▸ had)
            by_cases hci : c = i
            · right; right; left
              exact containsTemplate_F5_of hXY_ord.1 (x a).2 (x j).2 (x c).2
                (y r).2 (y d).2 (y l).2
                (coe_equiv_ne haj) (coe_equiv_ne hca.symm) (coe_equiv_ne (hci ▸ ne_ij.symm))
                (coe_equiv_ne hdr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hdl)
                hal neg_jr hcd har had (hj_all d) adj_jl hcr (hci ▸ neg_il.adj)
            · by_cases hcj : c = j
              · left
                exact containsTemplate_F3_of hXY_ord.1 (x i).2 (x j).2
                  (y l).2 (y q).2 (y d).2 (y r).2
                  (coe_equiv_ne ne_ij) (coe_equiv_ne ne_lq) (coe_equiv_ne hdl.symm)
                  (coe_equiv_ne ne_lr) (coe_equiv_ne hdq.symm) (coe_equiv_ne ne_qr)
                  (coe_equiv_ne hdr) neg_il neg_iq (hcj ▸ hcd) neg_jr
                  (hi_all d) adj_ir adj_jl adj_jq
              · have hcb : G.Adj (x c).1 (y b).1 := max_of_adj_r hci hcj hcr
                by_cases hcq : G.Adj (x c).1 (y q).1
                · right; right; left
                  exact containsTemplate_F5_of hXY_ord.1 (x a).2 (x j).2 (x c).2
                    (y r).2 (y d).2 (y q).2
                    (coe_equiv_ne haj) (coe_equiv_ne hca.symm) (coe_equiv_ne (Ne.symm hcj))
                    (coe_equiv_ne hdr.symm) (coe_equiv_ne ne_qr.symm) (coe_equiv_ne hdq)
                    haq neg_jr hcd har had (hj_all d) adj_jq hcr hcq
                · by_cases hbd : b = d
                  · by_cases hcl : G.Adj (x c).1 (y l).1
                    · right; right; left
                      exact containsTemplate_F5_of hXY_ord.1 (x a).2 (x j).2 (x c).2
                        (y r).2 (y b).2 (y l).2
                        (coe_equiv_ne haj) (coe_equiv_ne hca.symm) (coe_equiv_ne (Ne.symm hcj))
                        (coe_equiv_ne hbr.symm) (coe_equiv_ne ne_lr.symm) (coe_equiv_ne hbl)
                        hal neg_jr (hbd ▸ hcd) har hab.adj (hj_all b) adj_jl hcr hcl
                    · right; right; right
                      exact containsTemplate_F6_of hXY_ord.1 (x a).2 (x c).2 (x j).2 (x i).2
                        (y b).2 (y r).2 (y l).2 (y q).2
                        (coe_equiv_ne hca.symm) (coe_equiv_ne haj) (coe_equiv_ne hai)
                        (coe_equiv_ne hcj) (coe_equiv_ne hci) (coe_equiv_ne ne_ij.symm)
                        (coe_equiv_ne hbr) (coe_equiv_ne hbl) (coe_equiv_ne hbq)
                        (coe_equiv_ne ne_lr.symm) (coe_equiv_ne ne_qr.symm)
                        (coe_equiv_ne ne_lq)
                        hal haq hcl hcq hab (hbd ▸ hcd) neg_jr neg_il neg_iq
                        har hcr (hj_all b) adj_jl adj_jq (hi_all b) adj_ir
                  · right; left
                    exact containsTemplate_F4_of hXY_ord.1 (x j).2 (x a).2 (x c).2
                      (y r).2 (y b).2 (y d).2
                      (coe_equiv_ne (Ne.symm haj)) (coe_equiv_ne (Ne.symm hcj))
                      (coe_equiv_ne hca.symm) (coe_equiv_ne hbr.symm) (coe_equiv_ne hdr.symm)
                      (coe_equiv_ne hbd) neg_jr hab hcd (hj_all b) (hj_all d) har had hcr hcb
          · right; right; left
            obtain ⟨c, d, hac, hdr, hcr, had, hncd⟩ := hbasic.2.2.2.2 a r har hsim_ar
            have hcj : c ≠ j := fun h ↦ hncd (h ▸ hj_all d)
            have hci : c ≠ i := fun h ↦ hncd (h ▸ hi_all d)
            have hcb : G.Adj (x c).1 (y b).1 := max_of_adj_r hci hcj hcr
            have hdb : d ≠ b := fun h ↦ hncd (h ▸ hcb)
            exact containsTemplate_F5_of hXY_ord.1 (x c).2 (x j).2 (x a).2
              (y r).2 (y b).2 (y d).2
              (coe_equiv_ne hcj) (coe_equiv_ne hac.ne') (coe_equiv_ne (Ne.symm haj))
              (coe_equiv_ne hbr.symm) (coe_equiv_ne hdr.ne') (coe_equiv_ne hdb.symm)
              hncd neg_jr hab hcr hcb (hj_all b) (hj_all d) har had

end LemmaZ2

end Papers.arxiv_2512_14886
