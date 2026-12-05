module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj, A. Senthil Thilak, "Efficient
   $k$-limited Dominating Broadcasts in Product Graphs", arXiv:2502.04087,
   https://arxiv.org/abs/2502.04087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.04087/README.md.
-/

public import Papers.arxiv_2502_04087.StandardGraphs
public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Efficient $k$-Limited Dominating Broadcasts on Lexicographic Products

Formalization of Section 2.2.1 (`m.tex:290-405`) of Bharadwaj and A. Senthil Thilak,
"Efficient $k$-limited Dominating Broadcasts in Product Graphs", `arXiv:2502.04087`, using
standard Lean axioms only.

## Main declarations

- **Fiber uniqueness and radius-`1` characterization**:
  `snd_eq_of_isEfficientKLimited_lexProd`,
  `snd_eq_of_isEfficientKLimitedBroadcast_lexProd`,
  `exists_eccent_le_one_of_lexProd_eq_one`, `radius_eq_one_of_lexProd_eq_one`,
  `not_prop_of_isIsolated`.
- **General base lower bound and radius-`1` lifting**:
  `isKEfficientlyDominatable_of_lexProd`, `mcr_le_mcr_lexProd`,
  `mcr_lexProd_eq_mcr_of_radius_eq_one`.
- **Lexicographic products with paths (`P_m · H`)**:
  `mcr_pathGraph_lexProd_eq_one_iff`, `mcr_pathGraph_lexProd_of_radius_ne_one`,
  `mcr_pathGraph_lexProd`, `mcr_pathGraph_one_lexProd_pathGraph_four`.
- **$[k]-\{1\}$ lifting and Corollary `clex` erratum and repair**:
  `isKOneFreeEfficientlyDominatable_lexProd`, `not_coro_clex_pathGraph_three_top_two`,
  `mcr_lexProd_of_oneFree_of_radius_ne_one`, `two_le_mcr_lexProd_iff`.
- **Lexicographic products with cycles (`C_m · H`) errata and full repair**:
  `mcr_cycleGraph_lexProd_eq_one_iff`, `counterexample_cycleGraph_eight_lexProd_top_two`,
  `counterexample_cycleGraph_eight_lexProd_pathGraph_four`,
  `mcr_cycleGraph_lexProd_of_radius_eq_one`, `mcr_cycleGraph_lexProd_of_radius_ne_one`.

## Source correspondence

Corresponds to `m.tex` Section 2.2.1 (`m.tex:290-405`):
- `Definition 2.1`: `SimpleGraph.lexProd` (`PaperLib`).
- `Observation 2.1` (`m.tex:306-308`):
  `snd_eq_of_isEfficientKLimitedBroadcast_lexProd`.
- `Proposition 2.5` (`m.tex:310-319`):
  `exists_eccent_le_one_of_lexProd_eq_one`, `radius_eq_one_of_lexProd_eq_one`, and boundary check
  `not_prop_of_isIsolated`.
- `Theorem 2.6` (`m.tex:321-326`): `isKEfficientlyDominatable_of_lexProd`, `mcr_le_mcr_lexProd`.
- `Theorem 2.7`, `Theorem 2.8`, `Corollary 2.1` (`m.tex:328-349`):
  `mcr_pathGraph_lexProd_eq_one_iff`, `mcr_pathGraph_lexProd_of_radius_ne_one`,
  `mcr_pathGraph_lexProd`, `mcr_pathGraph_one_lexProd_pathGraph_four`.
- `Theorem 2.9`, `Corollary 2.2`, `Corollary 2.3` (`m.tex:354-365`):
  `isKOneFreeEfficientlyDominatable_lexProd`, `not_coro_clex_pathGraph_three_top_two`,
  `mcr_lexProd_of_oneFree_of_radius_ne_one`, `two_le_mcr_lexProd_iff`.
- `Theorem 2.10` (`m.tex:367-403`): `mcr_cycleGraph_lexProd_eq_one_iff`,
  `counterexample_cycleGraph_eight_lexProd_top_two`,
  `counterexample_cycleGraph_eight_lexProd_pathGraph_four`,
  `mcr_cycleGraph_lexProd_of_radius_eq_one`, `mcr_cycleGraph_lexProd_of_radius_ne_one`.

## Formalization notes

- **Observation 2.1 and Proposition 2.5**: implicitly require the base
  vertex `u` not to be isolated in `G`; `not_prop_of_isIsolated` gives the counterexample
  `G = P_1`, `H = P_4`.
- **Corollary 2.2 (`m.tex:358-360`)**: literal statement omits the hypothesis
  `rad(H) ≠ 1`; `not_coro_clex_pathGraph_three_top_two` refutes it on `P_3 · K_2` (`mcr = 1 ≠ 2`),
  and `mcr_lexProd_of_oneFree_of_radius_ne_one` establishes the repaired equality.
- **Theorem 2.10 (`C_m · H`, `m.tex:367-403`)**:
  (1) literal clause `"And in all other cases"` fails whenever `rad(H) = 1` and `m % 3 ≠ 0`
  (`counterexample_cycleGraph_eight_lexProd_top_two`: `mcr(C_8 · K_2) = 2`);
  (2) `"m ≡ 0 (mod 5) and m ∈ {3, 4}"` is a typo for `"or"`;
  (3) `m = 8` was omitted from `{9, 16, 18, 23}` when `rad(H) ≠ 1`
  (`counterexample_cycleGraph_eight_lexProd_pathGraph_four`: `mcr(C_8 · P_4) = 4`).
  The full repaired formulas are given by `mcr_cycleGraph_lexProd_of_radius_eq_one` and
  `mcr_cycleGraph_lexProd_of_radius_ne_one`.
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph

/-! ### 1. Shared Local Broadcast Helpers -/

section Helpers

private lemma le_gammaEB_of_forall_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k c : ℕ}
    (hk : IsKEfficientlyDominatable G k)
    (hle : ∀ f : V → ℕ, IsEfficientKLimitedBroadcast G k f → c ≤ broadcastCost f) :
    c ≤ gammaEB G k := by
  rw [isKEfficientlyDominatable_iff] at hk
  obtain ⟨f₀, hf₀⟩ := hk
  rw [gammaEB_def]
  refine le_csInf ⟨broadcastCost f₀, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hle f hf

private lemma isEfficientKLimitedBroadcast_of_forall_existsUnique
    {V : Type*} {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hb : ∀ v : V, f v ≤ k)
    (hu : ∀ u : V, ∃! v : V, 1 ≤ f v ∧ G.edist u v ≤ f v) :
    IsEfficientKLimitedBroadcast G k f := by
  rw [isEfficientKLimitedBroadcast_iff]
  refine ⟨hb, fun u ↦ ?_⟩
  simpa only [dominatesVertex_iff] using hu u

private lemma card_closedBallFinset_eq_ncard_metricBall {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (r : ℕ) :
    (G.closedBallFinset v r).card = (G.metricBall v r).ncard := by
  have hcoe : (G.closedBallFinset v r : Set V) = G.metricBall v r := by
    ext u
    simp [G.mem_closedBallFinset, G.mem_metricBall_iff]
  rw [← hcoe, Set.ncard_coe_finset]

private lemma card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast
    {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsEfficientKLimitedBroadcast G k f) :
    Fintype.card V =
      ∑ v ∈ Finset.univ.filter (fun v ↦ decide (1 ≤ f v)),
        (G.closedBallFinset v (f v)).card := by
  classical
  rw [isEfficientKLimitedBroadcast_iff] at hf
  let S : Finset V := Finset.univ.filter (fun v ↦ decide (1 ≤ f v))
  have huniv : Finset.univ = S.biUnion (fun v ↦ G.closedBallFinset v (f v)) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_biUnion, G.mem_closedBallFinset, true_iff]
    obtain ⟨v, hv, _⟩ := hf.2 u
    rw [dominatesVertex_iff] at hv
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, decide_eq_true hv.1⟩, ?_⟩
    rw [SimpleGraph.edist_comm]
    exact hv.2
  have hdisj : (S : Set V).PairwiseDisjoint (fun v ↦ G.closedBallFinset v (f v)) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Finset.coe_filter, Set.mem_ofPred_eq, decide_eq_true_eq] at hv₁ hv₂
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    rw [G.mem_closedBallFinset, SimpleGraph.edist_comm] at hu₁ hu₂
    exact (hf.2 u).unique (dominatesVertex_iff.mpr ⟨hv₁.2, hu₁⟩)
      (dominatesVertex_iff.mpr ⟨hv₂.2, hu₂⟩)
  calc Fintype.card V
      = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (S.biUnion (fun v ↦ G.closedBallFinset v (f v))).card := congrArg Finset.card huniv
    _ = ∑ v ∈ S, (G.closedBallFinset v (f v)).card := Finset.card_biUnion hdisj

private lemma not_isKOneFreeEfficientlyDominatable_le_one {V : Type*} [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : r ≤ 1) :
    ¬ IsKOneFreeEfficientlyDominatable G r := by
  rw [isKOneFreeEfficientlyDominatable_iff]
  rintro ⟨f, hf, hfree⟩
  obtain ⟨u⟩ := ‹Nonempty V›
  have hf' := isEfficientKLimitedBroadcast_iff.mp hf
  obtain ⟨v, hv, _⟩ := hf'.2 u
  rw [dominatesVertex_iff] at hv
  have hbd := hf'.1 v
  have hne := hfree v
  omega

private lemma isKOneFreeEfficientlyDominatable_mono {V : Type*} {G : SimpleGraph V}
    {k₁ k₂ : ℕ} (hk : IsKOneFreeEfficientlyDominatable G k₁) (hle : k₁ ≤ k₂) :
    IsKOneFreeEfficientlyDominatable G k₂ := by
  rw [isKOneFreeEfficientlyDominatable_iff] at hk ⊢
  obtain ⟨f, hf, hfree⟩ := hk
  exact ⟨f, hf.mono hle, hfree⟩

private lemma radius_pathGraph_four : (pathGraph 4).radius = 2 := by
  refine le_antisymm ?_ ?_
  · refine (radius_le_eccent (G := pathGraph 4) (u := 1)).trans ?_
    rw [eccent_le_iff]
    intro u
    rw [edist_pathGraph]
    fin_cases u <;> decide
  · refine le_iInf fun v ↦ ?_
    fin_cases v
    · exact (by rw [edist_pathGraph]; decide : (2 : ℕ∞) ≤ (pathGraph 4).edist 0 3).trans
        edist_le_eccent
    · exact (by rw [edist_pathGraph]; decide : (2 : ℕ∞) ≤ (pathGraph 4).edist 1 3).trans
        edist_le_eccent
    · exact (by rw [edist_pathGraph]; decide : (2 : ℕ∞) ≤ (pathGraph 4).edist 2 0).trans
        edist_le_eccent
    · exact (by rw [edist_pathGraph]; decide : (2 : ℕ∞) ≤ (pathGraph 4).edist 3 0).trans
        edist_le_eccent

end Helpers

/-! ### 2. Fiber Uniqueness, Radius-`1` Characterization, and Base Lower Bound -/

section LexProdFoundations

/-- **Fiber uniqueness observation ($k$-ELB version)**: if `u : V` is not isolated in `G`, then
in any efficient $k$-limited broadcast `f` of `G.lexProd H`, at most one vertex in the `H`-fiber
`{u} × W` can broadcast (`1 ≤ f (u, w₁) → 1 ≤ f (u, w₂) → w₁ = w₂`). -/
theorem snd_eq_of_isEfficientKLimited_lexProd {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hf : IsEfficientKLimited (G.lexProd H) k f) {u : V} (hu : ¬ G.IsIsolated u)
    {w₁ w₂ : W} (h1 : 1 ≤ f (u, w₁)) (h2 : 1 ≤ f (u, w₂)) : w₁ = w₂ := by
  obtain ⟨u', huu'⟩ := exists_adj_iff_not_isIsolated.mpr hu
  have hadj1 : (G.lexProd H).Adj (u', w₁) (u, w₁) := lexProd_adj.mpr (Or.inl huu'.symm)
  have hadj2 : (G.lexProd H).Adj (u', w₁) (u, w₂) := lexProd_adj.mpr (Or.inl huu'.symm)
  have hd1 : DominatesVertex (G.lexProd H) f (u, w₁) (u', w₁) :=
    dominatesVertex_iff.mpr
      ⟨h1, by rw [edist_eq_one_iff_adj.mpr hadj1]; exact Nat.cast_le.mpr h1⟩
  have hd2 : DominatesVertex (G.lexProd H) f (u, w₂) (u', w₁) :=
    dominatesVertex_iff.mpr
      ⟨h2, by rw [edist_eq_one_iff_adj.mpr hadj2]; exact Nat.cast_le.mpr h2⟩
  exact congrArg Prod.snd ((isEfficientKLimited_iff.mp hf).2 (u', w₁) (u, w₁) (u, w₂) hd1 hd2)

/-- **Fiber uniqueness observation**: if `u : V` is not isolated in `G`, then any $k$-ELDB `f`
of `G.lexProd H` has at most one broadcasting vertex in the fiber `{u} × W`. -/
theorem snd_eq_of_isEfficientKLimitedBroadcast_lexProd {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f) {u : V} (hu : ¬ G.IsIsolated u)
    {w₁ w₂ : W} (h1 : 1 ≤ f (u, w₁)) (h2 : 1 ≤ f (u, w₂)) : w₁ = w₂ :=
  snd_eq_of_isEfficientKLimited_lexProd hf.isEfficientKLimited hu h1 h2

/-- **Fiber radius-`1` proposition (eccentricity form)**: if `u : V` is not isolated in `G`, `f`
is a $k$-ELDB of `G.lexProd H`, and `f (u, v) = 1`, then `H.eccent v ≤ 1`. -/
theorem exists_eccent_le_one_of_lexProd_eq_one {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f) {u : V} (hu : ¬ G.IsIsolated u)
    {v : W} (hfuv : f (u, v) = 1) : H.eccent v ≤ 1 := by
  rw [eccent_le_one_iff]
  intro w hvw
  by_contra hnadj
  have hdom := (isEfficientKLimitedBroadcast_iff.mp hf).2
  obtain ⟨⟨u', w'⟩, hd, _⟩ := hdom (u, w)
  rw [dominatesVertex_iff] at hd
  rcases eq_or_ne u' u with hu' | hne
  · have hw' : w' = v :=
      snd_eq_of_isEfficientKLimitedBroadcast_lexProd hf hu
        (by simpa [hu'] using hd.1) (by omega)
    rw [hu', hw'] at hd
    have hed : (G.lexProd H).edist (u, w) (u, v) = 2 :=
      edist_lexProd_same_fst_of_not_adj hu hvw.symm (fun h ↦ hnadj h.symm)
    have hle : (G.lexProd H).edist (u, w) (u, v) ≤ f (u, v) := hd.2
    rw [hed, hfuv, Nat.cast_one] at hle
    exact absurd hle (by decide)
  · have hduv : DominatesVertex (G.lexProd H) f (u', w') (u, v) := by
      rw [dominatesVertex_iff]
      refine ⟨hd.1, ?_⟩
      calc (G.lexProd H).edist (u, v) (u', w')
          = G.edist u u' := edist_lexProd_of_ne_fst hne.symm
        _ = (G.lexProd H).edist (u, w) (u', w') :=
            (edist_lexProd_of_ne_fst (x := (u, w)) (y := (u', w')) hne.symm).symm
        _ ≤ f (u', w') := hd.2
    have hself : DominatesVertex (G.lexProd H) f (u, v) (u, v) := by
      rw [dominatesVertex_iff]
      exact ⟨by omega, by simp⟩
    have heq := (hdom (u, v)).unique hduv hself
    exact hne (congrArg Prod.fst heq)

/-- **Fiber radius-`1` proposition (radius form)**: when `W` is nontrivial and `u : V` is not
isolated in `G`, any $k$-ELDB `f` of `G.lexProd H` with `f (u, v) = 1` forces `H.radius = 1`. -/
theorem radius_eq_one_of_lexProd_eq_one {V W : Type*} [Nontrivial W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f) {u : V} (hu : ¬ G.IsIsolated u)
    {v : W} (hfuv : f (u, v) = 1) : H.radius = 1 := by
  have hle : H.radius ≤ 1 :=
    H.radius_le_eccent.trans (exists_eccent_le_one_of_lexProd_eq_one hf hu hfuv)
  have hge : 1 ≤ H.radius := Order.one_le_iff_ne_zero.mpr H.radius_ne_zero_of_nontrivial
  exact le_antisymm hle hge

/-- Boundary sharpness for Proposition `prop`: when `u = 0` is isolated (`G = P_1`, `H = P_4`), a
$1$-ELDB of `P_1 · P_4` can assign `f (0, 0) = 1` even though `(pathGraph 4).eccent 0 > 1` and
`(pathGraph 4).radius = 2 ≠ 1`. -/
theorem not_prop_of_isIsolated :
    ∃ f : Fin 1 × Fin 4 → ℕ,
      IsEfficientKLimitedBroadcast ((pathGraph 1).lexProd (pathGraph 4)) 1 f ∧
      f (0, 0) = 1 ∧ ¬ (pathGraph 4).eccent 0 ≤ 1 ∧ (pathGraph 4).radius ≠ 1 := by
  let f : Fin 1 × Fin 4 → ℕ := fun p ↦ if p.2 = 0 ∨ p.2 = 3 then 1 else 0
  have hf : IsEfficientKLimitedBroadcast ((pathGraph 1).lexProd (pathGraph 4)) 1 f := by
    refine isEfficientKLimitedBroadcast_of_forall_existsUnique
      (fun p ↦ by dsimp only [f]; split_ifs <;> omega) (fun ⟨u₀, w⟩ ↦ ?_)
    obtain rfl : u₀ = 0 := Fin.eq_zero u₀
    have hiso : (pathGraph 1).IsIsolated (0 : Fin 1) := fun v h ↦ by
      obtain rfl : v = 0 := Fin.eq_zero v
      exact (pathGraph 1).loopless.irrefl 0 h
    let c : Fin 4 := if w.1 < 2 then 0 else 3
    have hfc : f (0, c) = 1 := by dsimp only [f, c]; split_ifs <;> simp_all
    refine ⟨(0, c), ⟨by omega, ?_⟩, fun ⟨v₀, w'⟩ ⟨hfv, hed⟩ ↦ ?_⟩
    · rw [edist_lexProd_same_fst_of_isIsolated hiso, edist_pathGraph]
      dsimp only [f, c]; fin_cases w <;> decide
    · obtain rfl : v₀ = 0 := Fin.eq_zero v₀
      rw [edist_lexProd_same_fst_of_isIsolated hiso, edist_pathGraph] at hed
      dsimp only [f, c] at hfv hed ⊢
      fin_cases w <;> fin_cases w' <;> simp_all
  refine ⟨f, hf, rfl, fun h ↦ ?_, by rw [radius_pathGraph_four]; decide⟩
  have h3 : (3 : ℕ∞) ≤ (pathGraph 4).eccent 0 :=
    (by rw [edist_pathGraph]; decide : (3 : ℕ∞) ≤ (pathGraph 4).edist 0 3).trans edist_le_eccent
  exact absurd (h3.trans h) (by decide)

private noncomputable def projLexBroadcast {V W : Type*} (f : V × W → ℕ) (u : V) :
    ℕ := by
  classical
  exact if h : ∃ w : W, 1 ≤ f (u, w) then f (u, h.choose) else 0

private lemma projLexBroadcast_eq_of_one_le {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f)
    {u : V} (hu : ¬ G.IsIsolated u) {w : W} (hw : 1 ≤ f (u, w)) :
    projLexBroadcast f u = f (u, w) := by
  classical
  dsimp only [projLexBroadcast]
  split_ifs with hex
  · exact congrArg f (Prod.ext rfl (snd_eq_of_isEfficientKLimitedBroadcast_lexProd hf hu
      hex.choose_spec hw))
  · exact absurd ⟨w, hw⟩ hex

private lemma exists_of_one_le_projLexBroadcast {V W : Type*} {f : V × W → ℕ}
    {u : V} (hu : 1 ≤ projLexBroadcast f u) :
    ∃ w : W, 1 ≤ f (u, w) ∧ projLexBroadcast f u = f (u, w) := by
  classical
  dsimp only [projLexBroadcast] at hu
  split_ifs at hu with hex
  · refine ⟨hex.choose, hex.choose_spec, ?_⟩
    dsimp only [projLexBroadcast]
    split_ifs
    rfl
  · omega

private lemma projLexBroadcast_ne_one_of_forall_ne_one {V W : Type*}
    {f : V × W → ℕ} (hfree : ∀ p : V × W, f p ≠ 1) (u : V) :
    projLexBroadcast f u ≠ 1 := by
  classical
  dsimp only [projLexBroadcast]
  split_ifs with hex
  · exact hfree (u, hex.choose)
  · omega

private lemma isEfficientKLimitedBroadcast_projLexBroadcast {V W : Type*} [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hiso : ∀ u : V, ¬ G.IsIsolated u)
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f) :
    IsEfficientKLimitedBroadcast G k (projLexBroadcast f) := by
  classical
  have hf' := isEfficientKLimitedBroadcast_iff.mp hf
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique (fun u ↦ ?_) (fun u ↦ ?_)
  · dsimp only [projLexBroadcast]
    split_ifs with hex
    · exact hf'.1 (u, hex.choose)
    · exact Nat.zero_le k
  · obtain ⟨w₀⟩ := ‹Nonempty W›
    obtain ⟨⟨v, w⟩, hd, huniq⟩ := hf'.2 (u, w₀)
    rw [dominatesVertex_iff] at hd
    have hfv : projLexBroadcast f v = f (v, w) :=
      projLexBroadcast_eq_of_one_le hf (hiso v) hd.1
    refine ⟨v, ⟨by omega, ?_⟩, fun v' ⟨hfv', hed'⟩ ↦ ?_⟩
    · calc G.edist u v
          ≤ (G.lexProd H).edist (u, w₀) (v, w) := edist_fst_le_edist_lexProd G H (u, w₀) (v, w)
        _ ≤ f (v, w) := hd.2
        _ = projLexBroadcast f v := congrArg Nat.cast hfv.symm
    · obtain ⟨w', hw', hproj⟩ := exists_of_one_le_projLexBroadcast hfv'
      have hed_prod : (G.lexProd H).edist (u, w₀) (v', w') ≤ f (v', w') := by
        by_cases huv' : u = v'
        · subst huv'
          by_cases h1 : f (u, w') = 1
          · have hecc := exists_eccent_le_one_of_lexProd_eq_one hf (hiso u) h1
            by_cases hww' : w₀ = w'
            · subst hww'; simp [h1]
            · have hadj : H.Adj w' w₀ := (eccent_le_one_iff w').mp hecc w₀ (Ne.symm hww')
              rw [edist_lexProd_same_fst_of_adj hadj.symm, h1, Nat.cast_one]
          · have h2 : 2 ≤ f (u, w') := by omega
            exact (edist_lexProd_same_fst_le_two (hiso u) w₀ w').trans (Nat.cast_le.mpr h2)
        · rw [edist_lexProd_of_ne_fst huv', ← hproj]
          exact hed'
      have heq := huniq (v', w') (dominatesVertex_iff.mpr ⟨hw', hed_prod⟩)
      exact congrArg Prod.fst heq

private lemma broadcastCost_projLexBroadcast {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {f : V × W → ℕ}
    (hiso : ∀ u : V, ¬ G.IsIsolated u)
    (hf : IsEfficientKLimitedBroadcast (G.lexProd H) k f) :
    broadcastCost (projLexBroadcast f) = broadcastCost f := by
  classical
  rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hex : ∃ w : W, 1 ≤ f (u, w)
  · obtain ⟨w₀, hw₀⟩ := hex
    have hproj : projLexBroadcast f u = f (u, w₀) :=
      projLexBroadcast_eq_of_one_le hf (hiso u) hw₀
    rw [hproj, Finset.sum_eq_single w₀]
    · intro w _ hne
      by_contra hw_pos
      have hw1 : 1 ≤ f (u, w) := by omega
      exact hne (snd_eq_of_isEfficientKLimitedBroadcast_lexProd hf (hiso u) hw1 hw₀)
    · intro hmem; exact absurd (Finset.mem_univ w₀) hmem
  · have hproj : projLexBroadcast f u = 0 := by
      dsimp only [projLexBroadcast]
      split_ifs
      rfl
    rw [hproj]
    symm
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_contra hw_pos
    exact hex ⟨w, by omega⟩

private noncomputable def liftLexBroadcast {V W : Type*} (w₀ : W) (g : V → ℕ) : V × W → ℕ := by
  classical
  exact fun p ↦ if p.2 = w₀ then g p.1 else 0

private lemma isEfficientKLimitedBroadcast_liftLexBroadcast {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hiso : ∀ u : V, ¬ G.IsIsolated u) {w₀ : W} {g : V → ℕ}
    (hcond : H.eccent w₀ ≤ 1 ∨ ∀ u : V, g u ≠ 1) {k : ℕ}
    (hg : IsEfficientKLimitedBroadcast G k g) :
    IsEfficientKLimitedBroadcast (G.lexProd H) k (liftLexBroadcast w₀ g) := by
  classical
  have hg' := isEfficientKLimitedBroadcast_iff.mp hg
  refine isEfficientKLimitedBroadcast_of_forall_existsUnique (fun p ↦ ?_) (fun ⟨u', w'⟩ ↦ ?_)
  · dsimp only [liftLexBroadcast]
    split_ifs
    · exact hg'.1 p.1
    · exact Nat.zero_le k
  · obtain ⟨u, hgu, huniq⟩ := hg'.2 u'
    rw [dominatesVertex_iff] at hgu
    have hgu_pos : 1 ≤ g u := hgu.1
    have hflu : liftLexBroadcast w₀ g (u, w₀) = g u := by simp [liftLexBroadcast]
    refine ⟨(u, w₀), ⟨by omega, ?_⟩, fun ⟨v, w⟩ ⟨hfv, hed⟩ ↦ ?_⟩
    · rw [hflu]
      by_cases huu' : u' = u
      · rw [huu']
        rcases hcond with hecc | hfree
        · by_cases hww₀ : w' = w₀
          · rw [hww₀]; simp
          · have hadj : H.Adj w₀ w' := (eccent_le_one_iff w₀).mp hecc w' (Ne.symm hww₀)
            rw [edist_lexProd_same_fst_of_adj hadj.symm]
            exact Nat.cast_le.mpr hgu_pos
        · have hne1 : g u ≠ 1 := hfree u
          have h2 : 2 ≤ g u := by omega
          exact (edist_lexProd_same_fst_le_two (hiso u) w' w₀).trans (Nat.cast_le.mpr h2)
      · rw [edist_lexProd_of_ne_fst huu']
        exact hgu.2
    · have hww₀ : w = w₀ := by
        by_contra hne
        dsimp only [liftLexBroadcast] at hfv
        simp [hne] at hfv
      rw [hww₀] at hfv hed ⊢
      have hgv : liftLexBroadcast w₀ g (v, w₀) = g v := by simp [liftLexBroadcast]
      rw [hgv] at hfv hed
      have hd_base : DominatesVertex G g v u' :=
        dominatesVertex_iff.mpr ⟨hfv, (edist_fst_le_edist_lexProd G H _ _).trans hed⟩
      exact Prod.ext (huniq v hd_base) rfl

private lemma broadcastCost_liftLexBroadcast {V W : Type*} [Fintype V] [Fintype W] (w₀ : W)
    (g : V → ℕ) : broadcastCost (liftLexBroadcast w₀ g) = broadcastCost g := by
  classical
  rw [broadcastCost_def, broadcastCost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_eq_single w₀]
  · simp [liftLexBroadcast]
  · intro w _ hne; simp [liftLexBroadcast, hne]
  · intro hmem; exact absurd (Finset.mem_univ w₀) hmem

/-- **Projection theorem**: whenever no vertex of `G` is isolated and `W` is nonempty, any
$p$-ELDB of `G.lexProd H` projects to a $p$-ELDB of `G`. -/
theorem isKEfficientlyDominatable_of_lexProd {V W : Type*} [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hiso : ∀ u : V, ¬ G.IsIsolated u) {p : ℕ}
    (hp : IsKEfficientlyDominatable (G.lexProd H) p) : IsKEfficientlyDominatable G p := by
  rw [isKEfficientlyDominatable_iff] at hp ⊢
  obtain ⟨f, hf⟩ := hp
  exact ⟨projLexBroadcast f, isEfficientKLimitedBroadcast_projLexBroadcast hiso hf⟩

/-- **Base lower bound**: for a connected nonempty base graph `G` and nonempty `W`, whenever
`G.lexProd H` admits a $k$-ELDB for some `k`, `mcr G ≤ mcr (G.lexProd H)`. -/
theorem mcr_le_mcr_lexProd {V W : Type*} [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected)
    (hex : ∃ k : ℕ, IsKEfficientlyDominatable (G.lexProd H) k) :
    mcr G ≤ mcr (G.lexProd H) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have h1 : IsKEfficientlyDominatable G 1 := by
      rw [isKEfficientlyDominatable_iff]
      refine ⟨fun _ ↦ 1, isEfficientKLimitedBroadcast_of_forall_existsUnique
        (fun _ ↦ le_rfl) (fun u ↦ ?_)⟩
      exact ⟨u, ⟨le_rfl, by simp⟩, fun v _ ↦ Subsingleton.elim v u⟩
    exact (mcr_le_of_isKEfficientlyDominatable h1).trans (one_le_mcr hex)
  · have hdom := isKEfficientlyDominatable_mcr hex
    have hiso : ∀ u : V, ¬ G.IsIsolated u := fun u ↦ hG.preconnected.not_isIsolated u
    exact mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_of_lexProd hiso hdom)

/-- Whenever `G` has no isolated vertices and `H.radius = 1`, `G.lexProd H` and `G` are
$k$-efficiently dominatable for the exact same `k`, so `mcr (G.lexProd H) = mcr G`. -/
theorem mcr_lexProd_eq_mcr_of_radius_eq_one {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hiso : ∀ u : V, ¬ G.IsIsolated u) (hH : H.radius = 1) :
    mcr (G.lexProd H) = mcr G := by
  have hne : Nonempty W := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    have htop := H.radius_eq_top_of_isEmpty
    rw [hH] at htop
    exact absurd htop (by decide)
  have hiff : ∀ k : ℕ, IsKEfficientlyDominatable (G.lexProd H) k ↔ IsKEfficientlyDominatable G k :=
    fun k ↦ ⟨isKEfficientlyDominatable_of_lexProd hiso, fun hk ↦ by
      obtain ⟨w₀, hw₀⟩ := H.exists_eccent_eq_radius
      rw [hH] at hw₀
      rw [isKEfficientlyDominatable_iff] at hk ⊢
      obtain ⟨g, hg⟩ := hk
      exact ⟨liftLexBroadcast w₀ g,
        isEfficientKLimitedBroadcast_liftLexBroadcast hiso (Or.inl hw₀.le) hg⟩⟩
  simp only [mcr_def, hiff]

end LexProdFoundations

/-! ### 3. Lexicographic Products with Paths (`P_m · H`) -/

section PathProducts

/-- **Characterization of `mcr (P_m · H) = 1`**: for `2 ≤ m` and nontrivial `W`,
`mcr (P_m · H) = 1` if and only if `H.radius = 1`. -/
theorem mcr_pathGraph_lexProd_eq_one_iff {m : ℕ} (hm : 2 ≤ m) {W : Type*} [Nontrivial W]
    (H : SimpleGraph W) :
    mcr ((pathGraph m).lexProd H) = 1 ↔ H.radius = 1 := by
  have : NeZero m := ⟨by omega⟩
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr (by omega)
  have hiso : ∀ u : Fin m, ¬ (pathGraph m).IsIsolated u :=
    fun u ↦ hconn.preconnected.not_isIsolated u
  constructor
  · intro hmcr
    have h1 : IsKEfficientlyDominatable ((pathGraph m).lexProd H) 1 := by
      rw [isKEfficientlyDominatable_one_iff_exists_isPerfectCode]
      exact mcr_eq_one_iff_exists_isPerfectCode.mp hmcr
    obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp h1
    obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    obtain ⟨⟨u, v⟩, hd, _⟩ := (isEfficientKLimitedBroadcast_iff.mp hf).2 (0, w₀)
    rw [dominatesVertex_iff] at hd
    have hbd := (isEfficientKLimitedBroadcast_iff.mp hf).1 (u, v)
    have hfuv : f (u, v) = 1 := Nat.le_antisymm hbd hd.1
    exact radius_eq_one_of_lexProd_eq_one hf (hiso u) hfuv
  · intro hH
    rw [mcr_lexProd_eq_mcr_of_radius_eq_one hiso hH]
    exact mcr_pathGraph (by omega)

/-- **Minimum covering radius of `P_m · H` (`H.radius ≠ 1`)**: for `2 ≤ m`, nontrivial `W`, and
`H.radius ≠ 1`, `mcr (P_m · H) = 2`. -/
theorem mcr_pathGraph_lexProd_eq_two_of_radius_ne_one {m : ℕ} (hm : 2 ≤ m) {W : Type*}
    [Nontrivial W] (H : SimpleGraph W) (hH : H.radius ≠ 1) :
    mcr ((pathGraph m).lexProd H) = 2 := by
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr (by omega)
  have hiso : ∀ u : Fin m, ¬ (pathGraph m).IsIsolated u :=
    fun u ↦ hconn.preconnected.not_isIsolated u
  obtain ⟨g, hg, hfree, _⟩ := gammaEB_oneFree_pathGraph_two (by omega : 1 ≤ m)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  have hf : IsEfficientKLimitedBroadcast ((pathGraph m).lexProd H) 2 (liftLexBroadcast w₀ g) :=
    isEfficientKLimitedBroadcast_liftLexBroadcast hiso (Or.inr hfree) hg
  have h2 : IsKEfficientlyDominatable ((pathGraph m).lexProd H) 2 :=
    isKEfficientlyDominatable_iff.mpr ⟨_, hf⟩
  have hle : mcr ((pathGraph m).lexProd H) ≤ 2 := mcr_le_of_isKEfficientlyDominatable h2
  have hge : 1 ≤ mcr ((pathGraph m).lexProd H) := one_le_mcr ⟨2, h2⟩
  have hne1 : mcr ((pathGraph m).lexProd H) ≠ 1 :=
    (mcr_pathGraph_lexProd_eq_one_iff hm H).not.mpr hH
  omega

/-- **Path-product invariants (`H.radius ≠ 1`)**: for `2 ≤ m`, nontrivial finite `W`, and
`H.radius ≠ 1`, `mcr (P_m · H) = 2` and `γ_{eb2}(P_m · H) = 2 * ⌈m / 5⌉ = 2 * ((m + 4) / 5)`. -/
theorem mcr_pathGraph_lexProd_of_radius_ne_one {m : ℕ} (hm : 2 ≤ m) {W : Type*} [Nontrivial W]
    [Fintype W] (H : SimpleGraph W) (hH : H.radius ≠ 1) :
    mcr ((pathGraph m).lexProd H) = 2 ∧
      gammaEB ((pathGraph m).lexProd H) 2 = 2 * ((m + 4) / 5) := by
  refine ⟨mcr_pathGraph_lexProd_eq_two_of_radius_ne_one hm H hH, ?_⟩
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr (by omega)
  have hiso : ∀ u : Fin m, ¬ (pathGraph m).IsIsolated u :=
    fun u ↦ hconn.preconnected.not_isIsolated u
  obtain ⟨g₀, hg₀, hfree₀, hcost₀⟩ := gammaEB_oneFree_pathGraph_two (by omega : 1 ≤ m)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  have hf₀ : IsEfficientKLimitedBroadcast ((pathGraph m).lexProd H) 2 (liftLexBroadcast w₀ g₀) :=
    isEfficientKLimitedBroadcast_liftLexBroadcast hiso (Or.inr hfree₀) hg₀
  have hupper : gammaEB ((pathGraph m).lexProd H) 2 ≤ 2 * ((m + 4) / 5) :=
    (gammaEB_le_broadcastCost hf₀).trans_eq ((broadcastCost_liftLexBroadcast w₀ g₀).trans hcost₀)
  refine le_antisymm hupper ?_
  refine le_gammaEB_of_forall_le (isKEfficientlyDominatable_iff.mpr ⟨_, hf₀⟩) fun f hf ↦ ?_
  have hfree_f : ∀ p : Fin m × W, f p ≠ 1 := fun ⟨u, v⟩ h1 ↦
    hH (radius_eq_one_of_lexProd_eq_one hf (hiso u) h1)
  have hg : IsEfficientKLimitedBroadcast (pathGraph m) 2 (projLexBroadcast f) :=
    isEfficientKLimitedBroadcast_projLexBroadcast hiso hf
  have hfree_g : ∀ u : Fin m, projLexBroadcast f u ≠ 1 :=
    projLexBroadcast_ne_one_of_forall_ne_one hfree_f
  calc 2 * ((m + 4) / 5)
      ≤ broadcastCost (projLexBroadcast f) :=
        two_mul_ceil_five_le_broadcastCost_of_oneFree hg hfree_g
    _ = broadcastCost f := broadcastCost_projLexBroadcast hiso hf

/-- **Minimum covering radius of `P_m · H`**: for `2 ≤ m` and nontrivial `W`,
`mcr (P_m · H) = 1` if `H.radius = 1` and `2` otherwise. -/
theorem mcr_pathGraph_lexProd {m : ℕ} (hm : 2 ≤ m) {W : Type*} [Nontrivial W]
    (H : SimpleGraph W) :
    mcr ((pathGraph m).lexProd H) = if H.radius = 1 then 1 else 2 := by
  split_ifs with hH
  · exact (mcr_pathGraph_lexProd_eq_one_iff hm H).mpr hH
  · exact mcr_pathGraph_lexProd_eq_two_of_radius_ne_one hm H hH

/-- Boundary check at `m = 1`: `P_1 · P_4 ≃g P_4` has `mcr = 1` even though `(pathGraph 4).radius
= 2 ≠ 1`, demonstrating why `2 ≤ m` is required in `mcr_pathGraph_lexProd`. -/
theorem mcr_pathGraph_one_lexProd_pathGraph_four :
    mcr ((pathGraph 1).lexProd (pathGraph 4)) = 1 ∧ (pathGraph 4).radius = 2 := by
  refine ⟨?_, radius_pathGraph_four⟩
  rw [mcr_eq_of_iso (lexProdUniqueLeftIso (pathGraph 1) (pathGraph 4))]
  exact mcr_pathGraph (by decide)

end PathProducts

/-! ### 4. $[k]-\{1\}$ Lifting and Corollary `clex` Erratum & Repair -/

section OneFreeLifting

/-- **$[k]-\{1\}$-ED lifting theorem**: if `G` is connected on a nontrivial vertex type `V`, `W`
is nonempty, and `G` is $[k]-\{1\}$-efficiently dominatable, then so is `G.lexProd H`. -/
theorem isKOneFreeEfficientlyDominatable_lexProd {V W : Type*} [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) {k : ℕ}
    (hk : IsKOneFreeEfficientlyDominatable G k) :
    IsKOneFreeEfficientlyDominatable (G.lexProd H) k := by
  rw [isKOneFreeEfficientlyDominatable_iff] at hk ⊢
  obtain ⟨g, hg, hfree⟩ := hk
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hiso : ∀ u : V, ¬ G.IsIsolated u := fun u ↦ hG.preconnected.not_isIsolated u
  refine ⟨liftLexBroadcast w₀ g,
    isEfficientKLimitedBroadcast_liftLexBroadcast hiso (Or.inr hfree) hg, fun ⟨u, w⟩ ↦ ?_⟩
  classical
  dsimp only [liftLexBroadcast]
  split_ifs
  · exact hfree u
  · omega

/-- **Counterexample to unconditioned `1`-free corollary**: `P_3` is `1`-free with minimum
$[k]-\{1\}$-ED value `2`, yet `mcr (P_3 · K_2) = 1 ≠ 2` because `rad(K_2) = 1`. -/
theorem not_coro_clex_pathGraph_three_top_two :
    IsOneFree (pathGraph 3) ∧
      sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (pathGraph 3) r} = 2 ∧
      mcr ((pathGraph 3).lexProd (⊤ : SimpleGraph (Fin 2))) = 1 := by
  have h2 : IsKOneFreeEfficientlyDominatable (pathGraph 3) 2 :=
    isKOneFreeEfficientlyDominatable_pathGraph_two (by decide)
  have h1f : IsOneFree (pathGraph 3) := isOneFree_iff.mpr ⟨2, h2⟩
  have hsInf : sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (pathGraph 3) r} = 2 := by
    refine le_antisymm (Nat.sInf_le h2) ?_
    have hmem : IsKOneFreeEfficientlyDominatable (pathGraph 3)
        (sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (pathGraph 3) r}) :=
      Nat.sInf_mem (s := {r : ℕ | IsKOneFreeEfficientlyDominatable (pathGraph 3) r}) ⟨2, h2⟩
    by_contra hlt
    have hle1 : sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (pathGraph 3) r} ≤ 1 := by omega
    exact not_isKOneFreeEfficientlyDominatable_le_one (pathGraph 3) hle1 hmem
  have hmcr : mcr ((pathGraph 3).lexProd (⊤ : SimpleGraph (Fin 2))) = 1 :=
    (mcr_pathGraph_lexProd_eq_one_iff (by decide) (⊤ : SimpleGraph (Fin 2))).mpr radius_top
  exact ⟨h1f, hsInf, hmcr⟩

/-- **Repaired corollary for `1`-free base graphs**: when `G` is connected and nontrivial, `W`
is nontrivial, `H.radius ≠ 1`, and `G` is `1`-free, `mcr (G.lexProd H)` equals the minimum `k`
for which `G` is $[k]-\{1\}$-efficiently dominatable. -/
theorem mcr_lexProd_of_oneFree_of_radius_ne_one {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.radius ≠ 1)
    (h1f : IsOneFree G) :
    mcr (G.lexProd H) = sInf {r : ℕ | IsKOneFreeEfficientlyDominatable G r} := by
  let S : Set ℕ := {r : ℕ | IsKOneFreeEfficientlyDominatable G r}
  have hSne : S.Nonempty := isOneFree_iff.mp h1f
  have hk_mem : IsKOneFreeEfficientlyDominatable G (sInf S) := Nat.sInf_mem hSne
  have hk_prod : IsKOneFreeEfficientlyDominatable (G.lexProd H) (sInf S) :=
    isKOneFreeEfficientlyDominatable_lexProd hG hk_mem
  have hex_prod : ∃ r : ℕ, IsKEfficientlyDominatable (G.lexProd H) r :=
    ⟨sInf S, let ⟨f, hf, _⟩ := isKOneFreeEfficientlyDominatable_iff.mp hk_prod
      isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩⟩
  have hle : mcr (G.lexProd H) ≤ sInf S := by
    obtain ⟨f, hf, _⟩ := isKOneFreeEfficientlyDominatable_iff.mp hk_prod
    exact mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩)
  refine le_antisymm hle ?_
  have hiso : ∀ u : V, ¬ G.IsIsolated u := fun u ↦ hG.preconnected.not_isIsolated u
  obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp (isKEfficientlyDominatable_mcr hex_prod)
  have hfree_f : ∀ p : V × W, f p ≠ 1 := fun ⟨u, v⟩ h1 ↦
    hH (radius_eq_one_of_lexProd_eq_one hf (hiso u) h1)
  have hm_mem : mcr (G.lexProd H) ∈ S :=
    isKOneFreeEfficientlyDominatable_iff.mpr ⟨projLexBroadcast f,
      isEfficientKLimitedBroadcast_projLexBroadcast hiso hf,
      projLexBroadcast_ne_one_of_forall_ne_one hfree_f⟩
  exact Nat.sInf_le hm_mem

/-- **Radius-`1` threshold**: if `G` is connected, finite, nontrivial, and `1`-efficiently
dominatable, and `H` is finite and nontrivial, then `2 ≤ mcr (G.lexProd H)` if and only if
`H.radius ≠ 1`. -/
theorem two_le_mcr_lexProd_iff {V W : Type*} [Nontrivial V] [Finite V] [Nontrivial W]
    [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (h1 : IsKEfficientlyDominatable G 1) :
    2 ≤ mcr (G.lexProd H) ↔ H.radius ≠ 1 := by
  have hiso : ∀ u : V, ¬ G.IsIsolated u := fun u ↦ hG.preconnected.not_isIsolated u
  constructor
  · intro hge hH
    rw [mcr_lexProd_eq_mcr_of_radius_eq_one hiso hH] at hge
    have hle : mcr G ≤ 1 := mcr_le_of_isKEfficientlyDominatable h1
    omega
  · intro hH
    have hconn_prod : (G.lexProd H).Connected := hG.lexProd_of_nontrivial H
    have hex : ∃ k : ℕ, IsKEfficientlyDominatable (G.lexProd H) k :=
      ⟨_, isKEfficientlyDominatable_radius hconn_prod⟩
    have hge1 : 1 ≤ mcr (G.lexProd H) := one_le_mcr hex
    have hne1 : mcr (G.lexProd H) ≠ 1 := by
      intro hm1
      rw [mcr_eq_one_iff_exists_isPerfectCode,
        ← isKEfficientlyDominatable_one_iff_exists_isPerfectCode] at hm1
      obtain ⟨f, hf⟩ := isKEfficientlyDominatable_iff.mp hm1
      obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
      obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
      obtain ⟨⟨u, v⟩, hd, _⟩ := (isEfficientKLimitedBroadcast_iff.mp hf).2 (u₀, w₀)
      rw [dominatesVertex_iff] at hd
      have hbd := (isEfficientKLimitedBroadcast_iff.mp hf).1 (u, v)
      exact hH (radius_eq_one_of_lexProd_eq_one hf (hiso u) (Nat.le_antisymm hbd hd.1))
    omega

end OneFreeLifting

/-! ### 5. Lexicographic Products with Cycles (`C_m · H`) Errata & Full Repair -/

section CycleProducts

private lemma fin_sub_val_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    (a - b).val = n + a.1 - b.1 := by
  have := Fin.coe_sub_iff_lt.mpr h
  omega

private lemma edist_cycleGraph_le_iff {n : ℕ} (_hn : 0 < n) {u v : Fin n} {r : ℕ} :
    (cycleGraph n).edist u v ≤ r ↔
      (u.1 ≤ v.1 + r ∧ v.1 ≤ u.1 + r) ∨ u.1 + n ≤ v.1 + r ∨ v.1 + n ≤ u.1 + r := by
  rw [edist_cycleGraph, Nat.cast_le, min_le_iff]
  have hu : u.1 < n := u.isLt
  have hv : v.1 < n := v.isLt
  rcases le_or_gt v u with hvu | huv
  · rcases eq_or_lt_of_le hvu with rfl | hlt
    · simp only [Fin.sub_val_of_le le_rfl, Nat.sub_self, Nat.zero_le, or_self, true_iff]
      exact Or.inl ⟨by omega, by omega⟩
    · rw [Fin.sub_val_of_le hvu, fin_sub_val_of_lt hlt]
      have : v.1 < u.1 := hlt
      omega
  · rw [fin_sub_val_of_lt huv, Fin.sub_val_of_le huv.le]
    have : u.1 < v.1 := huv
    omega

private lemma isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
    {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (hcov : m ≤ 2 * k + 1) :
    IsKOneFreeEfficientlyDominatable (cycleGraph m) k := by
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → ℕ := fun v ↦ if v = 0 then k else 0
  refine isKOneFreeEfficientlyDominatable_iff.mpr ⟨f,
    isEfficientKLimitedBroadcast_of_forall_existsUnique
      (fun v ↦ by dsimp only [f]; split_ifs <;> omega) (fun u ↦ ?_),
    fun v ↦ by dsimp only [f]; split_ifs <;> omega⟩
  refine ⟨0, ⟨by dsimp only [f]; split_ifs <;> omega, ?_⟩, fun v ⟨hfv, _⟩ ↦ ?_⟩
  · have hf0 : f 0 = k := by dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hf0, edist_cycleGraph, Nat.cast_le, min_le_iff]
    rcases eq_or_ne u 0 with rfl | hu0
    · left; simp
    · have hpos : (0 : Fin m) < u := Fin.pos_iff_ne_zero.mpr hu0
      rw [Fin.sub_val_of_le (Fin.zero_le u), fin_sub_val_of_lt hpos, Fin.val_zero, Nat.sub_zero,
        Nat.add_zero]
      have hlt : u.1 < m := u.isLt
      omega
  · by_contra hne
    dsimp only [f] at hfv
    split_ifs at hfv
    omega

private def cycleCenters : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | s, r :: rs => (s + r, r) :: cycleCenters (s + (2 * r + 1)) rs

private lemma mem_cycleCenters_bounds :
    ∀ (s : ℕ) (L : List ℕ) {p : ℕ × ℕ}, p ∈ cycleCenters s L →
      p.2 ∈ L ∧ s + p.2 ≤ p.1 ∧ p.1 + p.2 < s + (L.map (fun x ↦ 2 * x + 1)).sum
  | _, [], _, hp => by simp [cycleCenters] at hp
  | s, r₀ :: rs, p, hp => by
    simp only [cycleCenters, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, le_rfl, by simp only [List.map_cons, List.sum_cons]; omega⟩
    · obtain ⟨hmem, hlo, hhi⟩ := mem_cycleCenters_bounds (s + (2 * r₀ + 1)) rs hp'
      exact ⟨List.mem_cons_of_mem _ hmem, by omega,
        by simp only [List.map_cons, List.sum_cons]; omega⟩

private lemma exists_mem_cycleCenters :
    ∀ (s : ℕ) (L : List ℕ) (u : ℕ),
      s ≤ u → u < s + (L.map (fun x ↦ 2 * x + 1)).sum →
      ∃ p ∈ cycleCenters s L, u ≤ p.1 + p.2 ∧ p.1 ≤ u + p.2
  | s, [], u, hsu, hus => by simp at hus; omega
  | s, r₀ :: rs, u, hsu, hus => by
    by_cases hu : u < s + (2 * r₀ + 1)
    · exact ⟨(s + r₀, r₀), List.mem_cons_self, by omega, by omega⟩
    · have hus' : u < s + (2 * r₀ + 1) + (rs.map (fun x ↦ 2 * x + 1)).sum := by
        simp only [List.map_cons, List.sum_cons] at hus
        omega
      obtain ⟨p, hp, h1, h2⟩ := exists_mem_cycleCenters (s + (2 * r₀ + 1)) rs u (by omega) hus'
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

private lemma cycleCenters_unique :
    ∀ (s : ℕ) (L : List ℕ) {p₁ p₂ : ℕ × ℕ} {u : ℕ},
      p₁ ∈ cycleCenters s L → p₂ ∈ cycleCenters s L →
      (u ≤ p₁.1 + p₁.2 ∧ p₁.1 ≤ u + p₁.2) →
      (u ≤ p₂.1 + p₂.2 ∧ p₂.1 ≤ u + p₂.2) → p₁ = p₂
  | _, [], _, _, _, h1, _, _, _ => by simp [cycleCenters] at h1
  | s, r₀ :: rs, p₁, p₂, u, h1, h2, hu1, hu2 => by
    simp only [cycleCenters, List.mem_cons] at h1 h2
    rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
    · rfl
    · have hb := (mem_cycleCenters_bounds (s + (2 * r₀ + 1)) rs h2').2.1
      omega
    · have hb := (mem_cycleCenters_bounds (s + (2 * r₀ + 1)) rs h1').2.1
      omega
    · exact cycleCenters_unique (s + (2 * r₀ + 1)) rs h1' h2' hu1 hu2

private lemma isKOneFreeEfficientlyDominatable_cycleGraph_of_partition {m k : ℕ} (hm : 3 ≤ m)
    (L : List ℕ) (hL : ∀ r ∈ L, 2 ≤ r ∧ r ≤ k)
    (hsum : (L.map (fun r ↦ 2 * r + 1)).sum = m) :
    IsKOneFreeEfficientlyDominatable (cycleGraph m) k := by
  classical
  have hm_pos : 0 < m := by omega
  let cs := cycleCenters 0 L
  let f : Fin m → ℕ := fun v ↦
    if h : ∃ p ∈ cs, p.1 = v.1 then h.choose.2 else 0
  have hfst_inj : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs, p₁.1 = p₂.1 → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦
    cycleCenters_unique 0 L hp₁ hp₂ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      ⟨by rw [← heq]; exact Nat.le_add_right _ _, by rw [heq]; exact Nat.le_add_right _ _⟩
  have hf_at : ∀ {p : ℕ × ℕ} (hp : p ∈ cs) (hlt : p.1 < m), f ⟨p.1, hlt⟩ = p.2 := by
    intro p hp hlt
    dsimp only [f]
    split_ifs with hex
    · exact congrArg Prod.snd (hfst_inj _ hex.choose_spec.1 p hp hex.choose_spec.2)
    · exact absurd ⟨p, hp, rfl⟩ hex
  have hf_pos : ∀ {v : Fin m}, 1 ≤ f v → ∃ p ∈ cs, p.1 = v.1 ∧ f v = p.2 := by
    intro v hv
    dsimp only [f] at hv ⊢
    split_ifs at hv ⊢ with hex
    · exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩
    · omega
  refine isKOneFreeEfficientlyDominatable_iff.mpr ⟨f,
    isEfficientKLimitedBroadcast_of_forall_existsUnique (fun v ↦ ?_) (fun u ↦ ?_), fun v ↦ ?_⟩
  · dsimp only [f]
    split_ifs with hex
    · exact (hL _ (mem_cycleCenters_bounds 0 L hex.choose_spec.1).1).2
    · exact Nat.zero_le k
  · have hu_lt : u.1 < 0 + (L.map (fun x ↦ 2 * x + 1)).sum := by rw [zero_add, hsum]; exact u.isLt
    obtain ⟨p, hp, h1, h2⟩ := exists_mem_cycleCenters 0 L u.1 (Nat.zero_le u.1) hu_lt
    obtain ⟨hpL, hp_lo, hp_hi⟩ := mem_cycleCenters_bounds 0 L hp
    have hp_lt : p.1 < m := by rw [← hsum]; omega
    let c : Fin m := ⟨p.1, hp_lt⟩
    have hfc : f c = p.2 := hf_at hp hp_lt
    have hcp2 : 2 ≤ p.2 := (hL p.2 hpL).1
    refine ⟨c, ⟨by omega, ?_⟩, fun v ⟨hfv, hed⟩ ↦ ?_⟩
    · rw [hfc, edist_cycleGraph_le_iff hm_pos]
      exact Or.inl ⟨h1, h2⟩
    · obtain ⟨q, hq, hqv, hfq⟩ := hf_pos hfv
      obtain ⟨_, hq_lo, hq_hi⟩ := mem_cycleCenters_bounds 0 L hq
      rw [hfq, edist_cycleGraph_le_iff hm_pos, ← hqv] at hed
      have hqa : u.1 ≤ q.1 + q.2 ∧ q.1 ≤ u.1 + q.2 := by
        have hlt_u : u.1 < m := u.isLt
        have hlt_q : q.1 + q.2 < m := by rw [← hsum]; omega
        rcases hed with h | h | h
        · exact h
        · omega
        · omega
      have hpq := cycleCenters_unique 0 L hp hq ⟨h1, h2⟩ hqa
      exact Fin.ext (hqv ▸ congrArg Prod.fst hpq.symm)
  · dsimp only [f]
    split_ifs with hex
    · have h2 := (hL _ (mem_cycleCenters_bounds 0 L hex.choose_spec.1).1).1
      omega
    · omega

private lemma exists_five_mul_add_seven_mul_of_le {m : ℕ} (hm : 24 ≤ m) :
    ∃ a b : ℕ, 5 * a + 7 * b = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm29 : 29 ≤ m
    · obtain ⟨a, b, hab⟩ := ih (m - 5) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩
    · interval_cases m
      · exact ⟨2, 2, rfl⟩
      · exact ⟨5, 0, rfl⟩
      · exact ⟨1, 3, rfl⟩
      · exact ⟨4, 1, rfl⟩
      · exact ⟨0, 4, rfl⟩

private lemma exists_finset_sum_of_isKOneFree_cycleGraph {m k : ℕ} (hm : 2 * k < m)
    (h : IsKOneFreeEfficientlyDominatable (cycleGraph m) k) :
    ∃ (S : Finset (Fin m)) (g : Fin m → ℕ),
      (∀ v ∈ S, ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧ g v = 2 * r + 1) ∧ ∑ v ∈ S, g v = m := by
  obtain ⟨f, hf, hfree⟩ := isKOneFreeEfficientlyDominatable_iff.mp h
  let S : Finset (Fin m) := Finset.univ.filter (fun v ↦ decide (1 ≤ f v))
  have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
  rw [Fintype.card_fin] at hcard
  refine ⟨S, fun v ↦ ((cycleGraph m).closedBallFinset v (f v)).card, fun v hv ↦ ?_, hcard.symm⟩
  have hv1 : 1 ≤ f v := by simpa [S] using (Finset.mem_filter.mp hv).2
  have hbd := (isEfficientKLimitedBroadcast_iff.mp hf).1 v
  have hne := hfree v
  refine ⟨f v, by omega, hbd, ?_⟩
  dsimp only
  rw [card_closedBallFinset_eq_ncard_metricBall]
  exact ncard_metricBall_cycleGraph_of_lt v (by omega)

private lemma finset_sum_closed {V : Type*} (P Q : ℕ → Prop) (h0 : P 0)
    (hstep : ∀ x s, Q x → P s → P (x + s)) (S : Finset V) (g : V → ℕ)
    (hg : ∀ v ∈ S, Q (g v)) : P (∑ v ∈ S, g v) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using h0
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact hstep (g a) (∑ v ∈ S, g v) (hg a (Finset.mem_insert_self a S))
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

private lemma not_isKOneFree_cycleGraph_two {m : ℕ} (hm5 : 5 ≤ m) (hmod : m % 5 ≠ 0) :
    ¬ IsKOneFreeEfficientlyDominatable (cycleGraph m) 2 := by
  intro h
  obtain ⟨S, g, hg, hsum⟩ := exists_finset_sum_of_isKOneFree_cycleGraph (by omega : 2 * 2 < m) h
  have hg5 : ∀ v ∈ S, g v = 5 := fun v hv ↦ by obtain ⟨r, _, _, hgv⟩ := hg v hv; omega
  rw [Finset.sum_congr rfl hg5, Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma not_isKOneFree_cycleGraph_three {m : ℕ}
    (hm : m = 8 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 16 ∨ m = 18 ∨ m = 23) :
    ¬ IsKOneFreeEfficientlyDominatable (cycleGraph m) 3 := by
  intro h
  obtain ⟨S, g, hg, hsum⟩ := exists_finset_sum_of_isKOneFree_cycleGraph (by omega : 2 * 3 < m) h
  have hP := finset_sum_closed
    (fun s ↦ s = 0 ∨ s = 5 ∨ s = 7 ∨ s = 10 ∨ s = 12 ∨ s = 14 ∨ s = 15 ∨
      s = 17 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ 24 ≤ s)
    (fun x ↦ x = 5 ∨ x = 7) (Or.inl rfl) (fun x s hx hs ↦ by
      rcases hx with rfl | rfl <;>
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
      all_goals omega)
    S g fun v hv ↦ by obtain ⟨r, _, _, hgv⟩ := hg v hv; omega
  omega

private lemma not_isKOneFree_cycleGraph_four {m : ℕ} (hm : m = 11 ∨ m = 13) :
    ¬ IsKOneFreeEfficientlyDominatable (cycleGraph m) 4 := by
  intro h
  obtain ⟨S, g, hg, hsum⟩ := exists_finset_sum_of_isKOneFree_cycleGraph (by omega : 2 * 4 < m) h
  have hP := finset_sum_closed
    (fun s ↦ s = 0 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ s = 12 ∨ 14 ≤ s)
    (fun x ↦ x = 5 ∨ x = 7 ∨ x = 9) (Or.inl rfl) (fun x s hx hs ↦ by
      rcases hx with rfl | rfl | rfl <;>
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | h <;> omega)
    S g fun v hv ↦ by
      obtain ⟨r, _, _, hgv⟩ := hg v hv
      rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl <;> omega
  omega

private lemma not_isKOneFree_cycleGraph_five_thirteen :
    ¬ IsKOneFreeEfficientlyDominatable (cycleGraph 13) 5 := by
  intro h
  obtain ⟨S, g, hg, hsum⟩ := exists_finset_sum_of_isKOneFree_cycleGraph (by decide : 2 * 5 < 13) h
  have hP := finset_sum_closed
    (fun s ↦ s = 0 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ 14 ≤ s)
    (fun x ↦ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11) (Or.inl rfl) (fun x s hx hs ↦ by
      rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> omega)
    S g fun v hv ↦ by
      obtain ⟨r, _, _, hgv⟩ := hg v hv
      rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl <;> omega
  omega

private lemma cyclePart {m k : ℕ} (hm : 3 ≤ m) (L : List ℕ)
    (hL : L.all (fun r ↦ decide (2 ≤ r ∧ r ≤ k)) = true)
    (hsum : (L.map (fun r ↦ 2 * r + 1)).sum = m) :
    IsKOneFreeEfficientlyDominatable (cycleGraph m) k :=
  isKOneFreeEfficientlyDominatable_cycleGraph_of_partition hm L
    (fun r hr ↦ of_decide_eq_true (List.all_eq_true.mp hL r hr)) hsum

private def cycleLexTarget (m : ℕ) : ℕ :=
  if m % 5 = 0 ∨ m = 3 ∨ m = 4 then 2
  else if m = 8 ∨ m = 9 ∨ m = 16 ∨ m = 18 ∨ m = 23 then 4
  else if m = 11 then 5
  else if m = 13 then 6
  else 3

private lemma isKOneFree_cycleGraph_target {m : ℕ} (hm : 3 ≤ m) :
    IsKOneFreeEfficientlyDominatable (cycleGraph m) (cycleLexTarget m) := by
  dsimp only [cycleLexTarget]
  split_ifs with h2 h4 h5 h6
  · rcases h2 with hdiv | rfl | rfl
    · refine isKOneFreeEfficientlyDominatable_cycleGraph_of_partition hm
        (List.replicate (m / 5) 2) (fun r hr ↦ ?_) ?_
      · rw [List.mem_replicate] at hr; obtain ⟨_, rfl⟩ := hr; omega
      · simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]; omega
    · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
        (by decide) (by decide) (by decide)
    · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
        (by decide) (by decide) (by decide)
  · rcases h4 with rfl | rfl | rfl | rfl | rfl
    · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
        (by decide) (by decide) (by decide)
    · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
        (by decide) (by decide) (by decide)
    · exact cyclePart hm [3, 4] (by decide) (by decide)
    · exact cyclePart hm [4, 4] (by decide) (by decide)
    · exact cyclePart hm [2, 4, 4] (by decide) (by decide)
  · subst h5
    exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
      (by decide) (by decide) (by decide)
  · subst h6
    exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
      (by decide) (by decide) (by decide)
  · by_cases hm24 : 24 ≤ m
    · obtain ⟨a, b, hab⟩ := exists_five_mul_add_seven_mul_of_le hm24
      refine isKOneFreeEfficientlyDominatable_cycleGraph_of_partition hm
        (List.replicate a 2 ++ List.replicate b 3) (fun r hr ↦ ?_) ?_
      · rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hr
        rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      · simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
          smul_eq_mul]
        omega
    · interval_cases m
      all_goals try (exfalso; simp_all; done)
      · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
          (m := 6) (k := 3) (by decide) (by decide) (by decide)
      · exact isKOneFreeEfficientlyDominatable_cycleGraph_of_le_two_mul_add_one
          (m := 7) (k := 3) (by decide) (by decide) (by decide)
      · exact cyclePart (m := 12) (k := 3) (by decide) [2, 3] (by decide) (by decide)
      · exact cyclePart (m := 14) (k := 3) (by decide) [3, 3] (by decide) (by decide)
      · exact cyclePart (m := 17) (k := 3) (by decide) [2, 2, 3] (by decide) (by decide)
      · exact cyclePart (m := 19) (k := 3) (by decide) [2, 3, 3] (by decide) (by decide)
      · exact cyclePart (m := 21) (k := 3) (by decide) [3, 3, 3] (by decide) (by decide)
      · exact cyclePart (m := 22) (k := 3) (by decide) [2, 2, 2, 3] (by decide) (by decide)

private lemma not_isKOneFree_cycleGraph_lt_target {m r : ℕ} (hm : 3 ≤ m)
    (hr : r < cycleLexTarget m) :
    ¬ IsKOneFreeEfficientlyDominatable (cycleGraph m) r := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  by_cases hr1 : r ≤ 1
  · exact not_isKOneFreeEfficientlyDominatable_le_one (cycleGraph m) hr1
  · intro hk
    dsimp only [cycleLexTarget] at hr
    split_ifs at hr with h2 h4 h5 h6
    · omega
    · exact not_isKOneFree_cycleGraph_three
        (by rcases h4 with rfl | rfl | rfl | rfl | rfl <;> omega)
        (isKOneFreeEfficientlyDominatable_mono hk (by omega))
    · subst h5
      exact not_isKOneFree_cycleGraph_four (Or.inl rfl)
        (isKOneFreeEfficientlyDominatable_mono hk (by omega))
    · subst h6
      exact not_isKOneFree_cycleGraph_five_thirteen
        (isKOneFreeEfficientlyDominatable_mono hk (by omega))
    · have h5m : 5 ≤ m := by
        by_contra hlt
        interval_cases m <;> simp at h2
      have hmod5 : m % 5 ≠ 0 := fun hdiv ↦ h2 (Or.inl hdiv)
      exact not_isKOneFree_cycleGraph_two h5m hmod5
        (isKOneFreeEfficientlyDominatable_mono hk (by omega))

/-- **Repaired `C_m · H` theorem (radius-`1` case)**: for `3 ≤ m` and any graph `H` with
`H.radius = 1`, `mcr (C_m · H) = mcr (C_m)`. -/
theorem mcr_cycleGraph_lexProd_of_radius_eq_one {m : ℕ} (hm : 3 ≤ m) {W : Type*}
    (H : SimpleGraph W) (hH : H.radius = 1) :
    mcr ((cycleGraph m).lexProd H) = mcr (cycleGraph m) := by
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hconn : (cycleGraph (n + 3)).Connected := connected_cycleGraph_add_one
  have hiso : ∀ u : Fin (n + 3), ¬ (cycleGraph (n + 3)).IsIsolated u :=
    fun u ↦ hconn.preconnected.not_isIsolated u
  exact mcr_lexProd_eq_mcr_of_radius_eq_one hiso hH

/-- **Repaired `C_m · H` theorem (radius `≠ 1` case)**: for `3 ≤ m`, nontrivial `W`, and
`H.radius ≠ 1`, `mcr (C_m · H)` equals `2` for `5 ∣ m` or `m ∈ {3, 4}`, `4` for
`m ∈ {8, 9, 16, 18, 23}`, `5` for `m = 11`, `6` for `m = 13`, and `3` otherwise. -/
theorem mcr_cycleGraph_lexProd_of_radius_ne_one {m : ℕ} (hm : 3 ≤ m) {W : Type*} [Nontrivial W]
    (H : SimpleGraph W) (hH : H.radius ≠ 1) :
    mcr ((cycleGraph m).lexProd H) =
      if m % 5 = 0 ∨ m = 3 ∨ m = 4 then 2
      else if m = 8 ∨ m = 9 ∨ m = 16 ∨ m = 18 ∨ m = 23 then 4
      else if m = 11 then 5
      else if m = 13 then 6
      else 3 := by
  have hnt : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hm
  have hconn : (cycleGraph m).Connected := by rw [hn]; exact connected_cycleGraph_add_one
  have h1f : IsOneFree (cycleGraph m) :=
    isOneFree_iff.mpr ⟨cycleLexTarget m, isKOneFree_cycleGraph_target hm⟩
  rw [mcr_lexProd_of_oneFree_of_radius_ne_one hconn hH h1f]
  change sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (cycleGraph m) r} = cycleLexTarget m
  refine le_antisymm (Nat.sInf_le (isKOneFree_cycleGraph_target hm)) ?_
  have hmem : IsKOneFreeEfficientlyDominatable (cycleGraph m)
      (sInf {r : ℕ | IsKOneFreeEfficientlyDominatable (cycleGraph m) r}) :=
    Nat.sInf_mem (s := {r : ℕ | IsKOneFreeEfficientlyDominatable (cycleGraph m) r})
      ⟨cycleLexTarget m, isKOneFree_cycleGraph_target hm⟩
  by_contra hlt
  exact not_isKOneFree_cycleGraph_lt_target hm (not_le.mp hlt) hmem

/-- **Cycle-product `mcr = 1` criterion**: for `3 ≤ m` and nontrivial `W`,
`mcr (C_m · H) = 1 ↔ m % 3 = 0 ∧ H.radius = 1`. -/
theorem mcr_cycleGraph_lexProd_eq_one_iff {m : ℕ} (hm : 3 ≤ m) {W : Type*} [Nontrivial W]
    (H : SimpleGraph W) :
    mcr ((cycleGraph m).lexProd H) = 1 ↔ m % 3 = 0 ∧ H.radius = 1 := by
  by_cases hH : H.radius = 1
  · rw [mcr_cycleGraph_lexProd_of_radius_eq_one hm H hH, mcr_cycleGraph hm]
    simp only [hH, and_true]
    split_ifs with hmod h7 <;> simp [hmod]
  · rw [mcr_cycleGraph_lexProd_of_radius_ne_one hm H hH]
    simp only [hH, and_false, iff_false]
    split_ifs <;> decide

/-- **Erratum 1 counterexample**: `"And in all other cases"` fails whenever `rad(H) = 1` and
`m % 3 ≠ 0`; for instance `mcr (C_8 · K_2) = mcr (C_8) = 2` (not `3` or `4`). -/
theorem counterexample_cycleGraph_eight_lexProd_top_two :
    (⊤ : SimpleGraph (Fin 2)).radius = 1 ∧
      mcr ((cycleGraph 8).lexProd (⊤ : SimpleGraph (Fin 2))) = 2 := by
  refine ⟨radius_top, ?_⟩
  rw [mcr_cycleGraph_lexProd_of_radius_eq_one (by decide) (⊤ : SimpleGraph (Fin 2)) radius_top,
    mcr_cycleGraph (by decide)]
  decide

/-- **Erratum 2 counterexample**: when `rad(H) ≠ 1`, `m = 8` was omitted from the radius-`4`
list `{9, 16, 18, 23}`; for instance `mcr (C_8 · P_4) = 4` (not `3`). -/
theorem counterexample_cycleGraph_eight_lexProd_pathGraph_four :
    (pathGraph 4).radius = 2 ∧ mcr ((cycleGraph 8).lexProd (pathGraph 4)) = 4 := by
  refine ⟨radius_pathGraph_four, ?_⟩
  rw [mcr_cycleGraph_lexProd_of_radius_ne_one (by decide) (pathGraph 4)
    (by rw [radius_pathGraph_four]; decide)]
  decide

end CycleProducts

end Papers.arxiv_2502_04087
