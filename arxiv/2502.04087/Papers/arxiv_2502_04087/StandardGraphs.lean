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

public import Papers.arxiv_2502_04087.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Efficient $k$-Limited Dominating Broadcasts on Standard Graphs

Formalization of Section 2.1 (Theorems 2.2, 2.3, and 2.4) of Bharadwaj and A. Senthil Thilak,
"Efficient $k$-limited Dominating Broadcasts in Product Graphs", `arXiv:2502.04087`, using
standard Lean axioms only.

## Main declarations

- **Paths (`pathGraph n`, Theorem 2.2 & $1$-free $2$-ELDBs)**:
  `ncard_metricBall_pathGraph_le`, `pathPerfectCode`, `isPerfectRCode_pathPerfectCode`,
  `ncard_pathPerfectCode`, `isKEfficientlyDominatable_pathGraph_one`, `mcr_pathGraph`,
  `gammaEB_pathGraph`, `isKOneFreeEfficientlyDominatable_pathGraph_two`,
  `two_mul_ceil_five_le_broadcastCost_of_oneFree`, `gammaEB_oneFree_pathGraph_two`.
- **Cycles (`cycleGraph n`, Theorem 2.3)**:
  `ncard_metricBall_cycleGraph_le`, `ncard_metricBall_cycleGraph_of_lt`,
  `ncard_metricBall_cycleGraph_one`, `ncard_metricBall_cycleGraph_two`,
  `isPerfectRCode_cycleGraph_one_iff`, `isPerfectRCode_cycleGraph_two_iff`,
  `mcr_cycleGraph`, `gammaEB_cycleGraph`.
- **Subdivided stars (`subdividedStar i m`, Theorem 2.4)**:
  `subdividedStar`, `subdividedStar_adj_iff`, `subdividedStar_zero_iso_starGraph`,
  `connected_subdividedStar`, `edist_subdividedStar_none_some`,
  `edist_subdividedStar_some_none`, `edist_subdividedStar_some_some_eq`,
  `edist_subdividedStar_some_some_ne`, `mcr_subdividedStar`, `gammaEB_subdividedStar_one`.
-/

public section

namespace Papers.arxiv_2502_04087

open SimpleGraph

/-! ### 1. Shared Broadcast Accounting Helpers -/

section Helpers

private lemma broadcastCost_ite_mem_eq {V : Type*} [Fintype V] (S : Set V)
    [DecidablePred (· ∈ S)] (r : ℕ) :
    broadcastCost (fun v : V ↦ if v ∈ S then r else 0) = r * Nat.card S := by
  classical
  rw [broadcastCost_def]
  have hsum :
      (∑ v : V, if v ∈ S then r else 0) =
        ∑ _v ∈ Finset.univ.filter (fun v : V ↦ v ∈ S), r := by
    rw [Finset.sum_filter]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
  congr 1
  rw [← Set.toFinset_card]
  congr 1
  ext v
  simp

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

end Helpers

/-! ### 2. Path Graphs and Perfect $d$-Codes (Theorem 2.2) -/

section PathGraphs

/-- Closed metric balls of radius `r` in `pathGraph n` contain at most `2 * r + 1` vertices. -/
theorem ncard_metricBall_pathGraph_le {n : ℕ} (v : Fin n) (r : ℕ) :
    ((pathGraph n).metricBall v r).ncard ≤ 2 * r + 1 := by
  rw [← card_closedBallFinset_eq_ncard_metricBall]
  exact card_closedBallFinset_pathGraph_le v r

/-- Canonical perfect `d`-code of `pathGraph n`: multiples of `2 * d + 1` when
`1 ≤ n % (2 * d + 1) ≤ d`, and translates `c ≡ d (mod 2 * d + 1)` otherwise. -/
def pathPerfectCode (n d : ℕ) : Set (Fin n) :=
  if 1 ≤ n % (2 * d + 1) ∧ n % (2 * d + 1) ≤ d then
    {c : Fin n | c.1 % (2 * d + 1) = 0}
  else
    {c : Fin n | c.1 % (2 * d + 1) = d}

lemma pathPerfectCode_def (n d : ℕ) :
    pathPerfectCode n d =
      if 1 ≤ n % (2 * d + 1) ∧ n % (2 * d + 1) ≤ d then
        {c : Fin n | c.1 % (2 * d + 1) = 0}
      else
        {c : Fin n | c.1 % (2 * d + 1) = d} := by rfl

private lemma edist_pathGraph_le_iff {n : ℕ} {u c : Fin n} {d : ℕ} :
    (pathGraph n).edist u c ≤ d ↔ (u.1 ≤ c.1 + d ∧ c.1 ≤ u.1 + d) := by
  rw [edist_pathGraph, Nat.cast_le]
  omega

private lemma mul_add_lt_iff_of_lt {j q p s r : ℕ} (hs : s < p) (hr : r < p) :
    j * p + s < q * p + r ↔ j < q + if s < r then 1 else 0 := by
  split_ifs with hsr
  · constructor <;> intro h
    · by_contra hge
      have h1 : (q + 1) * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (q + 1) * p = q * p + p := Nat.succ_mul q p
      omega
    · have h1 : j * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
      omega
  · constructor <;> intro h
    · by_contra hge
      have h1 : q * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have h1 : (j + 1) * p ≤ q * p := Nat.mul_le_mul_right p h
      have h2 : (j + 1) * p = j * p + p := Nat.succ_mul j p
      omega

private lemma nat_eq_of_mod_eq_of_diff_le {a b p s d : ℕ} (hp : 2 * d + 1 = p)
    (ha : a % p = s) (hb : b % p = s) (ha_le : a ≤ b + 2 * d) (hb_le : b ≤ a + 2 * d) :
    a = b := by
  have hda : a = (a / p) * p + s := by
    have := Nat.div_add_mod a p; rw [ha, mul_comm] at this; exact this.symm
  have hdb : b = (b / p) * p + s := by
    have := Nat.div_add_mod b p; rw [hb, mul_comm] at this; exact this.symm
  have hdiv : a / p = b / p := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (a / p + 1) * p ≤ (b / p) * p := Nat.mul_le_mul_right p hlt
      have h2 : (a / p + 1) * p = (a / p) * p + p := Nat.succ_mul _ p
      omega
    · have h1 : (b / p + 1) * p ≤ (a / p) * p := Nat.mul_le_mul_right p hgt
      have h2 : (b / p + 1) * p = (b / p) * p + p := Nat.succ_mul _ p
      omega
  rw [hda, hdb, hdiv]

/-- `pathPerfectCode n d` is a perfect `d`-code in `pathGraph n` whenever `1 ≤ n` and `1 ≤ d`. -/
theorem isPerfectRCode_pathPerfectCode {n d : ℕ} (_hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsPerfectRCode (pathGraph n) d (pathPerfectCode n d) := by
  rw [isPerfectRCode_iff]
  intro u
  set p := 2 * d + 1 with hp
  have hp_pos : 0 < p := by omega
  have hdiv_n : n = (n / p) * p + n % p := by rw [mul_comm, Nat.div_add_mod]
  have hmod_n : n % p < p := Nat.mod_lt n hp_pos
  have hdiv_u : u.1 = (u.1 / p) * p + u.1 % p := by rw [mul_comm, Nat.div_add_mod]
  have hmod_u : u.1 % p < p := Nat.mod_lt u.1 hp_pos
  have hbuild : ∀ s : ℕ, s < p →
      (∃ j : ℕ, j * p + s < n ∧ u.1 ≤ j * p + s + d ∧ j * p + s ≤ u.1 + d) →
      ∃! c : Fin n, c.1 % p = s ∧ (pathGraph n).edist u c ≤ d := by
    rintro s hs ⟨j, hjn, h1, h2⟩
    let c : Fin n := ⟨j * p + s, hjn⟩
    have hcs : c.1 % p = s := by
      dsimp [c]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
    have hcd : (pathGraph n).edist u c ≤ d := by rw [edist_pathGraph_le_iff]; dsimp [c]; omega
    refine ⟨c, ⟨hcs, hcd⟩, fun c' ⟨hc's, hc'd⟩ ↦ ?_⟩
    rw [edist_pathGraph_le_iff] at hcd hc'd
    exact Fin.ext (nat_eq_of_mod_eq_of_diff_le hp.symm hc's hcs (by omega) (by omega))
  have hu_lt : (u.1 / p) * p + u.1 % p < (n / p) * p + n % p := by have := u.isLt; omega
  rw [mul_add_lt_iff_of_lt hmod_u hmod_n] at hu_lt
  rw [pathPerfectCode_def, ← hp]
  split_ifs with hrem
  · refine hbuild 0 hp_pos ?_
    by_cases hs : u.1 % p ≤ d
    · exact ⟨u.1 / p, by omega, by omega, by omega⟩
    · have hlt : u.1 / p < n / p := by split_ifs at hu_lt <;> omega
      have hc_lt : (u.1 / p + 1) * p + 0 < (n / p) * p + n % p := by
        rw [mul_add_lt_iff_of_lt hp_pos hmod_n]; simp [show 0 < n % p by omega, hlt]
      have hsucc : (u.1 / p + 1) * p = (u.1 / p) * p + p := Nat.succ_mul _ p
      exact ⟨u.1 / p + 1, by omega, by omega, by omega⟩
  · refine hbuild d (by omega) ⟨u.1 / p, ?_, by omega, by omega⟩
    rcases (by omega : n % p = 0 ∨ d + 1 ≤ n % p) with hr0 | hrd
    · have hlt : u.1 / p < n / p := by split_ifs at hu_lt <;> omega
      have hc_lt : (u.1 / p) * p + d < (n / p) * p + n % p := by
        rw [mul_add_lt_iff_of_lt (by omega : d < p) hmod_n, hr0]; simpa using hlt
      omega
    · have hle : u.1 / p ≤ n / p := by split_ifs at hu_lt <;> omega
      have hc_lt : (u.1 / p) * p + d < (n / p) * p + n % p := by
        rw [mul_add_lt_iff_of_lt (by omega : d < p) hmod_n]
        simp [show d < n % p by omega]; omega
      omega

private lemma natCard_setOf_mod_eq {n p s q : ℕ} (hs : s < p)
    (hiff : ∀ j : ℕ, j * p + s < n ↔ j < q) :
    Nat.card ({c : Fin n | c.1 % p = s} : Set (Fin n)) = q := by
  have hp_pos : 0 < p := by omega
  let e : {c : Fin n | c.1 % p = s} ≃ Fin q :=
    { toFun := fun c ↦ ⟨c.1.1 / p, by
        rw [← hiff]
        have hdiv : c.1.1 = (c.1.1 / p) * p + s := by
          have := Nat.div_add_mod c.1.1 p; have hc2 : c.1.1 % p = s := c.2
          rw [hc2, mul_comm] at this; exact this.symm
        rw [← hdiv]; exact c.1.isLt⟩
      invFun := fun j ↦ ⟨⟨j.1 * p + s, (hiff j.1).mpr j.isLt⟩, by
        change (j.1 * p + s) % p = s
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]⟩
      left_inv := fun c ↦ by
        apply Subtype.ext; apply Fin.ext
        have hc2 : c.1.1 % p = s := c.2; have := Nat.div_add_mod c.1.1 p
        rw [hc2, mul_comm] at this; exact this
      right_inv := fun j ↦ Fin.ext (by
        dsimp; rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hs, add_zero]) }
  simpa using Nat.card_congr e

/-- Exact cardinality `Nat.card (pathPerfectCode n d) = (n + 2 * d) / (2 * d + 1)`. -/
theorem ncard_pathPerfectCode {n d : ℕ} (_hn : 1 ≤ n) (hd : 1 ≤ d) :
    Nat.card (pathPerfectCode n d) = (n + 2 * d) / (2 * d + 1) := by
  set p := 2 * d + 1 with hp
  have hp_pos : 0 < p := by omega
  have hdiv_n : n = (n / p) * p + n % p := by rw [mul_comm, Nat.div_add_mod]
  have hmod_n : n % p < p := Nat.mod_lt n hp_pos
  have hq_pos : 1 ≤ n % p → (n + 2 * d) / p = n / p + 1 := fun hpos ↦ by
    have hmul : p * (n / p + 1) = (n / p) * p + p := by ring
    have h1 : n + 2 * d = p * (n / p + 1) + (n % p - 1) := by omega
    have hdiv0 : (n % p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, Nat.mul_add_div hp_pos, hdiv0, add_zero]
  rw [pathPerfectCode_def, ← hp]
  split_ifs with hrem
  · rw [hq_pos hrem.1]
    refine natCard_setOf_mod_eq hp_pos fun j ↦ ?_
    conv_lhs => rw [hdiv_n]
    rw [mul_add_lt_iff_of_lt hp_pos hmod_n]
    simp [show 0 < n % p by omega]
  · rcases (by omega : n % p = 0 ∨ d + 1 ≤ n % p) with hr0 | hrd
    · have hq : (n + 2 * d) / p = n / p := by
        have hmul : p * (n / p) = (n / p) * p := mul_comm p _
        have h1 : n + 2 * d = p * (n / p) + 2 * d := by omega
        have hdiv0 : (2 * d) / p = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, Nat.mul_add_div hp_pos, hdiv0, add_zero]
      rw [hq]
      refine natCard_setOf_mod_eq (by omega) fun j ↦ ?_
      conv_lhs => rw [hdiv_n]
      rw [mul_add_lt_iff_of_lt (by omega : d < p) hmod_n, hr0]
      simp
    · rw [hq_pos (by omega)]
      refine natCard_setOf_mod_eq (by omega) fun j ↦ ?_
      conv_lhs => rw [hdiv_n]
      rw [mul_add_lt_iff_of_lt (by omega : d < p) hmod_n]
      simp [show d < n % p by omega]

/-- **Theorem 2.2** (part 1): `pathGraph n` (`1 ≤ n`) is $1$-efficiently dominatable. -/
theorem isKEfficientlyDominatable_pathGraph_one {n : ℕ} (hn : 1 ≤ n) :
    IsKEfficientlyDominatable (pathGraph n) 1 := by
  rw [isKEfficientlyDominatable_one_iff_exists_isPerfectCode]
  simp_rw [← isPerfectRCode_one_iff_isPerfectCode]
  exact ⟨pathPerfectCode n 1, isPerfectRCode_pathPerfectCode hn le_rfl⟩

/-- **Theorem 2.2** (part 2): for `1 ≤ n`, $\mathrm{mcr}(P_n) = 1$. -/
theorem mcr_pathGraph {n : ℕ} (hn : 1 ≤ n) : mcr (pathGraph n) = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact le_antisymm
    (mcr_le_of_isKEfficientlyDominatable (isKEfficientlyDominatable_pathGraph_one hn))
    (one_le_mcr ⟨1, isKEfficientlyDominatable_pathGraph_one hn⟩)

/-- **Theorem 2.2** (part 3): for every `1 ≤ n` and `1 ≤ k`,
$\gamma_{ebk}(P_n) = \lceil n / 3 \rceil = (n + 2) / 3$. -/
theorem gammaEB_pathGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    gammaEB (pathGraph n) k = (n + 2) / 3 := by
  classical
  let S := pathPerfectCode n 1
  have hS : IsPerfectRCode (pathGraph n) 1 S := isPerfectRCode_pathPerfectCode hn le_rfl
  let f₀ : Fin n → ℕ := fun v ↦ if v ∈ S then 1 else 0
  have hf₀ : IsEfficientKLimitedBroadcast (pathGraph n) k f₀ :=
    (hS.isEfficientKLimitedBroadcast le_rfl).mono hk
  have hcost₀ : broadcastCost f₀ = (n + 2) / 3 := by
    rw [broadcastCost_ite_mem_eq, one_mul, ncard_pathPerfectCode hn le_rfl]
  refine le_antisymm ((gammaEB_le_broadcastCost hf₀).trans_eq hcost₀) ?_
  refine le_gammaEB_of_forall_le (isKEfficientlyDominatable_iff.mpr ⟨f₀, hf₀⟩) fun f hf ↦ ?_
  have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
  rw [Fintype.card_fin] at hcard
  have hle : n ≤ 3 * broadcastCost f := by
    conv_lhs => rw [hcard]
    rw [broadcastCost_eq_sum_broadcastingVertices, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
    have hball := card_closedBallFinset_pathGraph_le v (f v)
    omega
  omega

/-- Lower bound for any $1$-free $2$-ELDB on `pathGraph n`: any $2$-ELDB `f` with `∀ v, f v ≠ 1`
satisfies $2 \lceil n / 5 \rceil \le \omega(f)$. -/
theorem two_mul_ceil_five_le_broadcastCost_of_oneFree {n : ℕ} {f : Fin n → ℕ}
    (hf : IsEfficientKLimitedBroadcast (pathGraph n) 2 f) (hfree : ∀ v : Fin n, f v ≠ 1) :
    2 * ((n + 4) / 5) ≤ broadcastCost f := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v ↦ decide (1 ≤ f v))
  have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
  rw [Fintype.card_fin] at hcard
  have hbd : ∀ v : Fin n, f v ≤ 2 := (isEfficientKLimitedBroadcast_iff.mp hf).1
  have hfv_eq : ∀ v ∈ S, f v = 2 := fun v hv ↦ by
    have hv1 : 1 ≤ f v := by simpa [S] using (Finset.mem_filter.mp hv).2
    have hv2 : f v ≤ 2 := hbd v
    have hne1 : f v ≠ 1 := hfree v
    omega
  have hn_le : n ≤ 5 * S.card := by
    calc n
        = ∑ v ∈ S, ((pathGraph n).closedBallFinset v (f v)).card := hcard
      _ ≤ ∑ _v ∈ S, 5 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [hfv_eq v hv]
          exact (card_closedBallFinset_pathGraph_le v 2).trans (by decide)
      _ = 5 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcost : broadcastCost f = 2 * S.card := by
    rw [broadcastCost_eq_sum_broadcastingVertices]
    change ∑ v ∈ S, f v = 2 * S.card
    rw [Finset.sum_congr rfl fun v hv ↦ hfv_eq v hv, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcost]
  omega

/-- Explicit $1$-free $2$-ELDB witness on `pathGraph n` (`1 ≤ n`) derived from
`pathPerfectCode n 2` achieving cost `2 * ((n + 4) / 5)`. -/
theorem gammaEB_oneFree_pathGraph_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : Fin n → ℕ, IsEfficientKLimitedBroadcast (pathGraph n) 2 f ∧
      (∀ v : Fin n, f v ≠ 1) ∧ broadcastCost f = 2 * ((n + 4) / 5) := by
  classical
  let S := pathPerfectCode n 2
  have hS : IsPerfectRCode (pathGraph n) 2 S := isPerfectRCode_pathPerfectCode hn (by decide)
  refine ⟨fun v ↦ if v ∈ S then 2 else 0, hS.isEfficientKLimitedBroadcast (by decide),
    fun v ↦ by dsimp only; split_ifs <;> omega, ?_⟩
  rw [broadcastCost_ite_mem_eq, ncard_pathPerfectCode hn (by decide)]

/-- `pathGraph n` (`1 ≤ n`) is $[2]-\{1\}$-efficiently dominatable. -/
theorem isKOneFreeEfficientlyDominatable_pathGraph_two {n : ℕ} (hn : 1 ≤ n) :
    IsKOneFreeEfficientlyDominatable (pathGraph n) 2 := by
  rw [isKOneFreeEfficientlyDominatable_iff]
  obtain ⟨f, hf, hfree, _⟩ := gammaEB_oneFree_pathGraph_two hn
  exact ⟨f, hf, hfree⟩

end PathGraphs

/-! ### 3. Cycle Graphs (Theorem 2.3) -/

section CycleGraphs

private lemma fin_sub_val_of_le {n : ℕ} {a b : Fin n} (h : b ≤ a) : (a - b).val = a.1 - b.1 :=
  Fin.sub_val_of_le h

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
    · simp only [fin_sub_val_of_le le_rfl, Nat.sub_self, Nat.zero_le, or_self, true_iff]
      exact Or.inl ⟨by omega, by omega⟩
    · rw [fin_sub_val_of_le hvu, fin_sub_val_of_lt hlt]
      have : v.1 < u.1 := hlt
      omega
  · rw [fin_sub_val_of_lt huv, fin_sub_val_of_le huv.le]
    have : u.1 < v.1 := huv
    omega

/-- Closed metric balls of radius `r` in `cycleGraph n` contain at most `min n (2 * r + 1)`
vertices. -/
theorem ncard_metricBall_cycleGraph_le {n : ℕ} (v : Fin n) (r : ℕ) :
    ((cycleGraph n).metricBall v r).ncard ≤ min n (2 * r + 1) := by
  refine le_min ?_ ?_
  · calc ((cycleGraph n).metricBall v r).ncard
        ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = n := by simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact v.elim0
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      let g : Unit ⊕ Fin r ⊕ Fin r → Fin (m + 1) := fun x ↦ match x with
        | Sum.inl () => v
        | Sum.inr (Sum.inl i) => v + ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
        | Sum.inr (Sum.inr i) => v - ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      have hsub : (cycleGraph (m + 1)).metricBall v r ⊆
          (Finset.univ.image g : Set (Fin (m + 1))) := by
        intro u hu
        rw [mem_metricBall_iff, edist_cycleGraph, Nat.cast_le, min_le_iff] at hu
        rw [Finset.mem_coe, Finset.mem_image]
        by_cases huv : u = v
        · exact ⟨Sum.inl (), Finset.mem_univ _, huv.symm⟩
        · have hcast : ∀ d : Fin (m + 1), d ≠ 0 → 0 < d.1 ∧
              (⟨((d.1 - 1) + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = d :=
            fun d hd ↦ by
              have hne : d.1 ≠ 0 := Fin.val_ne_of_ne hd
              have hlt : d.1 < m + 1 := d.isLt
              exact ⟨Nat.pos_of_ne_zero hne,
                Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
          rcases hu with h2 | h1
          · obtain ⟨hpos, hc⟩ := hcast (v - u) (sub_ne_zero.mpr (Ne.symm huv))
            refine ⟨Sum.inr (Sum.inr ⟨(v - u).val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
            dsimp [g]; rw [hc, sub_sub_cancel]
          · obtain ⟨hpos, hc⟩ := hcast (u - v) (sub_ne_zero.mpr huv)
            refine ⟨Sum.inr (Sum.inl ⟨(u - v).val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
            dsimp [g]; rw [hc]; exact add_sub_cancel v u
      calc ((cycleGraph (m + 1)).metricBall v r).ncard
          ≤ ((Finset.univ.image g : Finset (Fin (m + 1))) : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (Finset.univ.image g).card := Set.ncard_coe_finset _
        _ ≤ (Finset.univ : Finset (Unit ⊕ Fin r ⊕ Fin r)).card := Finset.card_image_le
        _ = 2 * r + 1 := by simp; omega

/-- When `2 * r < n`, every closed metric ball of radius `r` in `cycleGraph n` has exact
cardinality `2 * r + 1`. -/
theorem ncard_metricBall_cycleGraph_of_lt {n : ℕ} (v : Fin n) {r : ℕ} (hr : 2 * r < n) :
    ((cycleGraph n).metricBall v r).ncard = 2 * r + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · have hset : (cycleGraph n).metricBall v r =
        insert v (((cycleGraph n).graphPower r).neighborSet v) := by
      ext u
      rw [mem_metricBall_iff, Set.mem_insert_iff, mem_neighborSet, graphPower_adj]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu, Ne.symm hvu]
    have hnot : v ∉ ((cycleGraph n).graphPower r).neighborSet v :=
      fun h ↦ ((cycleGraph n).graphPower r).loopless.irrefl v h
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
      ncard_neighborSet_graphPower_cycleGraph hr v]

/-- In `cycleGraph n` (`3 ≤ n`), every closed metric ball of radius `1` has cardinality `3`. -/
theorem ncard_metricBall_cycleGraph_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).metricBall v 1).ncard = 3 :=
  ncard_metricBall_cycleGraph_of_lt v (by omega)

/-- In `cycleGraph n` (`5 ≤ n`), every closed metric ball of radius `2` has cardinality `5`. -/
theorem ncard_metricBall_cycleGraph_two {n : ℕ} (hn : 5 ≤ n) (v : Fin n) :
    ((cycleGraph n).metricBall v 2).ncard = 5 :=
  ncard_metricBall_cycleGraph_of_lt v (by omega)

private lemma dvd_fin_sub_of_dvd {n p : ℕ} (hp_n : n % p = 0)
    {a b : Fin n} (ha : a.1 % p = 0) (hb : b.1 % p = 0) : (a - b).val % p = 0 := by
  have hd_n : p ∣ n := Nat.dvd_of_mod_eq_zero hp_n
  have hd_a : p ∣ a.1 := Nat.dvd_of_mod_eq_zero ha
  have hd_b : p ∣ b.1 := Nat.dvd_of_mod_eq_zero hb
  rcases le_or_gt b a with hba | hab
  · rw [fin_sub_val_of_le hba]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd_a hd_b)
  · rw [fin_sub_val_of_lt hab]
    have hle : b.1 ≤ n + a.1 := by have := b.isLt; omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_add hd_n hd_a) hd_b)

private lemma eq_of_sub_val_eq_zero {n : ℕ} {a b : Fin n} (h : (a - b).val = 0) : a = b := by
  rcases le_or_gt b a with hba | hab
  · rw [fin_sub_val_of_le hba] at h
    exact Fin.ext (by have : b.1 ≤ a.1 := hba; omega)
  · rw [fin_sub_val_of_lt hab] at h
    have hb : b.1 < n := b.isLt
    omega

private lemma isPerfectRCode_cycleGraph_of_dvd {n d : ℕ} (hd : 1 ≤ d)
    (hn : 2 * d + 1 ≤ n) (hdiv : n % (2 * d + 1) = 0) :
    IsPerfectRCode (cycleGraph n) d {c : Fin n | c.1 % (2 * d + 1) = 0} := by
  set p := 2 * d + 1 with hp
  have hp_pos : 0 < p := by omega
  have hn_pos : 0 < n := by omega
  have hdiv_mod : n % p = 0 := hdiv
  have hdiv_n : n = (n / p) * p := by
    have := Nat.div_add_mod n p; rw [hdiv_mod, add_zero, mul_comm] at this
    exact this.symm
  rw [isPerfectRCode_iff]
  intro u
  have hdiv_u : u.1 = (u.1 / p) * p + u.1 % p := by rw [mul_comm, Nat.div_add_mod]
  have hmod_u : u.1 % p < p := Nat.mod_lt u.1 hp_pos
  have huniq : ∀ c₁ c₂ : Fin n,
      c₁.1 % p = 0 → (cycleGraph n).edist u c₁ ≤ d →
      c₂.1 % p = 0 → (cycleGraph n).edist u c₂ ≤ d → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hd₁ hc₂ hd₂
    have htri : (cycleGraph n).edist c₁ c₂ ≤ ((2 * d : ℕ) : ℕ∞) := by
      calc (cycleGraph n).edist c₁ c₂
          ≤ (cycleGraph n).edist c₁ u + (cycleGraph n).edist u c₂ := SimpleGraph.edist_triangle
        _ = (cycleGraph n).edist u c₁ + (cycleGraph n).edist u c₂ := by
            rw [SimpleGraph.edist_comm]
        _ ≤ (d : ℕ∞) + (d : ℕ∞) := add_le_add hd₁ hd₂
        _ = ((2 * d : ℕ) : ℕ∞) := by push_cast; ring
    rw [edist_cycleGraph, Nat.cast_le] at htri
    have hdvd1 : (c₁ - c₂).val % p = 0 := dvd_fin_sub_of_dvd hdiv_mod hc₁ hc₂
    have hdvd2 : (c₂ - c₁).val % p = 0 := dvd_fin_sub_of_dvd hdiv_mod hc₂ hc₁
    have hzero : min (c₁ - c₂).val (c₂ - c₁).val = 0 := by
      rcases le_total (c₁ - c₂).val (c₂ - c₁).val with hle | hle
      · rw [min_eq_left hle] at htri ⊢
        exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd1) (by omega)
      · rw [min_eq_right hle] at htri ⊢
        exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdvd2) (by omega)
    rcases min_eq_iff.mp hzero with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact eq_of_sub_val_eq_zero h1
    · exact (eq_of_sub_val_eq_zero h2).symm
  by_cases hs : u.1 % p ≤ d
  · let c : Fin n := ⟨(u.1 / p) * p, by omega⟩
    have hcp : c.1 % p = 0 := by simp [c]
    have hcd : (cycleGraph n).edist u c ≤ d := by
      rw [edist_cycleGraph_le_iff hn_pos]
      exact Or.inl ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩
    exact ⟨c, ⟨hcp, hcd⟩, fun c' ⟨hc'm, hc'd⟩ ↦ huniq c' c hc'm hc'd hcp hcd⟩
  · have hu_lt : u.1 < n := u.isLt
    have hj_lt : u.1 / p < n / p := by
      by_contra hge
      have h1 : (n / p) * p ≤ (u.1 / p) * p := Nat.mul_le_mul_right p (Nat.le_of_not_lt hge)
      omega
    have hmul_le : (u.1 / p + 1) * p ≤ n := by
      calc (u.1 / p + 1) * p ≤ (n / p) * p := Nat.mul_le_mul_right p hj_lt
        _ = n := hdiv_n.symm
    let c : Fin n := ⟨((u.1 / p + 1) * p) % n, Nat.mod_lt _ hn_pos⟩
    have hcp : c.1 % p = 0 := by
      dsimp [c]
      rcases lt_or_eq_of_le hmul_le with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]
      · rw [heq, Nat.mod_self, Nat.zero_mod]
    have hsucc : (u.1 / p + 1) * p = (u.1 / p) * p + p := Nat.succ_mul _ p
    have hcd : (cycleGraph n).edist u c ≤ d := by
      rw [edist_cycleGraph_le_iff hn_pos]
      rcases lt_or_eq_of_le hmul_le with hlt | heq
      · have hc_val : c.1 = (u.1 / p + 1) * p := by dsimp [c]; exact Nat.mod_eq_of_lt hlt
        exact Or.inl ⟨by omega, by omega⟩
      · have hc_val : c.1 = 0 := by dsimp [c]; rw [heq, Nat.mod_self]
        exact Or.inr (Or.inr (by omega))
    exact ⟨c, ⟨hcp, hcd⟩, fun c' ⟨hc'm, hc'd⟩ ↦ huniq c' c hc'm hc'd hcp hcd⟩

/-- `cycleGraph n` (`3 ≤ n`) admits a perfect `1`-code if and only if `3 ∣ n`. -/
theorem isPerfectRCode_cycleGraph_one_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ S : Set (Fin n), IsPerfectRCode (cycleGraph n) 1 S) ↔ n % 3 = 0 := by
  constructor
  · rintro ⟨S, hS⟩
    rw [isPerfectRCode_one_iff_isPerfectCode] at hS
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
      fun v ↦ cycleGraph_degree_three_le
    have hmul := hS.natCard_mul_succ_eq_card_of_isRegularOfDegree hreg
    rw [Fintype.card_fin] at hmul
    omega
  · intro hdiv
    exact ⟨{c : Fin n | c.1 % 3 = 0}, isPerfectRCode_cycleGraph_of_dvd le_rfl hn hdiv⟩

/-- `cycleGraph n` (`5 ≤ n`) admits a perfect `2`-code if and only if `5 ∣ n`. -/
theorem isPerfectRCode_cycleGraph_two_iff {n : ℕ} (hn : 5 ≤ n) :
    (∃ S : Set (Fin n), IsPerfectRCode (cycleGraph n) 2 S) ↔ n % 5 = 0 := by
  constructor
  · rintro ⟨S, hS⟩
    classical
    have hf := hS.isEfficientKLimitedBroadcast (by decide : 1 ≤ 2)
    have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
    rw [Fintype.card_fin] at hcard
    have hsum :
        (∑ v ∈ Finset.univ.filter (fun v ↦
            decide (1 ≤ (fun v ↦ if v ∈ S then 2 else 0) v)),
          ((cycleGraph n).closedBallFinset v (if v ∈ S then 2 else 0)).card) =
          ∑ _v ∈ Finset.univ.filter (fun v ↦
            decide (1 ≤ (fun v ↦ if v ∈ S then 2 else 0) v)), 5 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv1 : 1 ≤ (if v ∈ S then 2 else 0) := by
        simpa using (Finset.mem_filter.mp hv).2
      have hvs : v ∈ S := by by_contra hnot; simp [hnot] at hv1
      simp only [hvs, ↓reduceIte]
      rw [card_closedBallFinset_eq_ncard_metricBall, ncard_metricBall_cycleGraph_two hn v]
    rw [hsum, Finset.sum_const, smul_eq_mul] at hcard
    omega
  · intro hdiv
    exact ⟨{c : Fin n | c.1 % 5 = 0}, isPerfectRCode_cycleGraph_of_dvd (by decide) hn hdiv⟩

private lemma ceil_three_le_broadcastCost_cycleGraph {n k : ℕ} {f : Fin n → ℕ}
    (hf : IsEfficientKLimitedBroadcast (cycleGraph n) k f) :
    (n + 2) / 3 ≤ broadcastCost f := by
  have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
  rw [Fintype.card_fin] at hcard
  have hle : n ≤ 3 * broadcastCost f := by
    conv_lhs => rw [hcard]
    rw [broadcastCost_eq_sum_broadcastingVertices, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
    have hball : ((cycleGraph n).closedBallFinset v (f v)).card ≤ 2 * f v + 1 := by
      rw [card_closedBallFinset_eq_ncard_metricBall]
      exact (ncard_metricBall_cycleGraph_le v (f v)).trans (min_le_right _ _)
    omega
  omega

private lemma sum_three_or_five_ne_seven {V : Type*} (S : Finset V) (g : V → ℕ)
    (hg : ∀ v ∈ S, g v = 3 ∨ g v = 5) :
    let s := ∑ v ∈ S, g v
    s = 0 ∨ s = 3 ∨ s = 5 ∨ s = 6 ∨ 8 ≤ s := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have ha_mem : g a = 3 ∨ g a = 5 := hg a (Finset.mem_insert_self a S)
    have hih := ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv)
    dsimp only at hih ⊢
    rw [Finset.sum_insert ha]
    rcases ha_mem with ha3 | ha5 <;> rcases hih with h | h | h | h | h <;> omega

private lemma not_isKEfficientlyDominatable_cycleGraph_two_of_seven :
    ¬ IsKEfficientlyDominatable (cycleGraph 7) 2 := by
  rw [isKEfficientlyDominatable_iff]
  rintro ⟨f, hf⟩
  have hcard := card_eq_sum_closedBallFinset_of_isEfficientKLimitedBroadcast hf
  rw [Fintype.card_fin] at hcard
  have hbd : ∀ v : Fin 7, f v ≤ 2 := (isEfficientKLimitedBroadcast_iff.mp hf).1
  have hterms : ∀ v ∈ Finset.univ.filter (fun v ↦ decide (1 ≤ f v)),
      ((cycleGraph 7).closedBallFinset v (f v)).card = 3 ∨
      ((cycleGraph 7).closedBallFinset v (f v)).card = 5 := by
    intro v hv
    have hv1 : 1 ≤ f v := by simpa using (Finset.mem_filter.mp hv).2
    have hv2 : f v ≤ 2 := hbd v
    rw [card_closedBallFinset_eq_ncard_metricBall]
    rcases (by omega : f v = 1 ∨ f v = 2) with h1 | h2
    · left; rw [h1]; exact ncard_metricBall_cycleGraph_one (by decide) v
    · right; rw [h2]; exact ncard_metricBall_cycleGraph_two (by decide) v
  have hcases := sum_three_or_five_ne_seven _ _ hterms
  dsimp only at hcases
  omega

private lemma cycleGraph_four_witness :
    ∃ f : Fin 4 → ℕ, IsEfficientKLimitedBroadcast (cycleGraph 4) 2 f ∧ broadcastCost f = 2 := by
  refine ⟨fun v ↦ if v = 0 then 2 else 0,
    isEfficientKLimitedBroadcast_of_forall_existsUnique
      (fun v ↦ by split_ifs <;> omega) (fun u ↦ ?_), ?_⟩
  · refine ⟨0, ⟨by simp, ?_⟩, fun v ⟨hfv, _⟩ ↦ by_contra fun hne ↦ by simp [hne] at hfv⟩
    rw [edist_cycleGraph, Nat.cast_le]
    fin_cases u <;> decide
  · rw [broadcastCost_def]
    decide

private lemma cycleGraph_seven_witness :
    ∃ f : Fin 7 → ℕ, IsEfficientKLimitedBroadcast (cycleGraph 7) 3 f ∧ broadcastCost f = 3 := by
  refine ⟨fun v ↦ if v = 0 then 3 else 0,
    isEfficientKLimitedBroadcast_of_forall_existsUnique
      (fun v ↦ by split_ifs <;> omega) (fun u ↦ ?_), ?_⟩
  · refine ⟨0, ⟨by simp, ?_⟩, fun v ⟨hfv, _⟩ ↦ by_contra fun hne ↦ by simp [hne] at hfv⟩
    rw [edist_cycleGraph, Nat.cast_le]
    fin_cases u <;> decide
  · rw [broadcastCost_def]
    decide

private lemma card_filter_mod_three_shift {n b : ℕ} (hb : b ≤ n) (hdiv : (n - b) % 3 = 0) :
    (Finset.univ.filter (fun v : Fin n ↦ b ≤ v.1 ∧ (v.1 - b) % 3 = 1)).card = (n - b) / 3 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ b ≤ v.1 ∧ (v.1 - b) % 3 = 1)
  change S.card = (n - b) / 3
  have hbij : S.card = (Finset.univ : Finset (Fin ((n - b) / 3))).card := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨(v.1 - b) / 3, by
        have hv' := (Finset.mem_filter.mp hv).2
        have hlt : v.1 < n := v.isLt
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have heq := Fin.ext_iff.mp h
        dsimp at heq
        exact Fin.ext (by omega))
      (fun j _ ↦ by
        have hj : b + 3 * j.1 + 1 < n := by omega
        refine ⟨⟨b + 3 * j.1 + 1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · dsimp; omega
        · dsimp; omega)
  simpa using hbij

private lemma sum_ite_val_eq {n : ℕ} (k c : ℕ) (hk : k < n) :
    (∑ v : Fin n, if v.1 = k then c else 0) = c := by
  have heq : (∑ v : Fin n, if v.1 = k then c else 0) =
      ∑ v : Fin n, if v = (⟨k, hk⟩ : Fin n) then c else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by simp [Fin.ext_iff]
  rw [heq]; simp

private lemma sum_ite_mod_three_shift {n b : ℕ} (hb : b ≤ n) (hdiv : (n - b) % 3 = 0) :
    (∑ v : Fin n, if b ≤ v.1 ∧ (v.1 - b) % 3 = 1 then (1 : ℕ) else 0) = (n - b) / 3 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_filter_mod_three_shift hb hdiv

private lemma cycleGraph_mod_one_ge_ten_witness {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    ∃ f : Fin n → ℕ, IsEfficientKLimitedBroadcast (cycleGraph n) 2 f ∧
      broadcastCost f = (n + 2) / 3 := by
  let f : Fin n → ℕ := fun v ↦
    if v.1 = 2 ∨ v.1 = 7 then 2 else if 10 ≤ v.1 ∧ (v.1 - 10) % 3 = 1 then 1 else 0
  have hn_pos : 0 < n := by omega
  have hf_bound : ∀ v : Fin n, f v ≤ 2 := fun v ↦ by dsimp only [f]; split_ifs <;> omega
  have hf_cov : ∀ u : Fin n, ∃! v : Fin n, 1 ≤ f v ∧ (cycleGraph n).edist u v ≤ f v := by
    intro u
    have hu_lt : u.1 < n := u.isLt
    have huniq : ∀ v : Fin n, 1 ≤ f v ∧ (cycleGraph n).edist u v ≤ f v →
        (u.1 ≤ 4 ∧ v.1 = 2) ∨ (5 ≤ u.1 ∧ u.1 ≤ 9 ∧ v.1 = 7) ∨
        (10 ≤ u.1 ∧ v.1 = 10 + 3 * ((u.1 - 10) / 3) + 1) := by
      intro v ⟨hfv, hed⟩
      have hv_lt : v.1 < n := v.isLt
      dsimp only [f] at hfv hed
      split_ifs at hfv hed with h27 h10
      · rcases h27 with hv2 | hv7
        · rw [edist_cycleGraph_le_iff hn_pos] at hed; left; exact ⟨by omega, hv2⟩
        · rw [edist_cycleGraph_le_iff hn_pos] at hed; right; left; exact ⟨by omega, by omega, hv7⟩
      · have hne : v.1 ≠ n - 1 := by
          intro hlast
          have hrem : (v.1 - 10) % 3 = (n - 11) % 3 := by rw [hlast, Nat.sub_sub]
          omega
        rw [edist_cycleGraph_le_iff hn_pos] at hed; right; right; exact ⟨by omega, by omega⟩
      · omega
    by_cases hu4 : u.1 ≤ 4
    · have hf2 : f ⟨2, by omega⟩ = 2 := by dsimp only [f]; simp
      refine ⟨⟨2, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
      · rw [hf2, edist_cycleGraph_le_iff hn_pos]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
      · rcases huniq v hv with ⟨_, h⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · by_cases hu9 : u.1 ≤ 9
      · have hf7 : f ⟨7, by omega⟩ = 2 := by dsimp only [f]; simp
        refine ⟨⟨7, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
        · rw [hf7, edist_cycleGraph_le_iff hn_pos]
          exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
        · rcases huniq v hv with ⟨_, _⟩ | ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
      · let c : Fin n := ⟨10 + 3 * ((u.1 - 10) / 3) + 1, by omega⟩
        have hc10 : 10 ≤ c.1 ∧ (c.1 - 10) % 3 = 1 := by dsimp [c]; omega
        have hc_not : ¬ (c.1 = 2 ∨ c.1 = 7) := by dsimp [c]; omega
        have hfc : f c = 1 := by dsimp only [f]; simp [hc_not, hc10]
        refine ⟨c, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
        · rw [hfc, edist_cycleGraph_le_iff hn_pos]; dsimp [c]; exact Or.inl ⟨by omega, by omega⟩
        · rcases huniq v hv with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, h⟩ <;> [omega; omega; exact h]
  refine ⟨f, isEfficientKLimitedBroadcast_of_forall_existsUnique hf_bound hf_cov, ?_⟩
  rw [broadcastCost_def]
  have hpoint : ∀ v : Fin n,
      f v = (if v.1 = 2 then 2 else 0) + (if v.1 = 7 then 2 else 0) +
        (if 10 ≤ v.1 ∧ (v.1 - 10) % 3 = 1 then 1 else 0) := fun v ↦ by
    dsimp only [f]; split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_ite_val_eq 2 2 (by omega), sum_ite_val_eq 7 2 (by omega),
    sum_ite_mod_three_shift (by omega) (by omega)]
  omega

private lemma cycleGraph_mod_two_witness {n : ℕ} (hn : 5 ≤ n) (hmod : n % 3 = 2) :
    ∃ f : Fin n → ℕ, IsEfficientKLimitedBroadcast (cycleGraph n) 2 f ∧
      broadcastCost f = (n + 2) / 3 := by
  let f : Fin n → ℕ := fun v ↦
    if v.1 = 2 then 2 else if 5 ≤ v.1 ∧ (v.1 - 5) % 3 = 1 then 1 else 0
  have hn_pos : 0 < n := by omega
  have hf_bound : ∀ v : Fin n, f v ≤ 2 := fun v ↦ by dsimp only [f]; split_ifs <;> omega
  have hf_cov : ∀ u : Fin n, ∃! v : Fin n, 1 ≤ f v ∧ (cycleGraph n).edist u v ≤ f v := by
    intro u
    have hu_lt : u.1 < n := u.isLt
    have huniq : ∀ v : Fin n, 1 ≤ f v ∧ (cycleGraph n).edist u v ≤ f v →
        (u.1 ≤ 4 ∧ v.1 = 2) ∨ (5 ≤ u.1 ∧ v.1 = 5 + 3 * ((u.1 - 5) / 3) + 1) := by
      intro v ⟨hfv, hed⟩
      have hv_lt : v.1 < n := v.isLt
      dsimp only [f] at hfv hed
      split_ifs at hfv hed with h2 h5
      · rw [edist_cycleGraph_le_iff hn_pos] at hed; left; exact ⟨by omega, h2⟩
      · have hne : v.1 ≠ n - 1 := by
          intro hlast
          have hrem : (v.1 - 5) % 3 = (n - 6) % 3 := by rw [hlast, Nat.sub_sub]
          omega
        rw [edist_cycleGraph_le_iff hn_pos] at hed; right; exact ⟨by omega, by omega⟩
      · omega
    by_cases hu4 : u.1 ≤ 4
    · have hf2 : f ⟨2, by omega⟩ = 2 := by dsimp only [f]; simp
      refine ⟨⟨2, by omega⟩, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
      · rw [hf2, edist_cycleGraph_le_iff hn_pos]; exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
      · rcases huniq v hv with ⟨_, h⟩ | ⟨_, _⟩ <;> omega
    · let c : Fin n := ⟨5 + 3 * ((u.1 - 5) / 3) + 1, by omega⟩
      have hc5 : 5 ≤ c.1 ∧ (c.1 - 5) % 3 = 1 := by dsimp [c]; omega
      have hc_not : c.1 ≠ 2 := by dsimp [c]; omega
      have hfc : f c = 1 := by dsimp only [f]; simp [hc_not, hc5]
      refine ⟨c, ⟨by omega, ?_⟩, fun v hv ↦ Fin.ext ?_⟩
      · rw [hfc, edist_cycleGraph_le_iff hn_pos]; dsimp [c]; exact Or.inl ⟨by omega, by omega⟩
      · rcases huniq v hv with ⟨_, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
  refine ⟨f, isEfficientKLimitedBroadcast_of_forall_existsUnique hf_bound hf_cov, ?_⟩
  rw [broadcastCost_def]
  have hpoint : ∀ v : Fin n,
      f v = (if v.1 = 2 then 2 else 0) +
        (if 5 ≤ v.1 ∧ (v.1 - 5) % 3 = 1 then 1 else 0) := fun v ↦ by
    dsimp only [f]; split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [sum_ite_val_eq 2 2 (by omega), sum_ite_mod_three_shift (by omega) (by omega)]
  omega

private lemma cycleGraph_two_witness {n : ℕ} (_hn : 3 ≤ n) (hmod : n % 3 ≠ 0) (h7 : n ≠ 7) :
    ∃ f : Fin n → ℕ, IsEfficientKLimitedBroadcast (cycleGraph n) 2 f ∧
      broadcastCost f = (n + 2) / 3 := by
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hmod1 | hmod2
  · rcases (by omega : n = 4 ∨ 10 ≤ n) with rfl | h10
    · exact cycleGraph_four_witness
    · exact cycleGraph_mod_one_ge_ten_witness h10 hmod1
  · exact cycleGraph_mod_two_witness (by omega) hmod2

/-- **Theorem 2.3** (part 1): for `3 ≤ n`,
$\mathrm{mcr}(C_n) = 1$ if $3 \mid n$, $3$ if $n = 7$, and $2$ otherwise. -/
theorem mcr_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    mcr (cycleGraph n) = if n % 3 = 0 then 1 else if n = 7 then 3 else 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  by_cases hmod0 : n % 3 = 0
  · simp only [hmod0, ↓reduceIte]
    have h1 : IsKEfficientlyDominatable (cycleGraph n) 1 := by
      rw [isKEfficientlyDominatable_one_iff_exists_isPerfectCode]
      simp_rw [← isPerfectRCode_one_iff_isPerfectCode]
      exact (isPerfectRCode_cycleGraph_one_iff hn).mpr hmod0
    exact le_antisymm (mcr_le_of_isKEfficientlyDominatable h1) (one_le_mcr ⟨1, h1⟩)
  · simp only [hmod0, ↓reduceIte]
    have hnot1 : ¬ IsKEfficientlyDominatable (cycleGraph n) 1 := by
      rw [isKEfficientlyDominatable_one_iff_exists_isPerfectCode]
      simp_rw [← isPerfectRCode_one_iff_isPerfectCode]
      rw [isPerfectRCode_cycleGraph_one_iff hn]
      exact hmod0
    by_cases h7 : n = 7
    · subst h7
      simp only [↓reduceIte]
      obtain ⟨f, hf, _⟩ := cycleGraph_seven_witness
      have h3 : IsKEfficientlyDominatable (cycleGraph 7) 3 :=
        isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩
      refine le_antisymm (mcr_le_of_isKEfficientlyDominatable h3) ?_
      by_contra hlt
      have hm_le : mcr (cycleGraph 7) ≤ 2 := by omega
      have hdom : IsKEfficientlyDominatable (cycleGraph 7) (mcr (cycleGraph 7)) :=
        isKEfficientlyDominatable_mcr ⟨3, h3⟩
      exact not_isKEfficientlyDominatable_cycleGraph_two_of_seven (hdom.mono hm_le)
    · simp only [h7, ↓reduceIte]
      obtain ⟨f, hf, _⟩ := cycleGraph_two_witness hn hmod0 h7
      have hex2 : IsKEfficientlyDominatable (cycleGraph n) 2 :=
        isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩
      refine le_antisymm (mcr_le_of_isKEfficientlyDominatable hex2) ?_
      by_contra hlt
      have hm1 : mcr (cycleGraph n) ≤ 1 := by omega
      exact hnot1 ((isKEfficientlyDominatable_mcr ⟨2, hex2⟩).mono hm1)

/-- **Theorem 2.3** (part 2): for `3 ≤ n` and $k = \mathrm{mcr}(C_n)$,
$\gamma_{ebk}(C_n) = \lceil n / 3 \rceil = (n + 2) / 3$. -/
theorem gammaEB_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    gammaEB (cycleGraph n) (mcr (cycleGraph n)) = (n + 2) / 3 := by
  have finish : ∀ {k : ℕ}, (∃ f₀ : Fin n → ℕ,
      IsEfficientKLimitedBroadcast (cycleGraph n) k f₀ ∧ broadcastCost f₀ = (n + 2) / 3) →
      gammaEB (cycleGraph n) k = (n + 2) / 3 := by
    rintro k ⟨f₀, hf₀, hcost₀⟩
    exact le_antisymm ((gammaEB_le_broadcastCost hf₀).trans_eq hcost₀)
      (le_gammaEB_of_forall_le (isKEfficientlyDominatable_iff.mpr ⟨f₀, hf₀⟩)
        fun _ hf ↦ ceil_three_le_broadcastCost_cycleGraph hf)
  rw [mcr_cycleGraph hn]
  by_cases hmod0 : n % 3 = 0
  · simp only [hmod0, ↓reduceIte]
    classical
    obtain ⟨S, hS⟩ := (isPerfectRCode_cycleGraph_one_iff hn).mpr hmod0
    have hpc : (cycleGraph n).IsPerfectCode S := isPerfectRCode_one_iff_isPerfectCode.mp hS
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
      fun _ ↦ cycleGraph_degree_three_le
    have hcardS : Nat.card S = (m + 3 + 2) / 3 := by
      have hmul := hpc.natCard_mul_succ_eq_card_of_isRegularOfDegree hreg
      rw [Fintype.card_fin] at hmul
      omega
    refine finish ⟨fun v ↦ if v ∈ S then 1 else 0, hS.isEfficientKLimitedBroadcast le_rfl, ?_⟩
    rw [broadcastCost_ite_mem_eq, one_mul, hcardS]
  · simp only [hmod0, ↓reduceIte]
    by_cases h7 : n = 7
    · subst h7; simp only [↓reduceIte]; exact finish cycleGraph_seven_witness
    · simp only [h7, ↓reduceIte]; exact finish (cycleGraph_two_witness hn hmod0 h7)

end CycleGraphs

/-! ### 4. Subdivided Stars (Theorem 2.4) -/

section SubdividedStars

/-- The `i`-th subdivision $S_i(K_{1, m})$ of the star graph $K_{1, m}$, with central vertex
`none` ($v_0$) and `m` paths of length `i + 1` indexed by `some (a, j)` ($v_{j + 1}$ on branch
`a`). -/
def subdividedStar (i m : ℕ) : SimpleGraph (Option (Fin m × Fin (i + 1))) where
  Adj u v :=
    (u = none ∧ ∃ a : Fin m, v = some (a, 0)) ∨
    (v = none ∧ ∃ a : Fin m, u = some (a, 0)) ∨
    (∃ (a : Fin m) (j₁ j₂ : Fin (i + 1)),
      u = some (a, j₁) ∧ v = some (a, j₂) ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1))
  symm := ⟨by
    rintro u v (⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ | ⟨a, j₁, j₂, rfl, rfl, h⟩)
    · exact .inr (.inl ⟨rfl, a, rfl⟩)
    · exact .inl ⟨rfl, a, rfl⟩
    · exact .inr (.inr ⟨a, j₂, j₁, rfl, rfl, h.symm⟩)⟩
  loopless := ⟨by
    rintro (_ | ⟨a, j⟩) h
    · rcases h with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1, _⟩ <;> cases h1
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, h2, hj⟩
      · cases h1
      · cases h1
      · cases h1; cases h2; omega⟩

/-- Adjacency characterization for `subdividedStar i m`. -/
@[simp]
theorem subdividedStar_adj_iff {i m : ℕ} {u v : Option (Fin m × Fin (i + 1))} :
    (subdividedStar i m).Adj u v ↔
      (u = none ∧ ∃ a : Fin m, v = some (a, 0)) ∨
      (v = none ∧ ∃ a : Fin m, u = some (a, 0)) ∨
      (∃ (a : Fin m) (j₁ j₂ : Fin (i + 1)),
        u = some (a, j₁) ∧ v = some (a, j₂) ∧ (j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1)) := by
  rfl

/-- The $0$-th subdivision `subdividedStar 0 m` is graph-isomorphic to the star graph
`starGraph (none : Option (Fin m))`. -/
def subdividedStar_zero_iso_starGraph (m : ℕ) :
    subdividedStar 0 m ≃g starGraph (none : Option (Fin m)) where
  toFun
    | none => none
    | some (a, _) => some a
  invFun
    | none => none
    | some a => some (a, 0)
  left_inv
    | none => rfl
    | some (_, j) => by obtain rfl : j = 0 := Fin.ext (by omega); rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {u v} := by
    have hz : ∀ j : Fin (0 + 1), j = 0 := fun j ↦ Fin.ext (by omega)
    rcases u with _ | ⟨a₁, j₁⟩ <;> rcases v with _ | ⟨a₂, j₂⟩
    · simp
    · obtain rfl := hz j₂; simp
    · obtain rfl := hz j₁; simp
    · obtain rfl := hz j₁; obtain rfl := hz j₂; simp

private def walkCenterTo (i m : ℕ) (a : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ i), (subdividedStar i m).Walk none (some (a, ⟨k, by omega⟩))
  | 0, _ => Walk.cons (subdividedStar_adj_iff.mpr (.inl ⟨rfl, a, rfl⟩)) .nil
  | k + 1, hk =>
      (walkCenterTo i m a k (by omega)).concat
        (subdividedStar_adj_iff.mpr
          (.inr (.inr ⟨a, ⟨k, by omega⟩, ⟨k + 1, by omega⟩, rfl, rfl, .inl rfl⟩)))

private lemma length_walkCenterTo (i m : ℕ) (a : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ i), (walkCenterTo i m a k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by
      simp [walkCenterTo, Walk.length_concat, length_walkCenterTo i m a k (by omega)]

private def walkBranch (i m : ℕ) (a : Fin m) :
    ∀ (d : ℕ) (j₁ j₂ : Fin (i + 1)), j₁.1 + d = j₂.1 →
      (subdividedStar i m).Walk (some (a, j₁)) (some (a, j₂))
  | 0, j₁, j₂, h => by obtain rfl : j₁ = j₂ := Fin.ext (by omega); exact .nil
  | d + 1, j₁, j₂, h =>
      have hj' : j₁.1 + 1 < i + 1 := by omega
      Walk.cons
        (subdividedStar_adj_iff.mpr
          (.inr (.inr ⟨a, j₁, ⟨j₁.1 + 1, hj'⟩, rfl, rfl, .inl rfl⟩)))
        (walkBranch i m a d ⟨j₁.1 + 1, hj'⟩ j₂ (by dsimp; omega))

private lemma length_walkBranch (i m : ℕ) (a : Fin m) :
    ∀ (d : ℕ) (j₁ j₂ : Fin (i + 1)) (h : j₁.1 + d = j₂.1),
      (walkBranch i m a d j₁ j₂ h).length = d
  | 0, j₁, j₂, h => by obtain rfl : j₁ = j₂ := Fin.ext (by omega); rfl
  | d + 1, j₁, j₂, h => by
      simp [walkBranch, length_walkBranch i m a d ⟨j₁.1 + 1, by omega⟩ j₂ (by dsimp; omega)]

/-- `subdividedStar i m` is connected for all `i, m : ℕ`. -/
theorem connected_subdividedStar (i m : ℕ) : (subdividedStar i m).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hreach_none : ∀ w : Option (Fin m × Fin (i + 1)),
      (subdividedStar i m).Reachable none w := by
    rintro (_ | ⟨a, j⟩)
    · exact Reachable.refl none
    · exact ⟨(walkCenterTo i m a j.1 (Nat.lt_succ_iff.mp j.isLt)).copy rfl
        (congrArg some (Prod.ext rfl (Fin.ext rfl)))⟩
  exact (hreach_none u).symm.trans (hreach_none v)

private def subdividedStarDist {i m : ℕ} :
    Option (Fin m × Fin (i + 1)) → Option (Fin m × Fin (i + 1)) → ℕ
  | none, none => 0
  | none, some (_, j) => j.1 + 1
  | some (_, j), none => j.1 + 1
  | some (a₁, j₁), some (a₂, j₂) =>
      if a₁ = a₂ then Int.natAbs ((j₁.1 : ℤ) - j₂.1) else j₁.1 + j₂.1 + 2

private lemma subdividedStarDist_le_of_adj {i m : ℕ} {u u' v : Option (Fin m × Fin (i + 1))}
    (hadj : (subdividedStar i m).Adj u u') :
    subdividedStarDist u v ≤ subdividedStarDist u' v + 1 := by
  rw [subdividedStar_adj_iff] at hadj
  rcases hadj with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ | ⟨a, j₁, j₂, rfl, rfl, hj⟩ <;>
    rcases v with _ | ⟨b, j⟩ <;>
    simp only [subdividedStarDist, Fin.val_zero] <;>
    first | omega | (split_ifs <;> omega)

private lemma subdividedStarDist_le_walk_length {i m : ℕ} {u v : Option (Fin m × Fin (i + 1))}
    (w : (subdividedStar i m).Walk u v) : subdividedStarDist u v ≤ w.length := by
  induction w with
  | nil => rename_i x; rcases x with _ | ⟨a, j⟩ <;> simp [subdividedStarDist]
  | @cons u u' v hadj w' ih =>
      have hstep := subdividedStarDist_le_of_adj (v := v) hadj
      rw [Walk.length_cons]
      omega

private lemma edist_subdividedStar_eq {i m : ℕ} (u v : Option (Fin m × Fin (i + 1))) :
    (subdividedStar i m).edist u v = (subdividedStarDist u v : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rcases u with _ | ⟨a₁, j₁⟩ <;> rcases v with _ | ⟨a₂, j₂⟩
    · simp [subdividedStarDist]
    · let w := (walkCenterTo i m a₂ j₂.1 (Nat.lt_succ_iff.mp j₂.isLt)).copy rfl
        (congrArg some (Prod.ext rfl (Fin.ext rfl)))
      exact (edist_le w).trans_eq (congrArg Nat.cast (by
        simp [w, length_walkCenterTo, subdividedStarDist]))
    · let w := ((walkCenterTo i m a₁ j₁.1 (Nat.lt_succ_iff.mp j₁.isLt)).copy rfl
        (congrArg some (Prod.ext rfl (Fin.ext rfl)))).reverse
      exact (edist_le w).trans_eq (congrArg Nat.cast (by
        simp [w, Walk.length_reverse, length_walkCenterTo, subdividedStarDist]))
    · by_cases ha : a₁ = a₂
      · subst ha
        rcases le_total j₁.1 j₂.1 with hle | hle
        · let w := walkBranch i m a₁ (j₂.1 - j₁.1) j₁ j₂ (by omega)
          exact (edist_le w).trans_eq (congrArg Nat.cast (by
            simp [w, length_walkBranch, subdividedStarDist]; omega))
        · let w := (walkBranch i m a₁ (j₁.1 - j₂.1) j₂ j₁ (by omega)).reverse
          exact (edist_le w).trans_eq (congrArg Nat.cast (by
            simp [w, Walk.length_reverse, length_walkBranch, subdividedStarDist]; omega))
      · let w₁ := ((walkCenterTo i m a₁ j₁.1 (Nat.lt_succ_iff.mp j₁.isLt)).copy rfl
          (congrArg some (Prod.ext rfl (Fin.ext rfl)))).reverse
        let w₂ := (walkCenterTo i m a₂ j₂.1 (Nat.lt_succ_iff.mp j₂.isLt)).copy rfl
          (congrArg some (Prod.ext rfl (Fin.ext rfl)))
        exact (edist_le (w₁.append w₂)).trans_eq (congrArg Nat.cast (by
          simp [w₁, w₂, Walk.length_append, Walk.length_reverse, length_walkCenterTo,
            subdividedStarDist, ha]; omega))
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (subdividedStarDist_le_walk_length w)

/-- Exact extended distance in `subdividedStar i m` between `none` and `some (a, j)`. -/
@[simp]
theorem edist_subdividedStar_none_some (i m : ℕ) (a : Fin m) (j : Fin (i + 1)) :
    (subdividedStar i m).edist none (some (a, j)) = ((j.1 + 1 : ℕ) : ℕ∞) := by
  rw [edist_subdividedStar_eq]; rfl

/-- Exact extended distance in `subdividedStar i m` between `some (a, j)` and `none`. -/
@[simp]
theorem edist_subdividedStar_some_none (i m : ℕ) (a : Fin m) (j : Fin (i + 1)) :
    (subdividedStar i m).edist (some (a, j)) none = ((j.1 + 1 : ℕ) : ℕ∞) := by
  rw [edist_subdividedStar_eq]; rfl

/-- Exact extended distance in `subdividedStar i m` between vertices on the same branch `a`. -/
@[simp]
theorem edist_subdividedStar_some_some_eq (i m : ℕ) (a : Fin m) (j₁ j₂ : Fin (i + 1)) :
    (subdividedStar i m).edist (some (a, j₁)) (some (a, j₂)) =
      (Int.natAbs ((j₁.1 : ℤ) - j₂.1) : ℕ∞) := by
  rw [edist_subdividedStar_eq]
  simp [subdividedStarDist]

/-- Exact extended distance in `subdividedStar i m` between vertices on distinct branches. -/
@[simp]
theorem edist_subdividedStar_some_some_ne (i m : ℕ) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂)
    (j₁ j₂ : Fin (i + 1)) :
    (subdividedStar i m).edist (some (a₁, j₁)) (some (a₂, j₂)) =
      ((j₁.1 + j₂.1 + 2 : ℕ) : ℕ∞) := by
  rw [edist_subdividedStar_eq]
  simp [subdividedStarDist, ha]

private lemma card_filter_mod_three_aux {n r q : ℕ} (hr : r < 3)
    (hiff : ∀ j : ℕ, 3 * j + r < n ↔ j < q) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 % 3 = r)).card = q := by
  have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.1 % 3 = r)).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij
      (fun j hj ↦ ⟨j.1 / 3, (hiff (j.1 / 3)).mp (by
        have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have heq := Fin.ext_iff.mp h; dsimp at heq
        exact Fin.ext (by omega))
      (fun k _ ↦ by
        refine ⟨⟨3 * k.1 + r, (hiff k.1).mpr k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · dsimp; omega
        · dsimp; omega)
  simpa using hbij

private lemma card_filter_mod_three_eq {n r : ℕ} (hr : r < 3) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 % 3 = r)).card =
      if r < n % 3 then n / 3 + 1 else n / 3 := by
  split_ifs with hrem <;> exact card_filter_mod_three_aux hr fun j ↦ by omega

private lemma branch_unique_mod_three {j j₁ j₂ r : ℕ} (hm1 : j₁ % 3 = r) (hm2 : j₂ % 3 = r)
    (hd1 : Int.natAbs ((j : ℤ) - j₁) ≤ 1) (hd2 : Int.natAbs ((j : ℤ) - j₂) ≤ 1) :
    j₁ = j₂ := by omega

private lemma branch_exists_mod_three {i r : ℕ} (hr : r < 3) (hlast : i % 3 ≠ (r + 2) % 3)
    (j : Fin (i + 1)) (hprev : j.1 % 3 = (r + 1) % 3 → 1 ≤ j.1) :
    ∃ j' : Fin (i + 1), j'.1 % 3 = r ∧ Int.natAbs ((j.1 : ℤ) - j'.1) ≤ 1 := by
  have hj_lt : j.1 < i + 1 := j.isLt
  rcases (by omega : j.1 % 3 = r ∨ j.1 % 3 = (r + 1) % 3 ∨ j.1 % 3 = (r + 2) % 3)
    with h0 | h1 | h2
  · exact ⟨j, h0, by omega⟩
  · have := hprev h1
    exact ⟨⟨j.1 - 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨⟨j.1 + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩

private lemma subdividedStar_mod_one_witness {i m : ℕ} (hm : 1 ≤ m) (hmod : i % 3 = 1) :
    ∃ f : Option (Fin m × Fin (i + 1)) → ℕ,
      IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f ∧
      broadcastCost f = ((i + 2) / 3) * m := by
  let a₀ : Fin m := ⟨0, hm⟩
  let res : Fin m → ℕ := fun a ↦ if a = a₀ then 0 else 1
  let f : Option (Fin m × Fin (i + 1)) → ℕ := fun v ↦ match v with
    | none => 0
    | some (a, j) => if j.1 % 3 = res a then 1 else 0
  have hf_bound : ∀ v, f v ≤ 1 := by
    rintro (_ | ⟨a, j⟩)
    · exact Nat.zero_le 1
    · dsimp only [f]; split_ifs <;> omega
  have hf_cov : ∀ u, ∃! v, 1 ≤ f v ∧ (subdividedStar i m).edist u v ≤ f v := by
    rintro (_ | ⟨a, j⟩)
    · have hf0 : f (some (a₀, 0)) = 1 := by dsimp only [f, res]; simp
      refine ⟨some (a₀, 0), ⟨by omega, by simp [hf0]⟩, fun v ⟨hfv, hed⟩ ↦ ?_⟩
      rcases v with _ | ⟨a', j'⟩
      · simp [f] at hfv
      · have hf1 := hf_bound (some (a', j'))
        rw [edist_subdividedStar_none_some] at hed
        have hj0 : j'.1 = 0 := by have : j'.1 + 1 ≤ f (some (a', j')) := Nat.cast_le.mp hed; omega
        have ha' : a' = a₀ := by
          by_contra hne; dsimp only [f, res] at hfv; simp [hne, hj0] at hfv
        subst ha'; exact congrArg some (Prod.ext rfl (Fin.ext hj0))
    · have hres : res a < 3 := by dsimp [res]; split_ifs <;> omega
      have hlast : i % 3 ≠ (res a + 2) % 3 := by dsimp [res]; split_ifs <;> omega
      have hprev : j.1 % 3 = (res a + 1) % 3 → 1 ≤ j.1 := by dsimp [res]; split_ifs <;> omega
      obtain ⟨j', hj'm, hj'd⟩ := branch_exists_mod_three hres hlast j hprev
      have hfj' : f (some (a, j')) = 1 := by dsimp only [f]; simp [hj'm]
      refine ⟨some (a, j'), ⟨by omega, by
        rw [hfj', edist_subdividedStar_some_some_eq]; exact Nat.cast_le.mpr hj'd⟩, ?_⟩
      rintro (_ | ⟨a', j''⟩) ⟨hfv, hed⟩
      · simp [f] at hfv
      · have hf1 := hf_bound (some (a', j''))
        rcases eq_or_ne a' a with rfl | ha'
        · rw [edist_subdividedStar_some_some_eq] at hed
          have hed' : Int.natAbs ((j.1 : ℤ) - j''.1) ≤ 1 :=
            (Nat.cast_le.mp hed).trans hf1
          have hj''m : j''.1 % 3 = res a' := by
            dsimp only [f] at hfv; split_ifs at hfv with h <;> [exact h; omega]
          exact congrArg some
            (Prod.ext rfl (Fin.ext (branch_unique_mod_three hj''m hj'm hed' hj'd)))
        · rw [edist_subdividedStar_some_some_ne _ _ (Ne.symm ha')] at hed
          have : j.1 + j''.1 + 2 ≤ f (some (a', j'')) := Nat.cast_le.mp hed
          omega
  refine ⟨f, isEfficientKLimitedBroadcast_of_forall_existsUnique hf_bound hf_cov, ?_⟩
  rw [broadcastCost_def, Fintype.sum_option, Fintype.sum_prod_type]
  have hf0 : f none = 0 := rfl
  rw [hf0, zero_add]
  have hbranch : ∀ a : Fin m, (∑ j : Fin (i + 1), f (some (a, j))) = (i + 2) / 3 := fun a ↦ by
    have heq : (∑ j : Fin (i + 1), f (some (a, j))) =
        (Finset.univ.filter (fun j : Fin (i + 1) ↦ j.1 % 3 = res a)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hres : res a < 3 := by dsimp [res]; split_ifs <;> omega
    have hrem : res a < (i + 1) % 3 := by dsimp [res]; split_ifs <;> omega
    rw [heq, card_filter_mod_three_eq hres]; simp only [hrem, ↓reduceIte]; omega
  rw [Finset.sum_congr rfl fun a _ ↦ hbranch a, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    mul_comm]

private lemma subdividedStar_ne_mod_one_witness (i m : ℕ) (hmod : i % 3 ≠ 1) :
    ∃ f : Option (Fin m × Fin (i + 1)) → ℕ,
      IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f ∧
      broadcastCost f = ((i + 2) / 3) * m + 1 := by
  let f : Option (Fin m × Fin (i + 1)) → ℕ := fun v ↦ match v with
    | none => 1
    | some (_, j) => if j.1 % 3 = 2 then 1 else 0
  have hf_bound : ∀ v, f v ≤ 1 := by
    rintro (_ | ⟨a, j⟩)
    · exact le_rfl
    · dsimp only [f]; split_ifs <;> omega
  have hf_cov : ∀ u, ∃! v, 1 ≤ f v ∧ (subdividedStar i m).edist u v ≤ f v := by
    rintro (_ | ⟨a, j⟩)
    · refine ⟨none, ⟨by simp [f], by simp⟩, fun v ⟨hfv, hed⟩ ↦ ?_⟩
      rcases v with _ | ⟨a', j'⟩
      · rfl
      · have hf1 := hf_bound (some (a', j'))
        rw [edist_subdividedStar_none_some] at hed
        have hj0 : j'.1 = 0 := by have : j'.1 + 1 ≤ f (some (a', j')) := Nat.cast_le.mp hed; omega
        dsimp only [f] at hfv; simp [hj0] at hfv
    · by_cases hj0 : j.1 = 0
      · obtain rfl : j = 0 := Fin.ext hj0
        refine ⟨none, ⟨by simp [f], by simp [f]⟩, fun v ⟨hfv, hed⟩ ↦ ?_⟩
        rcases v with _ | ⟨a', j'⟩
        · rfl
        · have hf1 := hf_bound (some (a', j'))
          have hj'2 : j'.1 % 3 = 2 := by
            dsimp only [f] at hfv; split_ifs at hfv with h2 <;> [exact h2; omega]
          rcases eq_or_ne a' a with rfl | ha'
          · rw [edist_subdividedStar_some_some_eq] at hed
            have : Int.natAbs ((0 : ℤ) - j'.1) ≤ f (some (a', j')) := Nat.cast_le.mp hed
            omega
          · rw [edist_subdividedStar_some_some_ne _ _ (Ne.symm ha')] at hed
            have : 0 + j'.1 + 2 ≤ f (some (a', j')) := Nat.cast_le.mp hed
            omega
      · obtain ⟨j', hj'm, hj'd⟩ := branch_exists_mod_three (by decide : 2 < 3)
          (by omega : i % 3 ≠ (2 + 2) % 3) j (fun _ ↦ by omega)
        have hfj' : f (some (a, j')) = 1 := by dsimp only [f]; simp [hj'm]
        refine ⟨some (a, j'), ⟨by omega, by
          rw [hfj', edist_subdividedStar_some_some_eq]; exact Nat.cast_le.mpr hj'd⟩, ?_⟩
        rintro (_ | ⟨a', j''⟩) ⟨hfv, hed⟩
        · rw [edist_subdividedStar_some_none] at hed
          have : j.1 + 1 ≤ f none := Nat.cast_le.mp hed
          have : f none = 1 := rfl
          omega
        · have hf1 := hf_bound (some (a', j''))
          rcases eq_or_ne a' a with rfl | ha'
          · rw [edist_subdividedStar_some_some_eq] at hed
            have hed' : Int.natAbs ((j.1 : ℤ) - j''.1) ≤ 1 :=
              (Nat.cast_le.mp hed).trans hf1
            have hj''m : j''.1 % 3 = 2 := by
              dsimp only [f] at hfv; split_ifs at hfv with h <;> [exact h; omega]
            exact congrArg some
              (Prod.ext rfl (Fin.ext (branch_unique_mod_three hj''m hj'm hed' hj'd)))
          · rw [edist_subdividedStar_some_some_ne _ _ (Ne.symm ha')] at hed
            have : j.1 + j''.1 + 2 ≤ f (some (a', j'')) := Nat.cast_le.mp hed
            omega
  refine ⟨f, isEfficientKLimitedBroadcast_of_forall_existsUnique hf_bound hf_cov, ?_⟩
  rw [broadcastCost_def, Fintype.sum_option, Fintype.sum_prod_type]
  have hf_none : f none = 1 := rfl
  have hbranch : ∀ a : Fin m, (∑ j : Fin (i + 1), f (some (a, j))) = (i + 2) / 3 := fun a ↦ by
    have heq : (∑ j : Fin (i + 1), f (some (a, j))) =
        (Finset.univ.filter (fun j : Fin (i + 1) ↦ j.1 % 3 = 2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hnot : ¬ (2 < (i + 1) % 3) := by omega
    rw [heq, card_filter_mod_three_eq (by decide)]; simp only [hnot, ↓reduceIte]; omega
  rw [hf_none, Finset.sum_congr rfl fun a _ ↦ hbranch a, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_comm, add_comm]

/-- **Theorem 2.4** (part 1): for all `i, m : ℕ`, $\mathrm{mcr}(S_i(K_{1, m})) = 1$. -/
theorem mcr_subdividedStar (i m : ℕ) : mcr (subdividedStar i m) = 1 := by
  have h1 : IsKEfficientlyDominatable (subdividedStar i m) 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine isKEfficientlyDominatable_iff.mpr
        ⟨fun v ↦ if v = none then 1 else 0,
          isEfficientKLimitedBroadcast_of_forall_existsUnique
            (fun v ↦ by split_ifs <;> omega) (fun u ↦ ?_)⟩
      rcases u with _ | ⟨a, _⟩
      · exact ⟨none, ⟨by simp, by simp⟩, fun v ⟨hfv, _⟩ ↦
          by_contra fun hne ↦ by simp [hne] at hfv⟩
      · exact a.elim0
    · by_cases hmod : i % 3 = 1
      · obtain ⟨f, hf, _⟩ := subdividedStar_mod_one_witness hm hmod
        exact isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩
      · obtain ⟨f, hf, _⟩ := subdividedStar_ne_mod_one_witness i m hmod
        exact isKEfficientlyDominatable_iff.mpr ⟨f, hf⟩
  exact le_antisymm (mcr_le_of_isKEfficientlyDominatable h1) (one_le_mcr ⟨1, h1⟩)

private lemma branch_interval_cover_bound {i m : ℕ}
    {f : Option (Fin m × Fin (i + 1)) → ℕ}
    (_hf : IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f)
    (a : Fin m) (lo lo' : ℕ)
    (hcov : ∀ j : Fin (i + 1), lo ≤ j.1 →
      ∃ j' : Fin (i + 1), lo' ≤ j'.1 ∧ f (some (a, j')) = 1 ∧
        Int.natAbs ((j.1 : ℤ) - j'.1) ≤ 1) :
    i + 1 - lo ≤
      3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1), f (some (a, j)) := by
  classical
  let I : Finset (Fin (i + 1)) := Finset.univ.filter (fun j : Fin (i + 1) ↦ lo ≤ j.1)
  let C : Finset (Fin (i + 1)) :=
    Finset.univ.filter (fun j' : Fin (i + 1) ↦ lo' ≤ j'.1 ∧ f (some (a, j')) = 1)
  let ball (j' : Fin (i + 1)) : Finset (Fin (i + 1)) :=
    Finset.univ.filter (fun j : Fin (i + 1) ↦ Int.natAbs ((j.1 : ℤ) - j'.1) ≤ 1)
  have hsub : I ⊆ C.biUnion ball := by
    intro j hj
    obtain ⟨j', hj'lo, hj'f, hj'd⟩ := hcov j (Finset.mem_filter.mp hj).2
    exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'lo, hj'f⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'd⟩⟩
  have hball_le : ∀ j' : Fin (i + 1), (ball j').card ≤ 3 := fun j' ↦ by
    let emb : Fin (i + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hmap : (ball j').map emb ⊆ Finset.Icc (j'.1 - 1) (j'.1 + 1) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hj' := (Finset.mem_filter.mp hj).2
      change j.1 ∈ Finset.Icc (j'.1 - 1) (j'.1 + 1); rw [Finset.mem_Icc]; omega
    calc (ball j').card = ((ball j').map emb).card := (Finset.card_map _).symm
      _ ≤ (Finset.Icc (j'.1 - 1) (j'.1 + 1)).card := Finset.card_le_card hmap
      _ ≤ 3 := by rw [Nat.card_Icc]; omega
  have hI_card : I.card = i + 1 - lo := by
    have hbij : I.card = (Finset.univ : Finset (Fin (i + 1 - lo))).card := by
      refine Finset.card_bij
        (fun j hj ↦ ⟨j.1 - lo, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have heq := Fin.ext_iff.mp h; dsimp at heq; exact Fin.ext (by omega))
        (fun k _ ↦ ⟨⟨lo + k.1, by have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  have hC_card :
      C.card ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1), f (some (a, j)) := by
    rw [Finset.card_eq_sum_ones]
    have hsubC : C ⊆ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
    calc ∑ _j ∈ C, 1
        = ∑ j ∈ C, f (some (a, j)) :=
          Finset.sum_congr rfl fun j hj ↦ ((Finset.mem_filter.mp hj).2.2).symm
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1), f (some (a, j)) :=
          Finset.sum_le_sum_of_subset hsubC
  calc i + 1 - lo = I.card := hI_card.symm
    _ ≤ (C.biUnion ball).card := Finset.card_le_card hsub
    _ ≤ ∑ j' ∈ C, (ball j').card := Finset.card_biUnion_le
    _ ≤ ∑ _j' ∈ C, 3 := Finset.sum_le_sum fun j' _ ↦ hball_le j'
    _ = 3 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1), f (some (a, j)) :=
        Nat.mul_le_mul_left 3 hC_card

private lemma branch_tail_cover_ge {i m : ℕ} {f : Option (Fin m × Fin (i + 1)) → ℕ}
    (hf : IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f)
    (a : Fin m) (lo lo' : ℕ)
    (hcov_none : ∀ j : Fin (i + 1), lo ≤ j.1 →
      ¬ (1 ≤ f none ∧ (subdividedStar i m).edist (some (a, j)) none ≤ f none))
    (hcov_lt : ∀ j j' : Fin (i + 1), lo ≤ j.1 → j'.1 < lo' →
      ¬ (1 ≤ f (some (a, j')) ∧ Int.natAbs ((j.1 : ℤ) - j'.1) ≤ f (some (a, j')))) :
    i + 1 - lo ≤
      3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ lo' ≤ j.1), f (some (a, j)) := by
  refine branch_interval_cover_bound hf a lo lo' fun j hj ↦ ?_
  have hf' := isEfficientKLimitedBroadcast_iff.mp hf
  obtain ⟨v, hv, _⟩ := hf'.2 (some (a, j))
  rw [dominatesVertex_iff] at hv
  have hv1 : f v = 1 := Nat.le_antisymm (hf'.1 v) hv.1
  rcases v with _ | ⟨a', j'⟩
  · exact absurd hv (hcov_none j hj)
  · rcases eq_or_ne a' a with rfl | ha'
    · rw [edist_subdividedStar_some_some_eq] at hv
      by_cases hj' : lo' ≤ j'.1
      · exact ⟨j', hj', hv1, Nat.cast_le.mp (hv.2.trans (by rw [hv1]))⟩
      · exact absurd ⟨hv.1, Nat.cast_le.mp hv.2⟩ (hcov_lt j j' hj (by omega))
    · rw [hv1, edist_subdividedStar_some_some_ne _ _ (Ne.symm ha')] at hv
      have : j.1 + j'.1 + 2 ≤ 1 := Nat.cast_le.mp hv.2
      omega

private lemma subdividedStar_cost_lower_bound {i m : ℕ} (hm : 1 ≤ m)
    {f : Option (Fin m × Fin (i + 1)) → ℕ}
    (hf : IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f) :
    (if i % 3 = 1 then ((i + 2) / 3) * m else ((i + 2) / 3) * m + 1) ≤ broadcastCost f := by
  have hf' := isEfficientKLimitedBroadcast_iff.mp hf
  have hbd := hf'.1
  let B : Fin m → ℕ := fun a ↦ ∑ j : Fin (i + 1), f (some (a, j))
  have hcost_eq : broadcastCost f = f none + ∑ a : Fin m, B a := by
    rw [broadcastCost_def, Fintype.sum_option, Fintype.sum_prod_type]
  have hfilt0 (a : Fin m) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ 0 ≤ j.1), f (some (a, j)) = B a := by
    simp [B]
  obtain ⟨c₀, hc₀, hc₀_uniq⟩ := hf'.2 none
  rw [dominatesVertex_iff] at hc₀
  have hc₀_val : f c₀ = 1 := Nat.le_antisymm (hbd c₀) hc₀.1
  rcases c₀ with _ | ⟨a₀, j₀⟩
  · have hBa : ∀ a : Fin m, (i + 2) / 3 ≤ B a := fun a ↦ by
      have hcov := branch_tail_cover_ge hf a 1 0
        (fun j hj1 ⟨_, hed⟩ ↦ by
          rw [edist_subdividedStar_some_none] at hed
          have := hbd none; have : j.1 + 1 ≤ f none := Nat.cast_le.mp hed; omega)
        (fun _ _ _ hj' ↦ by omega)
      rw [hfilt0] at hcov; omega
    have hsum : m * ((i + 2) / 3) ≤ ∑ a : Fin m, B a := by
      calc m * ((i + 2) / 3) = ∑ _a : Fin m, (i + 2) / 3 := by simp [Finset.sum_const]
        _ ≤ ∑ a : Fin m, B a := Finset.sum_le_sum fun a _ ↦ hBa a
    rw [hcost_eq, hc₀_val]; split_ifs <;> nlinarith
  · rw [hc₀_val, edist_subdividedStar_none_some] at hc₀
    have hj₀ : j₀.1 = 0 := by have : j₀.1 + 1 ≤ 1 := Nat.cast_le.mp hc₀.2; omega
    obtain rfl : j₀ = 0 := Fin.ext hj₀
    have hnone0 : f none = 0 := by
      by_contra hne
      have heq := hc₀_uniq none (dominatesVertex_iff.mpr ⟨by omega, by simp⟩)
      cases heq
    have hBa_all : ∀ a : Fin m, (i + 3) / 3 ≤ B a := fun a ↦ by
      have hcov := branch_tail_cover_ge hf a 0 0
        (fun _ _ ⟨hn, _⟩ ↦ by omega) (fun _ _ _ hj' ↦ by omega)
      rw [hfilt0] at hcov; omega
    have hBa₀ : 1 + (i + 1) / 3 ≤ B a₀ := by
      by_cases hi0 : i = 0
      · subst hi0
        have hle : f (some (a₀, 0)) ≤ B a₀ :=
          Finset.single_le_sum (f := fun j : Fin (0 + 1) ↦ f (some (a₀, j)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (0 + 1)))
        omega
      · have hcov := branch_tail_cover_ge hf a₀ 2 1
          (fun j hj2 ⟨_, hed⟩ ↦ by
            rw [edist_subdividedStar_some_none] at hed
            have := hbd none; have : j.1 + 1 ≤ f none := Nat.cast_le.mp hed; omega)
          (fun j j' hj2 hj'1 ⟨_, hed⟩ ↦ by
            have := hbd (some (a₀, j'))
            have : Int.natAbs ((j.1 : ℤ) - j'.1) ≤ f (some (a₀, j')) := Nat.cast_le.mp hed
            omega)
        have hsplit : B a₀ = f (some (a₀, 0)) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin (i + 1) ↦ 1 ≤ j.1), f (some (a₀, j)) := by
          dsimp [B]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (i + 1) ↦ 1 ≤ j.1)]
          rw [add_comm]; congr 1
          have hzero : Finset.univ.filter (fun j : Fin (i + 1) ↦ ¬ (1 ≤ j.1)) = {0} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_zero]
            omega
          rw [hzero, Finset.sum_singleton]
        rw [hsplit, hc₀_val]; omega
    have hsum_split : ∑ a : Fin m, B a = B a₀ + ∑ a ∈ Finset.univ.erase a₀, B a := by
      rw [← Finset.add_sum_erase Finset.univ B (Finset.mem_univ a₀)]
    have h_other : (m - 1) * ((i + 2) / 3) ≤ ∑ a ∈ Finset.univ.erase a₀, B a := by
      calc (m - 1) * ((i + 2) / 3)
          = ∑ _a ∈ Finset.univ.erase a₀, (i + 2) / 3 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
              Finset.card_fin, smul_eq_mul]
        _ ≤ ∑ a ∈ Finset.univ.erase a₀, B a :=
            Finset.sum_le_sum fun a _ ↦ by have := hBa_all a; omega
    have hmul : ((i + 2) / 3) * m = (i + 2) / 3 + (m - 1) * ((i + 2) / 3) := by
      calc ((i + 2) / 3) * m = ((i + 2) / 3) * (1 + (m - 1)) := by congr 1; omega
        _ = (i + 2) / 3 + (m - 1) * ((i + 2) / 3) := by ring
    rw [hcost_eq, hnone0, zero_add, hsum_split]; split_ifs <;> omega

/-- **Theorem 2.4** (part 2): for `1 ≤ m`,
$\gamma_{eb1}(S_i(K_{1, m})) = \lceil i / 3 \rceil m$ if $i \equiv 1 \pmod 3$, and
$\lceil i / 3 \rceil m + 1$ otherwise. -/
theorem gammaEB_subdividedStar_one {i m : ℕ} (hm : 1 ≤ m) :
    gammaEB (subdividedStar i m) 1 =
      if i % 3 = 1 then ((i + 2) / 3) * m else ((i + 2) / 3) * m + 1 := by
  have hw : ∃ f₀ : Option (Fin m × Fin (i + 1)) → ℕ,
      IsEfficientKLimitedBroadcast (subdividedStar i m) 1 f₀ ∧
      broadcastCost f₀ =
        (if i % 3 = 1 then ((i + 2) / 3) * m else ((i + 2) / 3) * m + 1) := by
    by_cases hmod : i % 3 = 1
    · simpa [hmod] using subdividedStar_mod_one_witness hm hmod
    · simpa [hmod] using subdividedStar_ne_mod_one_witness i m hmod
  obtain ⟨f₀, hf₀, hcost₀⟩ := hw
  exact le_antisymm ((gammaEB_le_broadcastCost hf₀).trans_eq hcost₀)
    (le_gammaEB_of_forall_le (isKEfficientlyDominatable_iff.mpr ⟨f₀, hf₀⟩)
      fun _ hf ↦ subdividedStar_cost_lower_bound hm hf)

end SubdividedStars

end Papers.arxiv_2502_04087
