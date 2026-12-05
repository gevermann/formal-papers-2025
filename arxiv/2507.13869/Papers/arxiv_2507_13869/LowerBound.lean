module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13869.OracleModel
public import Papers.arxiv_2507_13869.ShortCyclePlanting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Edge-Oracle Query Lower Bound (`arXiv:2507.13869`, Section 5 & Theorem 2)

Formalizes Theorem 2 (`thm:lower_bound`, `main.tex:239-244, 824-842`) in the sequential
sorted-adjacency edge oracle model (`OracleModel.lean`) using Lemma 11
(`weighted_short_cycle_planting` in `ShortCyclePlanting.lean`) under standard Lean axioms.

## Main results

- `query_lower_bound`: **Theorem 2 (`thm:lower_bound`, `main.tex:239-244, 824-842`)**: assuming
  `ErdosGirthConjectureFor k` (`k ≥ 1`), for every `τ > 0`, every deterministic sequential-oracle
  algorithm computing a `(2k + 2 - τ)`-approximate girth cycle must make `Ω(n^{1+1/k})` queries
  on some connected `n`-vertex weighted graphs for all sufficiently large `n`.
- `query_lower_bound_one`: unconditional `k = 1` specialization (`4 - τ` approximation requires
  `Ω(n²)` queries).
- `query_lower_bound_nonvacuous`: concrete intended-domain witness confirming non-vacuity of
  `ErdosGirthConjectureFor`, `SortedAdjOracle`, `IsValidCycle`, and `ComputesApproxGirthCycle`.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph Cslib

section QueryLowerBoundProof

/-- Helper: any finite acyclic graph on `Fin n₀` (`n₀ ≥ 1`) has strictly fewer than `n₀` edges. -/
private lemma edgeCount_lt_of_isAcyclic {n₀ : ℕ} (hn₀ : 0 < n₀) {G₀ : SimpleGraph (Fin n₀)}
    (hacyc : G₀.IsAcyclic) : edgeCount G₀ < n₀ := by
  classical
  obtain ⟨G₁, _, hconn₁, heg₁, hed₁⟩ := exists_connected_extension_same_egirth hn₀ G₀
  have hacyc₁ : G₁.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top, heg₁, SimpleGraph.egirth_eq_top]
    exact hacyc
  have htree : G₁.IsTree := ⟨hconn₁, hacyc₁⟩
  let _ := Classical.decRel G₁.Adj
  have hcard := htree.card_edgeFinset
  rw [Fintype.card_fin, ← edgeCount_eq_card_edgeFinset] at hcard
  omega

/-- Helper: build a canonical sorted adjacency oracle for a graph on `Fin n` where every edge
weight lies in `{ε, 1, g}` (`ε < 1 < g`), placing any specified weight-`g` edge `e*` at a chosen
slot among the length-`g` edges (either first or last) while keeping the prefix of length-`ε` and
length-`1` edges fixed in canonical order. -/
private noncomputable def buildCanonicalOracle {n : ℕ} (W : WeightedGraph (Fin n))
    (priorityKey : Fin n → Fin n → ℝ)
    (hkey_mono : ∀ v w₁ w₂ : Fin n, W.graph.Adj v w₁ → W.graph.Adj v w₂ →
      priorityKey v w₁ ≤ priorityKey v w₂ → W.weight s(v, w₁) ≤ W.weight s(v, w₂)) :
    SortedAdjOracle W := by
  classical
  let _ := Classical.decRel W.graph.Adj
  -- Sort `neighborFinset v` by `(priorityKey v w, w)` using `List.mergeSort`.
  let leKey (v : Fin n) (w₁ w₂ : Fin n) : Bool :=
    decide (priorityKey v w₁ < priorityKey v w₂ ∨
      (priorityKey v w₁ = priorityKey v w₂ ∧ w₁ ≤ w₂))
  let adj (v : Fin n) : List (Fin n) := (W.graph.neighborFinset v).toList.mergeSort (leKey v)
  have htotal : ∀ v a b : Fin n, (leKey v a b || leKey v b a) = true := by
    intro v a b
    simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (priorityKey v a) (priorityKey v b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)
  have htrans : ∀ v a b c : Fin n, leKey v a b = true → leKey v b c = true →
      leKey v a c = true := by
    intro v a b c h1 h2
    simp only [leKey, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1e, h1l⟩ <;> rcases h2 with h2 | ⟨h2e, h2l⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2e ▸ h1)
    · exact Or.inl (h1e.symm ▸ h2)
    · exact Or.inr ⟨h1e.trans h2e, le_trans h1l h2l⟩
  refine
    { adj := adj
      nodup := fun v ↦ (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
      mem_iff := fun v w ↦ by
        rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, mem_neighborFinset]
      sorted := fun v ↦ ?_ }
  have hpw := List.pairwise_mergeSort (le := leKey v) (htrans v) (htotal v)
    (W.graph.neighborFinset v).toList
  have hmem : ∀ w ∈ adj v, W.graph.Adj v w := fun w hw ↦ by
    rwa [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, mem_neighborFinset] at hw
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb hle ↦ by
    simp only [leKey, decide_eq_true_eq] at hle
    exact hkey_mono v a b (hmem a ha) (hmem b hb)
      (hle.elim (fun h ↦ h.le) (fun h ↦ h.1.le))) hpw

/-- **Theorem 2 (`thm:lower_bound`, `main.tex:239-244, 824-842`)** — *Query lower bound*:
Assuming the Erdős Girth Conjecture holds for integer `k ≥ 1`, for every real `τ > 0`, there
exist `c_lb > 0` and `N₁` such that for every `n ≥ N₁` and every deterministic sequential-oracle
algorithm `A : SeqEdgeAlg n` computing a cycle of length at most `(2k + 2 - τ) * weightedGirth W`
on all connected `n`-vertex weighted graphs with a cycle, there exists a connected `n`-vertex
weighted graph `W` and valid sorted-adjacency oracle `O` on which `A` makes at least
`c_lb * n^{1 + 1/k}` queries. -/
theorem query_lower_bound (k : ℕ) (hk : 1 ≤ k) (hEGC : ErdosGirthConjectureFor k)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (c_lb : ℝ) (N₁ : ℕ), 0 < c_lb ∧
      ∀ (n : ℕ), N₁ ≤ n →
        ∀ (A : SeqEdgeAlg n),
          ComputesApproxGirthCycle n (2 * (k : ℝ) + 2 - τ) A →
          ∃ (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W),
            ¬ W.graph.IsAcyclic ∧
            c_lb * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
              ((runSeqAlg W O A (fun _ ↦ 0)).2.2 : ℝ) := by
  classical
  -- First handle the degenerate regime `2k + 2 ≤ τ` (impossible for ANY algorithm on ANY cycle!).
  by_cases hτ_big : 2 * (k : ℝ) + 2 ≤ τ
  · refine ⟨1, 3, zero_lt_one, fun n hn A hA ↦ ?_⟩
    exfalso
    have hn3 : 3 ≤ n := hn
    let W : WeightedGraph (Fin n) :=
      { graph := ⊤
        connected := by
          have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          exact SimpleGraph.connected_top
        weight := fun _ ↦ 1
        weight_pos := fun _ _ _ ↦ zero_lt_one }
    have hcyc : ¬ W.graph.IsAcyclic := by
      intro hacyc
      let v0 : Fin n := ⟨0, by omega⟩
      let v1 : Fin n := ⟨1, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      have h01 : W.graph.Adj v0 v1 := by simp [W, v0, v1, Fin.ext_iff]
      have h12 : W.graph.Adj v1 v2 := by simp [W, v1, v2, Fin.ext_iff]
      have h20 : W.graph.Adj v2 v0 := by simp [W, v2, v0, Fin.ext_iff]
      let p : W.graph.Walk v1 v0 := Walk.cons h12 (Walk.cons h20 .nil)
      have hp : p.IsPath := by
        refine Walk.IsPath.mk' ?_
        simp [p, v0, v1, v2, Fin.ext_iff]
      have hnot : s(v0, v1) ∉ p.edges := by
        simp [p, v0, v1, v2, Fin.ext_iff]
      exact hacyc (Walk.cons h01 p) ((Walk.cons_isCycle_iff p h01).mpr ⟨hp, hnot⟩)
    let O : SortedAdjOracle W :=
      buildCanonicalOracle W (fun _ _ ↦ 1) (fun _ _ _ _ _ _ ↦ le_rfl)
    obtain ⟨hval, hbound⟩ := hA W O hcyc
    obtain ⟨_, c, hc_cyc, hc_len⟩ := exists_walk_isCycle_of_isValidCycle hval
    have hg_pos : 0 < weightedGirth W := weightedGirth_pos hcyc
    have hcl_pos : 0 < cycleListWeight W (runSeqAlg W O A (fun _ ↦ 0)).1 := by
      rw [← hc_len]
      exact lt_trans (maxEdgeWeight_pos hc_cyc) (maxEdgeWeight_lt_walkLength hc_cyc)
    nlinarith
  -- Main regime: `0 < τ < 2k + 2`.
  have hα_pos : 0 < 2 * (k : ℝ) + 2 - τ := by linarith
  -- Choose `ε > 0` small enough that `ε < 1` AND `(2k + 2 - τ) * (1 + 2ε) < 2k + 2`.
  set ε : ℝ := min (1 / 2) (τ / (4 * (2 * (k : ℝ) + 2 - τ)))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by positivity) (by positivity)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_key : (2 * (k : ℝ) + 2 - τ) * (1 + 2 * ε) < 2 * (k : ℝ) + 2 := by
    have hle : ε ≤ τ / (4 * (2 * (k : ℝ) + 2 - τ)) := min_le_right _ _
    have hmul : (2 * (k : ℝ) + 2 - τ) * (2 * ε) ≤ τ / 2 := by
      have hne : (2 * (k : ℝ) + 2 - τ) ≠ 0 := hα_pos.ne'
      have h1 : 2 * ε ≤ τ / (2 * (2 * (k : ℝ) + 2 - τ)) := by
        calc 2 * ε ≤ 2 * (τ / (4 * (2 * (k : ℝ) + 2 - τ))) := by linarith
          _ = τ / (2 * (2 * (k : ℝ) + 2 - τ)) := by field_simp [hne]; ring
      calc (2 * (k : ℝ) + 2 - τ) * (2 * ε)
          ≤ (2 * (k : ℝ) + 2 - τ) * (τ / (2 * (2 * (k : ℝ) + 2 - τ))) :=
            mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ = τ / 2 := by
            rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
            calc (2 * (k : ℝ) + 2 - τ) * (τ / (2 * (2 * (k : ℝ) + 2 - τ))) * 2
                = (2 * (2 * (k : ℝ) + 2 - τ)) * (τ / (2 * (2 * (k : ℝ) + 2 - τ))) := by ring
              _ = τ := mul_div_cancel₀ τ (by positivity)
    linarith
  -- Extract Erdős Girth Conjecture constants `(c, N₀)`.
  obtain ⟨c, N₀, hc_pos, hEGC_spec⟩ := hEGC
  -- Choose `N₀'` large enough that `c * n₀^{1/k} ≥ 8` (so `m₀ ≥ 8 n₀`, `m₀ / (2n₀) ≥ 4`,
  -- and `m₀ / (2n₀) ≥ m₀ / (4n₀) ≥ (c/4) n₀^{1/k}`, and `¬ G₀.IsAcyclic`).
  let M_nat : ℕ := max (max N₀ 8) (Nat.ceil ((8 / c) ^ k) + 1)
  have hM_ge8 : 8 ≤ M_nat := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Final threshold `N₁ = 4 * M_nat` and constant `c_lb = c / (16 * 5^(1 + 1/k))`.
  set c_lb : ℝ := c / (16 * (5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)))
  have hclb_pos : 0 < c_lb := by positivity
  refine ⟨c_lb, 4 * M_nat, hclb_pos, fun n hn A hA ↦ ?_⟩
  set n₀ : ℕ := n / 4
  have hn₀_ge_M : M_nat ≤ n₀ := by omega
  have hn₀_ge_N0 : N₀ ≤ n₀ :=
    le_trans (le_trans (le_max_left N₀ 8) (le_max_left _ _)) hn₀_ge_M
  have hn₀_ge8 : 8 ≤ n₀ := le_trans hM_ge8 hn₀_ge_M
  have hn₀_pos : 0 < n₀ := by omega
  -- Step 1: obtain high-girth dense graph `G₀` from Erdős Girth Conjecture and make it connected.
  obtain ⟨G₀_raw, heg₀_raw, hm₀_raw⟩ := hEGC_spec n₀ hn₀_ge_N0
  obtain ⟨G₀, _, hconn₀, heg₀_eq, hed₀_le⟩ := exists_connected_extension_same_egirth hn₀_pos G₀_raw
  have heg₀ : ((2 * k + 2 : ℕ) : ℕ∞) ≤ G₀.egirth := heg₀_eq.symm ▸ heg₀_raw
  set m₀ : ℕ := edgeCount G₀
  have hm₀_ge : c * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤ (m₀ : ℝ) :=
    hm₀_raw.trans (by exact_mod_cast hed₀_le)
  -- Show `8 * n₀ ≤ m₀` (hence `¬ G₀.IsAcyclic` and `q := m₀ / (2n₀) ≥ 4`).
  have h8n0_le_m0 : (8 : ℝ) * (n₀ : ℝ) ≤ (m₀ : ℝ) := by
    have hn0_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
    have hpow_ge : (8 / c) ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hceil : (8 / c) ^ k ≤ (n₀ : ℝ) := by
        have h1 : Nat.ceil ((8 / c) ^ k) ≤ n₀ := le_trans (by omega : _ ≤ M_nat) hn₀_ge_M
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hnonneg : (0 : ℝ) ≤ 8 / c := by positivity
      calc 8 / c = ((8 / c) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
              have hk_ne : (k : ℝ) ≠ 0 := by positivity
              simp [hk_ne]
        _ ≤ (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hceil (by positivity)
    have h1 : (8 : ℝ) * (n₀ : ℝ) ≤ c * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      rw [Real.rpow_add hn0_rpos, Real.rpow_one]
      have h2 : (8 : ℝ) ≤ c * (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
      nlinarith
    exact h1.trans hm₀_ge
  have hcyc₀ : ¬ G₀.IsAcyclic := by
    intro hacyc
    have hlt := edgeCount_lt_of_isAcyclic hn₀_pos hacyc
    have hlt_r : (m₀ : ℝ) < (n₀ : ℝ) := by exact_mod_cast hlt
    have hn0_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
    linarith
  have hg₀_ge : 2 * k + 2 ≤ G₀.girth := by
    have hfin : G₀.egirth ≠ ⊤ := by rw [ne_eq, SimpleGraph.egirth_eq_top]; exact hcyc₀
    have hcoe : (G₀.girth : ℕ∞) = G₀.egirth := ENat.natCast_toNat hfin
    rw [← hcoe, Nat.cast_le] at heg₀
    exact heg₀
  -- Step 2: apply Lemma `lem:short_cycle` (`weighted_short_cycle_planting`) to `G₀` and `ε`.
  obtain ⟨hg3, V, _, _, Gp, wp, Sp, hub, ⟨hV_lo, hV_hi⟩, hS_card, hwp_range, hwp_vals,
    hgirth_p, hS_degs, hlen_g_spec, hconn_p_imp, hhub_not_S, hshort_avoid⟩ :=
    weighted_short_cycle_planting G₀ hcyc₀ hε_pos.le hε_lt1
  rw [Fintype.card_fin] at hV_lo hV_hi hS_card hS_degs
  set g : ℕ := G₀.girth
  have hg_ge_2k2 : (2 * (k : ℝ) + 2) ≤ (g : ℝ) := by exact_mod_cast hg₀_ge
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by
    have : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg3
    linarith
  have hconn_p : Gp.Connected := hconn_p_imp hconn₀
  -- Step 3: pad `V` with `n - |V|` pendant leaves attached to `hub ∉ Sp` (length 1) to get
  -- exactly `n` vertices, then transport across `e : (V ⊕ Fin (n - |V|)) ≃ Fin n`!
  have hV_le_n : Fintype.card V ≤ n := by omega
  let r_pad := n - Fintype.card V
  let Vext := V ⊕ Fin r_pad
  have hcard_ext : Fintype.card Vext = n := by
    simp only [Vext, Fintype.card_sum, Fintype.card_fin, r_pad]
    omega
  let eqV : Vext ≃ Fin n := Fintype.equivFinOfCardEq hcard_ext
  let Gext : SimpleGraph Vext :=
    { Adj := fun x y ↦
        match x, y with
        | .inl a, .inl b => Gp.Adj a b
        | .inl a, .inr _ => a = hub
        | .inr _, .inl b => b = hub
        | .inr _, .inr _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h⟩
      loopless := ⟨fun x h ↦ by
        cases x with | inl a => exact Gp.loopless.irrefl a h | inr _ => exact h⟩ }
  let inlHom : Gp →g Gext := ⟨Sum.inl, fun h ↦ h⟩
  have hconn_ext : Gext.Connected := by
    have : Nonempty Vext := ⟨Sum.inl hub⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hto_hub : ∀ z : Vext, Gext.Reachable z (Sum.inl hub) := by
      rintro (a | j)
      · obtain ⟨p⟩ := hconn_p a hub
        exact ⟨p.map inlHom⟩
      · exact Adj.reachable rfl
    exact (hto_hub x).trans (hto_hub y).symm
  let wext : Sym2 Vext → ℝ :=
    Sym2.lift ⟨fun x y ↦
      match x, y with
      | .inl a, .inl b => wp s(a, b)
      | _, _ => 1,
      fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
  -- Transport `(Gext, wext)` to `Fin n` via `eqV`.
  let W : WeightedGraph (Fin n) :=
    { graph := Gext.map eqV.toEmbedding
      connected := by
        have : Nonempty (Fin n) := ⟨eqV (Sum.inl hub)⟩
        refine SimpleGraph.Connected.mk fun x y ↦ ?_
        obtain ⟨p⟩ := hconn_ext (eqV.symm x) (eqV.symm y)
        have hmap := p.map (SimpleGraph.Iso.map eqV Gext).toHom
        exact ⟨hmap.copy (eqV.apply_symm_apply x) (eqV.apply_symm_apply y)⟩
      weight := fun e ↦ wext (Sym2.map eqV.symm e)
      weight_pos := by
        intro x y hxy
        rcases hxy with ⟨_, a, b, hab, hax, hby⟩
        subst hax; subst hby
        change 0 < wext s(eqV.symm (eqV a), eqV.symm (eqV b))
        simp only [Equiv.symm_apply_apply]
        cases a with
        | inl a' =>
          cases b with
          | inl b' =>
            change 0 < wp s(a', b')
            linarith [(hwp_range a' b' hab).1]
          | inr _ => exact zero_lt_one
        | inr _ => exact zero_lt_one }
  -- Helper: adjacency and weight transport equations for `W`.
  have hW_adj : ∀ a b : Vext, W.graph.Adj (eqV a) (eqV b) ↔ Gext.Adj a b := by
    intro a b
    constructor
    · rintro ⟨_, a', b', hab, ha, hb⟩
      have ha' := eqV.injective ha; have hb' := eqV.injective hb
      subst ha'; subst hb'; exact hab
    · intro hab; exact ⟨fun h ↦ hab.ne (eqV.injective h), a, b, hab, rfl, rfl⟩
  have hW_weight : ∀ a b : Vext, W.weight s(eqV a, eqV b) = wext s(a, b) := by
    intro a b
    change wext (Sym2.map eqV.symm s(eqV a, eqV b)) = wext s(a, b)
    simp
  -- Every cycle in `W` stays strictly inside `eqV (Sum.inl V)` (pendant leaves have degree 1!).
  have hcycle_in_V : ∀ {v₀ : Fin n} (c : W.graph.Walk v₀ v₀), c.IsCycle →
      ∃ (a₀ : V) (cp : Gp.Walk a₀ a₀),
        cp.IsCycle ∧
        (∀ e ∈ c.edges, ∃ a b : V, e = s(eqV (Sum.inl a), eqV (Sum.inl b)) ∧ s(a, b) ∈ cp.edges) ∧
        walkLength W.weight c = walkLength wp cp := by
    intro v₀ c hc
    -- First pull back `c` along `eqV.symm` to `Gext`.
    let isoExt : Gext ≃g W.graph := SimpleGraph.Iso.map eqV Gext
    let cext : Gext.Walk (eqV.symm v₀) (eqV.symm v₀) := c.map isoExt.symm.toHom
    have hcext_cyc : cext.IsCycle :=
      (Walk.isCycle_map_iff_of_injective isoExt.symm.injective).mpr hc
    -- No vertex of `cext.support` can be `Sum.inr j` (degree 1 cannot lie on a cycle!).
    have hno_pad : ∀ z ∈ cext.support, ∃ a : V, z = Sum.inl a := by
      intro z hz
      cases z with
      | inl a => exact ⟨a, rfl⟩
      | inr j =>
        exfalso
        set cr := cext.rotate (Sum.inr j) hz
        have hcr_cyc : cr.IsCycle := hcext_cyc.rotate hz
        have hlen3 : 3 ≤ cr.length := hcr_cyc.three_le_length
        cases h1 : cr with
        | nil => rw [h1] at hlen3; simp at hlen3
        | @cons _ b _ hjb p1 =>
          have hb_eq : b = Sum.inl hub := by
            cases b with
            | inl a => dsimp only [Gext] at hjb; subst hjb; rfl
            | inr _ => exact False.elim hjb
          subst hb_eq
          have hrev_cyc := hcr_cyc.reverse
          cases hrev : cr.reverse with
          | nil => rw [hrev] at hrev_cyc; exact absurd .nil hrev_cyc.not_nil
          | @cons _ b2 _ hjb2 p2 =>
            have hb2_eq : b2 = Sum.inl hub := by
              cases b2 with
              | inl a => dsimp only [Gext] at hjb2; subst hjb2; rfl
              | inr _ => exact False.elim hjb2
            subst hb2_eq
            have hnd := hcr_cyc.isTrail.edges_nodup
            have hfirst : cr.edges = s(Sum.inr j, Sum.inl hub) :: p1.edges := by
              rw [h1, Walk.edges_cons]
            have hlast : s(Sum.inr j, Sum.inl hub) ∈ p1.edges := by
              have hre : cr.edges.reverse = s(Sum.inr j, Sum.inl hub) :: p2.edges := by
                rw [← Walk.edges_reverse, hrev, Walk.edges_cons]
              have h1' : (s(Sum.inr j, Sum.inl hub) :: p1.edges).reverse =
                  s(Sum.inr j, Sum.inl hub) :: p2.edges := by rw [← hfirst, hre]
              rw [List.reverse_cons] at h1'
              cases hp1r : p1.edges.reverse with
              | nil =>
                have hp1n : p1.edges = [] := List.reverse_eq_nil_iff.mp hp1r
                have hp1_len : p1.length = 0 := by rw [← Walk.length_edges, hp1n]; rfl
                have hcr_len : cr.length = p1.length + 1 := by rw [h1]; simp
                omega
              | cons e es =>
                rw [hp1r, List.cons_append, List.cons.injEq] at h1'
                have : e ∈ p1.edges.reverse := by rw [hp1r]; exact List.mem_cons_self
                rwa [List.mem_reverse, h1'.1] at this
            rw [hfirst, List.nodup_cons] at hnd
            exact hnd.1 hlast
    -- Pull `cext` back to `Gp` on `V`!
    have hpull : ∀ {x y : Vext} (q : Gext.Walk x y) (a b : V)
        (ha : x = Sum.inl a) (hb : y = Sum.inl b),
        (∀ z ∈ q.support, ∃ u : V, z = Sum.inl u) →
        ∃ qp : Gp.Walk a b, q = (qp.map inlHom).copy ha.symm hb.symm := by
      intro x y q
      induction q with
      | nil =>
        intro a b ha hb _
        have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
        subst hab
        exact ⟨.nil, by cases ha; rfl⟩
      | @cons x y z hadj q' ih =>
        intro a c ha hc hall
        obtain ⟨b, hb⟩ := hall y (by simp)
        obtain ⟨qp', hqp'⟩ := ih b c hb hc fun w hw ↦ hall w (by simp [hw])
        have hab_p : Gp.Adj a b := by subst ha; subst hb; exact hadj
        refine ⟨Walk.cons hab_p qp', ?_⟩
        subst ha; subst hb; subst hc
        simp only [Walk.copy_rfl_rfl] at hqp' ⊢
        rw [hqp']; rfl
    obtain ⟨a₀, ha₀⟩ := hno_pad _ (Walk.start_mem_support cext)
    obtain ⟨cp, hcp_eq⟩ := hpull cext a₀ a₀ ha₀ ha₀ hno_pad
    have hcp_cyc : cp.IsCycle := by
      have h1 : (cp.map inlHom).IsCycle := by
        have := hcext_cyc
        rw [hcp_eq, Walk.isCycle_copy] at this
        exact this
      exact (Walk.isCycle_map_iff_of_injective Sum.inl_injective).mp h1
    -- Relate `c.edges` and `cp.edges`!
    have hedges_cext : cext.edges = c.edges.map (Sym2.map eqV.symm) := Walk.edges_map _ _
    have hedges_cp : cext.edges = cp.edges.map (Sym2.map Sum.inl) := by
      rw [hcp_eq, Walk.edges_copy, Walk.edges_map]; rfl
    have hedges_eq : c.edges = cp.edges.map (Sym2.map fun a : V ↦ eqV (Sum.inl a)) := by
      have h1 : c.edges.map (Sym2.map eqV.symm) = cp.edges.map (Sym2.map Sum.inl) :=
        hedges_cext.symm.trans hedges_cp
      have h2 := congrArg (List.map (Sym2.map eqV)) h1
      simp only [List.map_map] at h2
      have hid : (Sym2.map eqV) ∘ (Sym2.map eqV.symm) = id := by
        ext e; induction e using Sym2.ind with | _ x y => simp
      rw [hid, List.map_id] at h2
      rw [h2]
      refine List.map_congr_left fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    refine ⟨a₀, cp, hcp_cyc, ?_, ?_⟩
    · intro e he
      rw [hedges_eq, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      induction e' using Sym2.ind with
      | _ a b => exact ⟨a, b, rfl, he'⟩
    · unfold walkLength
      rw [hedges_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun e' _ ↦ ?_
      induction e' using Sym2.ind with
      | _ a b =>
        change W.weight s(eqV (Sum.inl a), eqV (Sum.inl b)) = wp s(a, b)
        rw [hW_weight]; rfl
  -- Hence `¬ W.graph.IsAcyclic` and `weightedGirth W ≥ g`!
  have hnot_acyc_W : ¬ W.graph.IsAcyclic := by
    intro hacyc
    obtain ⟨a_s, c_s, hc_s_cyc, _, _⟩ := hshort_avoid
    exact hacyc (c_s.map ((SimpleGraph.Iso.map eqV Gext).toHom.comp inlHom))
      ((Walk.isCycle_map_iff_of_injective (eqV.injective.comp Sum.inl_injective)).mpr hc_s_cyc)
  have hgirth_W : (g : ℝ) ≤ weightedGirth W := by
    obtain ⟨v₀, c, hsc, hlen⟩ := exists_isShortestCycle_eq_weightedGirth (W := W) hnot_acyc_W
    rw [← hlen]
    obtain ⟨a₀, cp, hcp_cyc, _, hcp_len⟩ := hcycle_in_V c hsc.1
    rw [hcp_len]
    exact hgirth_p a₀ cp hcp_cyc
  -- Step 4: Build canonical oracle `O` for `W` and run `A` on `(W, O)`.
  let O : SortedAdjOracle W :=
    buildCanonicalOracle W (fun v w ↦ W.weight s(v, w)) (fun _ _ _ _ _ h ↦ h)
  -- Suppose for contradiction that `A` makes `< c_lb * n^{1 + 1/k}` queries on `(W, O)`!
  by_contra hall_lt
  push Not at hall_lt
  have hq_W_lt : ((runSeqAlg W O A (fun _ ↦ 0)).2.2 : ℝ) <
      c_lb * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := hall_lt W O hnot_acyc_W
  -- Show `c_lb * n^{1 + 1/k} ≤ (n₀ / 4) * (m₀ / (2n₀))`!
  set q_deg : ℕ := m₀ / (2 * n₀)
  have hq_deg_ge4 : 4 ≤ q_deg := by
    have h8 : 8 * n₀ ≤ m₀ := by exact_mod_cast h8n0_le_m0
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n₀)).mpr (by omega)
  have hq_deg_lb : (c / 4) * (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (q_deg : ℝ) := by
    have hdiv : (m₀ : ℝ) / (2 * (n₀ : ℝ)) - 1 ≤ (q_deg : ℝ) := by
      have h1 : 2 * n₀ * q_deg + m₀ % (2 * n₀) = m₀ := Nat.div_add_mod m₀ (2 * n₀)
      have hmod : m₀ % (2 * n₀) < 2 * n₀ := Nat.mod_lt _ (by omega)
      have hmul_add : 2 * n₀ * (q_deg + 1) = 2 * n₀ * q_deg + 2 * n₀ := by ring
      have h2 : (m₀ : ℝ) < (2 * (n₀ : ℝ)) * ((q_deg : ℝ) + 1) := by
        have hnat : m₀ < 2 * n₀ * (q_deg + 1) := by omega
        exact_mod_cast hnat
      have hn_rpos : (0 : ℝ) < 2 * (n₀ : ℝ) := by positivity
      have h3 : (m₀ : ℝ) / (2 * (n₀ : ℝ)) < (q_deg : ℝ) + 1 :=
        (div_lt_iff₀ hn_rpos).mpr (by linarith)
      linarith
    have hhalf : (m₀ : ℝ) / (4 * (n₀ : ℝ)) ≤ (m₀ : ℝ) / (2 * (n₀ : ℝ)) - 1 := by
      have hn_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
      have h1 : (2 : ℝ) ≤ (m₀ : ℝ) / (4 * (n₀ : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n₀ : ℝ))]
        linarith
      have h2 : (m₀ : ℝ) / (2 * (n₀ : ℝ)) = 2 * ((m₀ : ℝ) / (4 * (n₀ : ℝ))) := by ring
      linarith
    have hm_div : (c / 4) * (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m₀ : ℝ) / (4 * (n₀ : ℝ)) := by
      have hn_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n₀ : ℝ))]
      have hmul : (c / 4) * (n₀ : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (4 * (n₀ : ℝ)) =
          c * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
        rw [Real.rpow_add hn_rpos, Real.rpow_one]; ring
      rw [hmul]; exact hm₀_ge
    exact (hm_div.trans hhalf).trans hdiv
  have hclb_le_thresh : c_lb * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
      ((n₀ : ℝ) / 4) * (q_deg : ℝ) := by
    have hn_le_5n0 : (n : ℝ) ≤ 5 * (n₀ : ℝ) := by
      have : n ≤ 5 * n₀ := by omega
      exact_mod_cast this
    have hn0_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
    have hrpow_le : (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
        (5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hn0_rpos.le]
      exact Real.rpow_le_rpow (by positivity) hn_le_5n0 (by positivity)
    have hstep1 : c_lb * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
        (c / 16) * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      dsimp only [c_lb]
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by positivity
      calc (c / (16 * (5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)))) * (n : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))
          ≤ (c / (16 * (5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)))) *
              ((5 : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = (c / 16) * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
            field_simp [h5pos.ne']
    have hstep2 : (c / 16) * (n₀ : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) ≤
        ((n₀ : ℝ) / 4) * (q_deg : ℝ) := by
      rw [Real.rpow_add hn0_rpos, Real.rpow_one]
      have := mul_le_mul_of_nonneg_left hq_deg_lb (by positivity : (0 : ℝ) ≤ (n₀ : ℝ) / 4)
      linarith
    exact hstep1.trans hstep2
  have hq_lt_thresh : ((runSeqAlg W O A (fun _ ↦ 0)).2.2 : ℝ) <
      ((n₀ : ℝ) / 4) * (q_deg : ℝ) := lt_of_lt_of_le hq_W_lt hclb_le_thresh
  -- Step 5: Pigeonhole on length-`g` edges (`main.tex:837`).
  set cnt : Fin n → ℕ := (runSeqAlg W O A (fun _ ↦ 0)).2.1
  let S_n : Finset (Fin n) := Sp.image fun a ↦ eqV (Sum.inl a)
  have hSn_card : n₀ ≤ S_n.card := by
    dsimp only [S_n]
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inl.inj (eqV.injective h))]
    exact hS_card
  let Sq : Finset (Fin n) := S_n.filter fun v ↦ q_deg ≤ cnt v
  have hSq_lt : 4 * Sq.card < n₀ := by
    have hsum_cnt : Sq.card * q_deg ≤ (runSeqAlg W O A (fun _ ↦ 0)).2.2 := by
      have h1 := (runSeqAlg_counters_le_queries W O A (fun _ ↦ 0)).2
      simp only [Nat.sub_zero] at h1
      calc Sq.card * q_deg = ∑ _v ∈ Sq, q_deg := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ Sq, cnt v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin n, cnt v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ (runSeqAlg W O A (fun _ ↦ 0)).2.2 := h1
    have hsum_r : (Sq.card : ℝ) * (q_deg : ℝ) < ((n₀ : ℝ) / 4) * (q_deg : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hsum_cnt) hq_lt_thresh
    have hq_rpos : (0 : ℝ) < (q_deg : ℝ) := by positivity
    have hcard_r : (Sq.card : ℝ) < (n₀ : ℝ) / 4 := lt_of_mul_lt_mul_right hsum_r hq_rpos.le
    have h4r : ((4 * Sq.card : ℕ) : ℝ) < (n₀ : ℝ) := by push_cast; linarith
    exact_mod_cast h4r
  -- Count all length-`g` undirected edges `E_g` in `W`.
  let _ := Classical.decRel W.graph.Adj
  let E_g : Finset (Sym2 (Fin n)) := W.graph.edgeFinset.filter fun e ↦ W.weight e = (g : ℝ)
  -- For every `x ∈ S_n`, `x` is incident to `1` edge of weight `ε`, `1..2` of weight `g`, and
  -- `≥ q_deg` of weight `1`!
  have hSn_degs : ∀ x ∈ S_n,
      (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = ε).card = 1 ∧
      (1 ≤ (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = (g : ℝ)).card ∧
       (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = (g : ℝ)).card ≤ 2) ∧
      q_deg ≤ (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = 1).card := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, haS, rfl⟩ := hx
    have ha_ne_hub : a ≠ hub := fun h ↦ hhub_not_S (h ▸ haS)
    have hSp_deg := hS_degs a haS
    -- Neighbors of `eqV (Sum.inl a)` in `W` are in bijection with neighbors of `a` in `Gp`!
    have hbij_val : ∀ val : ℝ,
        (W.graph.neighborFinset (eqV (Sum.inl a)) |>.filter fun y ↦
          W.weight s(eqV (Sum.inl a), y) = val).card =
        (let _ := Classical.decRel Gp.Adj
         Gp.neighborFinset a |>.filter fun b ↦ wp s(a, b) = val).card := by
      intro val
      let _ := Classical.decRel Gp.Adj
      symm
      refine Finset.card_bij
        (fun b _ ↦ eqV (Sum.inl b))
        (fun b hb ↦ by
          obtain ⟨hadj, hw⟩ := Finset.mem_filter.mp hb
          rw [mem_neighborFinset] at hadj
          refine Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((hW_adj _ _).mpr hadj), ?_⟩
          rw [hW_weight]; exact hw)
        (fun b₁ _ b₂ _ heq ↦ Sum.inl.inj (eqV.injective heq))
        (fun y hy ↦ by
          obtain ⟨hadj, hw⟩ := Finset.mem_filter.mp hy
          rw [mem_neighborFinset] at hadj
          have hadj_ext : Gext.Adj (Sum.inl a) (eqV.symm y) := by
            have := (hW_adj (Sum.inl a) (eqV.symm y)).mp (by rwa [Equiv.apply_symm_apply])
            exact this
          cases hy_eq : eqV.symm y with
          | inr j =>
            rw [hy_eq] at hadj_ext
            exact absurd hadj_ext ha_ne_hub
          | inl b =>
            rw [hy_eq] at hadj_ext
            have hy_val : eqV (Sum.inl b) = y := by rw [← hy_eq, Equiv.apply_symm_apply]
            refine ⟨b, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj_ext, ?_⟩, hy_val⟩
            rw [← hy_val, hW_weight] at hw
            exact hw)
    rw [hbij_val ε, hbij_val (g : ℝ), hbij_val 1]
    exact ⟨by convert hSp_deg.1, ⟨by convert hSp_deg.2.1.1, by convert hSp_deg.2.1.2⟩,
      by convert hSp_deg.2.2.1⟩
  -- Every edge `e ∈ E_g` has both endpoints in `S_n`.
  have hEg_endpoints : ∀ u v : Fin n, s(u, v) ∈ E_g → u ∈ S_n ∧ v ∈ S_n := by
    intro u v huv
    obtain ⟨he_mem, hwg⟩ := Finset.mem_filter.mp huv
    rw [SimpleGraph.mem_edgeFinset] at he_mem
    have hadj_ext : Gext.Adj (eqV.symm u) (eqV.symm v) :=
      (hW_adj (eqV.symm u) (eqV.symm v)).mp (by simpa using he_mem)
    cases hu : eqV.symm u with
    | inr _ =>
      have hw1 : W.weight s(u, v) = 1 := by
        change wext (Sym2.map eqV.symm s(u, v)) = 1
        simp [hu, wext]
      linarith
    | inl a =>
      cases hv : eqV.symm v with
      | inr _ =>
        have hw1 : W.weight s(u, v) = 1 := by
          change wext (Sym2.map eqV.symm s(u, v)) = 1
          simp [hv, wext]
        linarith
      | inl b =>
        rw [hu, hv] at hadj_ext
        have hwp_ab : wp s(a, b) = (g : ℝ) := by
          have hu' : eqV (Sum.inl a) = u := by rw [← hu, Equiv.apply_symm_apply]
          have hv' : eqV (Sum.inl b) = v := by rw [← hv, Equiv.apply_symm_apply]
          rw [← hu', ← hv', hW_weight] at hwg
          exact hwg
        have ⟨haS, hbS, _⟩ := hlen_g_spec a b hadj_ext hwp_ab
        exact ⟨Finset.mem_image.mpr ⟨a, haS, by rw [← hu, Equiv.apply_symm_apply]⟩,
          Finset.mem_image.mpr ⟨b, hbS, by rw [← hv, Equiv.apply_symm_apply]⟩⟩
  -- Count `2 * E_g.card ≥ S_n.card ≥ n₀`, while at most `2 * Sq.card` edges of `E_g` touch `Sq`!
  let G_g : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ W.graph.Adj u v ∧ W.weight s(u, v) = (g : ℝ)
      symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h ↦ h.1.ne rfl⟩ }
  let _ := Classical.decRel G_g.Adj
  have hEg_eq_Gg : E_g = G_g.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [E_g, G_g]
  have hGg_deg : ∀ x : Fin n,
      G_g.degree x =
        (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = (g : ℝ)).card := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    congr 1; ext y; simp [G_g]
  have hEg_lb : n₀ ≤ 2 * E_g.card := by
    rw [hEg_eq_Gg, ← G_g.sum_degrees_eq_twice_card_edges]
    calc n₀ ≤ S_n.card := hSn_card
      _ = ∑ _x ∈ S_n, 1 := by simp
      _ ≤ ∑ x ∈ S_n, G_g.degree x :=
          Finset.sum_le_sum fun x hx ↦ by rw [hGg_deg x]; exact (hSn_degs x hx).2.1.1
      _ ≤ ∑ x : Fin n, G_g.degree x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  let E_g_touched : Finset (Sym2 (Fin n)) :=
    Sq.biUnion fun x ↦ (G_g.neighborFinset x).image fun y ↦ s(x, y)
  have htouched_le : E_g_touched.card ≤ 2 * Sq.card := by
    calc E_g_touched.card
        ≤ ∑ x ∈ Sq, ((G_g.neighborFinset x).image fun y ↦ s(x, y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Sq, (G_g.neighborFinset x).card :=
          Finset.sum_le_sum fun x _ ↦ Finset.card_image_le
      _ ≤ ∑ _x ∈ Sq, 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [card_neighborFinset_eq_degree, hGg_deg x]
          exact (hSn_degs x (Finset.mem_filter.mp hx).1).2.1.2
      _ = 2 * Sq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have huntouched_ne : (E_g \ E_g_touched).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : E_g ⊆ E_g_touched := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have h1 := Finset.card_le_card hsub
    omega
  obtain ⟨eStar, heStar_sdiff⟩ := huntouched_ne
  obtain ⟨heStar_Eg, heStar_not_touched⟩ := Finset.mem_sdiff.mp heStar_sdiff
  induction eStar using Sym2.ind with
  | _ uStar vStar =>
    obtain ⟨huS, hvS⟩ := hEg_endpoints uStar vStar heStar_Eg
    obtain ⟨huv_adj_fin, huv_wg⟩ := Finset.mem_filter.mp heStar_Eg
    have huv_adj : W.graph.Adj uStar vStar := SimpleGraph.mem_edgeFinset.mp huv_adj_fin
    have hu_not_Sq : uStar ∉ Sq := by
      intro hin
      apply heStar_not_touched
      refine Finset.mem_biUnion.mpr ⟨uStar, hin, Finset.mem_image.mpr
        ⟨vStar, (mem_neighborFinset _ _ _).mpr ⟨huv_adj, huv_wg⟩, rfl⟩⟩
    have hv_not_Sq : vStar ∉ Sq := by
      intro hin
      apply heStar_not_touched
      refine Finset.mem_biUnion.mpr ⟨vStar, hin, Finset.mem_image.mpr
        ⟨uStar, (mem_neighborFinset _ _ _).mpr ⟨huv_adj.symm, by rwa [Sym2.eq_swap]⟩,
          Sym2.eq_swap⟩⟩
    have hcnt_u_lt : cnt uStar < q_deg := by
      by_contra hge
      exact hu_not_Sq (Finset.mem_filter.mpr ⟨huS, not_lt.mp hge⟩)
    have hcnt_v_lt : cnt vStar < q_deg := by
      by_contra hge
      exact hv_not_Sq (Finset.mem_filter.mpr ⟨hvS, not_lt.mp hge⟩)
    -- Key prefix observation: for any `x ∈ S_n` with `cnt x < q_deg`, every neighbor `w` at index
    -- `j < cnt x` in `O.adj x` has `W.weight s(x, w) ≤ 1` (hence `s(x, w) ≠ s(uStar, vStar)`!).
    have hprefix_le1 : ∀ x ∈ S_n, cnt x < q_deg → ∀ (j : ℕ), j < cnt x →
        ∀ w : Fin n, (O.adj x)[j]? = some w → W.weight s(x, w) ≤ 1 := by
      intro x hxS hcnt_lt j hj w hw_get
      by_contra hgt1
      have hgt1' : 1 < W.weight s(x, w) := not_le.mp hgt1
      -- Every element at index `≥ j` in `O.adj x` has weight `> 1` (by sortedness!), so EVERY
      -- neighbor of `x` with weight `≤ 1` must sit at index `< j`, giving `≤ j < q_deg` such
      -- neighbors, contradicting `1 + q_deg` neighbors of weight `∈ {ε, 1}`!
      have hj_len : j < (O.adj x).length := by
        cases hlt : (O.adj x)[j]? with
        | none => rw [hlt] at hw_get; cases hw_get
        | some _ => exact (List.getElem?_eq_some_iff.mp hlt).1
      have hw_eq : (O.adj x)[j]'hj_len = w :=
        Option.some.inj ((List.getElem?_eq_getElem hj_len).symm.trans hw_get)
      have hle1_card : 1 + q_deg ≤
          (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1).card := by
        have hdisj : Disjoint
            (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = ε)
            (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = 1) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have h1 := (Finset.mem_filter.mp hy1).2
          have h2 := (Finset.mem_filter.mp hy2).2
          linarith
        have hsub : (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = ε) ∪
            (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) = 1) ⊆
            (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1) := by
          intro y hy
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hy
          rw [Finset.mem_filter]
          rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, by linarith⟩
          · exact ⟨h1, by linarith⟩
        have hcard_u := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hcard_u
        have hd := hSn_degs x hxS
        omega
      -- Every `y` with `W.weight s(x, y) ≤ 1` lies at some index `< j` in `O.adj x`!
      have hex : ∀ y ∈ W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1,
          ∃ idx : Fin j, (O.adj x)[idx.val]? = some y := by
        intro y hy
        obtain ⟨hy_adj, hy_w⟩ := Finset.mem_filter.mp hy
        rw [mem_neighborFinset] at hy_adj
        have hy_mem : y ∈ O.adj x := (O.mem_iff x y).mpr hy_adj
        obtain ⟨idx, hidx_lt, hidx_get⟩ := List.mem_iff_getElem.mp hy_mem
        have hidx_lt_j : idx < j := by
          by_contra hge
          have hle_idx := not_lt.mp hge
          rcases lt_or_eq_of_le hle_idx with hlt_ji | rfl
          · have hpw := List.pairwise_iff_getElem.mp (O.sorted x) j idx hj_len hidx_lt hlt_ji
            rw [hw_eq, hidx_get] at hpw
            linarith
          · rw [hw_eq] at hidx_get; subst hidx_get; linarith
        exact ⟨⟨idx, hidx_lt_j⟩, by rw [List.getElem?_eq_getElem hidx_lt, hidx_get]⟩
      have hj_pos : 0 < j := by
        have hne : (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨idx, _⟩ := hex y₀ hy₀
        exact Nat.zero_lt_of_lt idx.isLt
      have hmap_lt_j :
          (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1).card ≤ j := by
        have hle_fin : (W.graph.neighborFinset x |>.filter fun y ↦ W.weight s(x, y) ≤ 1).card ≤
            (Finset.univ : Finset (Fin j)).card := by
          refine Finset.card_le_card_of_injOn
            (fun y ↦
              if h : ∃ idx : Fin j, (O.adj x)[idx.val]? = some y then Classical.choose h
              else ⟨0, hj_pos⟩)
            (fun _ _ ↦ Finset.mem_univ _) ?_
          intro y₁ hy₁ y₂ hy₂ heq
          have h1 := hex y₁ hy₁
          have h2 := hex y₂ hy₂
          simp only [h1, h2, dite_true] at heq
          have hg1 := Classical.choose_spec h1
          have hg2 := Classical.choose_spec h2
          rw [heq] at hg1
          exact Option.some.inj (hg1.symm.trans hg2)
        simpa using hle_fin
      omega
    -- Step 6: Build modified graphs `W_mod L` changing ONLY `s(uStar, vStar)`'s weight to `L > 0`,
    -- with matching sorted oracle `O_mod L` that keeps EVERY index `< 1 + q_deg` identical!
    have hmake_mod : ∀ (L : ℝ), (1 : ℝ) ≤ L →
        ∃ (W' : WeightedGraph (Fin n)) (O' : SortedAdjOracle W'),
          W'.graph = W.graph ∧
          (∀ e : Sym2 (Fin n), W'.weight e = if e = s(uStar, vStar) then L else W.weight e) ∧
          runSeqAlg W' O' A (fun _ ↦ 0) = runSeqAlg W O A (fun _ ↦ 0) := by
      intro L hL1
      let W' : WeightedGraph (Fin n) :=
        { graph := W.graph
          connected := W.connected
          weight := fun e ↦ if e = s(uStar, vStar) then L else W.weight e
          weight_pos := by
            intro a b hab
            split_ifs
            · linarith
            · exact W.weight_pos hab }
      -- Keep the exact same prefix `[0 .. cnt x - 1]` as `O` by splicing `partner` into `O.adj x`:
      -- at `x ∉ {uStar, vStar}`, `O'.adj x = O.adj x`; at `uStar` / `vStar`, remove `partner` and
      -- re-insert after `pref` (weight `≤ 1`) when `L ≤ g`, or at the end when `L > g`.
      let insertPartner (x partner : Fin n) : List (Fin n) :=
        let rest := (O.adj x).filter fun y ↦ y ≠ partner
        let pref := rest.filter fun y ↦ W.weight s(x, y) ≤ 1
        let suff := rest.filter fun y ↦ ¬ W.weight s(x, y) ≤ 1
        if L ≤ (g : ℝ) then pref ++ [partner] ++ suff else pref ++ suff ++ [partner]
      let adj' (x : Fin n) : List (Fin n) :=
        if x = uStar then insertPartner uStar vStar
        else if x = vStar then insertPartner vStar uStar
        else O.adj x
      -- Helper: for any `x` with `partner ∈ O.adj x` and `W.weight s(x, partner) = g`:
      -- (1) `insertPartner x partner` is a permutation of `O.adj x` (nodup, same mem, same len),
      -- (2) `insertPartner x partner` is sorted by `W'.weight s(x, ·)`,
      -- (3) for every `j` such that `(O.adj x)[j]` (and all `i ≤ j`) have `W.weight ≤ 1`,
      --     `(insertPartner x partner)[j]? = (O.adj x)[j]?`!
      have hins_props : ∀ (x partner : Fin n),
          s(x, partner) = s(uStar, vStar) →
          W.graph.Adj x partner →
          W.weight s(x, partner) = (g : ℝ) →
          (insertPartner x partner).Perm (O.adj x) ∧
          ((insertPartner x partner).Pairwise fun w₁ w₂ ↦
            W'.weight s(x, w₁) ≤ W'.weight s(x, w₂)) ∧
          ∀ (m : ℕ), (∀ j < m, ∀ w : Fin n, (O.adj x)[j]? = some w → W.weight s(x, w) ≤ 1) →
            ∀ j < m, (insertPartner x partner)[j]? = (O.adj x)[j]? := by
        intro x partner hpair hadj_xp hwg_xp
        have hmem_p : partner ∈ O.adj x := (O.mem_iff x partner).mpr hadj_xp
        have hnd_x : (O.adj x).Nodup := O.nodup x
        -- Split `O.adj x` into `p0 = filter (≤ 1)` and `s0 = filter (¬ ≤ 1)`.
        -- Because `O.adj x` is sorted by `W.weight s(x, ·)`, `O.adj x = p0 ++ s0`!
        have hsplit_sorted : ∀ (l : List (Fin n)),
            l.Pairwise (fun w₁ w₂ ↦ W.weight s(x, w₁) ≤ W.weight s(x, w₂)) →
            l = (l.filter fun y ↦ decide (W.weight s(x, y) ≤ 1)) ++
                (l.filter fun y ↦ decide (¬ W.weight s(x, y) ≤ 1)) := by
          intro l hpw
          induction l with
          | nil => rfl
          | cons a as ih =>
            rw [List.pairwise_cons] at hpw
            have ih' := ih hpw.2
            by_cases ha : W.weight s(x, a) ≤ 1
            · rw [List.filter_cons_of_pos (by simp [ha]),
                List.filter_cons_of_neg (by simp [ha]), List.cons_append]
              exact congrArg (a :: ·) ih'
            · have hall_gt : ∀ b ∈ as, ¬ W.weight s(x, b) ≤ 1 := fun b hb hle ↦
                ha ((hpw.1 b hb).trans hle)
              have hfilt_nil : as.filter (fun y ↦ decide (W.weight s(x, y) ≤ 1)) = [] :=
                List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hall_gt b hb]
              have hfilt_all : as.filter (fun y ↦ decide (¬ W.weight s(x, y) ≤ 1)) = as :=
                List.filter_eq_self.mpr fun b hb ↦ by simp [hall_gt b hb]
              rw [List.filter_cons_of_neg (by simp [ha]),
                List.filter_cons_of_pos (by simp [ha]), hfilt_nil, hfilt_all, List.nil_append]
        have hO_split := hsplit_sorted (O.adj x) (O.sorted x)
        set rest := (O.adj x).filter fun y ↦ y ≠ partner
        set pref := rest.filter fun y ↦ W.weight s(x, y) ≤ 1
        set suff := rest.filter fun y ↦ ¬ W.weight s(x, y) ≤ 1
        have hpref_eq : pref = (O.adj x).filter fun y ↦ decide (W.weight s(x, y) ≤ 1) := by
          dsimp only [pref, rest]
          rw [List.filter_filter]
          refine List.filter_congr fun y _ ↦ ?_
          by_cases hy : W.weight s(x, y) ≤ 1
          · have hne : y ≠ partner := fun h ↦ by subst h; linarith
            simp [hy, hne]
          · simp [hy]
        have hperm_ins : (insertPartner x partner).Perm (O.adj x) := by
          have hnd_rest : rest.Nodup := hnd_x.filter _
          have hnd_pref : pref.Nodup := hnd_rest.filter _
          have hnd_suff : suff.Nodup := hnd_rest.filter _
          have hdisj_ps : List.Disjoint pref suff := by
            intro y hy1 hy2
            have h1 := of_decide_eq_true (List.mem_filter.mp hy1).2
            have h2 := of_decide_eq_true (List.mem_filter.mp hy2).2
            exact h2 h1
          have hp_not_pref : partner ∉ pref := fun h ↦
            (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2) rfl
          have hp_not_suff : partner ∉ suff := fun h ↦
            (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2) rfl
          have hnd_ins : (insertPartner x partner).Nodup := by
            dsimp only [insertPartner]
            split_ifs
            · rw [List.nodup_append, List.nodup_append]
              refine ⟨⟨hnd_pref, List.nodup_singleton _, fun a ha b hb h ↦ by
                  simp only [List.mem_singleton] at hb; subst hb; subst h; exact hp_not_pref ha⟩,
                hnd_suff, fun a ha b hb h ↦ by
                  subst h
                  rw [List.mem_append, List.mem_singleton] at ha
                  rcases ha with ha | rfl
                  · exact hdisj_ps ha hb
                  · exact hp_not_suff hb⟩
            · rw [List.nodup_append, List.nodup_append]
              refine ⟨⟨hnd_pref, hnd_suff, fun a ha b hb h ↦ hdisj_ps ha (h ▸ hb)⟩,
                List.nodup_singleton _, fun a ha b hb h ↦ by
                  simp only [List.mem_singleton] at hb; subst hb; subst h
                  rw [List.mem_append] at ha
                  rcases ha with ha | ha
                  · exact hp_not_pref ha
                  · exact hp_not_suff ha⟩
          rw [List.perm_ext_iff_of_nodup hnd_ins hnd_x]
          intro y
          dsimp only [insertPartner]
          split_ifs <;>
          · simp only [List.mem_append, List.mem_singleton, List.mem_filter, decide_eq_true_eq]
            by_cases hyp : y = partner
            · subst hyp; simp [hmem_p]
            · by_cases hyw : W.weight s(x, y) ≤ 1 <;> simp [hyp, hyw]
        -- Sortedness of `insertPartner x partner` under `W'.weight s(x, ·)`.
        have hW'_ne : ∀ y : Fin n, y ≠ partner → W'.weight s(x, y) = W.weight s(x, y) := by
          intro y hne
          have hpair_ne : s(x, y) ≠ s(uStar, vStar) := by
            rw [← hpair, ne_eq, Sym2.eq_iff]
            rintro (⟨_, rfl⟩ | ⟨hxp, _⟩)
            · exact hne rfl
            · exact hadj_xp.ne hxp
          dsimp only [W']
          simp [hpair_ne]
        have hW'_p : W'.weight s(x, partner) = L := by
          dsimp only [W']; simp [hpair]
        have hpw_rest : rest.Pairwise fun w₁ w₂ ↦ W.weight s(x, w₁) ≤ W.weight s(x, w₂) :=
          (O.sorted x).filter _
        have hpw_pref : pref.Pairwise fun w₁ w₂ ↦ W'.weight s(x, w₁) ≤ W'.weight s(x, w₂) := by
          refine List.Pairwise.imp_of_mem (fun {a b} ha hb hle ↦ ?_) (hpw_rest.filter _)
          have ha_ne : a ≠ partner :=
            of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
          have hb_ne : b ≠ partner :=
            of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
          rw [hW'_ne a ha_ne, hW'_ne b hb_ne]
          exact hle
        have hpw_suff : suff.Pairwise fun w₁ w₂ ↦ W'.weight s(x, w₁) ≤ W'.weight s(x, w₂) := by
          refine List.Pairwise.imp_of_mem (fun {a b} ha hb hle ↦ ?_) (hpw_rest.filter _)
          have ha_ne : a ≠ partner :=
            of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
          have hb_ne : b ≠ partner :=
            of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
          rw [hW'_ne a ha_ne, hW'_ne b hb_ne]
          exact hle
        have hsuff_eq_g : ∀ y ∈ suff, W.weight s(x, y) = (g : ℝ) := by
          intro y hy
          have hgt1 : ¬ W.weight s(x, y) ≤ 1 := of_decide_eq_true (List.mem_filter.mp hy).2
          have hy_mem : y ∈ O.adj x := (List.mem_filter.mp (List.mem_filter.mp hy).1).1
          have hy_adj : W.graph.Adj x y := (O.mem_iff x y).mp hy_mem
          -- Every edge of `W` has weight in `{ε, 1, g}`!
          have hvals_W :
              W.weight s(x, y) = ε ∨ W.weight s(x, y) = 1 ∨ W.weight s(x, y) = (g : ℝ) := by
            have hadj_e := (hW_adj (eqV.symm x) (eqV.symm y)).mp (by simpa using hy_adj)
            have hw_e : W.weight s(x, y) = wext s(eqV.symm x, eqV.symm y) := by
              have := hW_weight (eqV.symm x) (eqV.symm y); simpa using this
            rw [hw_e]
            cases hx' : eqV.symm x with
            | inr _ => exact Or.inr (Or.inl (by simp [wext]))
            | inl a' =>
              cases hy' : eqV.symm y with
              | inr _ => exact Or.inr (Or.inl (by simp [wext]))
              | inl b' =>
                rw [hx', hy'] at hadj_e
                exact hwp_vals a' b' hadj_e
          rcases hvals_W with h1 | h2 | h3
          · exfalso; rw [h1] at hgt1; exact hgt1 hε_lt1.le
          · exfalso; rw [h2] at hgt1; exact hgt1 le_rfl
          · exact h3
        have hsorted_ins : (insertPartner x partner).Pairwise fun w₁ w₂ ↦
            W'.weight s(x, w₁) ≤ W'.weight s(x, w₂) := by
          dsimp only [insertPartner]
          split_ifs with hLg
          · rw [List.pairwise_append, List.pairwise_append]
            refine ⟨⟨hpw_pref, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩, hpw_suff,
              fun a ha b hb ↦ ?_⟩
            · have hb_eq : b = partner := List.mem_singleton.mp hb
              rw [hb_eq]
              have ha_ne : a ≠ partner :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
              have ha_le1 : W.weight s(x, a) ≤ 1 := of_decide_eq_true (List.mem_filter.mp ha).2
              rw [hW'_ne a ha_ne, hW'_p]; linarith
            · have hb_ne : b ≠ partner :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
              have hb_g : W.weight s(x, b) = (g : ℝ) := hsuff_eq_g b hb
              rw [hW'_ne b hb_ne, hb_g]
              rw [List.mem_append, List.mem_singleton] at ha
              rcases ha with ha | ha_eq
              · have ha_ne : a ≠ partner :=
                  of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
                have ha_le1 : W.weight s(x, a) ≤ 1 := of_decide_eq_true (List.mem_filter.mp ha).2
                rw [hW'_ne a ha_ne]; linarith
              · rw [ha_eq, hW'_p]; exact hLg
          · rw [List.pairwise_append, List.pairwise_append]
            refine ⟨⟨hpw_pref, hpw_suff, fun a ha b hb ↦ ?_⟩, List.pairwise_singleton _ _,
              fun a ha b hb ↦ ?_⟩
            · have ha_ne : a ≠ partner :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
              have hb_ne : b ≠ partner :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hb).1).2
              have ha_le1 : W.weight s(x, a) ≤ 1 := of_decide_eq_true (List.mem_filter.mp ha).2
              have hb_g : W.weight s(x, b) = (g : ℝ) := hsuff_eq_g b hb
              rw [hW'_ne a ha_ne, hW'_ne b hb_ne, hb_g]; linarith
            · have hb_eq : b = partner := List.mem_singleton.mp hb
              rw [hb_eq, hW'_p]
              rw [List.mem_append] at ha
              rcases ha with ha | ha
              · have ha_ne : a ≠ partner :=
                  of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
                have ha_le1 : W.weight s(x, a) ≤ 1 := of_decide_eq_true (List.mem_filter.mp ha).2
                rw [hW'_ne a ha_ne]; linarith
              · have ha_ne : a ≠ partner :=
                  of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
                have ha_g : W.weight s(x, a) = (g : ℝ) := hsuff_eq_g a ha
                rw [hW'_ne a ha_ne, ha_g]; linarith
        -- Prefix equality for all indices `< pref.length`!
        refine ⟨hperm_ins, hsorted_ins, fun m hm j hj ↦ ?_⟩
        by_cases hj_pref : j < pref.length
        · have hO_j : (O.adj x)[j]? = pref[j]? := by
            conv_lhs => rw [hO_split]
            rw [← hpref_eq, List.getElem?_append_left hj_pref]
          have hins_j : (insertPartner x partner)[j]? = pref[j]? := by
            dsimp only [insertPartner]
            split_ifs
            · rw [List.append_assoc, List.getElem?_append_left hj_pref]
            · rw [List.append_assoc, List.getElem?_append_left hj_pref]
          rw [hins_j, hO_j]
        · -- If `j ≥ pref.length`, `(O.adj x)[j]?` is `none` or in `suff` (weight `> 1`),
          -- contradicting `hm j hj`!
          cases hopt : (O.adj x)[j]? with
          | none =>
            have hlen_le : (O.adj x).length ≤ j := List.getElem?_eq_none_iff.mp hopt
            rw [List.getElem?_eq_none (hperm_ins.length_eq.symm ▸ hlen_le)]
          | some w =>
            exfalso
            have hw_le1 := hm j hj w hopt
            have hj_lt : j < (O.adj x).length := (List.getElem?_eq_some_iff.mp hopt).1
            have hget_eq : (O.adj x)[j]'hj_lt = w :=
              Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hopt)
            have hw_in_suff : w ∈ (O.adj x).filter fun y ↦ decide (¬ W.weight s(x, y) ≤ 1) := by
              have hge_p : pref.length ≤ j := not_lt.mp hj_pref
              have h1 : (O.adj x)[j]? =
                  ((O.adj x).filter fun y ↦ decide (¬ W.weight s(x, y) ≤ 1))[j - pref.length]? := by
                conv_lhs => rw [hO_split]
                rw [← hpref_eq, List.getElem?_append_right hge_p]
              rw [hopt] at h1
              exact List.mem_of_getElem? h1.symm
            exact (of_decide_eq_true (List.mem_filter.mp hw_in_suff).2) hw_le1
      have hu_props := hins_props uStar vStar rfl huv_adj huv_wg
      have hv_props := hins_props vStar uStar Sym2.eq_swap huv_adj.symm (by rwa [Sym2.eq_swap])
      let O' : SortedAdjOracle W' :=
        { adj := adj'
          nodup := fun x ↦ by
            dsimp only [adj']; split_ifs with h1 h2
            · subst h1; exact hu_props.1.nodup_iff.mpr (O.nodup _)
            · subst h2; exact hv_props.1.nodup_iff.mpr (O.nodup _)
            · exact O.nodup x
          mem_iff := fun x y ↦ by
            dsimp only [adj']; split_ifs with h1 h2
            · subst h1; exact hu_props.1.mem_iff.trans (O.mem_iff _ y)
            · subst h2; exact hv_props.1.mem_iff.trans (O.mem_iff _ y)
            · exact O.mem_iff x y
          sorted := fun x ↦ by
            dsimp only [adj']; split_ifs with h1 h2
            · subst h1; exact hu_props.2.1
            · subst h2; exact hv_props.2.1
            · refine List.Pairwise.imp_of_mem (fun {a b} _ _ hle ↦ ?_) (O.sorted x)
              have hne1 : s(x, a) ≠ s(uStar, vStar) := by
                rw [ne_eq, Sym2.eq_iff]
                rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> first | exact h1 rfl | exact h2 rfl
              have hne2 : s(x, b) ≠ s(uStar, vStar) := by
                rw [ne_eq, Sym2.eq_iff]
                rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> first | exact h1 rfl | exact h2 rfl
              dsimp only [W']; simp [hne1, hne2, hle] }
      have hdeg_eq : ∀ x : Fin n, (O'.adj x).length = (O.adj x).length := fun x ↦ by
        dsimp only [O', adj']; split_ifs with h1 h2
        · subst h1; exact hu_props.1.length_eq
        · subst h2; exact hv_props.1.length_eq
        · rfl
      have hrun_eq : runSeqAlg W O A (fun _ ↦ 0) = runSeqAlg W' O' A (fun _ ↦ 0) := by
        refine runSeqAlg_eq_of_prefix_agree O O' (fun x ↦ (hdeg_eq x).symm) A (fun _ ↦ 0) ?_
        intro x j _ hj_lt
        dsimp only [O', adj']
        split_ifs with h1 h2
        · subst h1
          have heq_j := (hu_props.2.2 (cnt x) (hprefix_le1 x huS hcnt_u_lt) j hj_lt).symm
          refine ⟨heq_j, fun w hw ↦ ?_⟩
          have hw_le1 := hprefix_le1 x huS hcnt_u_lt j hj_lt w hw
          have hne : s(x, w) ≠ s(x, vStar) := fun h ↦ by rw [h] at hw_le1; linarith
          dsimp only [W']; simp [hne]
        · subst h2
          have heq_j := (hv_props.2.2 (cnt x) (hprefix_le1 x hvS hcnt_v_lt) j hj_lt).symm
          refine ⟨heq_j, fun w hw ↦ ?_⟩
          have hw_le1 := hprefix_le1 x hvS hcnt_v_lt j hj_lt w hw
          have hne : s(x, w) ≠ s(uStar, x) := fun h ↦ by rw [h] at hw_le1; linarith
          dsimp only [W']; simp [hne]
        · refine ⟨rfl, fun w _ ↦ ?_⟩
          have hne : s(x, w) ≠ s(uStar, vStar) := by
            rw [ne_eq, Sym2.eq_iff]
            rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> first | exact h1 rfl | exact h2 rfl
          dsimp only [W']; simp [hne]
      exact ⟨W', O', rfl, fun _ ↦ rfl, hrun_eq.symm⟩
    -- Step 7: Inspect fixed output `cyc` of `A` on `(W, O)` and fool `A` on `W₁` or `W₂`!
    set cyc := (runSeqAlg W O A (fun _ ↦ 0)).1
    by_cases huses : s(uStar, vStar) ∈ cycleListEdges cyc
    · -- Modification 1: increase `W.weight s(uStar, vStar)` to `L₁ = (2k + 2) * g * (1 + 2ε) + 1`.
      set L₁ : ℝ := (2 * (k : ℝ) + 2) * (g : ℝ) * (1 + 2 * ε) + 1
      have hL₁_ge1 : (1 : ℝ) ≤ L₁ := by
        dsimp only [L₁]
        have : (0 : ℝ) ≤ (2 * (k : ℝ) + 2) * (g : ℝ) * (1 + 2 * ε) := by positivity
        linarith
      obtain ⟨W₁, O₁, hG₁, hw₁, hrun₁⟩ := hmake_mod L₁ hL₁_ge1
      have hnot_acyc₁ : ¬ W₁.graph.IsAcyclic := hG₁ ▸ hnot_acyc_W
      obtain ⟨hval₁, hbound₁⟩ := hA W₁ O₁ hnot_acyc₁
      have hcyc₁ : (runSeqAlg W₁ O₁ A (fun _ ↦ 0)).1 = cyc := congrArg Prod.fst hrun₁
      rw [hcyc₁] at hval₁ hbound₁
      -- Upper bound `weightedGirth W₁ ≤ g * (1 + 2ε)` using `hshort_avoid`.
      have hgirth₁_le : weightedGirth W₁ ≤ (g : ℝ) * (1 + 2 * ε) := by
        obtain ⟨a_s, c_s, hc_s_cyc, hc_s_nog, hc_s_len⟩ := hshort_avoid
        let toW₁ : Gp →g W₁.graph :=
          ⟨fun a ↦ eqV (Sum.inl a), fun hab ↦
            hG₁.symm ▸ ((hW_adj (Sum.inl _) (Sum.inl _)).mpr hab)⟩
        let c_s_W₁ : W₁.graph.Walk (eqV (Sum.inl a_s)) (eqV (Sum.inl a_s)) := c_s.map toW₁
        have hcyc_W₁ : c_s_W₁.IsCycle :=
          (Walk.isCycle_map_iff_of_injective (eqV.injective.comp Sum.inl_injective)).mpr hc_s_cyc
        have hlen_W₁ : walkLength W₁.weight c_s_W₁ = walkLength wp c_s := by
          have hedges_eq : c_s_W₁.edges = c_s.edges.map (Sym2.map fun a : V ↦ eqV (Sum.inl a)) :=
            Walk.edges_map toW₁ c_s
          unfold walkLength
          rw [hedges_eq, List.map_map]
          congr 1
          refine List.map_congr_left fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hne_g : wp s(a, b) ≠ (g : ℝ) := hc_s_nog s(a, b) he
            have hne_star : s(eqV (Sum.inl a), eqV (Sum.inl b)) ≠ s(uStar, vStar) := fun h ↦ by
              have h1 := hW_weight (Sum.inl a) (Sum.inl b)
              rw [h, huv_wg] at h1
              exact hne_g h1.symm
            change W₁.weight s(eqV (Sum.inl a), eqV (Sum.inl b)) = wp s(a, b)
            rw [hw₁, ite_eq_right_iff.mpr fun h ↦ absurd h hne_star, hW_weight]; rfl
        exact (weightedGirth_le_walkLength hcyc_W₁).trans (hlen_W₁.le.trans hc_s_len)
      -- Lower bound `cycleListWeight W₁ cyc ≥ L₁`.
      have hwt₁_ge : L₁ ≤ cycleListWeight W₁ cyc := by
        rw [cycleListWeight_eq_sum]
        have hnonneg : ∀ x ∈ (cycleListEdges cyc).map W₁.weight, 0 ≤ x := by
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          rw [hw₁]; split_ifs
          · linarith
          · have hmem_adj : ∀ e' ∈ cycleListEdges cyc, e' ∈ W.graph.edgeSet := by
              intro e' he'
              obtain ⟨idx, rfl⟩ := mem_cycleListEdges_iff.mp he'
              have h1 := hval₁.2.2 idx
              rw [hG₁] at h1
              exact h1
            induction e using Sym2.ind with
            | _ a b => exact (W.weight_pos (hmem_adj s(a, b) he)).le
        have hmem_L : L₁ ∈ (cycleListEdges cyc).map W₁.weight := by
          rw [List.mem_map]
          exact ⟨s(uStar, vStar), huses, by rw [hw₁]; simp⟩
        have hsingle : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → ∀ a ∈ l, a ≤ l.sum := by
          intro l
          induction l with
          | nil => intro _ _ h; cases h
          | cons b bs ih =>
            intro hnn a ha
            rw [List.sum_cons]
            rw [List.mem_cons] at ha
            have hsum_nn : 0 ≤ bs.sum :=
              List.sum_nonneg fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)
            rcases ha with rfl | ha'
            · linarith
            · have hb : 0 ≤ b := hnn b List.mem_cons_self
              have ih' := ih (fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)) a ha'
              linarith
        exact hsingle _ hnonneg L₁ hmem_L
      have hge_bad : (2 * (k : ℝ) + 2 - τ) * weightedGirth W₁ < L₁ := by
        have h1 : (2 * (k : ℝ) + 2 - τ) * weightedGirth W₁ ≤
            (2 * (k : ℝ) + 2 - τ) * ((g : ℝ) * (1 + 2 * ε)) :=
          mul_le_mul_of_nonneg_left hgirth₁_le hα_pos.le
        have h2 : (2 * (k : ℝ) + 2 - τ) * ((g : ℝ) * (1 + 2 * ε)) <
            (2 * (k : ℝ) + 2) * (g : ℝ) * (1 + 2 * ε) := by
          have hg12 : (0 : ℝ) < (g : ℝ) * (1 + 2 * ε) := by positivity
          nlinarith
        dsimp only [L₁]; linarith
      linarith
    · -- Modification 2: decrease `W.weight s(uStar, vStar)` to `L₂ = 1`.
      obtain ⟨W₂, O₂, hG₂, hw₂, hrun₂⟩ := hmake_mod 1 le_rfl
      have hnot_acyc₂ : ¬ W₂.graph.IsAcyclic := hG₂ ▸ hnot_acyc_W
      obtain ⟨hval₂, hbound₂⟩ := hA W₂ O₂ hnot_acyc₂
      have hcyc₂ : (runSeqAlg W₂ O₂ A (fun _ ↦ 0)).1 = cyc := congrArg Prod.fst hrun₂
      rw [hcyc₂] at hval₂ hbound₂
      -- Upper bound `weightedGirth W₂ ≤ 1 + 2ε` via the planted triangle from `hlen_g_spec`!
      have hgirth₂_le : weightedGirth W₂ ≤ 1 + 2 * ε := by
        have hadj_ext := (hW_adj (eqV.symm uStar) (eqV.symm vStar)).mp (by simpa using huv_adj)
        obtain ⟨aStar, bStar, haStar, hbStar⟩ :
            ∃ a b : V, eqV.symm uStar = Sum.inl a ∧ eqV.symm vStar = Sum.inl b := by
          rw [Finset.mem_image] at huS hvS
          obtain ⟨a, _, ha⟩ := huS; obtain ⟨b, _, hb⟩ := hvS
          exact ⟨a, b, by rw [← ha, Equiv.symm_apply_apply], by rw [← hb, Equiv.symm_apply_apply]⟩
        rw [haStar, hbStar] at hadj_ext
        have huStar_eq : uStar = eqV (Sum.inl aStar) := by
          rw [← haStar, Equiv.apply_symm_apply]
        have hvStar_eq : vStar = eqV (Sum.inl bStar) := by
          rw [← hbStar, Equiv.apply_symm_apply]
        have hwp_ab : wp s(aStar, bStar) = (g : ℝ) := by
          have := hW_weight (Sum.inl aStar) (Sum.inl bStar)
          rw [← huStar_eq, ← hvStar_eq, huv_wg] at this
          exact this.symm
        obtain ⟨_, _, a_tri, c_tri, hc_tri_cyc, hc_tri_len⟩ :=
          hlen_g_spec aStar bStar hadj_ext hwp_ab
        let toW₂ : Gp →g W₂.graph :=
          ⟨fun a ↦ eqV (Sum.inl a), fun hab ↦
            hG₂.symm ▸ ((hW_adj (Sum.inl _) (Sum.inl _)).mpr hab)⟩
        let c_tri_W₂ : W₂.graph.Walk (eqV (Sum.inl a_tri)) (eqV (Sum.inl a_tri)) := c_tri.map toW₂
        have hcyc_W₂ : c_tri_W₂.IsCycle :=
          (Walk.isCycle_map_iff_of_injective (eqV.injective.comp Sum.inl_injective)).mpr hc_tri_cyc
        have hlen_W₂ : walkLength W₂.weight c_tri_W₂ = 1 + 2 * ε := by
          rw [← hc_tri_len]
          have hedges_eq : c_tri_W₂.edges =
              c_tri.edges.map (Sym2.map fun a : V ↦ eqV (Sum.inl a)) :=
            Walk.edges_map toW₂ c_tri
          unfold walkLength
          rw [hedges_eq, List.map_map]
          congr 1
          refine List.map_congr_left fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            change W₂.weight s(eqV (Sum.inl a), eqV (Sum.inl b)) =
              (if s(a, b) = s(aStar, bStar) then 1 else wp s(a, b))
            rw [hw₂, huStar_eq, hvStar_eq]
            have hiff : s(eqV (Sum.inl a), eqV (Sum.inl b)) =
                s(eqV (Sum.inl aStar), eqV (Sum.inl bStar)) ↔ s(a, b) = s(aStar, bStar) := by
              rw [Sym2.eq_iff, Sym2.eq_iff]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact Or.inl ⟨Sum.inl.inj (eqV.injective h1), Sum.inl.inj (eqV.injective h2)⟩
                · exact Or.inr ⟨Sum.inl.inj (eqV.injective h1), Sum.inl.inj (eqV.injective h2)⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
            by_cases h2 : s(a, b) = s(aStar, bStar)
            · have h1 : s(eqV (Sum.inl a), eqV (Sum.inl b)) =
                  s(eqV (Sum.inl aStar), eqV (Sum.inl bStar)) := hiff.mpr h2
              simp [h1, h2]
            · have h1 : s(eqV (Sum.inl a), eqV (Sum.inl b)) ≠
                  s(eqV (Sum.inl aStar), eqV (Sum.inl bStar)) := fun h ↦ h2 (hiff.mp h)
              simp [h1, h2, hW_weight]; rfl
        exact (weightedGirth_le_walkLength hcyc_W₂).trans hlen_W₂.le
      -- Lower bound `cycleListWeight W₂ cyc = cycleListWeight W cyc ≥ g ≥ 2k + 2`.
      have hwt₂_eq : cycleListWeight W₂ cyc = cycleListWeight W cyc := by
        rw [cycleListWeight_eq_sum, cycleListWeight_eq_sum]
        congr 1
        refine List.map_congr_left fun e he ↦ ?_
        have hne : e ≠ s(uStar, vStar) := fun h ↦ huses (h ▸ he)
        rw [hw₂]; simp [hne]
      have hval_W : IsValidCycle W cyc := by
        refine ⟨hval₂.1, hval₂.2.1, fun idx ↦ ?_⟩
        have h1 := hval₂.2.2 idx
        rwa [hG₂] at h1
      obtain ⟨_, c_W, hc_W_cyc, hc_W_len⟩ := exists_walk_isCycle_of_isValidCycle hval_W
      have hwt_W_ge : (2 * (k : ℝ) + 2) ≤ cycleListWeight W cyc := by
        rw [← hc_W_len]
        exact hg_ge_2k2.trans (hgirth_W.trans (weightedGirth_le_walkLength hc_W_cyc))
      have hbad : (2 * (k : ℝ) + 2 - τ) * weightedGirth W₂ < 2 * (k : ℝ) + 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgirth₂_le hα_pos.le) hε_key
      exact not_lt_of_ge (hwt_W_ge.trans (hwt₂_eq.symm.trans_le hbound₂)) hbad

/-- Unconditional `k = 1` specialization of **Theorem 2 (`thm:lower_bound`)**: for every `τ > 0`,
computing a `(4 - τ)`-approximate girth cycle in the sequential sorted-adjacency edge oracle model
requires `Ω(n²)` queries on some connected `n`-vertex weighted graphs. -/
theorem query_lower_bound_one {τ : ℝ} (hτ : 0 < τ) :
    ∃ (c_lb : ℝ) (N₁ : ℕ), 0 < c_lb ∧
      ∀ (n : ℕ), N₁ ≤ n →
        ∀ (A : SeqEdgeAlg n),
          ComputesApproxGirthCycle n (4 - τ) A →
          ∃ (W : WeightedGraph (Fin n)) (O : SortedAdjOracle W),
            ¬ W.graph.IsAcyclic ∧
            c_lb * (n : ℝ) ^ (2 : ℕ) ≤ ((runSeqAlg W O A (fun _ ↦ 0)).2.2 : ℝ) := by
  obtain ⟨c_lb, N₁, hc_pos, hspec⟩ := query_lower_bound 1 le_rfl erdosGirthConjectureFor_one hτ
  refine ⟨c_lb, N₁, hc_pos, fun n hn A hA ↦ ?_⟩
  have hA' : ComputesApproxGirthCycle n (2 * ((1 : ℕ) : ℝ) + 2 - τ) A := by
    convert hA using 2; norm_num
  obtain ⟨W, O, hcyc, hq⟩ := hspec n hn A hA'
  refine ⟨W, O, hcyc, ?_⟩
  have hrpow : (n : ℝ) ^ (1 + (1 : ℝ) / ((1 : ℕ) : ℝ)) = (n : ℝ) ^ (2 : ℕ) := by
    have h2 : (1 : ℝ) + (1 : ℝ) / ((1 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
  rwa [hrpow] at hq

/-- Concrete intended-domain non-vacuity witness for **Theorem 2 (`thm:lower_bound`)** and the
sequential sorted-adjacency oracle model:
1. `ErdosGirthConjectureFor 1` holds unconditionally;
2. on `n = 4`, there is a non-uniformly weighted connected graph `W₄` (`K₄` with distinct edge
   weights), a valid `SortedAdjOracle W₄`, and a valid simple cycle `[0, 1, 2]` of weight `6`;
3. on `n = 3`, there is a concrete `SeqEdgeAlg 3` genuinely satisfying `ComputesApproxGirthCycle 3
   1 A` on every connected `3`-vertex weighted graph containing a cycle. -/
theorem query_lower_bound_nonvacuous :
    ErdosGirthConjectureFor 1 ∧
    (∃ (W₄ : WeightedGraph (Fin 4)) (_O₄ : SortedAdjOracle W₄),
      ¬ W₄.graph.IsAcyclic ∧ IsValidCycle W₄ [0, 1, 2] ∧
      cycleListWeight W₄ [0, 1, 2] = 6) ∧
    (∃ A₃ : SeqEdgeAlg 3, ComputesApproxGirthCycle 3 1 A₃) := by
  refine ⟨erdosGirthConjectureFor_one, ?_, ?_⟩
  · -- Concrete `K₄` on `Fin 4` with edge weights `s(0,1)=1, s(1,2)=2, s(0,2)=3, ...`.
    let w4 : Sym2 (Fin 4) → ℝ :=
      Sym2.lift ⟨fun a b ↦
        if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
        else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2
        else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 3
        else 4 + (a.val : ℝ) + (b.val : ℝ),
        fun a b ↦ by
          by_cases h1 : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
          · have h1' : (b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0) := by tauto
            simp [h1, h1']
          · have h1' : ¬ ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0)) := by tauto
            by_cases h2 : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
            · have h2' : (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 1) := by tauto
              simp [h1, h1', h2, h2']
            · have h2' : ¬ ((b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 1)) := by tauto
              by_cases h3 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
              · have h3' : (b = 0 ∧ a = 2) ∨ (b = 2 ∧ a = 0) := by tauto
                simp [h1, h1', h2, h2', h3, h3']
              · have h3' : ¬ ((b = 0 ∧ a = 2) ∨ (b = 2 ∧ a = 0)) := by tauto
                simp only [h1, h1', h2, h2', h3, h3', ite_false]; ring⟩
    let W₄ : WeightedGraph (Fin 4) :=
      { graph := ⊤
        connected := SimpleGraph.connected_top
        weight := w4
        weight_pos := by
          intro a b _
          dsimp only [w4]
          rw [Sym2.lift_mk]
          dsimp only
          have ha : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
          have hb : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
          split_ifs <;> linarith }
    let O₄ : SortedAdjOracle W₄ :=
      buildCanonicalOracle W₄ (fun v w ↦ W₄.weight s(v, w)) (fun _ _ _ _ _ h ↦ h)
    have hval : IsValidCycle W₄ [0, 1, 2] := by
      refine ⟨by decide, by decide, fun i ↦ ?_⟩
      change ([0, 1, 2][i.val]'i.isLt : Fin 4) ≠
        [0, 1, 2][(i.val + 1) % 3]'(Nat.mod_lt _ (by omega))
      rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | iv
      · simp
      · simp
      · simp
      · exfalso; dsimp only [List.length_cons, List.length_nil] at hiv; omega
    refine ⟨W₄, O₄, ?_, hval, ?_⟩
    · intro hacyc
      obtain ⟨_, c, hc, _⟩ := exists_walk_isCycle_of_isValidCycle hval
      exact hacyc c hc
    · rw [cycleListWeight_eq_sum, cycleListEdges_triple]
      have h01 : W₄.weight s((0 : Fin 4), 1) = 1 := by simp [W₄, w4]
      have h12 : W₄.weight s((1 : Fin 4), 2) = 2 := by simp [W₄, w4]
      have h20 : W₄.weight s((2 : Fin 4), 0) = 3 := by simp [W₄, w4]
      simp [h01, h12, h20]
      norm_num
  · -- Exact 1-approximate algorithm on `Fin 3`.
    refine ⟨.liftBind (.degree 0) (fun _ ↦ .pure [0, 1, 2]), fun W O hcyc ↦ ?_⟩
    dsimp only
    rw [runSeqAlg_degree, runSeqAlg_pure]
    dsimp only
    -- Every cycle in a 3-vertex graph traverses all 3 vertices and all 3 edges of `K₃`.
    have h3_cycle : ∀ {v₀ : Fin 3} (c : W.graph.Walk v₀ v₀), c.IsCycle →
        W.graph.Adj 0 1 ∧ W.graph.Adj 1 2 ∧ W.graph.Adj 2 0 ∧
        walkLength W.weight c =
          W.weight s((0 : Fin 3), 1) + W.weight s((1 : Fin 3), 2) +
            W.weight s((2 : Fin 3), 0) := by
      intro v₀ c hc
      have hlen_ge := hc.three_le_length
      have hlen_le : c.length ≤ 3 := by
        have hnd := hc.support_nodup
        have h1 := hnd.length_le_card
        rw [List.length_tail, Walk.length_support, Fintype.card_fin] at h1
        omega
      have hlen3 : c.length = 3 := by omega
      cases h1 : c with
      | nil => rw [h1] at hlen3; simp at hlen3
      | @cons _ b _ hab p1 =>
        cases h2 : p1 with
        | nil => rw [h1, h2] at hlen3; simp at hlen3
        | @cons _ d _ hbd p2 =>
          cases h3 : p2 with
          | nil => rw [h1, h2, h3] at hlen3; simp at hlen3
          | @cons _ e _ hde p3 =>
            cases h4 : p3 with
            | cons _ _ => rw [h1, h2, h3, h4] at hlen3; simp at hlen3
            | nil =>
              have hlen_eq :
                  walkLength W.weight (Walk.cons hab (Walk.cons hbd (Walk.cons hde .nil))) =
                  W.weight s(v₀, b) + W.weight s(b, d) + W.weight s(d, v₀) := by
                simp only [walkLength_cons, walkLength_nil, add_zero]; ring
              rw [hlen_eq]
              have hperm : ∀ (x y z : Fin 3),
                  W.graph.Adj x y → W.graph.Adj y z → W.graph.Adj z x →
                  W.graph.Adj 0 1 ∧ W.graph.Adj 1 2 ∧ W.graph.Adj 2 0 ∧
                  W.weight s(x, y) + W.weight s(y, z) + W.weight s(z, x) =
                    W.weight s((0 : Fin 3), 1) + W.weight s((1 : Fin 3), 2) +
                      W.weight s((2 : Fin 3), 0) := by
                have hfin3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by
                  rintro ⟨t, ht⟩
                  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                intro x y z hxy hyz hzx
                have h1 : x ≠ y := hxy.ne
                have h2 : y ≠ z := hyz.ne
                have h3 : z ≠ x := hzx.ne
                have h01_s : s((1 : Fin 3), 0) = s(0, 1) := Sym2.eq_swap
                have h12_s : s((2 : Fin 3), 1) = s(1, 2) := Sym2.eq_swap
                have h20_s : s((0 : Fin 3), 2) = s(2, 0) := Sym2.eq_swap
                rcases hfin3 x with rfl | rfl | rfl <;>
                  rcases hfin3 y with rfl | rfl | rfl <;>
                  rcases hfin3 z with rfl | rfl | rfl
                · exact absurd rfl h1
                · exact absurd rfl h1
                · exact absurd rfl h1
                · exact absurd rfl h3
                · exact absurd rfl h2
                · exact ⟨hxy, hyz, hzx, by ring⟩
                · exact absurd rfl h3
                · exact ⟨hzx.symm, hyz.symm, hxy.symm, by rw [h20_s, h12_s, h01_s]; ring⟩
                · exact absurd rfl h2
                · exact absurd rfl h2
                · exact absurd rfl h3
                · exact ⟨hxy.symm, hzx.symm, hyz.symm, by rw [h01_s, h20_s, h12_s]; ring⟩
                · exact absurd rfl h1
                · exact absurd rfl h1
                · exact absurd rfl h1
                · exact ⟨hzx, hxy, hyz, by ring⟩
                · exact absurd rfl h3
                · exact absurd rfl h2
                · exact absurd rfl h2
                · exact ⟨hyz, hzx, hxy, by ring⟩
                · exact absurd rfl h3
                · exact ⟨hyz.symm, hxy.symm, hzx.symm, by rw [h12_s, h01_s, h20_s]; ring⟩
                · exact absurd rfl h2
                · exact absurd rfl h3
                · exact absurd rfl h1
                · exact absurd rfl h1
                · exact absurd rfl h1
              exact hperm v₀ b d hab hbd hde
    obtain ⟨v₀, c₀, hsc₀, hlen₀⟩ := exists_isShortestCycle_eq_weightedGirth (W := W) hcyc
    obtain ⟨h01, h12, h20, hc₀_wt⟩ := h3_cycle c₀ hsc₀.1
    have hval : IsValidCycle W [0, 1, 2] := by
      refine ⟨by decide, by decide, fun i ↦ ?_⟩
      rcases i with ⟨iv, hiv⟩
      rcases iv with _ | _ | _ | iv
      · simpa using h01
      · simpa using h12
      · simpa using h20
      · exfalso; dsimp only [List.length_cons, List.length_nil] at hiv; omega
    have hwt : cycleListWeight W [0, 1, 2] =
        W.weight s((0 : Fin 3), 1) + W.weight s((1 : Fin 3), 2) +
          W.weight s((2 : Fin 3), 0) := by
      rw [cycleListWeight_eq_sum, cycleListEdges_triple]
      simp
      ring
    refine ⟨hval, ?_⟩
    rw [one_mul, ← hlen₀, hc₀_wt, hwt]

end QueryLowerBoundProof

end Papers.arxiv_2507_13869
