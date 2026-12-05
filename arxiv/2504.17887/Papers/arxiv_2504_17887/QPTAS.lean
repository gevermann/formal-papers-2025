module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASComplete
public import Papers.arxiv_2504_17887.VertexRanking

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QPTAS for the Tree Search Problem (`Theorem QPTAS`)

Implements **`qptasDT`** in `TimeM ℕ` by discretizing vertex costs and running the bottom-up
cluster-decomposition dynamic program `dpRootM` over geometrically increasing budget guesses
`B_j = (1 + ε/4)^j · max_{v ∈ S} c(v)`.

Proves **`qptasDT_spec`** and **`qptas`** (**Theorem `QPTAS`**, `main.tex:300-302`): for any
fixed `0 < ε ≤ 1`, there exists a `(1 + ε)`-approximation algorithm for the Tree Search Problem
running in `n^{O(\log n / \epsilon^2)}` time.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section DiscretizationHelpers

universe u

variable {V : Type u}

/-- Depth of a nodup `SearchTree` is at most its number of vertices. -/
theorem SearchTree.depth_le_card [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts) :
    D.depth ≤ D.verts.card := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    rw [SearchTree.depth_node, SearchTree.verts_node]
    obtain ⟨hqnot, hcs_nd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    rw [Finset.card_insert_of_notMem hqnot]
    have hlist : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
        SearchTree.depthList l ≤ (SearchTree.vertsList l).card := by
      intro l hl
      induction l with
      | nil => simp [SearchTree.depthList_nil, SearchTree.vertsList_nil]
      | cons a rest ihL =>
        have ha := hl a List.mem_cons_self
        rw [SearchTree.depthList_cons, SearchTree.vertsList_cons]
        have h1 : a.depth ≤ (a.verts ∪ SearchTree.vertsList rest).card :=
          le_trans (ih a ha (hcs_nd a ha)) (Finset.card_le_card Finset.subset_union_left)
        have h2 : SearchTree.depthList rest ≤ (a.verts ∪ SearchTree.vertsList rest).card :=
          le_trans (ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)))
            (Finset.card_le_card Finset.subset_union_right)
        exact max_le h1 h2
    have hcs_le := hlist cs (fun _ h ↦ h)
    omega

/-- For nonnegative costs `c` on `S`, every vertex `v ∈ S` has `c v ≤ optCost T S c`. -/
theorem le_optCost_of_mem [DecidableEq V] {T : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    {c : V → ℝ} (hc_nonneg : ∀ v ∈ S, 0 ≤ c v) {v : V} (hv : v ∈ S) :
    c v ≤ optCost T S c := by
  obtain ⟨D, hD, hDEq⟩ := exists_optimal_decisionTree T S hS c
  rw [← hDEq]
  have hvD : v ∈ D.verts := hD.verts_eq ▸ hv
  refine le_trans ?_ (D.pathCost_le_cost hvD)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((D.queryPath_isSome_iff v).mpr hvD)
  obtain ⟨hsub, hnd, hvp, _⟩ := D.queryPath_mem_verts_and_nodup hD.nodupVerts hp
  rw [SearchTree.pathCost_of_queryPath hp, SearchTree.foldr_add_eq_finset_sum c hnd]
  exact Finset.single_le_sum (fun x hx ↦ hc_nonneg x (hD.verts_eq ▸ hsub x
    (List.mem_toFinset.mp hx))) (List.mem_toFinset.mpr hvp)

/-- If `c v ≤ w v * u₀` on `D.verts` (`0 ≤ u₀`), then `D.cost c ≤ D.natCost w * u₀`. -/
theorem SearchTree.cost_le_natCost_mul [DecidableEq V] {c : V → ℝ} {w : V → ℕ} {u₀ : ℝ}
    (hu₀ : 0 ≤ u₀) {D : SearchTree V} (hnd : D.NodupVerts)
    (hle : ∀ v ∈ D.verts, c v ≤ (w v : ℝ) * u₀) :
    D.cost c ≤ (D.natCost w : ℝ) * u₀ := by
  rw [← SearchTree.cost_nat_eq_natCost w hnd, mul_comm, ← SearchTree.cost_scale u₀ hu₀]
  exact SearchTree.cost_mono hnd (fun v hv ↦ by simpa [mul_comm] using hle v hv)

/-- If `w v * u₀ ≤ c v + 2 * u₀` on `D.verts` (`0 ≤ u₀`), then
`(D.natCost w : ℝ) * u₀ ≤ D.cost c + 2 * D.depth * u₀`. -/
theorem SearchTree.natCost_mul_le_cost_add [DecidableEq V] {c : V → ℝ} {w : V → ℕ} {u₀ : ℝ}
    (hu₀ : 0 ≤ u₀) {D : SearchTree V} (hnd : D.NodupVerts)
    (hle : ∀ v ∈ D.verts, (w v : ℝ) * u₀ ≤ c v + 2 * u₀) :
    (D.natCost w : ℝ) * u₀ ≤ D.cost c + 2 * (D.depth : ℝ) * u₀ := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    obtain ⟨_, hcs_nd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    rw [SearchTree.natCost_node, SearchTree.cost_node hnd, SearchTree.depth_node]
    have hq : (w q : ℝ) * u₀ ≤ c q + 2 * u₀ :=
      hle q (SearchTree.mem_verts_node_iff.mpr (Or.inl rfl))
    have hlist : ∀ l : List (SearchTree V), (∀ t ∈ l, t ∈ cs) →
        (listNatCost w l : ℝ) * u₀ ≤
          l.foldr (fun t acc ↦ max (t.cost c) acc) 0 + 2 * (SearchTree.depthList l : ℝ) * u₀ := by
      intro l hl
      induction l with
      | nil =>
        simp [listNatCost_nil, SearchTree.depthList_nil]
      | cons a rest ihL =>
        have ha := hl a List.mem_cons_self
        have hrest_sub : ∀ t ∈ rest, t ∈ cs := fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
        have h1 : (a.natCost w : ℝ) * u₀ ≤ a.cost c + 2 * (a.depth : ℝ) * u₀ :=
          ih a ha (hcs_nd a ha) (fun v hv ↦
            hle v (SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨a, ha, hv⟩)))
        have h2 := ihL hrest_sub
        rw [listNatCost_cons, List.foldr_cons, SearchTree.depthList_cons]
        push_cast
        rw [max_mul_of_nonneg _ _ hu₀]
        refine max_le ?_ ?_
        · have hca : a.cost c ≤ max (a.cost c) (rest.foldr (fun t acc ↦ max (t.cost c) acc) 0) :=
            le_max_left _ _
          have hda : (a.depth : ℝ) ≤ max (a.depth : ℝ) (SearchTree.depthList rest : ℝ) :=
            le_max_left _ _
          have hmul : 2 * (a.depth : ℝ) * u₀ ≤
              2 * max (a.depth : ℝ) (SearchTree.depthList rest : ℝ) * u₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hda (by norm_num)) hu₀
          linarith
        · have hcr : rest.foldr (fun t acc ↦ max (t.cost c) acc) 0 ≤
              max (a.cost c) (rest.foldr (fun t acc ↦ max (t.cost c) acc) 0) :=
            le_max_right _ _
          have hdr : (SearchTree.depthList rest : ℝ) ≤
              max (a.depth : ℝ) (SearchTree.depthList rest : ℝ) :=
            le_max_right _ _
          have hmul : 2 * (SearchTree.depthList rest : ℝ) * u₀ ≤
              2 * max (a.depth : ℝ) (SearchTree.depthList rest : ℝ) * u₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdr (by norm_num)) hu₀
          linarith
    have hcs_le := hlist cs (fun _ h ↦ h)
    rw [listNatCost_eq_foldr] at hcs_le
    push_cast
    linarith

/-- Elementary real bound: for `1 ≤ x`, `x ≤ (2 : ℝ) ^ (2 * x)`. -/
private theorem le_two_rpow_two_mul {x : ℝ} (hx : 1 ≤ x) : x ≤ (2 : ℝ) ^ (2 * x) := by
  let m : ℕ := Nat.ceil x
  have h1 : x ≤ (m : ℝ) := Nat.le_ceil x
  have h2 : (m : ℝ) ≤ (2 ^ m : ℕ) := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := m))
  have h3 : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have h4 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (2 * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- Elementary real log bound: for `2 ≤ m`, `Real.logb 2 m ≤ m`. -/
private theorem logb_two_le_self {m : ℝ} (hm : 2 ≤ m) : Real.logb 2 m ≤ m := by
  have hpos : (0 : ℝ) < m := by linarith
  have h1 : Real.logb 2 m = Real.log m / Real.log 2 := rfl
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos hpos
  have hdiv : Real.log m / Real.log 2 ≤ (m - 1) / (1 / 2) := by
    have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    exact div_le_div₀ (by linarith) hlogm (by norm_num) hlog2
  have hstep : (m - 1) / (1 / 2 : ℝ) = 2 * m - 2 := by ring
  -- Actually `log₂ m ≤ m` directly from `m ≤ 2^m`:
  have hpow : m ≤ (2 : ℝ) ^ m := by
    let k : ℕ := Nat.ceil m
    have hk1 : m ≤ (k : ℝ) := Nat.le_ceil m
    have hk2 : (k : ℝ) < m + 1 := Nat.ceil_lt_add_one (by linarith)
    -- Use `m ≤ 2^m` via `2^m = exp(m * log 2) ≥ 1 + m * log 2`? Even simpler:
    -- `log m / log 2 ≤ m` iff `log m ≤ m * log 2`!
    -- For `m ≥ 2`, `log m = log(m/2) + log 2 ≤ (m/2 - 1) + log 2 ≤ m/2 ≤ m * log 2`!
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf : Real.log (m / 2) ≤ m / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hsplit : Real.log m = Real.log (m / 2) + Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]; ring
    have hlog_le : Real.log m ≤ m * Real.log 2 := by
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      nlinarith
    have hle := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hpos] at hle
    rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos]
  exact hpow

end DiscretizationHelpers

section QPTASAlgorithm

universe u

variable {V : Type u}

/-- Geometric budget-search loop in `TimeM ℕ`: tries budgets `B_j = (1 + ε') ^ j * cMax` for
`j ∈ js`, returning the first decision tree found by `dpRootM`. -/
noncomputable def qptasLoopM [DecidableEq V] (S : Finset V) (c : V → ℝ)
    (cMax ε' den : ℝ) (K W Δ : ℕ) (hΔ : 1 ≤ Δ) (CT : RootCluster V)
    (fallback : SearchTree V) : List ℕ → TimeM ℕ (SearchTree V)
  | [] => do
    TimeM.tick 1
    pure fallback
  | j :: js =>
    let B := (1 + ε') ^ j * cMax
    let u₀ := ε' * B / den
    let w : V → ℕ := fun v ↦ if v ∈ S then Nat.ceil (c v / u₀) + 1 else 1
    (dpRootM w K W Δ hΔ CT) >>= fun res ↦
      match res with
      | some D => TimeM.pure D
      | none => qptasLoopM S c cMax ε' den K W Δ hΔ CT fallback js

/-- Time bound for `qptasLoopM`: at most `js.length` calls to `dpRootM` plus `1`. -/
private theorem qptasLoopM_time_le [DecidableEq V] (S : Finset V) (c : V → ℝ)
    (cMax ε' den : ℝ) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (CT : RootCluster V)
    (fallback : SearchTree V) (js : List ℕ) :
    let N₁ := Fintype.card (Profile1 K W Δ)
    let N₂ := Fintype.card (Profile2 K W Δ)
    let perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
    (qptasLoopM S c cMax ε' den K W Δ hΔ CT fallback js).time ≤
      js.length * (CT.nodeCount * perNode) + 1 := by
  set N₁ := Fintype.card (Profile1 K W Δ)
  set N₂ := Fintype.card (Profile2 K W Δ)
  set perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
  induction js with
  | nil => simp [qptasLoopM]
  | cons j rest ih =>
    unfold qptasLoopM
    rw [TimeM.time_bind]
    set B := (1 + ε') ^ j * cMax
    set u₀ := ε' * B / den
    set w : V → ℕ := fun v ↦ if v ∈ S then Nat.ceil (c v / u₀) + 1 else 1
    have hdp : (dpRootM w K W Δ hΔ CT).time ≤ CT.nodeCount * perNode :=
      dpRootM_time_le hK hΔ CT
    cases hret : (dpRootM w K W Δ hΔ CT).ret with
    | some D =>
      dsimp only at ih ⊢
      have hpure : (TimeM.pure D : TimeM ℕ (SearchTree V)).time = 0 := rfl
      simp only [List.length_cons, hpure]
      have : (rest.length + 1) * (CT.nodeCount * perNode) =
          rest.length * (CT.nodeCount * perNode) + CT.nodeCount * perNode := by ring
      dsimp only [perNode] at hdp this ⊢
      omega
    | none =>
      dsimp only at ih ⊢
      simp only [List.length_cons]
      have : (rest.length + 1) * (CT.nodeCount * perNode) =
          rest.length * (CT.nodeCount * perNode) + CT.nodeCount * perNode := by ring
      dsimp only [perNode] at hdp this ⊢
      omega

/-- Specification of `qptasLoopM` on `List.range' s m`: if some `j ∈ [s, s + m)` succeeds, the
loop returns the decision tree from the *smallest* succeeding `j`. -/
private theorem qptasLoopM_range'_spec [DecidableEq V] (S : Finset V) (c : V → ℝ)
    (cMax ε' den : ℝ) {K W Δ : ℕ} (hΔ : 1 ≤ Δ) (CT : RootCluster V)
    (fallback : SearchTree V) (s m : ℕ)
    (hex : ∃ j, s ≤ j ∧ j < s + m ∧
      (dpRootM (fun v ↦ if v ∈ S then Nat.ceil (c v / (ε' * ((1 + ε') ^ j * cMax) / den)) + 1
        else 1) K W Δ hΔ CT).ret.isSome) :
    ∃ j, s ≤ j ∧ j < s + m ∧
      (dpRootM (fun v ↦ if v ∈ S then Nat.ceil (c v / (ε' * ((1 + ε') ^ j * cMax) / den)) + 1
        else 1) K W Δ hΔ CT).ret =
          some (qptasLoopM S c cMax ε' den K W Δ hΔ CT fallback (List.range' s m)).ret ∧
      ∀ j', s ≤ j' → j' < j →
        (dpRootM (fun v ↦ if v ∈ S then Nat.ceil (c v / (ε' * ((1 + ε') ^ j' * cMax) / den)) + 1
          else 1) K W Δ hΔ CT).ret = none := by
  induction m generalizing s with
  | zero =>
    obtain ⟨j, h1, h2, _⟩ := hex; omega
  | succ m ih =>
    rw [List.range'_succ]
    unfold qptasLoopM
    rw [TimeM.ret_bind]
    set ws : V → ℕ := fun v ↦
      if v ∈ S then Nat.ceil (c v / (ε' * ((1 + ε') ^ s * cMax) / den)) + 1 else 1
    cases hret : (dpRootM ws K W Δ hΔ CT).ret with
    | some D =>
      exact ⟨s, le_rfl, by omega, hret, fun j' h1 h2 ↦ by omega⟩
    | none =>
      have hex' : ∃ j, s + 1 ≤ j ∧ j < s + 1 + m ∧
          (dpRootM (fun v ↦ if v ∈ S then Nat.ceil (c v / (ε' * ((1 + ε') ^ j * cMax) / den)) + 1
            else 1) K W Δ hΔ CT).ret.isSome := by
        obtain ⟨j, h1, h2, h3⟩ := hex
        by_cases hjs : j = s
        · subst hjs; rw [hret] at h3; simp at h3
        · exact ⟨j, by omega, by omega, h3⟩
      obtain ⟨j, hj1, hj2, hretj, hprev⟩ := ih (s + 1) hex'
      refine ⟨j, by omega, by omega, hretj, fun j' h1 h2 ↦ ?_⟩
      by_cases hj's : j' = s
      · subst hj's; exact hret
      · exact hprev j' (by omega) h2

/-- **QPTAS algorithm (`qptasDT`)** for the Tree Search Problem in `TimeM ℕ`:
for `S.card ≤ 1` or `max c ≤ 0`, delegates directly to `rankingBasedDT`; otherwise discretizes
vertex costs on a balanced cluster tree `CT` and searches geometrically over budgets
`B_j = (1 + ε/4)^j · max c`. -/
noncomputable def qptasDT [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (hS : IsSubtreeSet T S) (c : V → ℝ) (ε : ℝ) :
    TimeM ℕ (SearchTree V) :=
  let cMax := S.sup' hS.nonempty c
  if S.card ≤ 1 ∨ cMax ≤ 0 ∨ ε ≤ 0 then
    rankingBasedDT T hT S hS
  else
    let ε' := ε / 4
    let CT := (exists_balanced_rootCluster hT hS).choose
    let H := CT.height
    let n := S.card
    let K := Nat.ceil (8 * (4 * (H : ℝ) + 3) / ε') + 2
    let den := 4 * ((n : ℝ) + 4 * (H : ℝ) + 3)
    let W := Nat.ceil ((1 + ε' / 2) * den / ε')
    let Δ := W / (K - 1) + 1
    let J := Nat.ceil (Real.logb (1 + ε') ((Nat.log 2 n + 1 : ℕ) : ℝ))
    let fallback := (rankingBasedDT T hT S hS).ret
    qptasLoopM S c cMax ε' den K W Δ (Nat.succ_pos _) CT fallback (List.range' 0 (J + 1))

/-- Pure arithmetic time-bound helper for `qptasDT_spec`, isolated from graph/DP hypotheses for
fast elaboration. -/
private theorem qptas_time_algebra {n H K W Δ J nodes time : ℕ} {ε : ℝ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hH_le : H ≤ 8 * Nat.log 2 n + 9) (hnodes_le : nodes ≤ 3 * n)
    (hK_def : K = Nat.ceil (8 * (4 * (H : ℝ) + 3) / (ε / 4)) + 2)
    (hW_def : W = Nat.ceil ((1 + (ε / 4) / 2) * (4 * ((n : ℝ) + 4 * (H : ℝ) + 3)) / (ε / 4)))
    (hΔ_def : Δ = W / (K - 1) + 1)
    (hJ_def : J = Nat.ceil (Real.logb (1 + ε / 4) ((Nat.log 2 n + 1 : ℕ) : ℝ)))
    (htime_nat :
      let N₁ := Fintype.card (Profile1 K W Δ)
      let N₂ := Fintype.card (Profile2 K W Δ)
      let perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
      time ≤ (J + 1) * (nodes * perNode) + 1) :
    let m : ℝ := max (n : ℝ) 2
    (time : ℝ) ≤ m ^ ((300000 : ℝ) * (Real.logb 2 m + 1) / ε ^ 2) := by
  set m : ℝ := max (n : ℝ) 2
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_eq : m = (n : ℝ) := max_eq_left hn2R
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_pos : 0 < m := by linarith
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 m := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hm2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  set L : ℝ := Real.logb 2 m + 1
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp [L]; linarith
  set ε' : ℝ := ε / 4
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 4 := by dsimp [ε']; linarith
  have h1pε'_gt1 : (1 : ℝ) < 1 + ε' := by linarith
  have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hinv_ge1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hK2 : 2 ≤ K := by rw [hK_def]; omega
  set den : ℝ := 4 * ((n : ℝ) + 4 * (H : ℝ) + 3)
  have hden_pos : 0 < den := by dsimp [den]; positivity
  set N₁ := Fintype.card (Profile1 K W Δ)
  set N₂ := Fintype.card (Profile2 K W Δ)
  set perNode := 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1)
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 m := by
    rw [hm_eq]
    have h1 : (Nat.log 2 n : ℤ) = ⌊Real.logb 2 (n : ℝ)⌋ :=
      (floor_logb_two_eq_nat_log (by omega)).symm
    have h2 : (Nat.log 2 n : ℝ) = (⌊Real.logb 2 (n : ℝ)⌋ : ℝ) := by exact_mod_cast h1
    rw [h2]; exact Int.floor_le _
  have hH_leR : (H : ℝ) ≤ 9 * L := by
    have h1 : (H : ℝ) ≤ 8 * (Nat.log 2 n : ℝ) + 9 := by exact_mod_cast hH_le
    dsimp [L]; linarith
  have h4H3 : 4 * (H : ℝ) + 3 ≤ 38 * L := by linarith
  have hL_le_2n : L ≤ 2 * (n : ℝ) := by
    have h1 : Real.logb 2 m ≤ m := logb_two_le_self hm2
    dsimp [L]; rw [hm_eq] at h1 ⊢; linarith
  have hK_leR : (K : ℝ) ≤ 1220 * L / ε := by
    have h1 : (K : ℝ) < 8 * (4 * (H : ℝ) + 3) / ε' + 3 := by
      rw [hK_def]; push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * (4 * (H : ℝ) + 3) / ε')]
    have h2 : 8 * (4 * (H : ℝ) + 3) / ε' = 32 * (4 * (H : ℝ) + 3) / ε := by dsimp [ε']; ring
    have h3 : 32 * (4 * (H : ℝ) + 3) / ε ≤ 32 * (38 * L) / ε :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
    have h4 : (3 : ℝ) ≤ 4 * L / ε := by rw [le_div_iff₀ hε0]; linarith
    have h5 : 32 * (38 * L) / ε + 4 * L / ε = 1220 * L / ε := by ring
    linarith
  have hden_le : den ≤ 308 * (n : ℝ) := by dsimp [den]; linarith
  have hW_leR : (W : ℝ) ≤ 2465 * (n : ℝ) / ε := by
    have h1 : (W : ℝ) < (1 + ε' / 2) * den / ε' + 1 := by
      rw [hW_def]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 + ε' / 2) * den / ε' ≤ 2 * den / ε' :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hden_pos)) (le_of_lt hε'0)
    have h3 : 2 * den / ε' = 8 * den / ε := by dsimp [ε']; ring
    have h4 : 8 * den / ε ≤ 8 * (308 * (n : ℝ)) / ε :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
    have h5 : (1 : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have h6 : 8 * (308 * (n : ℝ)) / ε + (n : ℝ) / ε = 2465 * (n : ℝ) / ε := by ring
    linarith
  have hW_ge : 4 * (n : ℝ) / ε ≤ (W : ℝ) := by
    have h1 : (1 + ε' / 2) * den / ε' ≤ (W : ℝ) := by rw [hW_def]; exact Nat.le_ceil _
    have h2 : 4 * (n : ℝ) ≤ den := by dsimp [den]; linarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
    have h3 : 4 * (n : ℝ) / ε ≤ (1 + ε' / 2) * den / ε' := by
      have : (1 + ε' / 2) * den / ε' = 4 * (1 + ε' / 2) * den / ε := by dsimp [ε']; ring
      rw [this]
      have h4 : den ≤ (1 + ε' / 2) * den := le_mul_of_one_le_left (le_of_lt hden_pos) (by linarith)
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
    linarith
  have hJ_leR : (J : ℝ) + 1 ≤ 10 * (n : ℝ) / ε := by
    have hlog1p : ε' / 2 ≤ Real.log (1 + ε') := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + ε')
      have h2 : ε' / 2 ≤ 1 - (1 + ε')⁻¹ := by
        have hne : (1 + ε') ≠ 0 := by linarith
        have h1 : 1 - (1 + ε')⁻¹ = ε' / (1 + ε') := by field_simp; ring
        rw [h1]
        exact div_le_div_of_nonneg_left (le_of_lt hε'0) (by linarith) (by linarith)
      linarith
    have hlog_num : Real.log ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ))
      have h2 : (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.log_le_self 2 n
      have h3 : ((Nat.log 2 n + 1 : ℕ) : ℝ) - 1 = (Nat.log 2 n : ℝ) := by push_cast; ring
      linarith
    have hlogb_le : Real.logb (1 + ε') ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 8 * (n : ℝ) / ε := by
      rw [Real.logb]
      have h1 : Real.log ((Nat.log 2 n + 1 : ℕ) : ℝ) / Real.log (1 + ε') ≤ (n : ℝ) / (ε' / 2) :=
        div_le_div₀ (by positivity) hlog_num (by positivity) hlog1p
      have h2 : (n : ℝ) / (ε' / 2) = 8 * (n : ℝ) / ε := by dsimp [ε']; ring
      linarith
    have hJ_lt : (J : ℝ) < 8 * (n : ℝ) / ε + 1 := by
      rw [hJ_def]
      have hnonneg : 0 ≤ Real.logb (1 + ε') ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
        Real.logb_nonneg h1pε'_gt1 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      exact lt_of_lt_of_le (Nat.ceil_lt_add_one hnonneg) (by linarith)
    have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hsum : 8 * (n : ℝ) / ε + 2 * (n : ℝ) / ε = 10 * (n : ℝ) / ε := by ring
    linarith
  set M : ℕ := max (2 * (W + 1)) (3 * K)
  have hM6 : 6 ≤ M := le_trans (by omega : 6 ≤ 3 * K) (le_max_right _ _)
  have hK_le_M : K ≤ M := le_trans (by omega : K ≤ 3 * K) (le_max_right _ _)
  have hW1_le_M : W + 1 ≤ M := le_trans (by omega : W + 1 ≤ 2 * (W + 1)) (le_max_left _ _)
  have h2Δ_le_M : 2 * Δ ≤ M := by
    have hdiv : W / (K - 1) ≤ W := Nat.div_le_self W (K - 1)
    exact le_trans (by rw [hΔ_def]; omega : 2 * Δ ≤ 2 * (W + 1)) (le_max_left _ _)
  have hN1_le : N₁ ≤ M ^ (2 * K + 1) := by
    rw [show N₁ = Fintype.card (Profile1 K W Δ) from rfl, card_profile1]
    calc K * (2 * Δ) ^ K * (W + 1) ^ K
        ≤ M * M ^ K * M ^ K := Nat.mul_le_mul
          (Nat.mul_le_mul hK_le_M (Nat.pow_le_pow_left h2Δ_le_M K))
          (Nat.pow_le_pow_left hW1_le_M K)
      _ = M ^ (2 * K + 1) := by ring
  have hN2_le : N₂ ≤ M ^ (6 * K + 5) := by
    rw [show N₂ = Fintype.card (Profile2 K W Δ) from rfl, card_profile2]
    have h3_le : 3 ≤ M := by omega
    calc 3 * K ^ 3 * (W + 1) * (2 * Δ) ^ (3 * K) * (W + 1) ^ (3 * K)
        ≤ M * M ^ 3 * M * M ^ (3 * K) * M ^ (3 * K) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul
                (Nat.mul_le_mul h3_le (Nat.pow_le_pow_left hK_le_M 3))
                hW1_le_M)
              (Nat.pow_le_pow_left h2Δ_le_M (3 * K)))
            (Nat.pow_le_pow_left hW1_le_M (3 * K))
      _ = M ^ (6 * K + 5) := by ring
  have hperNode_le : perNode ≤ M ^ (14 * K + 17) := by
    have hK2p1 : K * K + 1 ≤ M ^ 3 := by
      have h1 : K * K ≤ M * M := Nat.mul_le_mul hK_le_M hK_le_M
      have h2 : M * M + 1 ≤ M * M * M := by nlinarith only [hM6]
      have h3 : M * M * M = M ^ 3 := by ring
      omega
    have h8K2 : 8 * (K * K + 1) ≤ M ^ 5 := by
      have h8 : 8 ≤ M ^ 2 := by nlinarith only [hM6]
      calc 8 * (K * K + 1) ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul h8 hK2p1
        _ = M ^ 5 := by ring
    have hprodN : N₂ * N₂ * N₁ ≤ M ^ (14 * K + 11) := by
      calc N₂ * N₂ * N₁ ≤ M ^ (6 * K + 5) * M ^ (6 * K + 5) * M ^ (2 * K + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hN2_le hN2_le) hN1_le
        _ = M ^ (14 * K + 11) := by ring
    have hsumN : N₂ * N₂ * N₁ + K * K + 1 ≤ M ^ (14 * K + 12) := by
      have hK3 : K * K + 1 ≤ M ^ (14 * K + 11) :=
        le_trans hK2p1 (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : M ^ (14 * K + 11) + M ^ (14 * K + 11) ≤ M ^ (14 * K + 12) := by
        have hpow : M ^ (14 * K + 12) = M * M ^ (14 * K + 11) := by
          have : 14 * K + 12 = (14 * K + 11) + 1 := by omega
          rw [this, Nat.pow_succ']
        have h2M : 2 * M ^ (14 * K + 11) ≤ M * M ^ (14 * K + 11) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    calc perNode = 8 * (K * K + 1) * (N₂ * N₂ * N₁ + K * K + 1) := rfl
      _ ≤ M ^ 5 * M ^ (14 * K + 12) := Nat.mul_le_mul h8K2 hsumN
      _ = M ^ (14 * K + 17) := by ring
  have hnodes_le_M : nodes ≤ M := by
    have h1 : (3 * n : ℝ) ≤ (W : ℝ) := by
      have : 3 * (n : ℝ) ≤ 4 * (n : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have : 3 * (n : ℝ) * ε ≤ 3 * (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
        linarith
      linarith
    have h2 : 3 * n ≤ W := by exact_mod_cast h1
    exact le_trans hnodes_le (le_trans (by omega : 3 * n ≤ W + 1) hW1_le_M)
  have hJ1_le_M : J + 1 ≤ 2 * M := by
    have h1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      have hM_ge : 2 * ((W : ℝ) + 1) ≤ (M : ℝ) := by
        exact_mod_cast le_max_left (2 * (W + 1)) (3 * K)
      have h10_16 : 10 * (n : ℝ) / ε ≤ 16 * (n : ℝ) / ε :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
      have h16_eq : 16 * (n : ℝ) / ε = 4 * (4 * (n : ℝ) / ε) := by ring
      push_cast; linarith
    exact_mod_cast h1
  have htot_nat : time ≤ M ^ (14 * K + 21) := by
    calc time ≤ (J + 1) * (nodes * perNode) + 1 := htime_nat
      _ ≤ (2 * M) * (M * M ^ (14 * K + 17)) + 1 := by
          have h1 := Nat.mul_le_mul hJ1_le_M (Nat.mul_le_mul hnodes_le_M hperNode_le)
          omega
      _ ≤ M ^ (14 * K + 21) := by
          have heq1 : 2 * M * (M * M ^ (14 * K + 17)) = 2 * M ^ (14 * K + 19) := by ring
          have hge1 : 1 ≤ M ^ (14 * K + 19) := Nat.one_le_pow _ _ (by omega)
          have heq2 : M ^ (14 * K + 21) = M * M * M ^ (14 * K + 19) := by ring
          rw [heq1, heq2]
          have h3 : 3 ≤ M * M := by nlinarith only [hM6]
          have h4 : 3 * M ^ (14 * K + 19) ≤ M * M * M ^ (14 * K + 19) :=
            Nat.mul_le_mul_right _ h3
          omega
  have hM_leR : (M : ℝ) ≤ m ^ (16 / ε) := by
    have h1 : (2 * ((W : ℝ) + 1)) ≤ 7320 * (n : ℝ) / ε := by
      have h1ε : (1 : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
      have hsum : 2 * (2465 * (n : ℝ) / ε + (n : ℝ) / ε) = 4932 * (n : ℝ) / ε := by ring
      have hstep : 4932 * (n : ℝ) / ε ≤ 7320 * (n : ℝ) / ε :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
      linarith
    have h2 : (3 * (K : ℝ)) ≤ 7320 * (n : ℝ) / ε := by
      have hL' : 3 * (1220 * L / ε) ≤ 7320 * (n : ℝ) / ε := by
        have heq : 3 * (1220 * L / ε) = 3 * (1220 * L) / ε := by ring
        rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
      linarith
    have hM_le_7320 : (M : ℝ) ≤ 7320 * (n : ℝ) / ε := by
      dsimp [M]; push_cast
      exact max_le (by linarith) (by linarith)
    have h7320 : (7320 : ℝ) * (n : ℝ) ≤ m ^ (14 : ℝ) := by
      rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hm_eq]
      have h13 : (7320 : ℝ) ≤ (n : ℝ) ^ 13 := by
        have : (2 : ℝ) ^ 13 ≤ (n : ℝ) ^ 13 := by gcongr
        linarith [show (2 : ℝ) ^ 13 = 8192 by norm_num]
      have heq : (n : ℝ) ^ 14 = (n : ℝ) ^ 13 * (n : ℝ) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h13 (le_of_lt hn_posR)
    have hinv_pow : 1 / ε ≤ m ^ (2 / ε) := by
      have h1 := le_two_rpow_two_mul hinv_ge1
      have h2 : (2 : ℝ) ^ (2 * (1 / ε)) ≤ m ^ (2 * (1 / ε)) :=
        Real.rpow_le_rpow (by norm_num) hm2 (by positivity)
      have h3 : 2 * (1 / ε) = 2 / ε := by ring
      rw [h3] at h1 h2; linarith
    calc (M : ℝ) ≤ (7320 * (n : ℝ)) * (1 / ε) := by rw [mul_one_div]; exact hM_le_7320
      _ ≤ m ^ (14 : ℝ) * m ^ (2 / ε) := mul_le_mul h7320 hinv_pow (by positivity) (by positivity)
      _ = m ^ ((14 : ℝ) + 2 / ε) := (Real.rpow_add hm_pos _ _).symm
      _ ≤ m ^ (16 / ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (14 : ℝ) ≤ 14 / ε := by rw [le_div_iff₀ hε0]; linarith
          linarith [show (14 : ℝ) / ε + 2 / ε = 16 / ε by ring])
  have hexp_le : ((14 * K + 21 : ℕ) : ℝ) ≤ 17100 * L / ε := by
    push_cast
    have h21 : (21 : ℝ) ≤ 20 * L / ε := by rw [le_div_iff₀ hε0]; linarith
    have h14 : 14 * (K : ℝ) ≤ 14 * (1220 * L / ε) := by linarith
    linarith [show 14 * (1220 * L / ε) + 20 * L / ε = 17100 * L / ε by ring]
  have htotR : (time : ℝ) ≤ (M : ℝ) ^ ((14 * K + 21 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast htot_nat
  calc (time : ℝ)
      ≤ (M : ℝ) ^ ((14 * K + 21 : ℕ) : ℝ) := htotR
    _ ≤ (m ^ (16 / ε)) ^ ((14 * K + 21 : ℕ) : ℝ) :=
        Real.rpow_le_rpow (by positivity) hM_leR (by positivity)
    _ = m ^ ((16 / ε) * ((14 * K + 21 : ℕ) : ℝ)) := (Real.rpow_mul (le_of_lt hm_pos) _ _).symm
    _ ≤ m ^ ((16 / ε) * (17100 * L / ε)) := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ ≤ m ^ ((300000 : ℝ) * L / ε ^ 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have heq : (16 / ε) * (17100 * L / ε) = 273600 * L / ε ^ 2 := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ L by positivity])
          (le_of_lt hεsq_pos))

/-- **Explicit QPTAS specification (`qptasDT_spec`)**:
for any tree `T[S]` with nonnegative costs `c` and `0 < ε ≤ 1`, `res := qptasDT T hT S hS c ε`
returns a valid decision tree `res.ret` with cost `≤ (1 + ε) * optCost T S c` in time at most
`(max n 2) ^ (300000 * (log₂ (max n 2) + 1) / ε ^ 2)`. -/
theorem qptasDT_spec [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} (hc_nonneg : ∀ v ∈ S, 0 ≤ c v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let res := qptasDT T hT S hS c ε
    let m : ℝ := max (S.card : ℝ) 2
    IsDecisionTree T S res.ret ∧
    res.ret.cost c ≤ (1 + ε) * optCost T S c ∧
    (res.time : ℝ) ≤ m ^ ((300000 : ℝ) * (Real.logb 2 m + 1) / ε ^ 2) := by
  set cMax := S.sup' hS.nonempty c
  set m : ℝ := max (S.card : ℝ) 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_pos : 0 < m := by linarith
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 m := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hm2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hL_ge2 : (2 : ℝ) ≤ Real.logb 2 m + 1 := by linarith
  have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hεsq_le1 : ε ^ 2 ≤ 1 := by nlinarith
  have hinv_ge1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hinv_sq_ge1 : 1 ≤ 1 / ε ^ 2 := (one_le_div hεsq_pos).mpr hεsq_le1
  have hopt_nonneg : 0 ≤ optCost T S c := by
    obtain ⟨v₀, hv₀⟩ := hS.nonempty
    exact le_trans (hc_nonneg v₀ hv₀) (le_optCost_of_mem hS.nonempty hc_nonneg hv₀)
  unfold qptasDT
  dsimp only
  split_ifs with hbase
  · obtain ⟨hD_dt, hD_opt, _, hD_time⟩ := rankingBasedDT_spec hT hS (le_refl 0)
    refine ⟨hD_dt, ?_, ?_⟩
    · rcases hbase with hcard1 | hmax0 | hεle
      · have hcard_eq : S.card = 1 := by have := hS.nonempty.card_pos; omega
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard_eq
        have hD_cost : (rankingBasedDT T hT {u} hS).ret.cost c = c u := by
          have h1 := (rankingBasedDT T hT {u} hS).ret.cost_le_depth_mul_max (c := c) (M := c u)
            hD_dt.nodupVerts
            (fun v hv ↦ by
              rw [hD_dt.verts_eq, Finset.mem_singleton] at hv; exact le_of_eq (congrArg c hv))
            (hc_nonneg u (Finset.mem_singleton_self u))
          have hdep1 : (rankingBasedDT T hT {u} hS).ret.depth ≤ 1 := by
            have := SearchTree.depth_le_card hD_dt.nodupVerts
            rw [hD_dt.verts_eq, Finset.card_singleton] at this; exact this
          have hdep_eq : (rankingBasedDT T hT {u} hS).ret.depth = 1 := by
            have := (rankingBasedDT T hT {u} hS).ret.one_le_depth; omega
          have hup : (rankingBasedDT T hT {u} hS).ret.cost c ≤ c u := by
            rw [hdep_eq] at h1; simpa using h1
          have hlo : c u ≤ (rankingBasedDT T hT {u} hS).ret.cost c := by
            have hmem : u ∈ (rankingBasedDT T hT {u} hS).ret.verts := by
              rw [hD_dt.verts_eq]; exact Finset.mem_singleton_self u
            refine le_trans ?_ ((rankingBasedDT T hT {u} hS).ret.pathCost_le_cost hmem)
            obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
              (((rankingBasedDT T hT {u} hS).ret.queryPath_isSome_iff u).mpr hmem)
            obtain ⟨hsub, hnd, hup', _⟩ :=
              (rankingBasedDT T hT {u} hS).ret.queryPath_mem_verts_and_nodup hD_dt.nodupVerts hp
            rw [SearchTree.pathCost_of_queryPath hp, SearchTree.foldr_add_eq_finset_sum c hnd]
            exact Finset.single_le_sum (fun x hx ↦ hc_nonneg x (hD_dt.verts_eq ▸ hsub x
              (List.mem_toFinset.mp hx))) (List.mem_toFinset.mpr hup')
          linarith
        have hopt_ge : c u ≤ optCost T {u} c :=
          le_optCost_of_mem hS.nonempty hc_nonneg (Finset.mem_singleton_self u)
        nlinarith
      · have hczero : ∀ v ∈ S, c v = 0 := fun v hv ↦
          le_antisymm (le_trans (Finset.le_sup' c hv) hmax0) (hc_nonneg v hv)
        have hcost0 : (rankingBasedDT T hT S hS).ret.cost c = 0 := by
          have hup := (rankingBasedDT T hT S hS).ret.cost_le_depth_mul_max hD_dt.nodupVerts
            (fun v hv ↦ le_of_eq (hczero v (hD_dt.verts_eq ▸ hv))) (le_refl 0)
          have hlo : 0 ≤ (rankingBasedDT T hT S hS).ret.cost c :=
            le_trans hopt_nonneg (optCost_le_cost hD_dt)
          linarith
        nlinarith
      · linarith
    · -- Time: `30 * S.card ≤ 30 * m ≤ m ^ 6 ≤ m ^ (300000 * (log₂ m + 1) / ε^2)`.
      have ht1 : ((rankingBasedDT T hT S hS).time : ℝ) ≤ 30 * (S.card : ℝ) := by
        exact_mod_cast hD_time
      have hcard_le : (S.card : ℝ) ≤ m := le_max_left _ _
      have h6 : 30 * m ≤ m ^ (6 : ℝ) := by
        have hpow : m ^ (6 : ℝ) = m ^ (6 : ℕ) := Real.rpow_natCast m 6
        rw [hpow]
        have h5 : (30 : ℝ) ≤ m ^ 5 := by
          have : (2 : ℝ) ^ 5 ≤ m ^ 5 := by gcongr
          linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
        have : m ^ 6 = m ^ 5 * m := by ring
        nlinarith
      have hexp : (6 : ℝ) ≤ 300000 * (Real.logb 2 m + 1) / ε ^ 2 := by
        have : 6 * ε ^ 2 ≤ 300000 * (Real.logb 2 m + 1) := by nlinarith
        exact (le_div_iff₀ hεsq_pos).mpr this
      exact le_trans ht1 (le_trans (by linarith)
        (le_trans h6 (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)))
  · -- General case: `2 ≤ S.card`, `0 < cMax`, `0 < ε ≤ 1`.
    push Not at hbase
    obtain ⟨hn2, hcMax_pos, _⟩ := hbase
    have hm_eq : m = (S.card : ℝ) := max_eq_left (by exact_mod_cast hn2)
    set ε' : ℝ := ε / 4
    have hε'0 : 0 < ε' := by positivity
    have hε'1 : ε' ≤ 1 / 4 := by dsimp [ε']; linarith
    set CT := (exists_balanced_rootCluster hT hS).choose
    obtain ⟨hCT_valid, hH_le, hnodes_le⟩ := (exists_balanced_rootCluster hT hS).choose_spec
    set H := CT.height
    set n := S.card
    set K := Nat.ceil (8 * (4 * (H : ℝ) + 3) / ε') + 2
    set den : ℝ := 4 * ((n : ℝ) + 4 * (H : ℝ) + 3)
    set W := Nat.ceil ((1 + ε' / 2) * den / ε')
    set Δ := W / (K - 1) + 1
    set J := Nat.ceil (Real.logb (1 + ε') ((Nat.log 2 n + 1 : ℕ) : ℝ))
    set fallback := (rankingBasedDT T hT S hS).ret
    have hK2 : 2 ≤ K := by dsimp [K]; omega
    have hK1 : 1 ≤ K := by omega
    have hKm1_pos : 0 < K - 1 := by omega
    have hΔ1 : 1 ≤ Δ := Nat.succ_pos _
    have hW_lt : W < K * Δ := by
      have h1 : W < (K - 1) * (W / (K - 1) + 1) := Nat.lt_mul_div_succ W hKm1_pos
      have h2 : (K - 1) * Δ ≤ K * Δ := Nat.mul_le_mul_right Δ (by omega)
      exact lt_of_lt_of_le h1 h2
    have hden_pos : 0 < den := by dsimp [den]; positivity
    have h1pε'_gt1 : (1 : ℝ) < 1 + ε' := by linarith
    -- Helper: `cMax ≤ optCost T S c ≤ (Nat.log 2 n + 1) * cMax`.
    have hcMax_le_opt : cMax ≤ optCost T S c := by
      obtain ⟨vMax, hvMaxS, hvMaxEq⟩ := Finset.exists_mem_eq_sup' hS.nonempty c
      rw [show cMax = c vMax from hvMaxEq]
      exact le_optCost_of_mem hS.nonempty hc_nonneg hvMaxS
    have hopt_le_log : optCost T S c ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * cMax := by
      obtain ⟨hR_dt, _, hR_dep, _⟩ := rankingBasedDT_spec hT hS (le_refl 0)
      have hcost := (rankingBasedDT T hT S hS).ret.cost_le_depth_mul_max hR_dt.nodupVerts
        (fun v hv ↦ Finset.le_sup' c (hR_dt.verts_eq ▸ hv)) (le_of_lt hcMax_pos)
      have hdepR : ((rankingBasedDT T hT S hS).ret.depth : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hR_dep
      exact le_trans (optCost_le_cost hR_dt)
        (le_trans hcost (mul_le_mul_of_nonneg_right hdepR (le_of_lt hcMax_pos)))
    -- Discretization completeness: if `optCost T S c ≤ B`, `dpRootM` succeeds at budget `B`!
    have hdp_complete : ∀ j : ℕ, optCost T S c ≤ (1 + ε') ^ j * cMax →
        (dpRootM (fun v ↦ if v ∈ S then
            Nat.ceil (c v / (ε' * ((1 + ε') ^ j * cMax) / den)) + 1 else 1)
          K W Δ hΔ1 CT).ret.isSome := by
      intro j hoptB
      set B := (1 + ε') ^ j * cMax
      set u₀ := ε' * B / den
      set w : V → ℕ := fun v ↦ if v ∈ S then Nat.ceil (c v / u₀) + 1 else 1
      have hB_pos : 0 < B := mul_pos (pow_pos (by linarith) j) hcMax_pos
      have hu₀_pos : 0 < u₀ := div_pos (mul_pos hε'0 hB_pos) hden_pos
      have hw1 : ∀ v, 1 ≤ w v := fun v ↦ by dsimp [w]; split_ifs <;> omega
      obtain ⟨Dopt, hDopt, hDopt_eq⟩ := exists_optimal_decisionTree T S hS.nonempty c
      have hcost_le_W : Dopt.natCost w ≤ W := by
        have hpoint : ∀ v ∈ Dopt.verts, (w v : ℝ) * u₀ ≤ c v + 2 * u₀ := by
          intro v hv
          have hvS : v ∈ S := hDopt.verts_eq ▸ hv
          have hcv0 : 0 ≤ c v := hc_nonneg v hvS
          have hwv : (w v : ℝ) = (Nat.ceil (c v / u₀) : ℝ) + 1 := by
            simp [w, hvS]
          have hceil : (Nat.ceil (c v / u₀) : ℝ) < c v / u₀ + 1 :=
            Nat.ceil_lt_add_one (div_nonneg hcv0 (le_of_lt hu₀_pos))
          have h1 : (w v : ℝ) * u₀ ≤ (c v / u₀ + 2) * u₀ := by
            rw [hwv]
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu₀_pos)
          have h2 : (c v / u₀ + 2) * u₀ = c v + 2 * u₀ := by
            rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hu₀_pos)]
          linarith
        have hnat := SearchTree.natCost_mul_le_cost_add (le_of_lt hu₀_pos) hDopt.nodupVerts hpoint
        have hdep_le_n : (Dopt.depth : ℝ) ≤ (n : ℝ) := by
          have := SearchTree.depth_le_card hDopt.nodupVerts
          rw [hDopt.verts_eq] at this; exact_mod_cast this
        have h2n_le : 2 * (Dopt.depth : ℝ) * u₀ ≤ (ε' / 2) * B := by
          have h2nd : 2 * (Dopt.depth : ℝ) ≤ den / 2 := by
            dsimp [den]; linarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
          have hmul : 2 * (Dopt.depth : ℝ) * u₀ ≤ (den / 2) * u₀ :=
            mul_le_mul_of_nonneg_right h2nd (le_of_lt hu₀_pos)
          have heq : (den / 2) * u₀ = (ε' / 2) * B := by
            dsimp [u₀]
            have hne : den ≠ 0 := ne_of_gt hden_pos
            field_simp
          linarith
        have htot : (Dopt.natCost w : ℝ) * u₀ ≤ (1 + ε' / 2) * B := by
          rw [hDopt_eq] at hnat; linarith
        have hdiv : (Dopt.natCost w : ℝ) ≤ (1 + ε' / 2) * den / ε' := by
          have hle : (Dopt.natCost w : ℝ) ≤ (1 + ε' / 2) * B / u₀ :=
            (le_div_iff₀ hu₀_pos).mpr htot
          have heq : (1 + ε' / 2) * B / u₀ = (1 + ε' / 2) * den / ε' := by
            dsimp [u₀]
            have hneB : B ≠ 0 := ne_of_gt hB_pos
            have hneε : ε' ≠ 0 := ne_of_gt hε'0
            have hneD : den ≠ 0 := ne_of_gt hden_pos
            field_simp
          rwa [heq] at hle
        exact_mod_cast le_trans hdiv (Nat.le_ceil _)
      exact dpRootM_complete hT hS hw1 hK1 hΔ1 hW_lt hCT_valid hDopt hcost_le_W
    -- At `j = J`, `optCost T S c ≤ (1 + ε') ^ J * cMax`, so `dpRootM` succeeds!
    have hex_J : ∃ j, 0 ≤ j ∧ j < 0 + (J + 1) ∧
        (dpRootM (fun v ↦ if v ∈ S then
            Nat.ceil (c v / (ε' * ((1 + ε') ^ j * cMax) / den)) + 1 else 1)
          K W Δ hΔ1 CT).ret.isSome := by
      refine ⟨J, Nat.zero_le _, by omega, hdp_complete J ?_⟩
      have hpow : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 + ε') ^ J := by
        rw [← Real.rpow_natCast]
        have hpos : (0 : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.logb_le_iff_le_rpow h1pε'_gt1 hpos]
        exact Nat.le_ceil _
      exact le_trans hopt_le_log (mul_le_mul_of_nonneg_right hpow (le_of_lt hcMax_pos))
    obtain ⟨jStar, _, hjStar_lt, hret_jStar, hprev_none⟩ :=
      qptasLoopM_range'_spec S c cMax ε' den hΔ1 CT fallback 0 (J + 1) hex_J
    set BStar := (1 + ε') ^ jStar * cMax
    set uStar := ε' * BStar / den
    set wStar : V → ℕ := fun v ↦ if v ∈ S then Nat.ceil (c v / uStar) + 1 else 1
    have hBStar_pos : 0 < BStar := mul_pos (pow_pos (by linarith) jStar) hcMax_pos
    have huStar_pos : 0 < uStar := div_pos (mul_pos hε'0 hBStar_pos) hden_pos
    have hwStar1 : ∀ v, 1 ≤ wStar v := fun v ↦ by dsimp [wStar]; split_ifs <;> omega
    obtain ⟨hD_dt, hD_natCost⟩ := dpRootM_sound hT hS hwStar1 hΔ1 hCT_valid hret_jStar
    refine ⟨hD_dt, ?_, ?_⟩
    · -- Approximation ratio: `D.cost c ≤ (1 + 5/4 * ε') * BStar ≤ (1 + ε) * optCost T S c`!
      have hpoint_up : ∀ v ∈ (qptasLoopM S c cMax ε' den K W Δ hΔ1 CT fallback
          (List.range' 0 (J + 1))).ret.verts, c v ≤ (wStar v : ℝ) * uStar := by
        intro v hv
        have hvS : v ∈ S := hD_dt.verts_eq ▸ hv
        have hwv : (wStar v : ℝ) = (Nat.ceil (c v / uStar) : ℝ) + 1 := by simp [wStar, hvS]
        have h1 : c v / uStar ≤ (wStar v : ℝ) := by
          rw [hwv]; linarith [Nat.le_ceil (c v / uStar)]
        exact (div_le_iff₀ huStar_pos).mp h1
      have hcost_le_nat := SearchTree.cost_le_natCost_mul (le_of_lt huStar_pos)
        hD_dt.nodupVerts hpoint_up
      have hnatR : ((qptasLoopM S c cMax ε' den K W Δ hΔ1 CT fallback
          (List.range' 0 (J + 1))).ret.natCost wStar : ℝ) ≤
          (W : ℝ) + (4 * (H : ℝ) + 3) * (Δ : ℝ) := by
        exact_mod_cast hD_natCost
      have huStar_le : uStar ≤ (ε' / 4) * BStar := by
        have hden_ge4 : 4 ≤ den := by dsimp [den]; linarith [show (0 : ℝ) ≤ (H : ℝ) by positivity]
        have : uStar = (ε' * BStar) / den := rfl
        rw [this]
        have h1 : ε' * BStar / den ≤ ε' * BStar / 4 :=
          div_le_div_of_nonneg_left (le_of_lt (mul_pos hε'0 hBStar_pos)) (by norm_num) hden_ge4
        linarith
      have hH_uStar : (4 * (H : ℝ) + 3) * uStar ≤ (ε' / 4) * BStar := by
        have hH_le_den : 4 * (H : ℝ) + 3 ≤ den / 4 := by
          dsimp [den]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
        have h1 : (4 * (H : ℝ) + 3) * uStar ≤ (den / 4) * uStar :=
          mul_le_mul_of_nonneg_right hH_le_den (le_of_lt huStar_pos)
        have heq : (den / 4) * uStar = (ε' / 4) * BStar := by
          dsimp [uStar]; have hne : den ≠ 0 := ne_of_gt hden_pos; field_simp
        linarith
      have hW_uStar : (W : ℝ) * uStar ≤ (1 + 3 * ε' / 4) * BStar := by
        have hW_lt' : (W : ℝ) < (1 + ε' / 2) * den / ε' + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1 : (W : ℝ) * uStar ≤ ((1 + ε' / 2) * den / ε' + 1) * uStar :=
          mul_le_mul_of_nonneg_right (le_of_lt hW_lt') (le_of_lt huStar_pos)
        have h2 : ((1 + ε' / 2) * den / ε') * uStar = (1 + ε' / 2) * BStar := by
          dsimp [uStar]
          have hneε : ε' ≠ 0 := ne_of_gt hε'0
          have hneD : den ≠ 0 := ne_of_gt hden_pos
          field_simp
        linarith [h1, h2, huStar_le]
      have hK_bound : 8 * (4 * (H : ℝ) + 3) / ε' ≤ ((K - 1 : ℕ) : ℝ) := by
        have h1 : (K - 1 : ℕ) = Nat.ceil (8 * (4 * (H : ℝ) + 3) / ε') + 1 := rfl
        rw [h1]; push_cast; linarith [Nat.le_ceil (8 * (4 * (H : ℝ) + 3) / ε')]
      have hKm1_posR : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hKm1_pos
      have hdiv_le : ((W / (K - 1) : ℕ) : ℝ) ≤ (W : ℝ) / ((K - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hKm1_posR]
        exact_mod_cast Nat.div_mul_le_self W (K - 1)
      have hH_div : (4 * (H : ℝ) + 3) / ((K - 1 : ℕ) : ℝ) ≤ ε' / 8 := by
        rw [div_le_iff₀ hKm1_posR]
        have hmul : 8 * (4 * (H : ℝ) + 3) ≤ ((K - 1 : ℕ) : ℝ) * ε' :=
          (div_le_iff₀ hε'0).mp hK_bound
        linarith
      have hΔ_term : (4 * (H : ℝ) + 3) * (Δ : ℝ) * uStar ≤ (ε' / 2) * BStar := by
        have hΔ_eq : (Δ : ℝ) = ((W / (K - 1) : ℕ) : ℝ) + 1 := by dsimp [Δ]; push_cast; rfl
        have h1 : (4 * (H : ℝ) + 3) * ((W / (K - 1) : ℕ) : ℝ) * uStar ≤
            (4 * (H : ℝ) + 3) / ((K - 1 : ℕ) : ℝ) * ((W : ℝ) * uStar) := by
          have hle := mul_le_mul_of_nonneg_left hdiv_le (by positivity : (0 : ℝ) ≤ 4 * (H : ℝ) + 3)
          have hle2 := mul_le_mul_of_nonneg_right hle (le_of_lt huStar_pos)
          calc (4 * (H : ℝ) + 3) * ((W / (K - 1) : ℕ) : ℝ) * uStar
              ≤ (4 * (H : ℝ) + 3) * ((W : ℝ) / ((K - 1 : ℕ) : ℝ)) * uStar := hle2
            _ = (4 * (H : ℝ) + 3) / ((K - 1 : ℕ) : ℝ) * ((W : ℝ) * uStar) := by ring
        have h2 : (4 * (H : ℝ) + 3) / ((K - 1 : ℕ) : ℝ) * ((W : ℝ) * uStar) ≤
            (ε' / 8) * ((1 + 3 * ε' / 4) * BStar) :=
          mul_le_mul hH_div hW_uStar (by positivity) (by positivity)
        have h3 : (ε' / 8) * ((1 + 3 * ε' / 4) * BStar) ≤ (ε' / 4) * BStar := by
          have h4 : 1 + 3 * ε' / 4 ≤ 2 := by linarith
          have h5 : (1 + 3 * ε' / 4) * BStar ≤ 2 * BStar :=
            mul_le_mul_of_nonneg_right h4 (le_of_lt hBStar_pos)
          have h6 : (ε' / 8) * ((1 + 3 * ε' / 4) * BStar) ≤ (ε' / 8) * (2 * BStar) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
          linarith
        have hsplit : (4 * (H : ℝ) + 3) * (Δ : ℝ) * uStar =
            (4 * (H : ℝ) + 3) * ((W / (K - 1) : ℕ) : ℝ) * uStar + (4 * (H : ℝ) + 3) * uStar := by
          rw [hΔ_eq]; ring
        linarith
      have hcost_B : (qptasLoopM S c cMax ε' den K W Δ hΔ1 CT fallback
          (List.range' 0 (J + 1))).ret.cost c ≤ (1 + 5 * ε' / 4) * BStar := by
        have hmul := mul_le_mul_of_nonneg_right hnatR (le_of_lt huStar_pos)
        linarith
      have hB_opt : BStar ≤ (1 + ε') * optCost T S c := by
        cases jStar with
        | zero =>
          have hB0 : BStar = cMax := by simp [BStar]
          rw [hB0]
          have : 0 ≤ ε' * optCost T S c := mul_nonneg (le_of_lt hε'0) hopt_nonneg
          linarith
        | succ j0 =>
          have hprev := hprev_none j0 (Nat.zero_le _) (Nat.lt_succ_self j0)
          have hlt : (1 + ε') ^ j0 * cMax < optCost T S c := by
            by_contra hle; push Not at hle
            have hsome := hdp_complete j0 hle
            rw [hprev] at hsome; simp at hsome
          have hBs : BStar = (1 + ε') * ((1 + ε') ^ j0 * cMax) := by
            dsimp [BStar]; rw [pow_succ']; ring
          rw [hBs]
          exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
      have hprod : (1 + 5 * ε' / 4) * (1 + ε') ≤ 1 + ε := by
        have : ε = 4 * ε' := by dsimp [ε']; ring
        have hsq : ε' * ε' ≤ (1 / 4) * ε' := mul_le_mul_of_nonneg_right hε'1 (le_of_lt hε'0)
        linarith
      calc (qptasLoopM S c cMax ε' den K W Δ hΔ1 CT fallback (List.range' 0 (J + 1))).ret.cost c
          ≤ (1 + 5 * ε' / 4) * BStar := hcost_B
        _ ≤ (1 + 5 * ε' / 4) * ((1 + ε') * optCost T S c) :=
            mul_le_mul_of_nonneg_left hB_opt (by positivity)
        _ = ((1 + 5 * ε' / 4) * (1 + ε')) * optCost T S c := by ring
        _ ≤ (1 + ε) * optCost T S c := mul_le_mul_of_nonneg_right hprod hopt_nonneg
    · -- Time bound: `≤ n ^ (300000 * (log₂ n + 1) / ε ^ 2)`.
      have htime_nat := qptasLoopM_time_le (W := W) S c cMax ε' den hK1 hΔ1 CT fallback
        (List.range' 0 (J + 1))
      rw [List.length_range'] at htime_nat
      exact qptas_time_algebra hn2 hε0 hε1 hH_le hnodes_le rfl rfl rfl rfl htime_nat

/-- **Theorem `QPTAS` (`main.tex:300-302`)**:
For any fixed `0 < ε ≤ 1`, there exists a `(1 + ε)`-approximation algorithm for the Tree Search
Problem (`qptasDT`) running in `n^{O(\log n / \epsilon^2)}` time. -/
theorem qptas :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
        (S : Finset V) (hS : IsSubtreeSet T S) (c : V → ℝ),
        (∀ v ∈ S, 0 ≤ c v) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          let res := qptasDT T hT S hS c ε
          let m : ℝ := max (S.card : ℝ) 2
          IsDecisionTree T S res.ret ∧
          res.ret.cost c ≤ (1 + ε) * optCost T S c ∧
          (res.time : ℝ) ≤ m ^ (C * (Real.logb 2 m + 1) / ε ^ 2) :=
  ⟨300000, by norm_num, fun _ _ _ hT _ hS _ hc _ hε0 hε1 ↦ qptasDT_spec hT hS hc hε0 hε1⟩

end QPTASAlgorithm

end Papers.arxiv_2504_17887
