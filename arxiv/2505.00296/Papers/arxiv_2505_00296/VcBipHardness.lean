module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ChainSwap
public import CslibFrontier.Computability.Complexity.Problems.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of OHAAN on Complete Bipartite Graphs with Small Part (`thm:vc-bip`)

This module formalizes **Theorem 8 (`thm:vc-bip`, `vc.tex:95`)**:
For any constant `ε ∈ (0, 1)`, **OHAAN** is `NP`-hard even when the agent graph `G_A` is a
complete bipartite graph with one part of size at most `n ^ ε` and every house is preferred by
at most four agents.

It also exports reusable helper lemmas shared with Theorem 9 (`thm:vc-split`):
- `nat_le_rpow_of_pow_le`: translates `a ^ ⌈1 / ε⌉₊ ≤ b` into `(a : ℝ) ≤ (b : ℝ) ^ ε`.
- `computableInPolyTime_unary_pow_const`: polynomial-time unary constant power `n ↦ n ^ c`.
- `exists_clique_of_edges_incident_le`: if at least `k.choose 2` edges (`k ≥ 2`) touch at most `k`
  vertices, those vertices form a `k`-clique.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM Cslib.Complexity

/-! ## Shared Helpers for Theorems 8 and 9 -/

/-- If `ε > 0` and `a ^ ⌈1 / ε⌉₊ ≤ b` in `ℕ`, then `(a : ℝ) ≤ (b : ℝ) ^ ε`. -/
theorem nat_le_rpow_of_pow_le {ε : ℝ} (hε0 : 0 < ε) (a b : ℕ) (h : a ^ ⌈1 / ε⌉₊ ≤ b) :
    (a : ℝ) ≤ (b : ℝ) ^ ε := by
  by_cases ha : a = 0
  · subst ha
    simpa using Real.rpow_nonneg (Nat.cast_nonneg b) ε
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    have hc_le : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have hce1 : (1 : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hc_le hε0.le
      rwa [one_div_mul_cancel hε0.ne'] at this
    have h1 : (a : ℝ) ≤ (a : ℝ) ^ ((⌈1 / ε⌉₊ : ℝ) * ε) := by
      calc (a : ℝ) = (a : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (a : ℝ) ^ ((⌈1 / ε⌉₊ : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le ha1 hce1
    have h2 : (a : ℝ) ^ ((⌈1 / ε⌉₊ : ℝ) * ε) = ((a ^ ⌈1 / ε⌉₊ : ℕ) : ℝ) ^ ε := by
      rw [Real.rpow_mul (Nat.cast_nonneg a), Real.rpow_natCast, Nat.cast_pow]
    have h3 : ((a ^ ⌈1 / ε⌉₊ : ℕ) : ℝ) ^ ε ≤ (b : ℝ) ^ ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) hε0.le
    exact h1.trans (h2 ▸ h3)

/-- Raising a unary natural number to a fixed constant exponent `c` is poly-time computable. -/
theorem computableInPolyTime_unary_pow_const (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ c) encUnary encUnary := by
  induction c with
  | zero =>
    simpa using (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
  | succ c ih =>
    have h := ComputableInPolyTime.unary_mul.comp (ih.prod ComputableInPolyTime.id')
    convert h using 1
    funext n; simp [pow_succ]

/-- If `k ≥ 2` and a set `E'` of at least `k.choose 2` canonical edges of `H` is incident to at most
`k` vertices, then those incident vertices form a `k`-clique in `H`. -/
theorem exists_clique_of_edges_incident_le {N k : ℕ} (H : SimpleGraph (Fin N))
    [DecidableRel H.Adj] (hk : 2 ≤ k) (E' : Finset (Fin N × Fin N))
    (hsub : E' ⊆ (canonicalEdgeList H).toFinset) (hcard : k.choose 2 ≤ E'.card)
    (hinc : (Finset.univ.filter fun v : Fin N => ∃ e ∈ E', e.1 = v ∨ e.2 = v).card ≤ k) :
    ∃ S : Finset (Fin N), H.IsNClique k S := by
  let V' : Finset (Fin N) := Finset.univ.filter fun v : Fin N => ∃ e ∈ E', e.1 = v ∨ e.2 = v
  have hinc' : V'.card ≤ k := hinc
  have hE'_sub : E' ⊆ (canonicalEdgeList H).toFinset.filter fun e => e.1 ∈ V' ∧ e.2 ∈ V' := by
    intro e he
    refine Finset.mem_filter.mpr ⟨hsub he, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, Or.inl rfl⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, Or.inr rfl⟩⟩
  obtain ⟨hint_le, hint_iff⟩ := card_internal_edges_le_choose H V'
  have hch_le : k.choose 2 ≤ V'.card.choose 2 :=
    hcard.trans ((Finset.card_le_card hE'_sub).trans hint_le)
  have hV'_eq : V'.card = k := by
    by_contra hne
    have hlt : V'.card ≤ k - 1 := by omega
    have hmono : V'.card.choose 2 ≤ (k - 1).choose 2 := Nat.choose_le_choose 2 hlt
    have hk_eq : k = (k - 1) + 1 := by omega
    have hstep : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
      conv_lhs => rw [hk_eq]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega
  have hint_eq : ((canonicalEdgeList H).toFinset.filter fun e => e.1 ∈ V' ∧ e.2 ∈ V').card =
      V'.card.choose 2 := by
    have := Finset.card_le_card hE'_sub
    rw [hV'_eq] at hch_le hint_le ⊢
    omega
  exact ⟨V', hint_iff.mp hint_eq, hV'_eq⟩

private theorem range_eq_map_finRange' (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-! ## Core Construction for Theorem 8 (`thm:vc-bip`, `vc.tex:95`) -/

/-- The complete bipartite GHA instance constructed in Theorem 8 (`thm:vc-bip`) from a graph `H`
on `Fin N₀`, exponent `c = ⌈1 / ε⌉₊`, and clique size `k`:
- `N = N₀ + (2 * M) ^ c` vertex agents `a_v` (`0 ≤ a < N`),
- `2 * M` edge agents `a¹_e` (`N ≤ a < N + M`) and `a²_e` (`N + M ≤ a < N + 2 * M`),
- `M` edge houses `h_e` (`0 ≤ h < M`) and `N + 2 * M - k.choose 2` dummy houses. -/
@[expose] def vcBipInstance {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) : GHAInstance :=
  let E := canonicalEdgeList H
  let M := E.length
  let N := N₀ + (2 * M) ^ c
  let n := N + 2 * M
  let m := M + (n - k.choose 2)
  { numAgents := n
    numHouses := m
    adj := fun u v =>
      (decide (u.val < N) && decide (N ≤ v.val)) ||
      (decide (v.val < N) && decide (N ≤ u.val))
    adj_symm := fun u v => by simp [Bool.or_comm]
    adj_loopless := fun u => by
      by_cases h : u.val < N
      · simp [h, not_le.mpr h]
      · simp [h]
    pref := fun a h =>
      if hh : h.val < M then
        if a.val < N then
          let e := E[h.val]'hh
          decide (e.1.val = a.val ∨ e.2.val = a.val)
        else if a.val < N + M then decide (a.val - N = h.val)
        else decide (a.val - (N + M) = h.val)
      else false }

/-- `vcBipInstance` is complete bipartite with one part of size `2 * M ≤ n ^ ε`. -/
theorem vcBipInstance_isCompleteBipartite_smallPart {N₀ : ℕ} (H : SimpleGraph (Fin N₀))
    [DecidableRel H.Adj] {ε : ℝ} (hε0 : 0 < ε) (k : ℕ) :
    let x := vcBipInstance H ⌈1 / ε⌉₊ k
    ∃ L R : Finset (Fin x.numAgents),
      IsCompleteBipartiteWith x.graph L R ∧ (L.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε := by
  intro x
  let E := canonicalEdgeList H
  let M := E.length
  let c := ⌈1 / ε⌉₊
  let N := N₀ + (2 * M) ^ c
  let L : Finset (Fin x.numAgents) := Finset.univ.filter fun u => N ≤ u.val
  let R : Finset (Fin x.numAgents) := Finset.univ.filter fun u => u.val < N
  refine ⟨L, R, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
  · ext u; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact le_or_gt N u.val
  · intro u v
    change ((decide (u.val < N) && decide (N ≤ v.val)) ||
      (decide (v.val < N) && decide (N ≤ u.val))) = true ↔ _
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  · have hL_card : L.card = 2 * M := by
      trans (Finset.univ : Finset (Fin (2 * M))).card
      · refine Finset.card_bij (fun (u : Fin x.numAgents) hu =>
          (⟨u.val - N, by
            have hu1 : N ≤ u.val := (Finset.mem_filter.mp hu).2
            have hu2 : u.val < N + 2 * M := u.isLt
            omega⟩ : Fin (2 * M))) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 : N ≤ u₁.val := (Finset.mem_filter.mp hu₁).2
          have h2 : N ≤ u₂.val := (Finset.mem_filter.mp hu₂).2
          have hv : u₁.val - N = u₂.val - N := Fin.mk.inj heq
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨N + i.val, by change N + i.val < N + 2 * M; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change N ≤ N + i.val; omega⟩,
            Fin.ext (by simp)⟩
      · simp
    rw [hL_card]
    refine nat_le_rpow_of_pow_le hε0 (2 * M) x.numAgents ?_
    change (2 * M) ^ c ≤ N₀ + (2 * M) ^ c + 2 * M
    omega

/-- Every house in `vcBipInstance` is preferred by at most four agents. -/
theorem vcBipInstance_housePref_le_four {N₀ : ℕ} (H : SimpleGraph (Fin N₀))
    [DecidableRel H.Adj] (c k : ℕ) :
    let x := vcBipInstance H c k
    ∀ h : Fin x.numHouses, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 4 := by
  intro x h
  let E := canonicalEdgeList H
  let M := E.length
  let N := N₀ + (2 * M) ^ c
  by_cases hh : h.val < M
  · let e := E[h.val]'hh
    let a1 : Fin x.numAgents := ⟨e.1.val, by change e.1.val < N + 2 * M; omega⟩
    let a2 : Fin x.numAgents := ⟨e.2.val, by change e.2.val < N + 2 * M; omega⟩
    let a3 : Fin x.numAgents := ⟨N + h.val, by change N + h.val < N + 2 * M; omega⟩
    let a4 : Fin x.numAgents := ⟨N + M + h.val, by change N + M + h.val < N + 2 * M; omega⟩
    have hsub : (Finset.univ.filter fun a => h ∈ x.prefs a) ⊆ ({a1, a2, a3, a4} : Finset _) := by
      intro a ha
      have hp := (GHAInstance.mem_prefs_iff x a h).mp (Finset.mem_filter.mp ha).2
      dsimp only [x, vcBipInstance] at hp
      have hh' : h.val < (canonicalEdgeList H).length := hh
      simp only [hh', ↓reduceDIte] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs at hp with h1 h2
      · rcases decide_eq_true_eq.mp hp with hL | hR
        · left; exact Fin.ext hL.symm
        · right; left; exact Fin.ext hR.symm
      · have hval := decide_eq_true_eq.mp hp
        right; right; left
        exact Fin.ext (by dsimp only [a3, N, M, E]; omega)
      · have hval := decide_eq_true_eq.mp hp
        right; right; right
        exact Fin.ext (by dsimp only [a4, N, M, E]; omega)
    have h4 : ({a1, a2, a3, a4} : Finset (Fin x.numAgents)).card ≤ 4 := by
      calc ({a1, a2, a3, a4} : Finset _).card
          ≤ ({a2, a3, a4} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a3, a4} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le a2 {a3, a4}]
        _ ≤ ({a4} : Finset _).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le a3 {a4}]
        _ = 4 := by simp
    exact (Finset.card_le_card hsub).trans h4
  · have hempty : (Finset.univ.filter fun a => h ∈ x.prefs a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hp
      rw [GHAInstance.mem_prefs_iff] at hp
      dsimp only [x, vcBipInstance] at hp
      have hh' : ¬ h.val < (canonicalEdgeList H).length := hh
      simp only [hh', ↓reduceDIte] at hp
      exact Bool.false_ne_true hp
    rw [hempty]; simp

/-- **Correctness of the reduction in Theorem 8 (`thm:vc-bip`, `vc.tex:95`)**:
For `2 ≤ k` and `k.choose 2 ≤ M`, `⟨vcBipInstance H c k, k⟩ ∈ OHAAN ↔ ∃ S, H.IsNClique k S`. -/
theorem vcBipInstance_mem_OHAAN_iff {N₀ : ℕ} (H : SimpleGraph (Fin N₀)) [DecidableRel H.Adj]
    (c k : ℕ) (hk : 2 ≤ k) (hM : k.choose 2 ≤ (canonicalEdgeList H).length) :
    (⟨vcBipInstance H c k, k⟩ : OHAANDecisionInstance) ∈ OHAAN ↔
      ∃ S : Finset (Fin N₀), H.IsNClique k S := by
  let x := vcBipInstance H c k
  let E := canonicalEdgeList H
  let M := E.length
  let N := N₀ + (2 * M) ^ c
  have hE_nodup : E.Nodup := nodup_canonicalEdgeList H
  have hM' : k.choose 2 ≤ M := hM
  have hchoose_le_n : k.choose 2 ≤ x.numAgents := by
    change k.choose 2 ≤ N + 2 * M; omega
  have hadj_iff : ∀ u v : Fin x.numAgents,
      x.graph.Adj u v ↔ (u.val < N ∧ N ≤ v.val) ∨ (v.val < N ∧ N ≤ u.val) := by
    intro u v
    change ((decide (u.val < N) && decide (N ≤ v.val)) ||
      (decide (v.val < N) && decide (N ≤ u.val))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  let p1Agent : Fin M ↪ Fin x.numAgents :=
    ⟨fun r => ⟨N + r.val, by change N + r.val < N + 2 * M; omega⟩,
      fun r₁ r₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let p2Agent : Fin M ↪ Fin x.numAgents :=
    ⟨fun r => ⟨N + M + r.val, by change N + M + r.val < N + 2 * M; omega⟩,
      fun r₁ r₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
  let eHouse : Fin M ↪ Fin x.numHouses :=
    ⟨fun r => ⟨r.val, by change r.val < M + (N + 2 * M - k.choose 2); omega⟩,
      fun r₁ r₂ heq => Fin.ext (Fin.mk.inj heq)⟩
  have hpref_p1 : ∀ r : Fin M, x.prefs (p1Agent r) = {eHouse r} := by
    intro r; ext h
    rw [GHAInstance.mem_prefs_iff, Finset.mem_singleton]
    have hev : (eHouse r).val = r.val := rfl
    have hrlt : r.val < M := r.isLt
    change (if hh : h.val < M then
      if N + r.val < N then
        decide ((E[h.val]'hh).1.val = N + r.val ∨ (E[h.val]'hh).2.val = N + r.val)
      else if N + r.val < N + M then decide (N + r.val - N = h.val)
      else decide (N + r.val - (N + M) = h.val) else false) = true ↔ h = eHouse r
    by_cases hh : h.val < M
    · have h1 : ¬ (N + r.val < N) := by omega
      have h2 : N + r.val < N + M := by omega
      simp only [hh, ↓reduceDIte, h1, h2, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff, hev]
      omega
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff, Fin.ext_iff, hev]
      omega
  have hpref_p2 : ∀ r : Fin M, x.prefs (p2Agent r) = {eHouse r} := by
    intro r; ext h
    rw [GHAInstance.mem_prefs_iff, Finset.mem_singleton]
    have hev : (eHouse r).val = r.val := rfl
    have hrlt : r.val < M := r.isLt
    change (if hh : h.val < M then
      if N + M + r.val < N then
        decide ((E[h.val]'hh).1.val = N + M + r.val ∨ (E[h.val]'hh).2.val = N + M + r.val)
      else if N + M + r.val < N + M then decide (N + M + r.val - N = h.val)
      else decide (N + M + r.val - (N + M) = h.val) else false) = true ↔ h = eHouse r
    by_cases hh : h.val < M
    · have h1 : ¬ (N + M + r.val < N) := by omega
      have h2 : ¬ (N + M + r.val < N + M) := by omega
      simp only [hh, ↓reduceDIte, h1, h2, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff, hev]
      omega
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff, Fin.ext_iff, hev]
      omega
  have hpref_V : ∀ (a : Fin x.numAgents), a.val < N → ∀ (h : Fin x.numHouses),
      h ∈ x.prefs a ↔ ∃ r : Fin M, h = eHouse r ∧
        ((E[r.val]'r.isLt).1.val = a.val ∨ (E[r.val]'r.isLt).2.val = a.val) := by
    intro a ha h
    rw [GHAInstance.mem_prefs_iff]
    dsimp only [x, vcBipInstance]
    have ha' : a.val < N₀ + (2 * (canonicalEdgeList H).length) ^ c := ha
    by_cases hh : h.val < (canonicalEdgeList H).length
    · simp only [hh, ↓reduceDIte, ha', ↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hdisj; exact ⟨⟨h.val, hh⟩, Fin.ext rfl, hdisj⟩
      · rintro ⟨r, hr, hdisj⟩
        have hrv : r.val = h.val := (congrArg Fin.val hr).symm
        simpa [hrv] using hdisj
    · simp only [hh, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨r, hr, _⟩; exact hh (hr ▸ r.isLt)
  have hdummy_not_pref : ∀ (h : Fin x.numHouses), M ≤ h.val → ∀ a, h ∉ x.prefs a := by
    intro h hh a hp
    rw [GHAInstance.mem_prefs_iff] at hp
    dsimp only [x, vcBipInstance] at hp
    have hlt : ¬ h.val < (canonicalEdgeList H).length := not_lt.mpr hh
    simp only [hlt, ↓reduceDIte] at hp
    exact Bool.false_ne_true hp
  constructor
  · -- Reverse direction: OHAAN allocation with envy ≤ k → k-clique in H
    rintro ⟨φ₀, hφ₀_inj, hφ₀_envy⟩
    let IsNice (φ : Fin x.numAgents → Fin x.numHouses) : Prop :=
      ∀ r : Fin M, ∀ a : Fin x.numAgents, φ a = eHouse r → a = p1Agent r
    let goodCount (φ : Fin x.numAgents → Fin x.numHouses) : ℕ :=
      (Finset.univ.filter fun r : Fin M => φ (p1Agent r) = eHouse r).card
    have hex_nice : ∃ φ : Fin x.numAgents → Fin x.numHouses,
        IsAllocation φ ∧ IsNice φ ∧ envy x.graph x.prefs φ ≤ envy x.graph x.prefs φ₀ := by
      suffices ∀ (step : ℕ) (φ : Fin x.numAgents → Fin x.numHouses),
          M - goodCount φ ≤ step → IsAllocation φ →
          ∃ φ' : Fin x.numAgents → Fin x.numHouses,
            IsAllocation φ' ∧ IsNice φ' ∧ envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ by
        exact this M φ₀ (Nat.sub_le _ _) hφ₀_inj
      intro step
      induction step with
      | zero =>
        intro φ hgc hφ
        have hfull : goodCount φ = M := by
          have hle : goodCount φ ≤ M := (Finset.card_filter_le _ _).trans_eq (by simp)
          omega
        have hall : ∀ r : Fin M, φ (p1Agent r) = eHouse r := by
          have huniv : Finset.univ.filter (fun r : Fin M => φ (p1Agent r) = eHouse r) =
              Finset.univ := Finset.eq_univ_of_card _ (by simpa [goodCount] using hfull)
          intro r
          have hr : r ∈ Finset.univ.filter (fun r : Fin M => φ (p1Agent r) = eHouse r) := by
            rw [huniv]; exact Finset.mem_univ r
          exact (Finset.mem_filter.mp hr).2
        refine ⟨φ, hφ, fun r a ha => hφ (ha.trans (hall r).symm), le_rfl⟩
      | succ step ih =>
        intro φ hgc hφ
        by_cases hnice : IsNice φ
        · exact ⟨φ, hφ, hnice, le_rfl⟩
        · dsimp only [IsNice] at hnice
          push Not at hnice
          obtain ⟨r, a, ha_eq, ha_ne⟩ := hnice
          by_cases haE : N ≤ a.val
          · -- Cases I & II: `a ∈ A_E`, swap `a` and `p1Agent r` (both in `A_E`)
            let φ' : Fin x.numAgents → Fin x.numHouses := φ ∘ Equiv.swap a (p1Agent r)
            have hφ'_inj : IsAllocation φ' := hφ.comp (Equiv.swap a (p1Agent r)).injective
            have hgc_inc : goodCount φ < goodCount φ' := by
              refine Finset.card_lt_card ⟨?_, ?_⟩
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have hne1 : p1Agent j ≠ p1Agent r := fun h => by
                  have := p1Agent.injective h; subst this
                  exact ha_ne (hφ (ha_eq.trans hj.symm))
                have hne2 : p1Agent j ≠ a := fun h => by
                  have h1 : φ (p1Agent j) = eHouse r := h ▸ ha_eq
                  have h2 : j = r := eHouse.injective (hj.symm.trans h1)
                  exact ha_ne (h2 ▸ h.symm)
                simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne2 hne1, hj]
              · intro hsub
                have hr_in : r ∈ Finset.univ.filter fun j : Fin M => φ' (p1Agent j) = eHouse j := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ', Function.comp_apply,
                    Equiv.swap_apply_right, ha_eq]
                have hr_old := (Finset.mem_filter.mp (hsub hr_in)).2
                exact ha_ne (hφ (ha_eq.trans hr_old.symm))
            have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
              refine Finset.card_le_card fun z hz => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at hz ⊢
              obtain ⟨hz_np, w, hadj, hw_pref⟩ := hz
              by_cases hzV : z.val < N
              · -- `z ∈ A_V`, `w ∈ A_E`: `φ' w = φ (swap a (p1Agent r) w)` and swap preserves `A_E`
                have hz_ne_a : z ≠ a := fun h => by omega
                have hz_ne_p : z ≠ p1Agent r := fun h => by
                  have := congrArg Fin.val h; change z.val = N + r.val at this; omega
                have hφ'z : φ' z = φ z := by
                  simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hz_ne_a hz_ne_p]
                let w' : Fin x.numAgents := Equiv.swap a (p1Agent r) w
                have hw'E : N ≤ w'.val := by
                  by_cases hw1 : w = a
                  · subst hw1; simp only [w', Equiv.swap_apply_left]
                    change N ≤ N + r.val; omega
                  · by_cases hw2 : w = p1Agent r
                    · subst hw2; simp only [w', Equiv.swap_apply_right]; exact haE
                    · simp only [w', Equiv.swap_apply_of_ne_of_ne hw1 hw2]
                      rw [hadj_iff] at hadj; omega
                refine ⟨hφ'z ▸ hz_np, w', ?_, hw_pref⟩
                rw [hadj_iff]; left; exact ⟨hzV, hw'E⟩
              · -- `z ∈ A_E`, `w ∈ A_V`
                have hwV : w.val < N := by rw [hadj_iff] at hadj; omega
                have hw_ne_a : w ≠ a := fun h => by omega
                have hw_ne_p : w ≠ p1Agent r := fun h => by
                  have := congrArg Fin.val h; change w.val = N + r.val at this; omega
                have hφ'w : φ' w = φ w := by
                  simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hw_ne_a hw_ne_p]
                by_cases hzp : z = p1Agent r
                · subst hzp
                  exfalso; apply hz_np
                  rw [hpref_p1 r, Finset.mem_singleton]
                  simp only [φ', Function.comp_apply, Equiv.swap_apply_right, ha_eq]
                · by_cases hza : z = a
                  · subst hza
                    have hφw_pref : φ w ∈ x.prefs z := hφ'w ▸ hw_pref
                    have hφz_np : φ z ∉ x.prefs z := by
                      intro hmem
                      by_cases hz1 : z.val < N + M
                      · let j : Fin M := ⟨z.val - N, by omega⟩
                        have hz_eq_p1 : z = p1Agent j :=
                          Fin.ext (by change z.val = N + (z.val - N); omega)
                        have hpz : x.prefs z = {eHouse j} := hz_eq_p1 ▸ hpref_p1 j
                        rw [hpz, Finset.mem_singleton] at hmem hφw_pref
                        exact hw_ne_a (hφ (hφw_pref.trans hmem.symm))
                      · let j : Fin M := ⟨z.val - (N + M), by
                          have hzLt : z.val < N + 2 * M := z.isLt; omega⟩
                        have hz_eq_p2 : z = p2Agent j :=
                          Fin.ext (by change z.val = N + M + (z.val - (N + M)); omega)
                        have hpz : x.prefs z = {eHouse j} := hz_eq_p2 ▸ hpref_p2 j
                        rw [hpz, Finset.mem_singleton] at hmem hφw_pref
                        exact hw_ne_a (hφ (hφw_pref.trans hmem.symm))
                    exact ⟨hφz_np, w, hadj, hφw_pref⟩
                  · have hφ'z : φ' z = φ z := by
                      simp only [φ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hza hzp]
                    exact ⟨hφ'z ▸ hz_np, w, hadj, hφ'w ▸ hw_pref⟩
            obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
            exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
          · -- Case III: `a ∈ A_V` (`a.val < N`), apply `exists_chain_swap`!
            have haV : a.val < N := Nat.lt_of_not_le haE
            have ha_not_p1 : ∀ j : Fin M, p1Agent j ≠ a := fun j h => by
              have := congrArg Fin.val h; change N + j.val = a.val at this; omega
            obtain ⟨φ', d, S_ch, hφ'_inj, hd_dummy, hr_S, hφ'_a, hφ'_S, hφ'_other, hφ'_p1_img,
              hφ'_oth_img⟩ := exists_chain_swap hφ p1Agent eHouse ha_not_p1 ha_eq
            have hd_ge : M ≤ d.val := by
              by_contra hlt
              exact hd_dummy ⟨d.val, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
            have hgc_inc : goodCount φ < goodCount φ' := by
              refine Finset.card_lt_card ⟨?_, ?_⟩
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                by_cases hjS : j ∈ S_ch
                · exact (hφ'_S j hjS).1
                · rw [hφ'_other (p1Agent j) (ha_not_p1 j)
                    (fun l hl heq => hjS (p1Agent.injective heq ▸ hl))]
                  exact hj
              · intro hsub
                have hr_in : r ∈ Finset.univ.filter fun j : Fin M => φ' (p1Agent j) = eHouse j := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact (hφ'_S r hr_S).1
                exact (hφ'_S r hr_S).2 (Finset.mem_filter.mp (hsub hr_in)).2
            have henvy_le : envy x.graph x.prefs φ' ≤ envy x.graph x.prefs φ := by
              let E_old := Finset.univ.filter (IsEnvious x.graph x.prefs φ)
              let E_new := Finset.univ.filter (IsEnvious x.graph x.prefs φ')
              -- Both `p1Agent r` and `p2Agent r` are in `E_old \ E_new`
              have hp1_old : p1Agent r ∈ E_old := by
                simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
                refine ⟨?_, a, ?_, ?_⟩
                · rw [hpref_p1 r, Finset.mem_singleton]
                  intro heq; exact ha_ne (hφ (ha_eq.trans heq.symm))
                · rw [hadj_iff]; right; exact ⟨haV, by change N ≤ N + r.val; omega⟩
                · rw [hpref_p1 r, Finset.mem_singleton, ha_eq]
              have hp2_old : p2Agent r ∈ E_old := by
                simp only [E_old, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
                refine ⟨?_, a, ?_, ?_⟩
                · rw [hpref_p2 r, Finset.mem_singleton]
                  intro heq
                  have hpa := hφ (ha_eq.trans heq.symm)
                  have := congrArg Fin.val hpa; change a.val = N + M + r.val at this; omega
                · rw [hadj_iff]; right; exact ⟨haV, by change N ≤ N + M + r.val; omega⟩
                · rw [hpref_p2 r, Finset.mem_singleton, ha_eq]
              have hp1_not_new : p1Agent r ∉ E_new := by
                simp only [E_new, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
                rintro ⟨hnp, _⟩
                apply hnp; rw [hpref_p1 r, Finset.mem_singleton]; exact (hφ'_S r hr_S).1
              have hp2_not_new : p2Agent r ∉ E_new := by
                simp only [E_new, Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff]
                rintro ⟨_, w, hadj, hw_pref⟩
                rw [hpref_p2 r, Finset.mem_singleton] at hw_pref
                have hwp : w = p1Agent r := hφ'_inj (hw_pref.trans (hφ'_S r hr_S).1.symm)
                subst hwp
                rw [hadj_iff] at hadj
                have h1 : N ≤ (p1Agent r).val := by change N ≤ N + r.val; omega
                have h2 : N ≤ (p2Agent r).val := by change N ≤ N + M + r.val; omega
                omega
              have hp1_ne_p2 : p1Agent r ≠ p2Agent r := fun h => by
                have := congrArg Fin.val h; change N + r.val = N + M + r.val at this
                have := r.isLt; omega
              -- Only the 2 endpoints `u₁, u₂` of edge `E[r]` can enter `E_new \ E_old`
              let u1 : Fin x.numAgents :=
                ⟨(E[r.val]'r.isLt).1.val, by change _ < N + 2 * M; omega⟩
              let u2 : Fin x.numAgents :=
                ⟨(E[r.val]'r.isLt).2.val, by change _ < N + 2 * M; omega⟩
              have hnew_sub : E_new \ E_old ⊆ {u1, u2} := by
                intro z hz
                rw [Finset.mem_sdiff] at hz
                obtain ⟨hz_new, hz_not_old⟩ := hz
                by_contra hz_not_u
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not_u
                apply hz_not_old
                simp only [E_new, E_old, Finset.mem_filter, Finset.mem_univ, true_and,
                  isEnvious_iff] at hz_new ⊢
                obtain ⟨hz_np, w, hadj, hw_pref⟩ := hz_new
                by_cases hzV : z.val < N
                · -- `z ∈ A_V \ {u1, u2}`, `w ∈ A_E`
                  have hwE : N ≤ w.val := by rw [hadj_iff] at hadj; omega
                  have heHouse_not_pref : eHouse r ∉ x.prefs z := by
                    rw [hpref_V z hzV]
                    rintro ⟨r', hr', hdisj⟩
                    have hreq : r' = r := eHouse.injective hr'.symm
                    subst hreq
                    rcases hdisj with h1 | h2
                    · exact hz_not_u.1 (Fin.ext h1.symm)
                    · exact hz_not_u.2 (Fin.ext h2.symm)
                  have hφz_np : φ z ∉ x.prefs z := by
                    by_cases hza : z = a
                    · subst hza; rw [ha_eq]; exact heHouse_not_pref
                    · have hne : ∀ j ∈ S_ch, z ≠ p1Agent j := fun j _ h => by
                        have := congrArg Fin.val h; change z.val = N + j.val at this; omega
                      rw [← hφ'_other z hza hne]; exact hz_np
                  -- Find `w' ∈ A_E` with `φ w' = φ' w`
                  have hex_w' : ∃ w' : Fin x.numAgents, N ≤ w'.val ∧ φ w' = φ' w := by
                    by_cases hw_p1 : ∃ j : Fin M, p1Agent j = w
                    · obtain ⟨j, rfl⟩ := hw_p1
                      rcases hφ'_p1_img j with h_er | ⟨j', hj'⟩
                      · exfalso; rw [h_er] at hw_pref; exact heHouse_not_pref hw_pref
                      · exact ⟨p1Agent j', by change N ≤ N + j'.val; omega, hj'.symm⟩
                    · push Not at hw_p1
                      have hwa : w ≠ a := fun h => by omega
                      have hφ'w : φ' w = φ w := hφ'_other w hwa (fun j _ h => hw_p1 j h.symm)
                      exact ⟨w, hwE, hφ'w.symm⟩
                  obtain ⟨w', hw'E, hw'_eq⟩ := hex_w'
                  refine ⟨hφz_np, w', ?_, hw'_eq.symm ▸ hw_pref⟩
                  rw [hadj_iff]; left; exact ⟨hzV, hw'E⟩
                · -- `z ∈ A_E`, `w ∈ A_V`
                  have hwV : w.val < N := by rw [hadj_iff] at hadj; omega
                  have hwa : w ≠ a := by
                    intro h; subst h
                    rw [hφ'_a] at hw_pref
                    exact hdummy_not_pref d hd_ge z hw_pref
                  have hw_not_p1 : ∀ j ∈ S_ch, w ≠ p1Agent j := fun j _ h => by
                    have := congrArg Fin.val h; change w.val = N + j.val at this; omega
                  have hφ'w : φ' w = φ w := hφ'_other w hwa hw_not_p1
                  have hza : z ≠ a := fun h => by omega
                  have hz_not_S : ∀ j ∈ S_ch, z ≠ p1Agent j := fun j hj h => by
                    subst h
                    apply hz_np
                    rw [hpref_p1 j, Finset.mem_singleton]
                    exact (hφ'_S j hj).1
                  have hφ'z : φ' z = φ z := hφ'_other z hza hz_not_S
                  exact ⟨hφ'z ▸ hz_np, w, hadj, hφ'w ▸ hw_pref⟩
              have hold_sub : ({p1Agent r, p2Agent r} : Finset _) ⊆ E_old \ E_new := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_sdiff.mpr ⟨hp1_old, hp1_not_new⟩
                · exact Finset.mem_sdiff.mpr ⟨hp2_old, hp2_not_new⟩
              have hold_card : 2 ≤ (E_old \ E_new).card := by
                have := Finset.card_le_card hold_sub
                rwa [Finset.card_pair hp1_ne_p2] at this
              have hnew_card : (E_new \ E_old).card ≤ 2 :=
                (Finset.card_le_card hnew_sub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
              have hident : E_new.card + (E_old \ E_new).card =
                  E_old.card + (E_new \ E_old).card := by
                have h1 := Finset.card_sdiff_add_card_inter E_old E_new
                have h2 := Finset.card_sdiff_add_card_inter E_new E_old
                rw [Finset.inter_comm] at h2
                omega
              change E_new.card ≤ E_old.card
              omega
            obtain ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy⟩ := ih φ' (by omega) hφ'_inj
            exact ⟨φ'', hφ''_inj, hφ''_nice, hφ''_envy.trans henvy_le⟩
    obtain ⟨φ, hφ_inj, hφ_nice, hφ_envy_le⟩ := hex_nice
    have hφ_envy : envy x.graph x.prefs φ ≤ k := hφ_envy_le.trans hφ₀_envy
    -- Count how many edge indices `r : Fin M` have `φ (p1Agent r) = eHouse r`
    let S_E : Finset (Fin M) := Finset.univ.filter fun r => φ (p1Agent r) = eHouse r
    have hSE_ge : k.choose 2 ≤ S_E.card := by
      let nonS : Finset (Fin x.numAgents) := Finset.univ \ (S_E.image p1Agent)
      have hnonS_card : nonS.card = x.numAgents - S_E.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ p1Agent.injective]
      have himg_dummy : nonS.image φ ⊆
          Finset.univ.filter (fun h : Fin x.numHouses => M ≤ h.val) := by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        let r : Fin M := ⟨(φ a).val, Nat.lt_of_not_le hlt⟩
        have hr_eq : φ a = eHouse r := Fin.ext rfl
        have ha_eq : a = p1Agent r := hφ_nice r a hr_eq
        have hr_in : r ∈ S_E := by
          simp only [S_E, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [← ha_eq]
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨r, hr_in, ha_eq.symm⟩)
      have hdummy_card : (Finset.univ.filter fun h : Fin x.numHouses => M ≤ h.val).card =
          x.numAgents - k.choose 2 := by
        have hpart : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M).card +
            (Finset.univ.filter fun h : Fin x.numHouses => M ≤ h.val).card = x.numHouses := by
          rw [← Finset.card_union_of_disjoint]
          · have huniv : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M) ∪
                (Finset.univ.filter fun h : Fin x.numHouses => M ≤ h.val) = Finset.univ := by
              ext h; simp [lt_or_ge]
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_filter]; intro h _ h1 h2; omega
        have hlt_card : (Finset.univ.filter fun h : Fin x.numHouses => h.val < M).card = M := by
          trans (Finset.univ : Finset (Fin M)).card
          · refine Finset.card_bij (fun (h : Fin x.numHouses) hh =>
              (⟨h.val, (Finset.mem_filter.mp hh).2⟩ : Fin M)) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
              (fun r _ => ⟨eHouse r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
          · simp
        rw [hlt_card] at hpart
        change M + _ = M + (x.numAgents - k.choose 2) at hpart
        omega
      have hle := Finset.card_le_card himg_dummy
      rw [Finset.card_image_of_injective _ hφ_inj, hnonS_card, hdummy_card] at hle
      omega
    let E' : Finset (Fin N₀ × Fin N₀) := S_E.image fun r => E[r.val]'r.isLt
    have hE'_sub : E' ⊆ E.toFinset := by
      intro e he
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
      exact List.mem_toFinset.mpr (List.getElem_mem r.isLt)
    have hE'_card : k.choose 2 ≤ E'.card := by
      have hinj : Function.Injective (fun r : Fin M => E[r.val]'r.isLt) :=
        List.nodup_iff_injective_getElem.mp hE_nodup
      rw [Finset.card_image_of_injective _ hinj]
      exact hSE_ge
    have hinc_le : (Finset.univ.filter fun v : Fin N₀ => ∃ e ∈ E', e.1 = v ∨ e.2 = v).card ≤ k := by
      have hle_envy : (Finset.univ.filter fun v : Fin N₀ => ∃ e ∈ E', e.1 = v ∨ e.2 = v).card ≤
          envy x.graph x.prefs φ := by
        refine Finset.card_le_card_of_injOn
          (fun v : Fin N₀ => (⟨v.val, by change v.val < N + 2 * M; omega⟩ : Fin x.numAgents))
          ?_ (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨e, he, hve⟩ := hv
        obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp he
        have hφr : φ (p1Agent r) = eHouse r := (Finset.mem_filter.mp hrS).2
        let av : Fin x.numAgents := ⟨v.val, by change v.val < N + 2 * M; omega⟩
        have havV : av.val < N := by change v.val < N₀ + (2 * M) ^ c; omega
        rw [isEnvious_iff]
        refine ⟨?_, p1Agent r, ?_, ?_⟩
        · rw [hpref_V av havV]
          rintro ⟨r', hr', _⟩
          have heq := hφ_nice r' av hr'
          have := congrArg Fin.val heq; change v.val = N + r'.val at this; omega
        · rw [hadj_iff]; left; exact ⟨havV, by change N ≤ N + r.val; omega⟩
        · rw [hφr, hpref_V av havV]
          refine ⟨r, rfl, ?_⟩
          rcases hve with h1 | h2
          · left; exact congrArg Fin.val h1
          · right; exact congrArg Fin.val h2
      exact hle_envy.trans hφ_envy
    exact exists_clique_of_edges_incident_le H hk E' hE'_sub hE'_card hinc_le
  · -- Forward direction: k-clique `S` in `H` → allocation with envy ≤ k
    rintro ⟨S, hcl, hS_card⟩
    let E_S : Finset (Fin M) :=
      Finset.univ.filter fun r => (E[r.val]'r.isLt).1 ∈ S ∧ (E[r.val]'r.isLt).2 ∈ S
    have hES_card : E_S.card = k.choose 2 := by
      have hbij : E_S.card = (E.toFinset.filter fun e => e.1 ∈ S ∧ e.2 ∈ S).card := by
        refine Finset.card_bij (fun r _ => E[r.val]'r.isLt) ?_ ?_ ?_
        · intro r hr
          simp only [E_S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem r.isLt), hr⟩
        · intro r₁ _ r₂ _ heq
          exact (List.nodup_iff_injective_getElem.mp hE_nodup) heq
        · intro e he
          simp only [Finset.mem_filter, List.mem_toFinset] at he
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he.1
          exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩
      rw [hbij, (card_internal_edges_le_choose H S).2.mpr hcl, hS_card]
    let assignedA : Finset (Fin x.numAgents) := E_S.image p1Agent
    have hA_card : assignedA.card = k.choose 2 := by
      rw [Finset.card_image_of_injective _ p1Agent.injective, hES_card]
    have hrem_card : Fintype.card {a : Fin x.numAgents // a ∉ assignedA} =
        Fintype.card (Fin (x.numAgents - k.choose 2)) := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
        hA_card]
    let eRem : {a : Fin x.numAgents // a ∉ assignedA} ≃ Fin (x.numAgents - k.choose 2) :=
      Fintype.equivOfCardEq hrem_card
    let dummyH : Fin (x.numAgents - k.choose 2) ↪ Fin x.numHouses :=
      ⟨fun q => ⟨M + q.val, by change M + q.val < M + (x.numAgents - k.choose 2); omega⟩,
        fun q₁ q₂ heq => Fin.ext (by have := Fin.mk.inj heq; omega)⟩
    let φ : Fin x.numAgents → Fin x.numHouses := fun a =>
      if ha : a ∈ assignedA then
        eHouse ⟨a.val - N, by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
          change (N + r.val) - N < M; omega⟩
      else dummyH (eRem ⟨a, ha⟩)
    have hφ_inj : IsAllocation φ := by
      intro a₁ a₂ heq
      simp only [φ] at heq
      split_ifs at heq with h1 h2 h2
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2
        have hval := congrArg Fin.val (eHouse.injective heq)
        change (N + r₁.val) - N = (N + r₂.val) - N at hval
        exact congrArg p1Agent (Fin.ext (by omega))
      · exfalso
        have hval := congrArg Fin.val heq
        simp only [eHouse, dummyH] at hval
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        change (N + r₁.val) - N = M + _ at hval
        have := r₁.isLt; omega
      · exfalso
        have hval := congrArg Fin.val heq
        simp only [eHouse, dummyH] at hval
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2
        change M + _ = (N + r₂.val) - N at hval
        have := r₂.isLt; omega
      · exact congrArg Subtype.val (eRem.injective (dummyH.injective heq))
    refine ⟨φ, hφ_inj, ?_⟩
    -- Every envious agent corresponds to a vertex in `S`
    have henvy_le : envy x.graph x.prefs φ ≤ S.card := by
      have hsub : Finset.univ.filter (IsEnvious x.graph x.prefs φ) ⊆
          S.image (fun v : Fin N₀ =>
            (⟨v.val, by change v.val < N + 2 * M; omega⟩ : Fin x.numAgents)) := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isEnvious_iff] at ha
        obtain ⟨_, a', hadj, ha'_pref⟩ := ha
        have ha'_in : a' ∈ assignedA := by
          by_contra hnot
          have hφa' : φ a' = dummyH (eRem ⟨a', hnot⟩) := by simp only [φ, hnot, ↓reduceDIte]
          rw [hφa'] at ha'_pref
          exact hdummy_not_pref _ (by change M ≤ M + _; omega) a ha'_pref
        obtain ⟨r, hrES, rfl⟩ := Finset.mem_image.mp ha'_in
        have hφr : φ (p1Agent r) = eHouse r := by
          simp only [φ, ha'_in, ↓reduceDIte]
          congr 1; apply Fin.ext; change (N + r.val) - N = r.val; omega
        rw [hφr] at ha'_pref
        have haV : a.val < N := by
          rw [hadj_iff] at hadj
          have : N ≤ (p1Agent r).val := by change N ≤ N + r.val; omega
          omega
        rw [hpref_V a haV] at ha'_pref
        obtain ⟨r', hr', hdisj⟩ := ha'_pref
        have hreq : r' = r := eHouse.injective hr'.symm
        subst hreq
        have hr_mem := (Finset.mem_filter.mp hrES).2
        rw [Finset.mem_image]
        rcases hdisj with h1 | h2
        · exact ⟨(E[r'.val]'r'.isLt).1, hr_mem.1, Fin.ext h1⟩
        · exact ⟨(E[r'.val]'r'.isLt).2, hr_mem.2, Fin.ext h2⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact henvy_le.trans_eq hS_card

/-! ## Polynomial-Time Reduction from `Cslib.Complexity.Clique` (`thm:vc-bip`) -/

/-- Fixed trivial YES instance for Theorem 8 (`n = 1, m = 1`, `L = ∅`, `|L| = 0 ≤ 1^ε`,
target 0). -/
@[expose] def trivialYesVcBip : OHAANDecisionInstance where
  inst :=
    { numAgents := 1
      numHouses := 1
      adj := fun _ _ => false
      adj_symm := fun _ _ => rfl
      adj_loopless := fun _ => rfl
      pref := fun _ _ => false }
  target := 0

/-- Fixed trivial NO instance for Theorem 8 (`K_{1, 1}`, 2 agents both preferring house 0, 2 houses,
target 0, `L = {0}`, `|L| = 1 ≤ 2^ε`, each house preferred by `≤ 2 ≤ 4` agents). -/
@[expose] def trivialNoVcBip : OHAANDecisionInstance where
  inst :=
    { numAgents := 2
      numHouses := 2
      adj := fun u v => decide (u ≠ v)
      adj_symm := fun u v => by by_cases h : u = v <;> simp [h, ne_comm]
      adj_loopless := fun u => by simp
      pref := fun _ h => decide (h.val = 0) }
  target := 0

private theorem trivialYesVcBip_spec {ε : ℝ} (_hε0 : 0 < ε) :
    trivialYesVcBip ∈ OHAANRestricted (fun x =>
      (∃ L R, IsCompleteBipartiteWith x.graph L R ∧ (L.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε) ∧
      ∀ h, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 4) := by
  refine ⟨⟨⟨∅, Finset.univ, ⟨Finset.disjoint_empty_left _, Finset.empty_union _, fun u v => ?_⟩,
      ?_⟩, fun h => ?_⟩, ?_⟩
  · change false = true ↔ (u ∈ (∅ : Finset _) ∧ v ∈ Finset.univ) ∨
      (u ∈ Finset.univ ∧ v ∈ (∅ : Finset _))
    simp
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · have hempty : (Finset.univ.filter fun a => h ∈ trivialYesVcBip.inst.prefs a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hp
      rw [GHAInstance.mem_prefs_iff] at hp
      exact Bool.false_ne_true hp
    rw [hempty]; simp
  · let φ : Fin trivialYesVcBip.inst.numAgents → Fin trivialYesVcBip.inst.numHouses :=
      fun a => ⟨a.val, a.isLt⟩
    refine ⟨φ, fun a b h => Fin.ext (Fin.mk.inj h), ?_⟩
    have hzero : envy trivialYesVcBip.inst.graph trivialYesVcBip.inst.prefs φ = 0 := by
      rw [← isZeroEnvy_iff_envy_eq_zero]
      intro a; ext a'
      simp only [envySet_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hadj, _⟩
      exact Bool.false_ne_true hadj
    change envy trivialYesVcBip.inst.graph trivialYesVcBip.inst.prefs φ ≤ 0
    omega

private theorem trivialNoVcBip_not_mem {ε : ℝ} :
    trivialNoVcBip ∉ OHAANRestricted (fun x =>
      (∃ L R, IsCompleteBipartiteWith x.graph L R ∧ (L.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε) ∧
      ∀ h, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 4) := by
  rintro ⟨_, φ, hφ, henvy⟩
  change envy trivialNoVcBip.inst.graph trivialNoVcBip.inst.prefs φ ≤ 0 at henvy
  have hzero : envy trivialNoVcBip.inst.graph trivialNoVcBip.inst.prefs φ = 0 :=
    Nat.le_zero.mp henvy
  rw [← isZeroEnvy_iff_envy_eq_zero] at hzero
  have hbij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ
  obtain ⟨a, ha⟩ := hbij.2 ⟨0, by decide⟩
  let b : Fin trivialNoVcBip.inst.numAgents := ⟨1 - a.val, by have := a.isLt; change _ < 2; omega⟩
  have hab : b ≠ a := by
    intro h; have hv := congrArg Fin.val h; have haLt : a.val < 2 := a.isLt
    change 1 - a.val = a.val at hv; omega
  have hφb : φ b ≠ ⟨0, by decide⟩ := fun h => hab (hφ (h.trans ha.symm))
  have hmem : a ∈ envySet trivialNoVcBip.inst.graph trivialNoVcBip.inst.prefs φ b := by
    rw [envySet_eq_filter, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · change decide (b ≠ a) = true; simp [hab]
    · intro hp; rw [GHAInstance.mem_prefs_iff] at hp
      exact hφb (Fin.ext (decide_eq_true_eq.mp hp))
    · rw [GHAInstance.mem_prefs_iff]; change decide ((φ a).val = 0) = true; rw [ha]; rfl
  rw [hzero b] at hmem
  exact Finset.notMem_empty _ hmem

/-- Polynomial-time reduction from `Clique` to `OHAAN` for Theorem 8 (`thm:vc-bip`). -/
@[expose] def cliqueToVcBip (c : ℕ) (x : CliqueInstance) : OHAANDecisionInstance :=
  let N₀ := x.graph.distinctVertices.length
  let M := (canonicalEdgeList (graphOnFin x.graph)).length
  if x.m = 0 then trivialYesVcBip
  else if x.m = 1 then if 1 ≤ N₀ then trivialYesVcBip else trivialNoVcBip
  else if x.m.choose 2 ≤ M then ⟨vcBipInstance (graphOnFin x.graph) c x.m, x.m⟩
  else trivialNoVcBip

/-- Raw polynomial-time version of `cliqueToVcBip`. -/
@[expose] def cliqueToVcBipRaw (c : ℕ) (x : CliqueInstance) : GHAInstance.RawGHA × ℕ :=
  let vs := x.graph.distinctVertices
  let N₀ := vs.length
  let E : List (ℕ × ℕ) :=
    (List.range N₀).flatMap fun u =>
      ((List.range N₀).filter fun v =>
        decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v => (u, v)
  let M := E.length
  if decide (x.m = 0) then (trivialYesVcBip.inst.toRaw, 0)
  else if decide (x.m = 1) then
    if decide (1 ≤ N₀) then (trivialYesVcBip.inst.toRaw, 0) else (trivialNoVcBip.inst.toRaw, 0)
  else if decide ((x.m * (x.m - 1)) / 2 ≤ M) then
    let N := N₀ + (2 * M) ^ c
    let n := N + 2 * M
    let m := M + (n - min ((x.m * (x.m - 1)) / 2) n)
    let adjB : List Bool :=
      (List.range n).flatMap fun u =>
        (List.range n).map fun v =>
          (decide (u < N) && decide (N ≤ v)) || (decide (v < N) && decide (N ≤ u))
    let prefB : List Bool :=
      (List.range n).flatMap fun a =>
        (List.range m).map fun h =>
          if decide (h < M) then
            if decide (a < N) then
              let e := E.getD h (0, 0)
              decide (e.1 = a) || decide (e.2 = a)
            else if decide (a < N + M) then decide (a - N = h)
            else decide (a - (N + M) = h)
          else false
    (((n, m), (adjB, prefB)), x.m)
  else (trivialNoVcBip.inst.toRaw, 0)

private theorem cliqueToVcBipRaw_eq (c : ℕ) (x : CliqueInstance) :
    cliqueToVcBipRaw c x = ((cliqueToVcBip c x).inst.toRaw, (cliqueToVcBip c x).target) := by
  have hE_eq :
      ((List.range x.graph.distinctVertices.length).flatMap fun u =>
        ((List.range x.graph.distinctVertices.length).filter fun v =>
          decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
            (x.graph.distinctVertices.getD v 0)).map fun v => (u, v)) =
      (canonicalEdgeList (graphOnFin x.graph)).map fun p => (p.1.val, p.2.val) := by
    rw [canonicalEdgeList_eq]
    rw [range_eq_map_finRange', List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun u _ => ?_
    rw [List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun v _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ u.isLt,
      List.getD_eq_getElem _ _ v.isLt, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  have hM_eq : ((List.range x.graph.distinctVertices.length).flatMap fun u =>
      ((List.range x.graph.distinctVertices.length).filter fun v =>
        decide (u < v) && x.graph.adjBool (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).map fun v => (u, v)).length =
      (canonicalEdgeList (graphOnFin x.graph)).length := by
    rw [hE_eq, List.length_map]
  unfold cliqueToVcBipRaw cliqueToVcBip
  dsimp only
  simp only [Nat.choose_two_right, decide_eq_true_eq]
  rw [hM_eq]
  split_ifs with h0 h1 h1N hch
  · rfl
  · rfl
  · rfl
  · have hmin : min (x.m * (x.m - 1) / 2)
        (x.graph.distinctVertices.length +
          (2 * (canonicalEdgeList (graphOnFin x.graph)).length) ^ c +
          2 * (canonicalEdgeList (graphOnFin x.graph)).length) =
        x.m * (x.m - 1) / 2 := Nat.min_eq_left (by omega)
    simp only [Prod.mk.injEq, GHAInstance.toRaw_eq, vcBipInstance, Nat.choose_two_right, hmin,
      true_and, and_true]
    refine ⟨?_, ?_⟩
    · rw [GHAInstance.adjBits_eq]
      rw [range_eq_map_finRange', List.flatMap_map]
      refine List.flatMap_congr fun u _ => ?_
      rw [List.map_map]
      rfl
    · rw [GHAInstance.prefBits_eq]
      rw [hE_eq, ← Nat.choose_two_right]
      simp only [range_eq_map_finRange', List.flatMap_map, List.map_map]
      refine List.flatMap_congr fun a _ => List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply]
      split_ifs with hh h1' h2'
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hh), List.getElem_map]
        simp [Bool.decide_or]
      · rfl
      · rfl
      · rfl
  · rfl

/-- `cliqueToVcBip c` is computable in polynomial time for any constant `c`. -/
theorem computableInPolyTime_cliqueToVcBip (c : ℕ) :
    ComputableInPolyTime (cliqueToVcBip c) encCliqueInstance encOHAANDecision := by
  have hraw : ComputableInPolyTime (cliqueToVcBipRaw c) encCliqueInstance
      (encPair GHAInstance.encRawGHA encNat) := by
    let edgeListFn : CliqueInstance → List (ℕ × ℕ) := fun x =>
      let vs := x.graph.distinctVertices
      let N₀ := vs.length
      (List.range N₀).flatMap fun u =>
        ((List.range N₀).filter fun v =>
          decide (u < v) && x.graph.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v => (u, v)
    have hE_poly : ComputableInPolyTime edgeListFn encCliqueInstance
        (encList (encPair encUnary encUnary)) := by
      unfold edgeListFn
      have hN₀ : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
          encCliqueInstance encUnary := by fun_prop
      have hinner : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ =>
            ((List.range p.1.graph.distinctVertices.length).filter fun v =>
              decide (p.2 < v) &&
                p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                  (p.1.graph.distinctVertices.getD v 0)).map fun v => (p.2, v))
          (encPair encCliqueInstance encUnary) (encList (encPair encUnary encUnary)) := by
        let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
        have hlt : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × ℕ => decide (q.1.2 < q.2)) encQ encBool := by fun_prop
        have hG : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1.graph)
            encQ encGraph := by fun_prop
        have hvs : ComputableInPolyTime
            (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices)
            encQ (encList encNat) := by fun_prop
        have hgetu := ComputableInPolyTime.listGetDWithInput hvs
          (by fun_prop : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
            encQ encUnary) 0
        have hgetv := ComputableInPolyTime.listGetDWithInput hvs
          (by fun_prop : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
            encQ encUnary) 0
        have hadj := Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG hgetu hgetv
        have hpred := ComputableInPolyTime.bool_and' hlt hadj
        have hfilt := ComputableInPolyTime.filterWithInput
          (test := fun (p : CliqueInstance × ℕ) (v : ℕ) =>
            decide (p.2 < v) &&
              p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
                (p.1.graph.distinctVertices.getD v 0))
          (hlist := ComputableInPolyTime.range.comp
            (hN₀.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)))
          hpred
        exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN₀) hinner
    have hM_u : ComputableInPolyTime (fun x : CliqueInstance => (edgeListFn x).length)
        encCliqueInstance encUnary :=
      (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp hE_poly
    have hN₀_u : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
        encCliqueInstance encUnary := by fun_prop
    have h2M_pow : ComputableInPolyTime (fun x : CliqueInstance => (2 * (edgeListFn x).length) ^ c)
        encCliqueInstance encUnary :=
      (computableInPolyTime_unary_pow_const c).comp
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hM_u))
    have hN_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c)
        encCliqueInstance encUnary := ComputableInPolyTime.unary_add.comp (hN₀_u.prod h2M_pow)
    have hn_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c +
            2 * (edgeListFn x).length) encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hN_u.prod (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hM_u)))
    have hch_bin : ComputableInPolyTime (fun x : CliqueInstance => (x.m * (x.m - 1)) / 2)
        encCliqueInstance encNat := by fun_prop
    have hch_cap : ComputableInPolyTime
        (fun x : CliqueInstance =>
          min ((x.m * (x.m - 1)) / 2)
            (x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c +
              2 * (edgeListFn x).length)) encCliqueInstance encUnary := by
      have h1 := ComputableInPolyTime.binary_min_unary.comp (hn_u.prod hch_bin)
      convert h1 using 1; funext x; exact Nat.min_comm _ _
    have hm_u : ComputableInPolyTime
        (fun x : CliqueInstance =>
          (edgeListFn x).length +
            ((x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c +
              2 * (edgeListFn x).length) -
              min ((x.m * (x.m - 1)) / 2)
                (x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c +
                  2 * (edgeListFn x).length)))
        encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_add.comp
        (hM_u.prod (ComputableInPolyTime.unary_sub.comp (hn_u.prod hch_cap)))
    have hadjB : ComputableInPolyTime (fun x : CliqueInstance =>
        let N := x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c
        let n := N + 2 * (edgeListFn x).length
        (List.range n).flatMap fun u =>
          (List.range n).map fun v =>
            (decide (u < N) && decide (N ≤ v)) || (decide (v < N) && decide (N ≤ u)))
        encCliqueInstance encBits := by
      have hlist : ComputableInPolyTime (fun x : CliqueInstance =>
          let N := x.graph.distinctVertices.length + (2 * (edgeListFn x).length) ^ c
          let n := N + 2 * (edgeListFn x).length
          (List.range n).flatMap fun u =>
            (List.range n).map fun v =>
              (decide (u < N) && decide (N ≤ v)) || (decide (v < N) && decide (N ≤ u)))
          encCliqueInstance (encList encBool) := by
        have hrow : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
            let N := p.1.graph.distinctVertices.length + (2 * (edgeListFn p.1).length) ^ c
            (List.range (N + 2 * (edgeListFn p.1).length)).map fun v =>
              (decide (p.2 < N) && decide (N ≤ v)) || (decide (v < N) && decide (N ≤ p.2)))
            (encPair encCliqueInstance encUnary) (encList encBool) := by
          have hr := ComputableInPolyTime.range.comp
            (hn_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
          refine ComputableInPolyTime.mapWithInput hr ?_
          let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
          have hqN : ComputableInPolyTime
              (fun q : (CliqueInstance × ℕ) × ℕ =>
                q.1.1.graph.distinctVertices.length + (2 * (edgeListFn q.1.1).length) ^ c)
              encQ encUnary := hN_u.comp (by fun_prop)
          have hqu : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
              encQ encUnary := by fun_prop
          have hqv : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
              encQ encUnary := by fun_prop
          exact ComputableInPolyTime.bool_or'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.unary_lt.comp (hqu.prod hqN))
              (ComputableInPolyTime.unary_le.comp (hqN.prod hqv)))
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.unary_lt.comp (hqv.prod hqN))
              (ComputableInPolyTime.unary_le.comp (hqN.prod hqu)))
        exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) hrow
      exact (bits_encList_polyTime encBool).2.comp hlist
    have hprefB : ComputableInPolyTime (fun x : CliqueInstance =>
        let E := edgeListFn x
        let M := E.length
        let N := x.graph.distinctVertices.length + (2 * M) ^ c
        let n := N + 2 * M
        let m := M + (n - min ((x.m * (x.m - 1)) / 2) n)
        (List.range n).flatMap fun a =>
          (List.range m).map fun h =>
            if decide (h < M) then
              if decide (a < N) then
                let e := E.getD h (0, 0)
                decide (e.1 = a) || decide (e.2 = a)
              else if decide (a < N + M) then decide (a - N = h)
              else decide (a - (N + M) = h)
            else false)
        encCliqueInstance encBits := by
      have hlist : ComputableInPolyTime (fun x : CliqueInstance =>
          let E := edgeListFn x
          let M := E.length
          let N := x.graph.distinctVertices.length + (2 * M) ^ c
          let n := N + 2 * M
          let m := M + (n - min ((x.m * (x.m - 1)) / 2) n)
          (List.range n).flatMap fun a =>
            (List.range m).map fun h =>
              if decide (h < M) then
                if decide (a < N) then
                  let e := E.getD h (0, 0)
                  decide (e.1 = a) || decide (e.2 = a)
                else if decide (a < N + M) then decide (a - N = h)
                else decide (a - (N + M) = h)
              else false)
          encCliqueInstance (encList encBool) := by
        have hrow : ComputableInPolyTime (fun p : CliqueInstance × ℕ =>
            let E := edgeListFn p.1
            let M := E.length
            let N := p.1.graph.distinctVertices.length + (2 * M) ^ c
            let n := N + 2 * M
            let m := M + (n - min ((p.1.m * (p.1.m - 1)) / 2) n)
            (List.range m).map fun h =>
              if decide (h < M) then
                if decide (p.2 < N) then
                  let e := E.getD h (0, 0)
                  decide (e.1 = p.2) || decide (e.2 = p.2)
                else if decide (p.2 < N + M) then decide (p.2 - N = h)
                else decide (p.2 - (N + M) = h)
              else false)
            (encPair encCliqueInstance encUnary) (encList encBool) := by
          have hr := ComputableInPolyTime.range.comp
            (hm_u.comp (ComputableInPolyTime.fst encCliqueInstance encUnary))
          refine ComputableInPolyTime.mapWithInput hr ?_
          let encQ := encPair (encPair encCliqueInstance encUnary) encUnary
          have hqx : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.1)
              encQ encCliqueInstance := by fun_prop
          have hqa : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.1.2)
              encQ encUnary := by fun_prop
          have hqh : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ => q.2)
              encQ encUnary := by fun_prop
          have hqE := hE_poly.comp hqx
          have hqM := hM_u.comp hqx
          have hqN := hN_u.comp hqx
          have hqNM := ComputableInPolyTime.unary_add.comp (hqN.prod hqM)
          have hqe := ComputableInPolyTime.listGetDWithInput hqE hqh (0, 0)
          have hqe1 := (ComputableInPolyTime.fst encUnary encUnary).comp hqe
          have hqe2 := (ComputableInPolyTime.snd encUnary encUnary).comp hqe
          have hc1 := ComputableInPolyTime.unary_lt.comp (hqh.prod hqM)
          have hc2 := ComputableInPolyTime.unary_lt.comp (hqa.prod hqN)
          have hc3 := ComputableInPolyTime.unary_lt.comp (hqa.prod hqNM)
          have hb1 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
              decide (((edgeListFn q.1.1).getD q.2 (0, 0)).1 = q.1.2) ||
              decide (((edgeListFn q.1.1).getD q.2 (0, 0)).2 = q.1.2)) encQ encBool := by
            have h := ComputableInPolyTime.bool_or'
              (ComputableInPolyTime.unary_beq hqe1 hqa)
              (ComputableInPolyTime.unary_beq hqe2 hqa)
            convert h using 1
            funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
          have hb2 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
              decide (q.1.2 - (q.1.1.graph.distinctVertices.length +
                (2 * (edgeListFn q.1.1).length) ^ c) = q.2)) encQ encBool := by
            have h := ComputableInPolyTime.unary_beq
              (ComputableInPolyTime.unary_sub.comp (hqa.prod hqN)) hqh
            convert h using 1
            funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
          have hb3 : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × ℕ =>
              decide (q.1.2 - (q.1.1.graph.distinctVertices.length +
                (2 * (edgeListFn q.1.1).length) ^ c + (edgeListFn q.1.1).length) = q.2))
              encQ encBool := by
            have h := ComputableInPolyTime.unary_beq
              (ComputableInPolyTime.unary_sub.comp (hqa.prod hqNM)) hqh
            convert h using 1
            funext q; rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
          exact hc1.ite (hc2.ite hb1 (hc3.ite hb2 hb3)) (ComputableInPolyTime.const false)
        exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn_u) hrow
      exact (bits_encList_polyTime encBool).2.comp hlist
    have hmain : ComputableInPolyTime (fun x : CliqueInstance =>
        let E := edgeListFn x
        let M := E.length
        let N := x.graph.distinctVertices.length + (2 * M) ^ c
        let n := N + 2 * M
        let m := M + (n - min ((x.m * (x.m - 1)) / 2) n)
        let adjB : List Bool :=
          (List.range n).flatMap fun u =>
            (List.range n).map fun v =>
              (decide (u < N) && decide (N ≤ v)) || (decide (v < N) && decide (N ≤ u))
        let prefB : List Bool :=
          (List.range n).flatMap fun a =>
            (List.range m).map fun h =>
              if decide (h < M) then
                if decide (a < N) then
                  let e := E.getD h (0, 0)
                  decide (e.1 = a) || decide (e.2 = a)
                else if decide (a < N + M) then decide (a - N = h)
                else decide (a - (N + M) = h)
              else false
        (((n, m), (adjB, prefB)), x.m))
        encCliqueInstance (encPair GHAInstance.encRawGHA encNat) :=
      ((hn_u.prod hm_u).prod (hadjB.prod hprefB)).prod (by fun_prop)
    unfold cliqueToVcBipRaw
    have hcond0 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 0))
        encCliqueInstance encBool := by fun_prop
    have hcond1 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 1))
        encCliqueInstance encBool := by fun_prop
    have hcond1N : ComputableInPolyTime
        (fun x : CliqueInstance => decide (1 ≤ x.graph.distinctVertices.length))
        encCliqueInstance encBool := by fun_prop
    have hM_bin : ComputableInPolyTime (fun x : CliqueInstance => (edgeListFn x).length)
        encCliqueInstance encNat := ComputableInPolyTime.unary_to_binary.comp hM_u
    have hcondM : ComputableInPolyTime
        (fun x : CliqueInstance => decide ((x.m * (x.m - 1)) / 2 ≤ (edgeListFn x).length))
        encCliqueInstance encBool :=
      ComputableInPolyTime.binary_le.comp (hch_bin.prod hM_bin)
    exact hcond0.ite (ComputableInPolyTime.const _)
      (hcond1.ite (hcond1N.ite (ComputableInPolyTime.const _) (ComputableInPolyTime.const _))
        (hcondM.ite hmain (ComputableInPolyTime.const _)))
  exact computableInPolyTime_of_enc_eq hraw fun x => by
    rw [cliqueToVcBipRaw_eq c x]; rfl

/-- Correctness of `cliqueToVcBip ⌈1 / ε⌉₊`. -/
theorem cliqueToVcBip_mem_iff {ε : ℝ} (hε0 : 0 < ε) (x : CliqueInstance) :
    x ∈ Clique ↔
      cliqueToVcBip ⌈1 / ε⌉₊ x ∈ OHAANRestricted (fun y =>
        (∃ L R, IsCompleteBipartiteWith y.graph L R ∧ (L.card : ℝ) ≤ (y.numAgents : ℝ) ^ ε) ∧
        ∀ h, (Finset.univ.filter fun a => h ∈ y.prefs a).card ≤ 4) := by
  rw [mem_Clique_iff_graphOnFin]
  unfold cliqueToVcBip
  dsimp only
  split_ifs with h0 h1 h1N hM
  · rw [h0]
    exact ⟨fun _ => trivialYesVcBip_spec hε0, fun _ => ⟨∅, by simp⟩⟩
  · rw [h1]
    refine ⟨fun _ => trivialYesVcBip_spec hε0, fun _ => ?_⟩
    exact ⟨{⟨0, by omega⟩}, by simp [SimpleGraph.IsClique], Finset.card_singleton _⟩
  · rw [h1]
    constructor
    · rintro ⟨S, _, hcard⟩
      have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
    · exact fun h => absurd h trivialNoVcBip_not_mem
  · have hk2 : 2 ≤ x.m := by omega
    rw [← vcBipInstance_mem_OHAAN_iff (graphOnFin x.graph) ⌈1 / ε⌉₊ x.m hk2 hM]
    exact ⟨fun h => ⟨⟨vcBipInstance_isCompleteBipartite_smallPart (graphOnFin x.graph) hε0 x.m,
        vcBipInstance_housePref_le_four (graphOnFin x.graph) ⌈1 / ε⌉₊ x.m⟩, h⟩,
      fun h => h.2⟩
  · constructor
    · rintro ⟨S, hcl, hcard⟩
      exfalso; apply hM
      have hint := (card_internal_edges_le_choose (graphOnFin x.graph) S).2.mpr hcl
      rw [hcard] at hint
      have hle : ((canonicalEdgeList (graphOnFin x.graph)).toFinset.filter fun e =>
          e.1 ∈ S ∧ e.2 ∈ S).card ≤ (canonicalEdgeList (graphOnFin x.graph)).length :=
        (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
      omega
    · exact fun h => absurd h trivialNoVcBip_not_mem

/-- **Theorem 8 (`thm:vc-bip`, `vc.tex:95`)**: For any constant `ε ∈ (0, 1)`, **OHAAN** is
`NP`-hard even when `G_A` is a complete bipartite graph with one part of size at most `n ^ ε`
and every house is preferred by at most four agents. -/
theorem thm_vc_bip {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    NPHard encOHAANDecision (OHAANRestricted fun x =>
      (∃ L R, IsCompleteBipartiteWith x.graph L R ∧ (L.card : ℝ) ≤ (x.numAgents : ℝ) ^ ε) ∧
      ∀ h, (Finset.univ.filter fun a => h ∈ x.prefs a).card ≤ 4) :=
  Clique_npHard.trans
    ⟨cliqueToVcBip ⌈1 / ε⌉₊, computableInPolyTime_cliqueToVcBip ⌈1 / ε⌉₊,
      cliqueToVcBip_mem_iff hε0⟩

end Papers.arxiv_2505_00296
