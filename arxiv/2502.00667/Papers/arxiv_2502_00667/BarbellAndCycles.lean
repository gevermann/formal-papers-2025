module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.SpidersAndCycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Barbell Graph Versus Cycles in the Rainbow-Forbidden Preorder

Formalizes the barbell-vs-cycle theorem and supporting claims in Section 4.2 of `arXiv:2502.00667`:
- Claim `\label{few_edges}` (`barbell_cycle_at_most_one_high_color`): for a rainbow barbell-free
  complete graph containing a rainbow $C_k$ ($k \ge 6$), each cycle vertex sends at most one
  color outside the cycle's induced color set to vertices outside the cycle;
- Claim `\label{preferred_pair}` (`IsDistantPair`, `exists_distant_pair_avoiding_color`): for
  $k \ge 6$ and any injective coloring of $C_k$ plus one distinguished color $b_2$, there exists a
  distant pair $(i, j)$ whose four incident cycle-edge colors avoid $b_2$;
- Theorem `\label{barbell_cycles}`: $B \le C_k$ for every $k \ge 6$
  (`rainbowPreorder_barbellGraph_cycleGraph`) and $B \not\le C_k$ for $3 \le k \le 5$
  (`not_rainbowPreorder_barbellGraph_cycleGraph_of_le_five`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.barbell_cycle_at_most_one_high_color`
- `Papers.arxiv_2502_00667.IsDistantPair`,
  `Papers.arxiv_2502_00667.exists_distant_pair_avoiding_color`
- `Papers.arxiv_2502_00667.rainbowPreorder_barbellGraph_cycleGraph`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_barbellGraph_cycleGraph_of_le_five`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 4.2
(lines 1565–1782): Theorem `\label{barbell_cycles}` with Claims `\label{few_edges}` and
`\label{preferred_pair}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

private lemma topGet_comm {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (huv : u ≠ v) (hvu : v ≠ u) : C.get u v huv = C.get v u hvu :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma topGet_congr {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

private lemma topGet_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := (topGet_congr C h₁ h₂ hu hv).trans hc

private lemma topGet_swap_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = v₂) (hv : v₁ = u₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := by subst hu; subst hv; exact (topGet_comm C h₁ h₂).trans hc

private lemma false_of_barbell {V K : Type*} (C : TopEdgeLabeling V K)
    (hfree : C.IsRainbowFree barbellGraph) {u v a₀ a₁ b₀ b₁ : V} {c₀ c₁ c₂ c₃ c₄ : K}
    (huv : u ≠ v) (hua₀ : u ≠ a₀) (hua₁ : u ≠ a₁) (hub₀ : u ≠ b₀) (hub₁ : u ≠ b₁)
    (hva₀ : v ≠ a₀) (hva₁ : v ≠ a₁) (hvb₀ : v ≠ b₀) (hvb₁ : v ≠ b₁) (ha₀₁ : a₀ ≠ a₁)
    (ha₀b₀ : a₀ ≠ b₀) (ha₀b₁ : a₀ ≠ b₁) (ha₁b₀ : a₁ ≠ b₀) (ha₁b₁ : a₁ ≠ b₁) (hb₀₁ : b₀ ≠ b₁)
    (hc0 : C.get u v huv = c₀) (hc1 : C.get u a₀ hua₀ = c₁) (hc2 : C.get u a₁ hua₁ = c₂)
    (hc3 : C.get v b₀ hvb₀ = c₃) (hc4 : C.get v b₁ hvb₁ = c₄)
    (hne01 : c₀ ≠ c₁) (hne02 : c₀ ≠ c₂) (hne03 : c₀ ≠ c₃) (hne04 : c₀ ≠ c₄) (hne12 : c₁ ≠ c₂)
    (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄) (hne23 : c₂ ≠ c₃) (hne24 : c₂ ≠ c₄) (hne34 : c₃ ≠ c₄) :
    False := by
  let g := copyBarbellGraph (G := (⊤ : SimpleGraph V)) huv hua₀ hua₁ hub₀ hub₁
    hva₀ hva₁ hvb₀ hvb₁ ha₀₁ ha₀b₀ ha₀b₁ ha₁b₀ ha₁b₁ hb₀₁ huv hua₀ hua₁ hvb₀ hvb₁
  have hgu : g (.inl none) = u := copyBarbellGraph_inl_none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hga0 : g (.inl (some 0)) = a₀ :=
    copyBarbellGraph_inl_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hga1 : g (.inl (some 1)) = a₁ :=
    copyBarbellGraph_inl_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hgv : g (.inr none) = v := copyBarbellGraph_inr_none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hgb0 : g (.inr (some 0)) = b₀ :=
    copyBarbellGraph_inr_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hgb1 : g (.inr (some 1)) = b₁ :=
    copyBarbellGraph_inr_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine hfree g (isRainbowCopy_of_five_edges C g (s₁ := s(.inl none, .inr none))
    (s₂ := s(.inl none, .inl (some 0))) (s₃ := s(.inl none, .inl (some 1)))
    (s₄ := s(.inr none, .inr (some 0))) (s₅ := s(.inr none, .inr (some 1))) ?_
    hne01 hne02 hne03 hne04 hne12 hne13 hne14 hne23 hne24 hne34)
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
  change barbellGraph.Adj x y at hs
  change _ ∧ C.get (g x) (g y) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ huv hgu hgv hc0⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ huv hgv hgu hc0⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ hua₀ hgu hga0 hc1⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ hua₀ hga0 hgu hc1⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ hua₁ hgu hga1 hc2⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ hua₁ hga1 hgu hc2⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ hvb₀ hgv hgb0 hc3⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ hvb₀ hgb0 hgv hc3⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, topGet_eq C _ hvb₁ hgv hgb1 hc4⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, topGet_swap_eq C _ hvb₁ hgb1 hgv hc4⟩)))

/-- In any rainbow `barbellGraph`-free complete graph `C` containing a rainbow cycle
`f : Copy (cycleGraph k) ⊤` of length $k \ge 6$, for each cycle vertex `f i`, at most one color
outside the set of colors realized on the complete subgraph induced by `Set.range f` appears on
edges joining `f i` to vertices outside `Set.range f`. -/
theorem barbell_cycle_at_most_one_high_color {V K : Type*} {k : ℕ} (hk : 6 ≤ k)
    (C : TopEdgeLabeling V K) (hfree : C.IsRainbowFree barbellGraph)
    (f : Copy (cycleGraph k) (⊤ : SimpleGraph V)) (hf : C.IsRainbowGraphCopy f)
    (i : Fin k) {u v : V} (hu : u ∉ Set.range f) (hv : v ∉ Set.range f)
    (hiu : f i ≠ u) (hiv : f i ≠ v)
    (hcu : C.get (f i) u hiu ∉
      {c : K | ∃ (a b : Fin k) (hab : f a ≠ f b), C.get (f a) (f b) hab = c})
    (hcv : C.get (f i) v hiv ∉
      {c : K | ∃ (a b : Fin k) (hab : f a ≠ f b), C.get (f a) (f b) hab = c}) :
    C.get (f i) u hiu = C.get (f i) v hiv := by
  by_contra hc_ne
  have huv : u ≠ v := fun h ↦ hc_ne (by subst h; rfl)
  have hk3 : 3 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let low : Set K := cycleChordColors C f
  have hcu_low : C.get (f i) u hiu ∉ low := fun h ↦ hcu ((mem_cycleChordColors_iff C f).mp h)
  have hcv_low : C.get (f i) v hiv ∉ low := fun h ↦ hcv ((mem_cycleChordColors_iff C f).mp h)
  let vne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_vne hk1 f hpq h1 h2
  let cne {p q : ℤ} (hpq : p ≠ q := by omega) (h1 : -(k : ℤ) < p - q := by omega)
      (h2 : p - q < (k : ℤ) := by omega) := cyc_cne hk3 C f hf hpq h1 h2
  let out (p : ℤ) {y : V} (hy : y ∉ Set.range f) := cyc_out_ne hk1 f p hy
  let n : ℤ := i.val
  have hnu : C.get (f (cycIdx hk1 n)) u (out n hu) = C.get (f i) u hiu :=
    topGet_congr C _ _ (congrArg f (cycIdx_coe hk1 i)) rfl
  have hnv : C.get (f (cycIdx hk1 n)) v (out n hv) = C.get (f i) v hiv :=
    topGet_congr C _ _ (congrArg f (cycIdx_coe hk1 i)) rfl
  have hm : ∀ p : ℤ, cycEdgeColor hk3 C f p ∈ low := cycEdgeColor_mem_cycleChordColors hk3 C f
  let cdiag := C.get (f (cycIdx hk1 (n + 1))) (f (cycIdx hk1 (n - 1))) vne
  have hcdiag_low : cdiag ∈ low :=
    (mem_cycleChordColors_iff C f).mpr ⟨cycIdx hk1 (n + 1), cycIdx hk1 (n - 1), vne, rfl⟩
  have hdiag_or : cdiag = cycEdgeColor hk3 C f n ∨ cdiag = cycEdgeColor hk3 C f (n + 1) := by
    by_contra hnot; push Not at hnot
    exact false_of_barbell C hfree vne (out n hu) (out n hv) vne vne
      (out (n + 1) hu) (out (n + 1) hv) vne vne huv (out (n + 2) hu).symm (out (n - 1) hu).symm
      (out (n + 2) hv).symm (out (n - 1) hv).symm vne
      (cycEdgeColor_get_fwd hk3 C f n (n + 1) _) hnu hnv
      (cycEdgeColor_get_fwd hk3 C f (n + 1) (n + 2) _) rfl
      (ne_of_mem_of_not_mem (hm n) hcu_low) (ne_of_mem_of_not_mem (hm n) hcv_low) cne
      hnot.1.symm hc_ne (ne_of_mem_of_not_mem (hm (n + 1)) hcu_low).symm
      (ne_of_mem_of_not_mem hcdiag_low hcu_low).symm
      (ne_of_mem_of_not_mem (hm (n + 1)) hcv_low).symm
      (ne_of_mem_of_not_mem hcdiag_low hcv_low).symm hnot.2.symm
  have hne_m1 : cdiag ≠ cycEdgeColor hk3 C f (n - 1) := by
    rcases hdiag_or with h | h <;> exact h ▸ cne
  have hne_m2 : cdiag ≠ cycEdgeColor hk3 C f (n - 2) := by
    rcases hdiag_or with h | h <;> exact h ▸ cne
  exact false_of_barbell C hfree vne (out n hu) (out n hv) vne vne
    (out (n - 1) hu) (out (n - 1) hv) vne vne huv (out (n - 2) hu).symm (out (n + 1) hu).symm
    (out (n - 2) hv).symm (out (n + 1) hv).symm vne
    (cycEdgeColor_get_bwd hk3 C f n (n - 1) _) hnu hnv
    (cycEdgeColor_get_bwd hk3 C f (n - 1) (n - 2) _) (topGet_comm C vne vne)
    (ne_of_mem_of_not_mem (hm (n - 1)) hcu_low) (ne_of_mem_of_not_mem (hm (n - 1)) hcv_low) cne
    hne_m1.symm hc_ne (ne_of_mem_of_not_mem (hm (n - 2)) hcu_low).symm
    (ne_of_mem_of_not_mem hcdiag_low hcu_low).symm
    (ne_of_mem_of_not_mem (hm (n - 2)) hcv_low).symm
    (ne_of_mem_of_not_mem hcdiag_low hcv_low).symm hne_m2.symm

/-- A pair of indices `(i, j)` on a `k`-cycle forms a *distant pair* if both cyclic forward
distances from `i` to `j` and from `j` to `i` are at least `3`. -/
def IsDistantPair (k : ℕ) (i j : Fin k) : Prop :=
  3 ≤ (j.val + k - i.val) % k ∧ 3 ≤ (i.val + k - j.val) % k

/-- Definitional expansion of `IsDistantPair`. -/
lemma isDistantPair_def (k : ℕ) (i j : Fin k) :
    IsDistantPair k i j = (3 ≤ (j.val + k - i.val) % k ∧ 3 ≤ (i.val + k - j.val) % k) := by rfl

/-- Characterization of `IsDistantPair`. -/
@[simp, grind =]
lemma isDistantPair_iff {k : ℕ} {i j : Fin k} :
    IsDistantPair k i j ↔ 3 ≤ (j.val + k - i.val) % k ∧ 3 ≤ (i.val + k - j.val) % k := by rfl

/-- For every cycle length $k \ge 6$, injective edge-color assignment `ccyc : Fin k → K`, and
color `b : K`, there exists a distant pair `(i, j)` whose four incident cycle-edge colors exclude
`b`. -/
theorem exists_distant_pair_avoiding_color {K : Type*} {k : ℕ} (hk : 6 ≤ k)
    {ccyc : Fin k → K} (hccyc : Function.Injective ccyc) (b : K) :
    ∃ i j : Fin k, IsDistantPair k i j ∧
      b ∉ ({ccyc ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩, ccyc i,
            ccyc ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩, ccyc j} : Set K) := by
  have hd : ∀ (a : ℕ) (ha : a + 3 < k), IsDistantPair k ⟨a, by omega⟩ ⟨a + 3, ha⟩ := fun a ha ↦ by
    rw [isDistantPair_iff, show a + 3 + k - a = 3 + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), show a + k - (a + 3) = k - 3 by omega,
      Nat.mod_eq_of_lt (by omega)]
    omega
  by_contra hnone; push Not at hnone
  have mp : ∀ a : ℕ, 1 ≤ a → a < k → (a + k - 1) % k = a - 1 := fun a _ _ ↦ by
    rw [show a + k - 1 = (a - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have mp0 : (0 + k - 1) % k = k - 1 := by rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have h0 := hnone ⟨0, by omega⟩ ⟨3, by omega⟩ (hd 0 (by omega))
  have h1 := hnone ⟨1, by omega⟩ ⟨4, by omega⟩ (hd 1 (by omega))
  have h2 := hnone ⟨2, by omega⟩ ⟨5, by omega⟩ (hd 2 (by omega))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mp0, mp 1 (by omega) (by omega),
    mp 2 (by omega) (by omega), mp 3 (by omega) (by omega), mp 4 (by omega) (by omega),
    mp 5 (by omega) (by omega)] at h0 h1 h2
  rcases h1 with hb | hb | hb | hb <;> rw [hb] at h0 h2
  all_goals rcases h0 with e0 | e0 | e0 | e0 <;> rcases h2 with e2 | e2 | e2 | e2
  all_goals have v0 := congrArg Fin.val (hccyc e0); have v2 := congrArg Fin.val (hccyc e2)
  all_goals dsimp at v0 v2; omega

private lemma isDistantPair_six_distinct {k : ℕ} (hk : 6 ≤ k) {p q : Fin k}
    (hd : IsDistantPair k p q) :
    p ≠ q ∧ p ≠ cycPrev p ∧ p ≠ cycNext p ∧ p ≠ cycPrev q ∧ p ≠ cycNext q ∧
    q ≠ cycPrev p ∧ q ≠ cycNext p ∧ q ≠ cycPrev q ∧ q ≠ cycNext q ∧
    cycPrev p ≠ cycNext p ∧ cycPrev p ≠ cycPrev q ∧ cycPrev p ≠ cycNext q ∧
    cycNext p ≠ cycPrev q ∧ cycNext p ≠ cycNext q ∧ cycPrev q ≠ cycNext q := by
  rw [isDistantPair_iff] at hd
  rcases hd with ⟨hd1, hd2⟩
  have hgap : (p.val < q.val ∧ 3 ≤ q.val - p.val ∧ q.val - p.val ≤ k - 3) ∨
      (q.val < p.val ∧ 3 ≤ p.val - q.val ∧ p.val - q.val ≤ k - 3) := by
    rcases lt_trichotomy p.val q.val with hlt | heq | hgt
    · left; rw [show q.val + k - p.val = (q.val - p.val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hd1
      rw [Nat.mod_eq_of_lt (by omega)] at hd2; exact ⟨hlt, hd1, by omega⟩
    · rw [heq, show q.val + k - q.val = k by omega, Nat.mod_self] at hd1; omega
    · right; rw [show p.val + k - q.val = (p.val - q.val) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hd2
      rw [Nat.mod_eq_of_lt (by omega)] at hd1; exact ⟨hgt, hd2, by omega⟩
  have hprev : ∀ a : Fin k, (cycPrev a).val = if a.val = 0 then k - 1 else a.val - 1 := fun a ↦ by
    rw [cycPrev_val]; split_ifs with ha0
    · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show a.val + k - 1 = (a.val - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hnext : ∀ a : Fin k, (cycNext a).val = if a.val + 1 = k then 0 else a.val + 1 := fun a ↦ by
    rw [cycNext_val]; split_ifs with hak
    · rw [hak, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have nv : ∀ {x y : Fin k}, x.val ≠ y.val → x ≠ y := fun h heq ↦ h (congrArg Fin.val heq)
  refine ⟨nv ?_, nv ?_, nv ?_, nv ?_, nv ?_, nv ?_, nv ?_, nv ?_, nv ?_,
    nv ?_, nv ?_, nv ?_, nv ?_, nv ?_, nv ?_⟩
  all_goals (try rw [hprev p]); (try rw [hnext p]); (try rw [hprev q]); (try rw [hnext q])
  all_goals rcases hgap with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (try split_ifs) <;> omega

/-- The barbell graph $B$ precedes every cycle $C_k$ of length $k \ge 6$ in the rainbow-forbidden
preorder. -/
theorem rainbowPreorder_barbellGraph_cycleGraph {k : ℕ} (hk : 6 ≤ k) :
    RainbowPreorder barbellGraph (cycleGraph k) := by
  refine ⟨k * (k + 1) / 2 + 4, by omega, fun V _ C hcnt hfree f hf ↦ ?_⟩
  classical
  let U : Set V := Set.range f; let low : Set ℕ := cycleChordColors C f
  have hk3 : 3 ≤ k := by omega
  let high : Fin k → Set ℕ := fun i ↦
    {c : ℕ | c ∉ low ∧ ∃ (y : V) (_ : y ∉ U) (hiy : f i ≠ y), C.get (f i) y hiy = c}
  have hhigh_le : ∀ i : Fin k, (high i).ncard ≤ 1 := fun i ↦ by
    have hfin : (high i).Finite :=
      C.finite_usedColors.subset fun c ⟨_, y, _, hiy, hc⟩ ↦ ⟨⟨s(f i, y), hiy⟩, hc⟩
    rw [Set.ncard_le_one_iff hfin]
    intro c₁ c₂ ⟨hc₁_low, u, hu, hiu, hc₁_eq⟩ ⟨hc₂_low, v, hv, hiv, hc₂_eq⟩
    exact hc₁_eq ▸ hc₂_eq ▸ barbell_cycle_at_most_one_high_color hk C hfree f hf i hu hv hiu hiv
      (fun h ↦ hc₁_low (hc₁_eq ▸ (mem_cycleChordColors_iff C f).mpr h))
      (fun h ↦ hc₂_low (hc₂_eq ▸ (mem_cycleChordColors_iff C f).mpr h))
  obtain ⟨hbad_fin, hbad_card0, hU_bad⟩ := cycleBadColors_spec C f hhigh_le
  let bad : Set ℕ := low ∪ ⋃ i : Fin k, high i
  have hbad_card : bad.ncard ≤ k * (k + 1) / 2 := by
    obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self k).two_dvd
    have : k * (k + 1) = 2 * m + 2 * k := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact hbad_card0.trans (by omega)
  obtain ⟨z₁, z₂, z₃, _, hz12, hz13, _, hz23, _, _, hz₁U, hz₂U, hz₃U, _, hb12, _, _, hb₁_bad, _⟩ :=
    exists_rainbow_path4_outside_of_colorCount C U bad hbad_fin
      (le_trans (Nat.add_le_add_right hbad_card 4) hcnt) hU_bad
  let ccyc := cycEdgeColorFin hk3 C f; have hccyc_inj := cycEdgeColorFin_injective hk3 C f hf
  obtain ⟨i₀, j₀, hd₀, hb₂_avoid₀⟩ :=
    exists_distant_pair_avoiding_color hk hccyc_inj (C.get z₂ z₃ hz23)
  have finish_pq : ∀ (p q : Fin k), IsDistantPair k p q →
      C.get z₂ z₃ hz23 ≠ ccyc (cycPrev p) → C.get z₂ z₃ hz23 ≠ ccyc p →
      C.get z₂ z₃ hz23 ≠ ccyc (cycPrev q) → C.get z₂ z₃ hz23 ≠ ccyc q →
      (∃ hpq : f p ≠ f q,
        C.get (f p) (f q) hpq = ccyc (cycPrev p) ∨ C.get (f p) (f q) hpq = ccyc p) → False := by
    intro p q hdpq hb2_pp hb2_p hb2_qp hb2_q ⟨hpq, hcpq⟩
    obtain ⟨h_pq, h_ppp, h_ppn, h_pqp, h_pqn, h_qpp, h_qpn, h_qqp, h_qqn,
      h_pppn, h_ppqp, h_ppqn, h_pnqp, h_pnqn, h_qpqn⟩ := isDistantPair_six_distinct hk hdpq
    have out : ∀ (a : Fin k) {y : V}, y ∉ U → y ≠ f a := fun a _ hy h ↦ hy ⟨a, h.symm⟩
    have cmem : ∀ a : Fin k, ccyc a ∈ bad :=
      fun a ↦ Or.inl (cycEdgeColorFin_mem_cycleChordColors hk3 C f a)
    have hczp_bad : C.get z₂ (f p) (out p hz₂U) ∈ bad := hU_bad _ (Or.inr ⟨p, rfl⟩)
    have hczq_bad : C.get z₂ (f q) (out q hz₂U) ∈ bad := hU_bad _ (Or.inr ⟨q, rfl⟩)
    have hczp_3 : C.get z₂ (f p) (out p hz₂U) = C.get z₂ z₃ hz23 ∨
        C.get z₂ (f p) (out p hz₂U) = ccyc (cycPrev p) ∨
        C.get z₂ (f p) (out p hz₂U) = ccyc p := by
      by_contra hnot; push Not at hnot
      exact false_of_barbell C hfree (out p hz₂U) hz12.symm hz23 (out (cycPrev p) hz₂U)
        (out (cycNext p) hz₂U) (out p hz₁U).symm (out p hz₃U).symm (f.injective.ne h_ppp)
        (f.injective.ne h_ppn) hz13 (out (cycPrev p) hz₁U) (out (cycNext p) hz₁U)
        (out (cycPrev p) hz₃U) (out (cycNext p) hz₃U) (f.injective.ne h_pppn)
        rfl (topGet_comm C hz12.symm hz12) rfl (cycEdgeColorFin_get_prev hk3 C f p _)
        (cycEdgeColorFin_eq hk3 C f p _).symm
        (ne_of_mem_of_not_mem hczp_bad hb₁_bad) hnot.1 hnot.2.1 hnot.2.2 hb12
        (ne_of_mem_of_not_mem (cmem (cycPrev p)) hb₁_bad).symm
        (ne_of_mem_of_not_mem (cmem p) hb₁_bad).symm hb2_pp hb2_p (hccyc_inj.ne h_ppp.symm)
    have hczp_2 : C.get z₂ (f p) (out p hz₂U) = ccyc (cycPrev p) ∨
        C.get z₂ (f p) (out p hz₂U) = ccyc p := by
      rcases hczp_3 with hzp_b2 | h | h
      · exfalso; rcases hcpq with hcpq_prev | hcpq_fwd
        · exact false_of_barbell C hfree hpq (out p hz₂U).symm (f.injective.ne h_ppn)
            (f.injective.ne h_pqp) (f.injective.ne h_pqn) (out q hz₂U).symm (f.injective.ne h_qpn)
            (f.injective.ne h_qqp) (f.injective.ne h_qqn) (out (cycNext p) hz₂U)
            (out (cycPrev q) hz₂U) (out (cycNext q) hz₂U) (f.injective.ne h_pnqp)
            (f.injective.ne h_pnqn) (f.injective.ne h_qpqn) hcpq_prev
            ((topGet_comm C _ _).trans hzp_b2) (cycEdgeColorFin_eq hk3 C f p _).symm
            (cycEdgeColorFin_get_prev hk3 C f q _) (cycEdgeColorFin_eq hk3 C f q _).symm
            hb2_pp.symm (hccyc_inj.ne h_ppp.symm) (hccyc_inj.ne h_ppqp) (hccyc_inj.ne h_qpp.symm)
            hb2_p hb2_qp hb2_q (hccyc_inj.ne h_pqp) (hccyc_inj.ne h_pq) (hccyc_inj.ne h_qqp.symm)
        · exact false_of_barbell C hfree hpq (out p hz₂U).symm (f.injective.ne h_ppp)
            (f.injective.ne h_pqp) (f.injective.ne h_pqn) (out q hz₂U).symm (f.injective.ne h_qpp)
            (f.injective.ne h_qqp) (f.injective.ne h_qqn) (out (cycPrev p) hz₂U)
            (out (cycPrev q) hz₂U) (out (cycNext q) hz₂U) (f.injective.ne h_ppqp)
            (f.injective.ne h_ppqn) (f.injective.ne h_qpqn) hcpq_fwd
            ((topGet_comm C _ _).trans hzp_b2) (cycEdgeColorFin_get_prev hk3 C f p _)
            (cycEdgeColorFin_get_prev hk3 C f q _) (cycEdgeColorFin_eq hk3 C f q _).symm
            hb2_p.symm (hccyc_inj.ne h_ppp)
            (hccyc_inj.ne h_pqp) (hccyc_inj.ne h_pq) hb2_pp hb2_qp hb2_q (hccyc_inj.ne h_ppqp)
            (hccyc_inj.ne h_qpp.symm) (hccyc_inj.ne h_qqp.symm)
      · exact Or.inl h
      · exact Or.inr h
    have hczq_eq_b2 : C.get z₂ (f q) (out q hz₂U) = C.get z₂ z₃ hz23 := by
      by_contra hzq_ne
      have hcpq_bad : C.get (f q) (f p) hpq.symm ∈ bad := hU_bad _ (Or.inl ⟨q, rfl⟩)
      have hcpq_ne_b2 : C.get (f q) (f p) hpq.symm ≠ C.get z₂ z₃ hz23 := by
        rw [topGet_comm C hpq.symm hpq]; rcases hcpq with h | h <;> rw [h]
        · exact hb2_pp.symm
        · exact hb2_p.symm
      have hcpq_ne_qp : C.get (f q) (f p) hpq.symm ≠ ccyc (cycPrev q) := by
        rw [topGet_comm C hpq.symm hpq]; rcases hcpq with h | h <;> rw [h]
        · exact hccyc_inj.ne h_ppqp
        · exact hccyc_inj.ne h_pqp
      have hcpq_ne_q : C.get (f q) (f p) hpq.symm ≠ ccyc q := by
        rw [topGet_comm C hpq.symm hpq]; rcases hcpq with h | h <;> rw [h]
        · exact hccyc_inj.ne h_qpp.symm
        · exact hccyc_inj.ne h_pq
      have hzq_1 : C.get z₂ (f q) (out q hz₂U) = ccyc (cycPrev q) ∨
          C.get z₂ (f q) (out q hz₂U) = ccyc q := by
        by_contra hnot; push Not at hnot
        exact false_of_barbell C hfree (out q hz₂U) hz12.symm hz23 (out (cycPrev q) hz₂U)
          (out (cycNext q) hz₂U) (out q hz₁U).symm (out q hz₃U).symm (f.injective.ne h_qqp)
          (f.injective.ne h_qqn) hz13 (out (cycPrev q) hz₁U) (out (cycNext q) hz₁U)
          (out (cycPrev q) hz₃U) (out (cycNext q) hz₃U) (f.injective.ne h_qpqn)
          rfl (topGet_comm C hz12.symm hz12) rfl (cycEdgeColorFin_get_prev hk3 C f q _)
          (cycEdgeColorFin_eq hk3 C f q _).symm
          (ne_of_mem_of_not_mem hczq_bad hb₁_bad) hzq_ne hnot.1 hnot.2 hb12
          (ne_of_mem_of_not_mem (cmem (cycPrev q)) hb₁_bad).symm
          (ne_of_mem_of_not_mem (cmem q) hb₁_bad).symm hb2_qp hb2_q (hccyc_inj.ne h_qqp.symm)
      rcases hzq_1 with hzq_qp | hzq_q
      · exact false_of_barbell C hfree (out q hz₂U) hz12.symm hz23 (out (cycNext q) hz₂U)
          (out p hz₂U) (out q hz₁U).symm (out q hz₃U).symm (f.injective.ne h_qqn) hpq.symm hz13
          (out (cycNext q) hz₁U) (out p hz₁U) (out (cycNext q) hz₃U) (out p hz₃U)
          (f.injective.ne h_pqn.symm) hzq_qp (topGet_comm C hz12.symm hz12) rfl
          (cycEdgeColorFin_eq hk3 C f q _).symm rfl
          (ne_of_mem_of_not_mem (cmem (cycPrev q)) hb₁_bad) hb2_qp.symm
          (hccyc_inj.ne h_qqp.symm) hcpq_ne_qp.symm hb12
          (ne_of_mem_of_not_mem (cmem q) hb₁_bad).symm
          (ne_of_mem_of_not_mem hcpq_bad hb₁_bad).symm hb2_q hcpq_ne_b2.symm hcpq_ne_q.symm
      · exact false_of_barbell C hfree (out q hz₂U) hz12.symm hz23 (out (cycPrev q) hz₂U)
          (out p hz₂U) (out q hz₁U).symm (out q hz₃U).symm (f.injective.ne h_qqp) hpq.symm hz13
          (out (cycPrev q) hz₁U) (out p hz₁U) (out (cycPrev q) hz₃U) (out p hz₃U)
          (f.injective.ne h_pqp.symm) hzq_q (topGet_comm C hz12.symm hz12) rfl
          (cycEdgeColorFin_get_prev hk3 C f q _) rfl (ne_of_mem_of_not_mem (cmem q) hb₁_bad)
          hb2_q.symm (hccyc_inj.ne h_qqp) hcpq_ne_q.symm hb12
          (ne_of_mem_of_not_mem (cmem (cycPrev q)) hb₁_bad).symm
          (ne_of_mem_of_not_mem hcpq_bad hb₁_bad).symm hb2_qp hcpq_ne_b2.symm hcpq_ne_qp.symm
    have hczp_ne_b2 : C.get z₂ (f p) (out p hz₂U) ≠ C.get z₂ z₃ hz23 := by
      rcases hczp_2 with h | h <;> rw [h]; exacts [hb2_pp.symm, hb2_p.symm]
    have hczp_ne_qp : C.get z₂ (f p) (out p hz₂U) ≠ ccyc (cycPrev q) := by
      rcases hczp_2 with h | h <;> rw [h]; exacts [hccyc_inj.ne h_ppqp, hccyc_inj.ne h_pqp]
    have hczp_ne_q : C.get z₂ (f p) (out p hz₂U) ≠ ccyc q := by
      rcases hczp_2 with h | h <;> rw [h]; exacts [hccyc_inj.ne h_qpp.symm, hccyc_inj.ne h_pq]
    exact false_of_barbell C hfree (out q hz₂U) hz12.symm (out p hz₂U) (out (cycPrev q) hz₂U)
      (out (cycNext q) hz₂U) (out q hz₁U).symm hpq.symm (f.injective.ne h_qqp)
      (f.injective.ne h_qqn) (out p hz₁U) (out (cycPrev q) hz₁U) (out (cycNext q) hz₁U)
      (f.injective.ne h_pqp) (f.injective.ne h_pqn) (f.injective.ne h_qpqn) hczq_eq_b2
      (topGet_comm C hz12.symm hz12) rfl (cycEdgeColorFin_get_prev hk3 C f q _)
      (cycEdgeColorFin_eq hk3 C f q _).symm
      hb12.symm hczp_ne_b2.symm hb2_qp hb2_q (ne_of_mem_of_not_mem hczp_bad hb₁_bad).symm
      (ne_of_mem_of_not_mem (cmem (cycPrev q)) hb₁_bad).symm
      (ne_of_mem_of_not_mem (cmem q) hb₁_bad).symm
      hczp_ne_qp hczp_ne_q (hccyc_inj.ne h_qqp.symm)
  obtain ⟨h_ij, h_iip, h_iin, h_ijp, h_ijn, h_jip, h_jin, h_jjp, h_jjn,
    h_ipn, h_ipjp, h_ipjn, h_injp, h_injn, h_jpn⟩ := isDistantPair_six_distinct hk hd₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₂_avoid₀; push Not at hb₂_avoid₀
  have h_i0p : (⟨(i₀.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = cycPrev i₀ :=
    Fin.ext (cycPrev_val i₀).symm
  have h_j0p : (⟨(j₀.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = cycPrev j₀ :=
    Fin.ext (cycPrev_val j₀).symm
  rw [h_i0p, h_j0p] at hb₂_avoid₀
  have hmem_I : C.get (f i₀) (f j₀) (f.injective.ne h_ij) = ccyc (cycPrev i₀) ∨
      C.get (f i₀) (f j₀) (f.injective.ne h_ij) = ccyc i₀ ∨
      C.get (f i₀) (f j₀) (f.injective.ne h_ij) = ccyc (cycPrev j₀) ∨
      C.get (f i₀) (f j₀) (f.injective.ne h_ij) = ccyc j₀ := by
    by_contra hnot; push Not at hnot
    exact false_of_barbell C hfree (f.injective.ne h_ij) (f.injective.ne h_iip)
      (f.injective.ne h_iin) (f.injective.ne h_ijp) (f.injective.ne h_ijn) (f.injective.ne h_jip)
      (f.injective.ne h_jin) (f.injective.ne h_jjp) (f.injective.ne h_jjn) (f.injective.ne h_ipn)
      (f.injective.ne h_ipjp) (f.injective.ne h_ipjn) (f.injective.ne h_injp)
      (f.injective.ne h_injn) (f.injective.ne h_jpn) rfl (cycEdgeColorFin_get_prev hk3 C f i₀ _)
      (cycEdgeColorFin_eq hk3 C f i₀ _).symm
      (cycEdgeColorFin_get_prev hk3 C f j₀ _) (cycEdgeColorFin_eq hk3 C f j₀ _).symm
      hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
      (hccyc_inj.ne h_iip.symm) (hccyc_inj.ne h_ipjp) (hccyc_inj.ne h_jip.symm)
      (hccyc_inj.ne h_ijp) (hccyc_inj.ne h_ij) (hccyc_inj.ne h_jjp.symm)
  rcases hmem_I with h | h | h | h
  · exact finish_pq i₀ j₀ hd₀ hb₂_avoid₀.1 hb₂_avoid₀.2.1 hb₂_avoid₀.2.2.1 hb₂_avoid₀.2.2.2
      ⟨f.injective.ne h_ij, Or.inl h⟩
  · exact finish_pq i₀ j₀ hd₀ hb₂_avoid₀.1 hb₂_avoid₀.2.1 hb₂_avoid₀.2.2.1 hb₂_avoid₀.2.2.2
      ⟨f.injective.ne h_ij, Or.inr h⟩
  · exact finish_pq j₀ i₀ ⟨hd₀.2, hd₀.1⟩ hb₂_avoid₀.2.2.1 hb₂_avoid₀.2.2.2 hb₂_avoid₀.1
      hb₂_avoid₀.2.1 ⟨f.injective.ne h_ij.symm, Or.inl ((topGet_comm C _ _).trans h)⟩
  · exact finish_pq j₀ i₀ ⟨hd₀.2, hd₀.1⟩ hb₂_avoid₀.2.2.1 hb₂_avoid₀.2.2.2 hb₂_avoid₀.1
      hb₂_avoid₀.2.1 ⟨f.injective.ne h_ij.symm, Or.inr ((topGet_comm C _ _).trans h)⟩

/-- The barbell graph $B$ does not precede $C_k$ for $3 \le k \le 5$ in the rainbow-forbidden
preorder. -/
theorem not_rainbowPreorder_barbellGraph_cycleGraph_of_le_five {k : ℕ}
    (hk3 : 3 ≤ k) (hk5 : k ≤ 5) : ¬ RainbowPreorder barbellGraph (cycleGraph k) := by
  refine not_rainbowPreorder_of_forall_finite fun t _ ↦ ?_
  let C : TopEdgeLabeling (Fin k ⊕ (Fin t × Bool)) ℕ :=
    EdgeLabeling.ofSym2 ⊤ (cyclePlusMatchingSym2 hk3 t)
  obtain ⟨hcnt, hcyc⟩ := cyclePlusMatching_colorCount_and_cycle hk3 t
  refine ⟨Fin k ⊕ (Fin t × Bool), inferInstance, ℕ, C,
    le_trans (by omega : t ≤ k + t) hcnt, fun f hf ↦ ?_, hcyc⟩
  have hge2_left : ∃ a : Fin k, 2 ≤ a.val ∧ f (.inl none) = .inl a := by
    by_contra hnot; obtain ⟨y₀, hy₀⟩ := cyclePlusMatching_unique_non_one_of_not_ge_two hk3 hnot
    exact false_of_three_rainbow_of_unique C hf (w := .inl none) (w₁ := .inr none)
      (w₂ := .inl (some 0)) (w₃ := .inl (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy₀
  have hge2_right : ∃ b : Fin k, 2 ≤ b.val ∧ f (.inr none) = .inl b := by
    by_contra hnot; obtain ⟨y₀, hy₀⟩ := cyclePlusMatching_unique_non_one_of_not_ge_two hk3 hnot
    exact false_of_three_rainbow_of_unique C hf (w := .inr none) (w₁ := .inl none)
      (w₂ := .inr (some 0)) (w₃ := .inr (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hy₀
  obtain ⟨a, _, hfa⟩ := hge2_left; obtain ⟨b, _, hfb⟩ := hge2_right
  have h1_left : C.get (f (.inl none)) (f (.inr none)) (f.toHom.map_adj (by decide)) = 1 ∨
      C.get (f (.inl none)) (f (.inl (some 0))) (f.toHom.map_adj (by decide)) = 1 ∨
      C.get (f (.inl none)) (f (.inl (some 1))) (f.toHom.map_adj (by decide)) = 1 :=
    exists_default_of_three_of_two_nondefault C (.inl (cycPrev a)) (.inl (cycNext a))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)) _ _ _
      fun y hxy hne1 ↦ cyclePlusMatching_two_non_one_of_inl hk3 a y (hfa ▸ hxy)
        (fun h ↦ hne1 ((topGet_congr C hxy (hfa ▸ hxy) hfa rfl).trans h))
  have h1_right : C.get (f (.inr none)) (f (.inl none)) (f.toHom.map_adj (by decide)) = 1 ∨
      C.get (f (.inr none)) (f (.inr (some 0))) (f.toHom.map_adj (by decide)) = 1 ∨
      C.get (f (.inr none)) (f (.inr (some 1))) (f.toHom.map_adj (by decide)) = 1 :=
    exists_default_of_three_of_two_nondefault C (.inl (cycPrev b)) (.inl (cycNext b))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)) _ _ _
      fun y hxy hne1 ↦ cyclePlusMatching_two_non_one_of_inl hk3 b y (hfb ▸ hxy)
        (fun h ↦ hne1 ((topGet_congr C hxy (hfb ▸ hxy) hfb rfl).trans h))
  have hcenter_one : C.get (f (.inl none)) (f (.inr none)) (f.toHom.map_adj (by decide)) = 1 := by
    rcases h1_left with h | h | h
    · exact h
    · exfalso; rcases h1_right with hr | hr | hr <;>
        first
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 0)))
            (by decide : barbellGraph.Adj (.inr none) (.inl none)) (by decide) (h.trans hr.symm)
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 0)))
            (by decide : barbellGraph.Adj (.inr none) (.inr (some 0))) (by decide) (h.trans hr.symm)
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 0)))
            (by decide : barbellGraph.Adj (.inr none) (.inr (some 1))) (by decide) (h.trans hr.symm)
    · exfalso; rcases h1_right with hr | hr | hr <;>
        first
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 1)))
            (by decide : barbellGraph.Adj (.inr none) (.inl none)) (by decide) (h.trans hr.symm)
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 1)))
            (by decide : barbellGraph.Adj (.inr none) (.inr (some 0))) (by decide) (h.trans hr.symm)
        | exact hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inl (some 1)))
            (by decide : barbellGraph.Adj (.inr none) (.inr (some 1))) (by decide) (h.trans hr.symm)
  have hall_inl : ∀ w : Option (Fin 2) ⊕ Option (Fin 2), ∃ c : Fin k, f w = .inl c := fun w ↦ by
    have leaf_inl : ∀ {u v : Option (Fin 2) ⊕ Option (Fin 2)} {c₀ : Fin k},
        barbellGraph.Adj u v → s(u, v) ≠ s(.inl none, .inr none) → f u = .inl c₀ →
        ∃ c : Fin k, f v = .inl c := fun {u v c₀} huv hs hfu ↦ by
      have hne1 : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ 1 := fun h ↦
        hf.ne_of_adj (by decide : barbellGraph.Adj (.inl none) (.inr none)) huv hs.symm
          (hcenter_one.trans h.symm)
      exact (cyclePlusMatching_two_non_one_of_inl hk3 c₀ (f v) (hfu ▸ f.toHom.map_adj huv)
        (fun h ↦ hne1 ((topGet_congr C (f.toHom.map_adj huv) _ hfu rfl).trans h))).elim
        (fun h ↦ ⟨cycPrev c₀, h⟩) (fun h ↦ ⟨cycNext c₀, h⟩)
    fin_cases w <;>
      first
      | exact ⟨a, hfa⟩
      | exact ⟨b, hfb⟩
      | exact leaf_inl (by decide) (by decide) hfa
      | exact leaf_inl (by decide) (by decide) hfb
  choose g hg using hall_inl
  have hle := Fintype.card_le_of_injective g fun x y hxy ↦
    f.injective ((hg x).trans ((congrArg Sum.inl hxy).trans (hg y).symm))
  rw [show Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 by decide, Fintype.card_fin] at hle
  omega

end Papers.arxiv_2502_00667
