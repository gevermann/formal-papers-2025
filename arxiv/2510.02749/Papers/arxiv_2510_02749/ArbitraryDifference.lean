module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Papers.arxiv_2510_02749.Preliminaries
public import Papers.arxiv_2510_02749.TorusMinusOne
public import Papers.arxiv_2510_02749.TorusMinusTwo

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Arbitrarily Large Difference for $\gamma_d^d$ in Strong Products

Formalization of Section 6 of Bujtás, Iršič Chenoweth, Klavžar, and
Zhang, *"On $d$-distance $p$-packing domination number in strong products"* (`arXiv:2510.02749`),
under standard Lean axioms: Theorem 6.1, Remark 6.2, and the concluding distance-domination
counterexamples
refuting $\gamma_d(G \boxtimes H) = \gamma_d(G)\gamma_d(H)$.

## Main declarations

- `Papers.arxiv_2510_02749.gluedCycles`, `Papers.arxiv_2510_02749.gluedCycles_adj`: graph
  $G_k$ obtained by gluing $k$ cycles $C_L$ along two adjacent shared vertices `.inl 0` ($v_1$)
  and `.inl 1` ($v_2$).
- `Papers.arxiv_2510_02749.gluedCycles_connected`: $G_k$ is connected for $L \ge 3$.
- `Papers.arxiv_2510_02749.gluedCycles_packingDomNum`: $\gamma_d^d(G_k) = 2k$ for $L = 4d + 3$,
  $k \ge 2$, and $d \ge 2$.
- `Papers.arxiv_2510_02749.gluedCycles_strongProd_packingDomNum_le`:
  $\gamma_d^d(G_k \boxtimes C_{4d+3}) \le 5k + 3$ for $k \ge 2$ and $d \ge 2$.
- `Papers.arxiv_2510_02749.theorem_6_1`: arbitrarily large
  $\gamma_2^2(G)\gamma_2^2(H) - \gamma_2^2(G \boxtimes H)$ for connected $G$ and cycle $H$.
- `Papers.arxiv_2510_02749.remark_6_2`: extension of Theorem 6.1 to $\gamma_d^d$ for every
  $d \ge 2$.
- `Papers.arxiv_2510_02749.distDomNum_torus_minus_two`,
  `Papers.arxiv_2510_02749.distDomNum_torus_minus_one`: strict submultiplicativity
  counterexamples for the distance-$d$ domination number $\gamma_d(G \boxtimes H)$ via
  Theorems 5.1 and 5.3.
- `Papers.arxiv_2510_02749.remark_6_2_display_typo_counterexample`: counterexample to the
  typographical `C_{4k+3}` factor in the displayed inequality of Remark 6.2.

## Source correspondence

- `\label{thm:arbitrary-difference}` (Theorem 6.1): `theorem_6_1` (via `gluedCycles`,
  `gluedCycles_connected`, `gluedCycles_packingDomNum`,
  `gluedCycles_strongProd_packingDomNum_le`).
- `\label{rmk:large-difference-gen}` (Remark 6.2): `remark_6_2`,
  `remark_6_2_display_typo_counterexample`.
- Section 6 concluding paragraph (refuting $\gamma_k(G \boxtimes H) = \gamma_k(G)\gamma_k(H)$ via
  Proposition 2.1 and Theorems 5.1 and 5.3): `distDomNum_torus_minus_two`,
  `distDomNum_torus_minus_one`.

## Formalization Notes

- In `\label{rmk:large-difference-gen}` (`submit.tex`, lines
  861–862), the displayed inequality writes $C_{4k+3}$ as a typographical slip for $C_{4d+3}$
  (which is used in lines 857 and 860 of the same remark). See
  `remark_6_2_display_typo_counterexample` and `remark_6_2`.
-/

public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

/-! ### 1. Glued Cycles Graph and Distance Toolkit -/

private def gluedStep {k L : ℕ}
    (u v : Fin 2 ⊕ (Fin k × Fin (L - 2))) : Prop :=
  (u = .inl 0 ∧ v = .inl 1) ∨
  (∃ j : Fin k, ∃ t : Fin (L - 2), u = .inl 1 ∧ v = .inr (j, t) ∧ t.val = 0) ∨
  (∃ j : Fin k, ∃ t₁ t₂ : Fin (L - 2),
    u = .inr (j, t₁) ∧ v = .inr (j, t₂) ∧ t₁.val + 1 = t₂.val) ∨
  (∃ j : Fin k, ∃ t : Fin (L - 2), u = .inr (j, t) ∧ v = .inl 0 ∧ t.val + 3 = L)

private lemma gluedStep_irrefl {k L : ℕ} (u : Fin 2 ⊕ (Fin k × Fin (L - 2))) :
    ¬ gluedStep u u := by
  rintro (⟨h1, h2⟩ | ⟨j, t, h1, h2, _⟩ | ⟨j, t₁, t₂, h1, h2, hlt⟩ | ⟨j, t, h1, h2, _⟩) <;>
    rw [h1] at h2
  · cases h2
  · cases h2
  · have ht := (Prod.ext_iff.mp (Sum.inr.inj h2)).2; dsimp at ht; rw [ht] at hlt; omega
  · cases h2

/-- The glued-cycles graph $G_k$ formed by gluing $k$ copies of the $L$-cycle $C_L$ along two
adjacent shared vertices `.inl 0` ($v_1$) and `.inl 1` ($v_2$), where `.inr (j, t)` represents
$v_{t+3}^j$ for $0 \le t < L - 2$. -/
def gluedCycles (k L : ℕ) : SimpleGraph (Fin 2 ⊕ (Fin k × Fin (L - 2))) where
  Adj u v := gluedStep u v ∨ gluedStep v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (gluedStep_irrefl u) (gluedStep_irrefl u)⟩

/-- Adjacency characterization for `gluedCycles`. -/
@[simp]
theorem gluedCycles_adj {k L : ℕ} (u v : Fin 2 ⊕ (Fin k × Fin (L - 2))) :
    (gluedCycles k L).Adj u v ↔
      (u = .inl 0 ∧ v = .inl 1) ∨ (u = .inl 1 ∧ v = .inl 0) ∨
      (∃ j : Fin k, ∃ t : Fin (L - 2),
        ((u = .inl 1 ∧ v = .inr (j, t)) ∨ (u = .inr (j, t) ∧ v = .inl 1)) ∧ t.val = 0) ∨
      (∃ j : Fin k, ∃ t₁ t₂ : Fin (L - 2),
        u = .inr (j, t₁) ∧ v = .inr (j, t₂) ∧
          (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)) ∨
      (∃ j : Fin k, ∃ t : Fin (L - 2),
        ((u = .inr (j, t) ∧ v = .inl 0) ∨ (u = .inl 0 ∧ v = .inr (j, t))) ∧
          t.val + 3 = L) := by
  change gluedStep u v ∨ gluedStep v u ↔ _
  simp only [gluedStep]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (⟨rfl, rfl⟩ | ⟨j, t, rfl, rfl, ht⟩ | ⟨j, t₁, t₂, rfl, rfl, ht⟩ |
        ⟨j, t, rfl, rfl, ht⟩) |
      (⟨rfl, rfl⟩ | ⟨j, t, rfl, rfl, ht⟩ | ⟨j, t₁, t₂, rfl, rfl, ht⟩ |
        ⟨j, t, rfl, rfl, ht⟩) <;> simp [*]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht⟩ |
      ⟨j, t₁, t₂, rfl, rfl, ht | ht⟩ | ⟨j, t, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht⟩ <;> simp [*]

private def gluedCoordFun (k L : ℕ) (hL : 3 ≤ L) :
    Fin 2 ⊕ (Fin k × Fin (L - 2)) → Fin L
  | .inl a => ⟨a.val, by omega⟩
  | .inr (_, t) => ⟨t.val + 2, by omega⟩

private lemma cycleGraph_adj_mk {L : ℕ} (hL : 3 ≤ L) {a b : ℕ}
    (ha : a < L) (hb : b < L) (hab : (a + 1) % L = b) :
    (cycleGraph L).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have : NeZero L := ⟨by omega⟩
  have heq : (⟨a, ha⟩ : Fin L) + 1 = ⟨b, hb⟩ := by
    ext
    simpa [Fin.val_add, Fin.val_one' L, Nat.mod_eq_of_lt (by omega : 1 < L)] using hab
  rw [← heq]
  exact TauCeti.cycleGraph_adj_add_one hL ⟨a, ha⟩

private lemma gluedCoord_map_step {k L : ℕ} (hL : 3 ≤ L)
    {u v : Fin 2 ⊕ (Fin k × Fin (L - 2))} (h : gluedStep u v) :
    (cycleGraph L).Adj (gluedCoordFun k L hL u) (gluedCoordFun k L hL v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨j, t, rfl, rfl, ht⟩ | ⟨j, t₁, t₂, rfl, rfl, ht⟩ |
    ⟨j, t, rfl, rfl, ht⟩
  · exact cycleGraph_adj_mk hL (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
  · exact cycleGraph_adj_mk hL (by omega) (by omega)
      (by dsimp [gluedCoordFun]; rw [ht]; exact Nat.mod_eq_of_lt (by omega))
  · exact cycleGraph_adj_mk hL (by omega) (by omega)
      (by rw [show t₁.val + 2 + 1 = t₂.val + 2 by omega]; exact Nat.mod_eq_of_lt (by omega))
  · simpa [gluedCoordFun] using cycleGraph_adj_mk hL (by omega) (by omega)
      (by rw [show t.val + 2 + 1 = L by omega, Nat.mod_self])

private def gluedCoord (k L : ℕ) (hL : 3 ≤ L) : gluedCycles k L →g cycleGraph L where
  toFun := gluedCoordFun k L hL
  map_rel' h := by
    change gluedStep _ _ ∨ gluedStep _ _ at h
    exact h.elim (gluedCoord_map_step hL) fun h' ↦ (gluedCoord_map_step hL h').symm

private lemma cycleDist_gluedCoord_le_edist {k L : ℕ} (hL : 3 ≤ L)
    (u v : Fin 2 ⊕ (Fin k × Fin (L - 2))) :
    (cycleDist L (gluedCoord k L hL u) (gluedCoord k L hL v) : ℕ∞) ≤
      (gluedCycles k L).edist u v := by
  rw [← edist_cycleGraph]
  exact (gluedCoord k L hL).edist_le u v

private def gluedBranchFun (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) (a : Fin L) :
    Fin 2 ⊕ (Fin k × Fin (L - 2)) :=
  if h0 : a.val = 0 then .inl 0
  else if h1 : a.val = 1 then .inl 1
  else .inr (j, ⟨a.val - 2, by omega⟩)

private lemma gluedBranchFun_zero (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) {a : Fin L}
    (ha : a.val = 0) : gluedBranchFun k L hL j a = .inl 0 := by simp [gluedBranchFun, ha]

private lemma gluedBranchFun_one (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) {a : Fin L}
    (ha : a.val = 1) : gluedBranchFun k L hL j a = .inl 1 := by simp [gluedBranchFun, ha]

private lemma gluedBranchFun_ge_two (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) {a : Fin L}
    (ha : 2 ≤ a.val) :
    gluedBranchFun k L hL j a = .inr (j, ⟨a.val - 2, by have := a.isLt; omega⟩) := by
  have h0 : a.val ≠ 0 := by omega
  have h1 : a.val ≠ 1 := by omega
  simp [gluedBranchFun, h0, h1]

private lemma gluedBranchFun_add_two (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) (t : Fin (L - 2)) :
    gluedBranchFun k L hL j ⟨t.val + 2, by omega⟩ = .inr (j, t) := by
  simp [gluedBranchFun]

private lemma gluedCoord_gluedBranch {k L : ℕ} (hL : 3 ≤ L) (j : Fin k) (a : Fin L) :
    gluedCoord k L hL (gluedBranchFun k L hL j a) = a := by
  dsimp [gluedCoord, gluedCoordFun, gluedBranchFun]
  split_ifs with h0 h1
  · exact Fin.ext (by simp [h0])
  · exact Fin.ext (by simp [h1])
  · exact Fin.ext (by dsimp; omega)

private lemma gluedBranch_step_adj {k L : ℕ} [NeZero L] (hL : 3 ≤ L) (j : Fin k) (a : Fin L) :
    (gluedCycles k L).Adj (gluedBranchFun k L hL j a)
      (gluedBranchFun k L hL j (a + 1)) := by
  have ha1 : (a + 1).val = (a.val + 1) % L := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have ha := a.isLt
  refine Or.inl ?_
  by_cases h0 : a.val = 0
  · rw [gluedBranchFun_zero _ _ hL _ h0,
      gluedBranchFun_one _ _ hL _ (by rw [ha1, h0]; exact Nat.mod_eq_of_lt (by omega))]
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases h1 : a.val = 1
    · have ha1_eq : (a + 1).val = 2 := by rw [ha1, h1]; exact Nat.mod_eq_of_lt (by omega)
      rw [gluedBranchFun_one _ _ hL _ h1, gluedBranchFun_ge_two _ _ hL _ (by omega)]
      exact Or.inr <| Or.inl ⟨j, _, rfl, rfl, by dsimp; omega⟩
    · by_cases hlast : a.val + 1 = L
      · rw [gluedBranchFun_ge_two _ _ hL _ (by omega),
          gluedBranchFun_zero _ _ hL _ (by rw [ha1, hlast, Nat.mod_self])]
        exact Or.inr <| Or.inr <| Or.inr ⟨j, _, rfl, rfl, by dsimp; omega⟩
      · have ha1_eq : (a + 1).val = a.val + 1 := by
          rw [ha1, Nat.mod_eq_of_lt (by omega)]
        rw [gluedBranchFun_ge_two _ _ hL _ (by omega), gluedBranchFun_ge_two _ _ hL _ (by omega)]
        exact Or.inr <| Or.inr <| Or.inl ⟨j, _, _, rfl, rfl, by dsimp; omega⟩

private def gluedBranchHom (k L : ℕ) (hL : 3 ≤ L) (j : Fin k) :
    cycleGraph L →g gluedCycles k L where
  toFun := gluedBranchFun k L hL j
  map_rel' h := by
    have : NeZero L := ⟨by omega⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact gluedBranch_step_adj hL j _
    · exact (gluedBranch_step_adj hL j _).symm

private lemma edist_gluedBranch {k L : ℕ} (hL : 3 ≤ L) (j : Fin k) (a b : Fin L) :
    (gluedCycles k L).edist (gluedBranchFun k L hL j a) (gluedBranchFun k L hL j b) =
      cycleDist L a b := by
  refine le_antisymm ?_ ?_
  · calc (gluedCycles k L).edist (gluedBranchFun k L hL j a) (gluedBranchFun k L hL j b)
        ≤ (cycleGraph L).edist a b := (gluedBranchHom k L hL j).edist_le a b
      _ = cycleDist L a b := edist_cycleGraph a b
  · have hle := cycleDist_gluedCoord_le_edist hL
      (gluedBranchFun k L hL j a) (gluedBranchFun k L hL j b)
    rwa [gluedCoord_gluedBranch, gluedCoord_gluedBranch] at hle

/-- The glued-cycles graph `gluedCycles k L` is connected whenever `3 ≤ L`. -/
theorem gluedCycles_connected {k L : ℕ} (hL : 3 ≤ L) :
    (gluedCycles k L).Connected := by
  have hne : Nonempty (Fin 2 ⊕ (Fin k × Fin (L - 2))) := ⟨.inl 0⟩
  have hcyc : (cycleGraph L).Connected := connected_cycleGraph (by omega)
  have hreach0 : ∀ u : Fin 2 ⊕ (Fin k × Fin (L - 2)),
      (gluedCycles k L).Reachable (.inl 0) u := by
    rintro (a | ⟨j, t⟩)
    · fin_cases a
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable
          (Or.inl (Or.inl ⟨rfl, rfl⟩) : (gluedCycles k L).Adj (.inl 0) (.inl 1))
    · obtain ⟨w⟩ := hcyc ⟨0, by omega⟩ ⟨t.val + 2, by omega⟩
      exact ⟨(w.map (gluedBranchHom k L hL j)).copy
        (gluedBranchFun_zero k L hL j (a := ⟨0, by omega⟩) rfl)
        (gluedBranchFun_add_two k L hL j t)⟩
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private def gateDist {k L : ℕ} : Fin 2 ⊕ (Fin k × Fin (L - 2)) → ℕ
  | .inl _ => 0
  | .inr (_, t) => min (t.val + 1) (L - 2 - t.val)

private lemma gateDist_adj_le {k L : ℕ}
    {u v : Fin 2 ⊕ (Fin k × Fin (L - 2))} (h : (gluedCycles k L).Adj u v) :
    gateDist u ≤ gateDist v + 1 ∧ gateDist v ≤ gateDist u + 1 := by
  have hstep : ∀ {a b : Fin 2 ⊕ (Fin k × Fin (L - 2))}, gluedStep a b →
      gateDist a ≤ gateDist b + 1 ∧ gateDist b ≤ gateDist a + 1 := by
    rintro a b (⟨rfl, rfl⟩ | ⟨j, t, rfl, rfl, ht⟩ | ⟨j, t₁, t₂, rfl, rfl, ht⟩ |
      ⟨j, t, rfl, rfl, ht⟩)
    · simp [gateDist]
    · have := t.isLt; simp only [gateDist, ht, zero_add]; omega
    · have := t₁.isLt; have := t₂.isLt; simp only [gateDist]; omega
    · have := t.isLt; simp only [gateDist]; omega
  change gluedStep u v ∨ gluedStep v u at h
  exact h.elim hstep fun h' ↦ (hstep h').symm

private lemma gateDist_walk_le {k L : ℕ} {u v : Fin 2 ⊕ (Fin k × Fin (L - 2))}
    (w : (gluedCycles k L).Walk u v) :
    gateDist u ≤ gateDist v + w.length ∧ gateDist v ≤ gateDist u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj q ih => have := gateDist_adj_le hadj; rw [Walk.length_cons]; omega

private lemma gateDist_add_le_walk_of_mem_inl {k L : ℕ}
    {u v : Fin 2 ⊕ (Fin k × Fin (L - 2))} (w : (gluedCycles k L).Walk u v)
    (hinl : ∃ b : Fin 2, .inl b ∈ w.support) :
    gateDist u + gateDist v ≤ w.length := by
  induction w with
  | nil =>
    obtain ⟨b, hb⟩ := hinl
    simp only [Walk.support_nil, List.mem_singleton] at hb
    subst hb; simp [gateDist]
  | @cons a c v hadj q ih =>
    rw [Walk.length_cons]
    cases a with
    | inl b =>
      have hgate := (gateDist_walk_le q).2
      have hstep := (gateDist_adj_le hadj).2
      have hb0 : gateDist (k := k) (L := L) (.inl b) = 0 := rfl
      rw [hb0] at hstep ⊢; omega
    | inr p =>
      obtain ⟨b, hb⟩ := hinl
      rw [Walk.support_cons, List.mem_cons] at hb
      rcases hb with heq | hb
      · cases heq
      · have := ih ⟨b, hb⟩; have := (gateDist_adj_le hadj).1; omega

private lemma walk_cross_branch_mem_inl {k L : ℕ}
    {u v : Fin 2 ⊕ (Fin k × Fin (L - 2))} (w : (gluedCycles k L).Walk u v) :
    ∀ {j₁ j₂ : Fin k} {t₁ t₂ : Fin (L - 2)},
      u = .inr (j₁, t₁) → v = .inr (j₂, t₂) → j₁ ≠ j₂ →
      ∃ b : Fin 2, .inl b ∈ w.support := by
  induction w with
  | nil =>
    intro j₁ j₂ t₁ t₂ hu hv hne; rw [hu] at hv
    exact absurd (Prod.ext_iff.mp (Sum.inr.inj hv)).1 hne
  | @cons a c v hadj q ih =>
    intro j₁ j₂ t₁ t₂ hu hv hne
    cases c with
    | inl b => exact ⟨b, by simp [Walk.support_cons]⟩
    | inr p =>
      have hj : p.1 = j₁ := by
        subst hu
        have hadj' := (gluedCycles_adj (.inr (j₁, t₁)) (.inr p)).mp hadj
        simp only [reduceCtorEq, false_and, and_false, or_false, false_or, exists_false] at hadj'
        obtain ⟨_, _, _, h1, h2, _⟩ := hadj'
        exact (Prod.ext_iff.mp (Sum.inr.inj h2)).1.trans
          (Prod.ext_iff.mp (Sum.inr.inj h1)).1.symm
      obtain ⟨b, hb⟩ := ih rfl hv (hj.symm ▸ hne)
      exact ⟨b, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hb⟩

private lemma gateDist_add_le_edist_of_ne {k L : ℕ} {j₁ j₂ : Fin k}
    (hne : j₁ ≠ j₂) (t₁ t₂ : Fin (L - 2)) :
    ((gateDist (k := k) (.inr (j₁, t₁)) + gateDist (k := k) (.inr (j₂, t₂)) : ℕ) : ℕ∞) ≤
      (gluedCycles k L).edist (.inr (j₁, t₁)) (.inr (j₂, t₂)) := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  exact Nat.cast_le.mpr
    (gateDist_add_le_walk_of_mem_inl w (walk_cross_branch_mem_inl w rfl rfl hne))

/-! ### 2. Cycle Distance Arithmetic Helpers -/

private lemma cycleDist_le_iff {M d : ℕ} {u v : Fin M} :
    cycleDist M u v ≤ d ↔
      (u.val ≤ v.val + d ∧ v.val ≤ u.val + d) ∨
        (v.val < u.val ∧ v.val + M ≤ u.val + d) ∨
        (u.val < v.val ∧ u.val + M ≤ v.val + d) := by
  have : NeZero M := u.neZero
  rw [cycleDist_def, min_le_iff]
  rcases lt_trichotomy u.val v.val with huv | heq | hvu
  · have hlt : u < v := Fin.lt_def.mpr huv
    rw [Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt]
    have := u.isLt; have := v.isLt; omega
  · obtain rfl : u = v := Fin.ext heq; simp
  · have hlt : v < u := Fin.lt_def.mpr hvu
    rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le]
    have := u.isLt; have := v.isLt; omega

private lemma cycleDist_mk_le_iff {M d a b : ℕ} (ha : a < M) (hb : b < M) :
    cycleDist M ⟨a, ha⟩ ⟨b, hb⟩ ≤ d ↔
      (a ≤ b + d ∧ b ≤ a + d) ∨
        (b < a ∧ b + M ≤ a + d) ∨
        (a < b ∧ a + M ≤ b + d) :=
  cycleDist_le_iff

private lemma cycleDist_le_right_mk {M d : ℕ} {u : Fin M} {b : ℕ} (hb : b < M)
    (h : (u.val ≤ b + d ∧ b ≤ u.val + d) ∨
      (b < u.val ∧ b + M ≤ u.val + d) ∨
      (u.val < b ∧ u.val + M ≤ b + d)) :
    cycleDist M u ⟨b, hb⟩ ≤ d :=
  cycleDist_le_iff.mpr h

private lemma add_one_le_cycleDist_mk {M d a b : ℕ} (ha : a < M) (hb : b < M)
    (h1 : d + 1 ≤ Int.natAbs ((a : ℤ) - (b : ℤ)))
    (h2 : Int.natAbs ((a : ℤ) - (b : ℤ)) + (d + 1) ≤ M) :
    d + 1 ≤ cycleDist M ⟨a, ha⟩ ⟨b, hb⟩ := by
  by_contra hlt
  have hle : cycleDist M ⟨a, ha⟩ ⟨b, hb⟩ ≤ d := by omega
  rcases (cycleDist_mk_le_iff ha hb).mp hle with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ### 3. Exact $\gamma_d^d(G_k) = 2k$ for $L = 4d + 3$ -/

private lemma cycleGraph_packingDomNum_four_mul_add_three {d : ℕ} (hd : 2 ≤ d) :
    (cycleGraph (4 * d + 3)).packingDomNum d d = 3 := by
  rw [theorem_2_4_nat (4 * d + 3) d d (by omega) (by omega) (by omega)]
  have hdiv : (4 * d + 3 + 2 * d) / (2 * d + 1) = 3 := by
    rw [show 4 * d + 3 + 2 * d = 3 * (2 * d + 1) by ring]
    exact Nat.mul_div_cancel 3 (by omega)
  rw [hdiv]
  have hcond : 3 * (d + 1) ≤ 4 * d + 3 := by omega
  simp [hcond]

private lemma edist_inr_le_elim {k d : ℕ} (j : Fin k) (t₀ : ℕ) (ht₀ : t₀ < 4 * d + 1)
    (u : Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2)))
    (h : (gluedCycles k (4 * d + 3)).edist (.inr (j, ⟨t₀, by omega⟩)) u ≤ d) :
    (u = .inl 0 ∧ (t₀ + 2 ≤ d ∨ 4 * d + 3 ≤ t₀ + 2 + d)) ∨
    (u = .inl 1 ∧ (t₀ + 1 ≤ d ∨ 4 * d + 4 ≤ t₀ + 2 + d)) ∨
    (∃ t : Fin (4 * d + 1), u = .inr (j, t) ∧
      ((t₀ ≤ t.val + d ∧ t.val ≤ t₀ + d) ∨
        (t.val < t₀ ∧ t.val + (4 * d + 3) ≤ t₀ + d) ∨
        (t₀ < t.val ∧ t₀ + (4 * d + 3) ≤ t.val + d))) ∨
    (∃ j' : Fin k, ∃ t : Fin (4 * d + 1), j' ≠ j ∧ u = .inr (j', t) ∧
      gateDist (k := k) (L := 4 * d + 3) (.inr (j, ⟨t₀, by omega⟩)) +
        gateDist (k := k) (L := 4 * d + 3) (.inr (j', t)) ≤ d) := by
  have hL : 3 ≤ 4 * d + 3 := by omega
  rcases u with a | ⟨j', t⟩
  · have hcd : cycleDist (4 * d + 3) (gluedCoord k (4 * d + 3) hL (.inr (j, ⟨t₀, by omega⟩)))
        (gluedCoord k (4 * d + 3) hL (.inl a)) ≤ d :=
      Nat.cast_le.mp ((cycleDist_gluedCoord_le_edist hL _ _).trans h)
    rw [cycleDist_le_iff] at hcd
    dsimp [gluedCoord, gluedCoordFun] at hcd
    fin_cases a
    · exact Or.inl ⟨rfl, by simp at hcd; omega⟩
    · exact Or.inr (Or.inl ⟨rfl, by simp at hcd; omega⟩)
  · by_cases hj : j' = j
    · subst hj
      have hcd : cycleDist (4 * d + 3)
          (gluedCoord k (4 * d + 3) hL (.inr (j', ⟨t₀, by omega⟩)))
          (gluedCoord k (4 * d + 3) hL (.inr (j', t))) ≤ d :=
        Nat.cast_le.mp ((cycleDist_gluedCoord_le_edist hL _ _).trans h)
      rw [cycleDist_le_iff] at hcd
      dsimp [gluedCoord, gluedCoordFun] at hcd
      exact Or.inr (Or.inr (Or.inl ⟨t, rfl, by omega⟩))
    · have hcross := (gateDist_add_le_edist_of_ne (Ne.symm hj) ⟨t₀, by omega⟩ t).trans h
      exact Or.inr (Or.inr (Or.inr ⟨j', t, hj, rfl, Nat.cast_le.mp hcross⟩))

private lemma gluedCycles_branch_two_le {k d : ℕ} (hd : 2 ≤ d)
    {S : Finset (Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2)))}
    (hS : (gluedCycles k (4 * d + 3)).IsDistPackingDomSet d d (S : Set _))
    (j : Fin k) :
    2 ≤ (S.filter fun u ↦ ∃ t : Fin (4 * d + 3 - 2), u = .inr (j, t)).card := by
  let Sj := S.filter fun u ↦ ∃ t : Fin (4 * d + 3 - 2), u = .inr (j, t)
  have hdom_branch : ∀ t₀ : ℕ, ∀ ht₀ : t₀ < 4 * d + 1,
      d + 1 ≤ min (t₀ + 1) (4 * d + 1 - t₀) →
      ∃ t : Fin (4 * d + 1), .inr (j, t) ∈ S ∧
        ((t₀ ≤ t.val + d ∧ t.val ≤ t₀ + d) ∨
          (t.val < t₀ ∧ t.val + (4 * d + 3) ≤ t₀ + d) ∨
          (t₀ < t.val ∧ t₀ + (4 * d + 3) ≤ t.val + d)) := by
    intro t₀ ht₀ hgate
    obtain ⟨u, huS, hdu⟩ := hS.1 (.inr (j, ⟨t₀, by omega⟩))
    rcases edist_inr_le_elim j t₀ ht₀ u hdu with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨t, rfl, hcd⟩ | ⟨j', t, _, rfl, hcross⟩
    · omega
    · omega
    · exact ⟨t, Finset.mem_coe.mp huS, hcd⟩
    · dsimp [gateDist] at hcross; omega
  have hne_zero : Sj.card ≠ 0 := by
    obtain ⟨t, ht, _⟩ := hdom_branch (2 * d) (by omega) (by omega)
    exact Finset.card_ne_zero.mpr ⟨.inr (j, t), Finset.mem_filter.mpr ⟨ht, t, rfl⟩⟩
  by_contra hlt2
  have hcard1 : Sj.card = 1 := by change ¬ 2 ≤ Sj.card at hlt2; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
  have hu₀_mem := hu₀ ▸ Finset.mem_singleton_self u₀
  rw [Finset.mem_filter] at hu₀_mem
  obtain ⟨_, t₀, rfl⟩ := hu₀_mem
  have huniq : ∀ t : Fin (4 * d + 3 - 2), .inr (j, t) ∈ S → t = t₀ := fun t ht ↦ by
    have hmem : .inr (j, t) ∈ Sj := Finset.mem_filter.mpr ⟨ht, t, rfl⟩
    rw [hu₀, Finset.mem_singleton] at hmem
    exact (Prod.ext_iff.mp (Sum.inr.inj hmem)).2
  have hle2d : t₀.val ≤ 2 * d := by
    obtain ⟨t, ht, _⟩ := hdom_branch d (by omega) (by omega)
    obtain rfl := huniq t ht; have := t.isLt; omega
  have hge2d : 2 * d ≤ t₀.val := by
    obtain ⟨t, ht, _⟩ := hdom_branch (3 * d) (by omega) (by omega)
    obtain rfl := huniq t ht; have := t.isLt; omega
  have hinl1 : .inl 1 ∈ S := by
    obtain ⟨u, huS, hdu⟩ := hS.1 (.inr (j, ⟨d - 1, by omega⟩))
    rcases edist_inr_le_elim j (d - 1) (by omega) u hdu with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨t, rfl, _⟩ | ⟨j', t, _, rfl, hcross⟩
    · omega
    · exact Finset.mem_coe.mp huS
    · obtain rfl := huniq t (Finset.mem_coe.mp huS); omega
    · have := t.isLt; dsimp [gateDist] at hcross; omega
  have hinl0 : .inl 0 ∈ S := by
    obtain ⟨u, huS, hdu⟩ := hS.1 (.inr (j, ⟨3 * d + 1, by omega⟩))
    rcases edist_inr_le_elim j (3 * d + 1) (by omega) u hdu with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨t, rfl, _⟩ | ⟨j', t, _, rfl, hcross⟩
    · exact Finset.mem_coe.mp huS
    · omega
    · obtain rfl := huniq t (Finset.mem_coe.mp huS); omega
    · have := t.isLt; dsimp [gateDist] at hcross; omega
  have hp : ((d + 1 : ℕ) : ℕ∞) ≤ (gluedCycles k (4 * d + 3)).edist (.inl 0) (.inl 1) :=
    hS.2 (Finset.mem_coe.mpr hinl0) (Finset.mem_coe.mpr hinl1) (by simp)
  rw [show (gluedCycles k (4 * d + 3)).edist (.inl 0) (.inl 1) = 1 from
    edist_eq_one_iff_adj.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))] at hp
  have : d + 1 ≤ 1 := by exact_mod_cast hp
  omega

/-- Exact value $\gamma_d^d(G_k) = 2k$ for $L = 4d + 3$, $k \ge 2$, and $d \ge 2$. -/
theorem gluedCycles_packingDomNum (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    (gluedCycles k (4 * d + 3)).packingDomNum d d = ((2 * k : ℕ) : ℕ∞) := by
  classical
  have hL : 3 ≤ 4 * d + 3 := by omega
  refine le_antisymm ?_ ?_
  · let c₁ : Fin k → ℕ := fun j ↦ if j.val = 0 then d else d - 1
    let c₂ : Fin k → ℕ := fun j ↦ if j.val = 0 then 3 * d + 1 else 3 * d
    have hc1_lt : ∀ j, c₁ j < 4 * d + 3 - 2 := fun j ↦ by dsimp [c₁]; split_ifs <;> omega
    have hc2_lt : ∀ j, c₂ j < 4 * d + 3 - 2 := fun j ↦ by dsimp [c₂]; split_ifs <;> omega
    let p₁ : Fin k → Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2)) := fun j ↦ .inr (j, ⟨c₁ j, hc1_lt j⟩)
    let p₂ : Fin k → Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2)) := fun j ↦ .inr (j, ⟨c₂ j, hc2_lt j⟩)
    let S := Finset.univ.image p₁ ∪ Finset.univ.image p₂
    have hp1_branch (j) : p₁ j =
        gluedBranchFun k (4 * d + 3) hL j ⟨c₁ j + 2, by have := hc1_lt j; omega⟩ :=
      (gluedBranchFun_add_two k (4 * d + 3) hL j ⟨c₁ j, hc1_lt j⟩).symm
    have hp2_branch (j) : p₂ j =
        gluedBranchFun k (4 * d + 3) hL j ⟨c₂ j + 2, by have := hc2_lt j; omega⟩ :=
      (gluedBranchFun_add_two k (4 * d + 3) hL j ⟨c₂ j, hc2_lt j⟩).symm
    have hdom : (gluedCycles k (4 * d + 3)).IsDistDominatingSet d (S : Set _) := by
      have hp1_mem (j) : p₁ j ∈ (S : Set _) := Finset.mem_coe.mpr <|
        Finset.mem_union_left _ <| Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hp2_mem (j) : p₂ j ∈ (S : Set _) := Finset.mem_coe.mpr <|
        Finset.mem_union_right _ <| Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rintro (a | ⟨j, t⟩)
      · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · refine ⟨p₂ ⟨0, by omega⟩, hp2_mem _, ?_⟩
          rw [← gluedBranchFun_zero k (4 * d + 3) hL ⟨0, by omega⟩ (a := ⟨0, by omega⟩) rfl,
            hp2_branch, edist_gluedBranch, Nat.cast_le, cycleDist_mk_le_iff]
          dsimp [c₂]; omega
        · refine ⟨p₁ ⟨1, by omega⟩, hp1_mem _, ?_⟩
          rw [← gluedBranchFun_one k (4 * d + 3) hL ⟨1, by omega⟩ (a := ⟨1, by omega⟩) rfl,
            hp1_branch, edist_gluedBranch, Nat.cast_le, cycleDist_mk_le_iff]
          dsimp [c₁]; omega
      · have ht := (gluedBranchFun_add_two k (4 * d + 3) hL j t).symm
        have htlt := t.isLt
        by_cases hmid : t.val ≤ if j.val = 0 then 2 * d else 2 * d - 1
        · refine ⟨p₁ j, hp1_mem j, ?_⟩
          rw [ht, hp1_branch, edist_gluedBranch, Nat.cast_le, cycleDist_mk_le_iff]
          dsimp [c₁]; split_ifs at hmid ⊢ <;> omega
        · refine ⟨p₂ j, hp2_mem j, ?_⟩
          rw [ht, hp2_branch, edist_gluedBranch, Nat.cast_le, cycleDist_mk_le_iff]
          dsimp [c₂]; split_ifs at hmid ⊢ <;> omega
    have hpack : (gluedCycles k (4 * d + 3)).IsPacking d (S : Set _) := by
      have hgate1 : ∀ j, d ≤ gateDist (p₁ j) := fun j ↦ by
        dsimp [p₁, gateDist, c₁]; split_ifs <;> omega
      have hgate2 : ∀ j, d ≤ gateDist (p₂ j) := fun j ↦ by
        dsimp [p₂, gateDist, c₂]; split_ifs <;> omega
      have hp12 : ∀ j, ((d + 1 : ℕ) : ℕ∞) ≤ (gluedCycles k (4 * d + 3)).edist (p₁ j) (p₂ j) := by
        intro j
        rw [hp1_branch, hp2_branch, edist_gluedBranch, Nat.cast_le]
        apply add_one_le_cycleDist_mk <;> dsimp [c₁, c₂] <;> split_ifs <;> omega
      have hcross : ∀ {j₁ j₂ : Fin k} {t₁ t₂ : Fin (4 * d + 3 - 2)},
          j₁ ≠ j₂ → d ≤ gateDist (k := k) (L := 4 * d + 3) (.inr (j₁, t₁)) →
          d ≤ gateDist (k := k) (L := 4 * d + 3) (.inr (j₂, t₂)) →
          ((d + 1 : ℕ) : ℕ∞) ≤
            (gluedCycles k (4 * d + 3)).edist (.inr (j₁, t₁)) (.inr (j₂, t₂)) :=
        fun hne _ _ ↦ le_trans (Nat.cast_le.mpr (by omega)) (gateDist_add_le_edist_of_ne hne _ _)
      intro u hu v hv hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu1 | hu2 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv1 | hv2
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv1
        exact hcross (fun h ↦ hne (congrArg p₁ h)) (hgate1 j₁) (hgate1 j₂)
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu1
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv2
        rcases eq_or_ne j₁ j₂ with rfl | hj
        · exact hp12 j₁
        · exact hcross hj (hgate1 j₁) (hgate2 j₂)
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu2
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv1
        rcases eq_or_ne j₁ j₂ with rfl | hj
        · rw [SimpleGraph.edist_comm]; exact hp12 j₁
        · exact hcross hj (hgate2 j₁) (hgate1 j₂)
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu2
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv2
        exact hcross (fun h ↦ hne (congrArg p₂ h)) (hgate2 j₁) (hgate2 j₂)
    have hcard : S.card ≤ 2 * k :=
      (Finset.card_union_le _ _).trans <|
        (add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp; omega)
    exact (packingDomNum_le_card S ⟨hdom, hpack⟩).trans (Nat.cast_le.mpr hcard)
  · refine le_packingDomNum_of_finset fun S hS ↦ Nat.cast_le.mpr ?_
    let B : Fin k → Finset (Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2))) := fun j ↦
      S.filter fun u ↦ ∃ t : Fin (4 * d + 3 - 2), u = .inr (j, t)
    have hsub : (Finset.univ : Finset (Fin k)).biUnion B ⊆ S :=
      Finset.biUnion_subset.mpr fun j _ ↦ Finset.filter_subset _ S
    calc 2 * k
        = ∑ _j : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin k, (B j).card :=
          Finset.sum_le_sum fun j _ ↦ gluedCycles_branch_two_le hd hS j
      _ = ((Finset.univ : Finset (Fin k)).biUnion B).card :=
          (Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
            rw [Finset.mem_filter] at hu1 hu2
            obtain ⟨t₁, rfl⟩ := hu1.2; obtain ⟨t₂, ht2⟩ := hu2.2
            exact hne (Prod.ext_iff.mp (Sum.inr.inj ht2)).1).symm
      _ ≤ S.card := Finset.card_le_card hsub

/-! ### 4. Strong-Product Upper Bound on $G_k \boxtimes C_{4d+3}$ -/

private def prodPtVal (d : ℕ) : Fin 8 → ℕ × ℕ
  | 0 => (0, d)
  | 1 => (0, 3 * d)
  | 2 => (1, 4 * d + 1)
  | 3 => (d + 1, 2 * d)
  | 4 => (d + 2, 4 * d + 2)
  | 5 => (2 * d + 2, d)
  | 6 => (2 * d + 2, 3 * d + 1)
  | 7 => (3 * d + 3, 4 * d + 2)

private lemma prodPtVal_lt {d : ℕ} (hd : 2 ≤ d) (i : Fin 8) :
    (prodPtVal d i).1 < 4 * d + 3 ∧ (prodPtVal d i).2 < 4 * d + 3 := by
  fin_cases i
  · exact ⟨by change 0 < _; omega, by change d < _; omega⟩
  · exact ⟨by change 0 < _; omega, by change 3 * d < _; omega⟩
  · exact ⟨by change 1 < _; omega, by change 4 * d + 1 < _; omega⟩
  · exact ⟨by change d + 1 < _; omega, by change 2 * d < _; omega⟩
  · exact ⟨by change d + 2 < _; omega, by change 4 * d + 2 < _; omega⟩
  · exact ⟨by change 2 * d + 2 < _; omega, by change d < _; omega⟩
  · exact ⟨by change 2 * d + 2 < _; omega, by change 3 * d + 1 < _; omega⟩
  · exact ⟨by change 3 * d + 3 < _; omega, by change 4 * d + 2 < _; omega⟩

private def prodPt (d : ℕ) (hd : 2 ≤ d) (i : Fin 8) : Fin (4 * d + 3) × Fin (4 * d + 3) :=
  (⟨(prodPtVal d i).1, (prodPtVal_lt hd i).1⟩, ⟨(prodPtVal d i).2, (prodPtVal_lt hd i).2⟩)

private def domIdx (d x y : ℕ) : Fin 8 :=
  if x ≤ d then if y ≤ 2 * d then 0 else if y ≤ 4 * d then 1 else 2
  else if x = d + 1 then if y ≤ d - 1 then 4 else if y ≤ 3 * d then 3 else 2
  else if x ≤ 2 * d + 2 then if y ≤ 2 * d then 5 else if y ≤ 4 * d + 1 then 6 else 4
  else if x ≤ 3 * d + 2 then if y ≤ 2 * d then 5 else if y ≤ 4 * d + 1 then 6 else 7
  else if x = 3 * d + 3 then if y ≤ 2 * d then 0 else if y ≤ 4 * d then 1 else 7
  else if y ≤ 2 * d then 0 else if y ≤ 4 * d then 1 else 2

private lemma prodPt_dom {d : ℕ} (hd : 2 ≤ d) (x y : Fin (4 * d + 3)) :
    ∃ i : Fin 8,
      cycleDist (4 * d + 3) x (prodPt d hd i).1 ≤ d ∧
        cycleDist (4 * d + 3) y (prodPt d hd i).2 ≤ d := by
  refine ⟨domIdx d x.val y.val, ?_⟩
  have hx := x.isLt; have hy := y.isLt
  dsimp only [domIdx]
  split_ifs <;>
    exact ⟨cycleDist_le_right_mk _ (by dsimp [prodPt, prodPtVal]; omega),
      cycleDist_le_right_mk _ (by dsimp [prodPt, prodPtVal]; omega)⟩

private lemma prodPt_pack {d : ℕ} (hd : 2 ≤ d) {i j : Fin 8} (hne : i ≠ j) :
    d + 1 ≤ max (cycleDist (4 * d + 3) (prodPt d hd i).1 (prodPt d hd j).1)
      (cycleDist (4 * d + 3) (prodPt d hd i).2 (prodPt d hd j).2) := by
  have hsym : ∀ {a b : Fin 8}, a.val < b.val →
      d + 1 ≤ max (cycleDist (4 * d + 3) (prodPt d hd a).1 (prodPt d hd b).1)
        (cycleDist (4 * d + 3) (prodPt d hd a).2 (prodPt d hd b).2) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab
    all_goals
      first
      | exact le_max_of_le_left
          (add_one_le_cycleDist_mk _ _
            (by dsimp [prodPtVal]; omega) (by dsimp [prodPtVal]; omega))
      | exact le_max_of_le_right
          (add_one_le_cycleDist_mk _ _
            (by dsimp [prodPtVal]; omega) (by dsimp [prodPtVal]; omega))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hsym hlt
  · rw [cycleDist_comm (prodPt d hd i).1, cycleDist_comm (prodPt d hd i).2]
    exact hsym hgt

private def branchProd (k d : ℕ) (hd : 2 ≤ d) (j : Fin k) (i : Fin 8) :
    (Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2))) × Fin (4 * d + 3) :=
  (gluedBranchFun k (4 * d + 3) (by omega) j (prodPt d hd i).1, (prodPt d hd i).2)

private lemma branchProd_shared {k d : ℕ} (hd : 2 ≤ d) (j₀ j : Fin k) {i : Fin 8}
    (hi : i.val < 3) : branchProd k d hd j i = branchProd k d hd j₀ i := by
  fin_cases i <;>
    first
    | exact absurd hi (by decide)
    | simp [branchProd, prodPt, prodPtVal, gluedBranchFun]

private lemma branchProd_inr {k d : ℕ} (hd : 2 ≤ d) (j : Fin k) (m : Fin 5) :
    ∃ t : Fin (4 * d + 3 - 2),
      (branchProd k d hd j ⟨m.val + 3, by omega⟩).1 = .inr (j, t) ∧
      d ≤ gateDist (k := k) (L := 4 * d + 3) (.inr (j, t)) := by
  fin_cases m <;> dsimp [branchProd, prodPt, prodPtVal, gluedBranchFun]
  · exact ⟨⟨d - 1, by omega⟩, by simp; omega, by simp [gateDist]; omega⟩
  · exact ⟨⟨d, by omega⟩, by simp, by simp [gateDist]; omega⟩
  · exact ⟨⟨2 * d, by omega⟩, by simp, by simp [gateDist]; omega⟩
  · exact ⟨⟨2 * d, by omega⟩, by simp, by simp [gateDist]; omega⟩
  · exact ⟨⟨3 * d + 1, by omega⟩, by simp, by simp [gateDist]; omega⟩

/-- Upper bound $\gamma_d^d(G_k \boxtimes C_{4d+3}) \le 5k + 3$ for $k \ge 2$ and $d \ge 2$. -/
theorem gluedCycles_strongProd_packingDomNum_le (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    (gluedCycles k (4 * d + 3) ⊠ cycleGraph (4 * d + 3)).packingDomNum d d ≤
      ((5 * k + 3 : ℕ) : ℕ∞) := by
  classical
  have hL : 3 ≤ 4 * d + 3 := by omega
  let j₀ : Fin k := ⟨0, by omega⟩
  let shared : Finset ((Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2))) × Fin (4 * d + 3)) :=
    (Finset.univ : Finset (Fin 3)).image fun i ↦ branchProd k d hd j₀ ⟨i.val, by omega⟩
  let priv : Finset ((Fin 2 ⊕ (Fin k × Fin (4 * d + 3 - 2))) × Fin (4 * d + 3)) :=
    (Finset.univ : Finset (Fin k × Fin 5)).image fun p ↦
      branchProd k d hd p.1 ⟨p.2.val + 3, by omega⟩
  let S := shared ∪ priv
  have hmem_S : ∀ (j : Fin k) (i : Fin 8), branchProd k d hd j i ∈ (S : Set _) := by
    intro j i
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hi : i.val < 3
    · left; rw [branchProd_shared hd j₀ j hi]
      exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    · right
      exact Finset.mem_image.mpr
        ⟨(j, ⟨i.val - 3, by omega⟩), Finset.mem_univ _, by congr 1; ext; dsimp; omega⟩
  have hdom : (gluedCycles k (4 * d + 3) ⊠ cycleGraph (4 * d + 3)).IsDistDominatingSet d
      (S : Set _) := by
    rintro ⟨u, y⟩
    have hvert : ∃ (j : Fin k) (x : Fin (4 * d + 3)),
        u = gluedBranchFun k (4 * d + 3) hL j x := by
      rcases u with a | ⟨j, t⟩
      · fin_cases a
        · exact ⟨j₀, ⟨0, by omega⟩, by simp [gluedBranchFun]⟩
        · exact ⟨j₀, ⟨1, by omega⟩, by simp [gluedBranchFun]⟩
      · exact ⟨j, ⟨t.val + 2, by omega⟩, (gluedBranchFun_add_two _ _ _ _ _).symm⟩
    obtain ⟨j, x, rfl⟩ := hvert
    obtain ⟨i, hx, hy⟩ := prodPt_dom hd x y
    refine ⟨branchProd k d hd j i, hmem_S j i, ?_⟩
    dsimp [branchProd]
    rw [edist_strongProd, max_le_iff, edist_gluedBranch, edist_cycleGraph,
      Nat.cast_le, Nat.cast_le]
    exact ⟨hx, hy⟩
  have hpack : (gluedCycles k (4 * d + 3) ⊠ cycleGraph (4 * d + 3)).IsPacking d (S : Set _) := by
    have hsame : ∀ (j : Fin k) {i₁ i₂ : Fin 8}, i₁ ≠ i₂ →
        ((d + 1 : ℕ) : ℕ∞) ≤ (gluedCycles k (4 * d + 3) ⊠ cycleGraph (4 * d + 3)).edist
          (branchProd k d hd j i₁) (branchProd k d hd j i₂) := by
      intro j i₁ i₂ hne
      dsimp [branchProd]
      rw [edist_strongProd, edist_gluedBranch, edist_cycleGraph, ← Nat.mono_cast.map_max,
        Nat.cast_le]
      exact prodPt_pack hd hne
    intro u hu v hv huv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu1 | hu2 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv1 | hv2
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv1
      exact hsame j₀ fun h ↦ huv (congrArg (branchProd k d hd j₀) h)
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨⟨j₂, m₂⟩, _, rfl⟩ := Finset.mem_image.mp hv2
      rw [← branchProd_shared hd j₀ j₂ (i := ⟨i₁.val, by omega⟩) i₁.isLt]
      exact hsame j₂ fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    · obtain ⟨⟨j₁, m₁⟩, _, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv1
      rw [← branchProd_shared hd j₀ j₁ (i := ⟨i₂.val, by omega⟩) i₂.isLt]
      exact hsame j₁ fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    · obtain ⟨⟨j₁, m₁⟩, _, rfl⟩ := Finset.mem_image.mp hu2
      obtain ⟨⟨j₂, m₂⟩, _, rfl⟩ := Finset.mem_image.mp hv2
      rcases eq_or_ne j₁ j₂ with rfl | hj
      · exact hsame j₁ fun h ↦ huv (congrArg (branchProd k d hd j₁) h)
      · obtain ⟨t₁, ht1, hg1⟩ := branchProd_inr hd j₁ m₁
        obtain ⟨t₂, ht2, hg2⟩ := branchProd_inr hd j₂ m₂
        rw [edist_strongProd]
        refine le_trans ?_ (le_max_left _ _)
        rw [ht1, ht2]
        exact le_trans (Nat.cast_le.mpr (by omega)) (gateDist_add_le_edist_of_ne hj t₁ t₂)
  have hcard : S.card ≤ 5 * k + 3 :=
    (Finset.card_union_le _ _).trans <|
      (add_le_add Finset.card_image_le Finset.card_image_le).trans (by
        simp [Fintype.card_prod]; ring_nf; rfl)
  exact (packingDomNum_le_card S ⟨hdom, hpack⟩).trans (Nat.cast_le.mpr hcard)

/-! ### 5. Main Theorems: Theorem 6.1 and Remark 6.2 -/

/-- Arbitrarily large strong-product submultiplicativity gap for $d = p \ge 2$: for every
$d \ge 2$ and every $M \in \mathbb{N}$, there exist finite connected graphs $G$ and $H$ with $H$
isomorphic to a cycle $C_n$ ($n \ge 3$) such that $\gamma_d^d(G)$, $\gamma_d^d(H)$, and
$\gamma_d^d(G \boxtimes H)$ are finite and
$\gamma_d^d(G)\gamma_d^d(H) - \gamma_d^d(G \boxtimes H) \ge M$. -/
theorem remark_6_2 (d : ℕ) (hd : 2 ≤ d) (M : ℕ) :
    ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ),
      Finite V ∧ Finite W ∧ 3 ≤ n ∧ G.Connected ∧ H.Connected ∧
      Nonempty (H ≃g cycleGraph n) ∧
      G.packingDomNum d d < ⊤ ∧ H.packingDomNum d d < ⊤ ∧
      (G ⊠ H).packingDomNum d d < ⊤ ∧
      (M : ℤ) ≤ ((G.packingDomNum d d).toNat : ℤ) * ((H.packingDomNum d d).toNat : ℤ) -
        (((G ⊠ H).packingDomNum d d).toNat : ℤ) ∧
      (G ⊠ H).packingDomNum d d + (M : ℕ∞) ≤ G.packingDomNum d d * H.packingDomNum d d := by
  let k := M + 3
  let L := 4 * d + 3
  have hk : 2 ≤ k := by omega
  have hL : 3 ≤ L := by omega
  refine ⟨Fin 2 ⊕ (Fin k × Fin (L - 2)), Fin L, gluedCycles k L, cycleGraph L, L,
    inferInstance, inferInstance, hL, gluedCycles_connected hL,
    connected_cycleGraph (by omega), ⟨SimpleGraph.Iso.refl⟩, ?_⟩
  have hG : (gluedCycles k L).packingDomNum d d = ((2 * k : ℕ) : ℕ∞) :=
    gluedCycles_packingDomNum k d hk hd
  have hH : (cycleGraph L).packingDomNum d d = 3 := cycleGraph_packingDomNum_four_mul_add_three hd
  have hGH_le : (gluedCycles k L ⊠ cycleGraph L).packingDomNum d d ≤ ((5 * k + 3 : ℕ) : ℕ∞) :=
    gluedCycles_strongProd_packingDomNum_le k d hk hd
  have hGH_toNat := ENat.toNat_le_of_le_natCast hGH_le
  refine ⟨hG ▸ ENat.natCast_lt_top _, hH ▸ ENat.natCast_lt_top 3,
    hGH_le.trans_lt (ENat.natCast_lt_top _), ?_, ?_⟩
  · rw [show ((gluedCycles k L).packingDomNum d d).toNat = 2 * k by rw [hG, ENat.toNat_natCast],
      show ((cycleGraph L).packingDomNum d d).toNat = 3 by rw [hH]; rfl]
    omega
  · calc (gluedCycles k L ⊠ cycleGraph L).packingDomNum d d + (M : ℕ∞)
        ≤ ((5 * k + 3 : ℕ) : ℕ∞) + (M : ℕ∞) := add_le_add_left hGH_le _
      _ = ((2 * k * 3 : ℕ) : ℕ∞) := by norm_cast; dsimp [k]; omega
      _ = (gluedCycles k L).packingDomNum d d * (cycleGraph L).packingDomNum d d := by
          rw [hG, hH, Nat.cast_mul]; rfl

/-- Arbitrarily large strong-product submultiplicativity gap for $d = p = 2$: for every
$M \in \mathbb{N}$, there exist finite connected graphs $G, H$ with $H \simeq C_n$ ($n \ge 3$)
such that $\gamma_2^2(G)$, $\gamma_2^2(H)$, and $\gamma_2^2(G \boxtimes H)$ are finite and
$\gamma_2^2(G)\gamma_2^2(H) - \gamma_2^2(G \boxtimes H) \ge M$. -/
theorem theorem_6_1 (M : ℕ) :
    ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ),
      Finite V ∧ Finite W ∧ 3 ≤ n ∧ G.Connected ∧ H.Connected ∧
      Nonempty (H ≃g cycleGraph n) ∧
      G.packingDomNum 2 2 < ⊤ ∧ H.packingDomNum 2 2 < ⊤ ∧
      (G ⊠ H).packingDomNum 2 2 < ⊤ ∧
      (M : ℤ) ≤ ((G.packingDomNum 2 2).toNat : ℤ) * ((H.packingDomNum 2 2).toNat : ℤ) -
        (((G ⊠ H).packingDomNum 2 2).toNat : ℤ) ∧
      (G ⊠ H).packingDomNum 2 2 + (M : ℕ∞) ≤ G.packingDomNum 2 2 * H.packingDomNum 2 2 :=
  remark_6_2 2 (by decide) M

/-! ### 6. Distance-Domination Counterexamples and Remark 6.2 Erratum Witness -/

/-- Counterexample refuting $\gamma_d(G \boxtimes H) = \gamma_d(G)\gamma_d(H)$: for $t = 0$ or
$t \ge 2$, $d = \lfloor 5(t + 1) / 2 \rfloor$, and $N = 11(t + 1)$,
$\gamma_d(C_N \boxtimes C_N) \le 7 < 9 = \gamma_d(C_N)\gamma_d(C_N)$. -/
theorem distDomNum_torus_minus_two (t : ℕ) (ht : t = 0 ∨ 2 ≤ t) :
    let d := (5 * (t + 1)) / 2
    let N := 11 * (t + 1)
    (cycleGraph N).distDomNum d = 3 ∧
      (cycleGraph N ⊠ cycleGraph N).distDomNum d ≤ 7 ∧
      (cycleGraph N ⊠ cycleGraph N).distDomNum d <
        (cycleGraph N).distDomNum d * (cycleGraph N).distDomNum d := by
  intro d N
  have hd_div : 2 * d + (5 * (t + 1)) % 2 = 5 * (t + 1) := Nat.div_add_mod (5 * (t + 1)) 2
  have hd_mod : (5 * (t + 1)) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hN3 : 3 ≤ N := by omega
  have hN2 : 2 * d + 2 ≤ N := by omega
  have hq3 : (N + 2 * d) / (2 * d + 1) = 3 := by
    have hlo : 3 * (2 * d + 1) ≤ N + 2 * d := by omega
    have hhi : N + 2 * d < 4 * (2 * d + 1) := by omega
    rw [Nat.mul_comm 4 (2 * d + 1)] at hhi
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
      ((Nat.le_div_iff_mul_le (by omega)).mpr hlo)
  have hC0 : (cycleGraph N).packingDomNum d 0 = 3 := by
    rw [theorem_2_4_nat N d 0 hN3 (by omega) hN2, hq3]
    split_ifs with hcond
    · rfl
    · omega
  have hdistC : (cycleGraph N).distDomNum d = 3 := by
    have h := (packingDomNum_zero_eq_distDomNum (cycleGraph N) d).symm.trans hC0
    exact_mod_cast h
  have hprod_le : (cycleGraph N ⊠ cycleGraph N).packingDomNum d 0 ≤ 7 :=
    (proposition_2_1 (cycleGraph N ⊠ cycleGraph N) le_rfl (Nat.zero_le (3 * t + 2))).trans
      (theorem_5_1 t ht).2.1
  have hdistP : (cycleGraph N ⊠ cycleGraph N).distDomNum d ≤ 7 := by
    rw [packingDomNum_zero_eq_distDomNum] at hprod_le
    exact_mod_cast hprod_le
  refine ⟨hdistC, hdistP, ?_⟩
  rw [hdistC]
  omega

/-- General-$d$ counterexample refuting $\gamma_d(G \boxtimes H) = \gamma_d(G)\gamma_d(H)$ for
every $d \ge 1$: when $m \ge 2d + 2$, $n \ge 4d + 3$, and
$m \bmod (2d + 1), n \bmod (2d + 1) \in [1, d]$,
$\gamma_d(C_m \boxtimes C_n) \le \gamma_d(C_m)\gamma_d(C_n) - 1 <
\gamma_d(C_m)\gamma_d(C_n)$. -/
theorem distDomNum_torus_minus_one (m n d : ℕ) (hd : 1 ≤ d)
    (hm : 2 * d + 2 ≤ m) (hn : 4 * d + 3 ≤ n)
    (hm_mod : 1 ≤ m % (2 * d + 1) ∧ m % (2 * d + 1) ≤ d)
    (hn_mod : 1 ≤ n % (2 * d + 1) ∧ n % (2 * d + 1) ≤ d) :
    (cycleGraph m ⊠ cycleGraph n).distDomNum d ≤
        (cycleGraph m).distDomNum d * (cycleGraph n).distDomNum d - 1 ∧
      (cycleGraph m ⊠ cycleGraph n).distDomNum d <
        (cycleGraph m).distDomNum d * (cycleGraph n).distDomNum d := by
  have h53 := theorem_5_3 m n d 0 hd (Nat.zero_le d) hm hn hm_mod hn_mod
  rw [packingDomNum_zero_eq_distDomNum, packingDomNum_zero_eq_distDomNum,
    packingDomNum_zero_eq_distDomNum, ← Nat.cast_mul, ← Nat.cast_one,
    ← ENat.natCast_sub] at h53
  have hle : (cycleGraph m ⊠ cycleGraph n).distDomNum d ≤
      (cycleGraph m).distDomNum d * (cycleGraph n).distDomNum d - 1 := by
    exact_mod_cast h53
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hm_pos : 1 ≤ (cycleGraph m).distDomNum d := one_le_distDomNum_of_nonempty (cycleGraph m) d
  have hn_pos : 1 ≤ (cycleGraph n).distDomNum d := one_le_distDomNum_of_nonempty (cycleGraph n) d
  have hmul_pos : 1 ≤ (cycleGraph m).distDomNum d * (cycleGraph n).distDomNum d :=
    Nat.mul_pos hm_pos hn_pos
  exact ⟨hle, by omega⟩

/-- Concrete counterexample at $d = 2$ and $k = 5$ showing that replacing $C_{4d+3}$ with
$C_{4k+3}$ in the $G_k \boxtimes C_L$ gap inequality fails: $3 \cdot 2k - (k - 3) = 28$,
whereas $\gamma_2^2(G_5)\gamma_2^2(C_{23}) - (5 - 3) = 10 \cdot 5 - 2 = 48 \ne 28$. -/
theorem remark_6_2_display_typo_counterexample :
    ((3 * 2 * 5 - (5 - 3) : ℕ) : ℕ∞) ≠
      (gluedCycles 5 (4 * 2 + 3)).packingDomNum 2 2 *
        (cycleGraph (4 * 5 + 3)).packingDomNum 2 2 - ((5 - 3 : ℕ) : ℕ∞) := by
  have hG : (gluedCycles 5 (4 * 2 + 3)).packingDomNum 2 2 = 10 := by
    simpa using gluedCycles_packingDomNum 5 2 (by decide) (by decide)
  have hC : (cycleGraph (4 * 5 + 3)).packingDomNum 2 2 = 5 := by
    rw [theorem_2_4_nat 23 2 2 (by decide) (by decide) (by decide)]
    decide
  rw [hG, hC]
  decide

end Papers.arxiv_2510_02749

end
