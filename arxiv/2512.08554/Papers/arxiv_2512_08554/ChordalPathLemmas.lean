module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPathPrelims
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 2.1 Structural Lemmas for Induced Path Minimizers

This module establishes the decomposition of a `Δ`-minimizing nonnegative integer combination
`(λ, Ψ)` around a simplicial vertex `v` and neighbor `u ∈ N(v)` in Section 2.1 of
arXiv:2512.08554, proving Lemmas 2.5–2.10 together with the Case-1 counterexample for literal
Lemma 2.7 (`lem:psiuI1complete`).

## Main definitions

* `pathCombInt`: nonnegative integer combination `∑ P, λ_P ξ^P`.
* `IsPathValid`, `deltaEdge`, `totalDelta`, `IsPathMinimizer`: Conditions (i)–(iii) of Section 2.1.
* `psiU`, `psi2U`, `psiI2U`, `psiI1U`, `psiUV`, `K2U`: the decomposition of `Ψ` around `u ∈ N(v)`.
* `lem27CounterexampleGraph`: 5-vertex chordal counterexample for literal Lemma 2.7.

## Main results

* `delta_eq_zero_or_psiU_empty`: **Lemma 2.5** (`lem:psiuemptyR`).
* `delta_eq_zero_or_psiI1_nonempty`: **Lemma 2.6** (`lem:psiuI1nonempty`).
* `lemma_psiuI1complete_counterexample`: 5-vertex chordal witness showing that literal
  **Lemma 2.7** (`lem:psiuI1complete`) requires the `Δ_{uv} = 0 ∨ ...` disjunct.
* `delta_eq_zero_or_psiI1_complete`: repaired **Lemma 2.7** (`lem:psiuI1complete`).
* `delta_eq_zero_or_lambda_uv_zero`: **Lemma 2.8** (`lem:lambdauvzero`).
* `delta_eq_zero_or_K2u_nonempty`: **Lemma 2.9** (`main.tex:661`).
* `delta_eq_zero_or_psiUV_complete`: **Lemma 2.10** (`lem:psiuvcomplete`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph

/-! ### Section 2.1 Definitions: Combinations, Minimizers, and Path Classes -/

/-- Integer combination `∑ W, λ_W ξ^W` of extended incidence vectors. -/
@[expose] noncomputable def pathCombInt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) : ExtIntVec G :=
  ∑ W : Finset V, (lam W : ℤ) • extIncidenceInt G W

theorem pathCombInt_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : Finset V → ℕ) :
    pathCombInt G lam = ∑ W : Finset V, (lam W : ℤ) • extIncidenceInt G W := by rfl

/-- Conditions (i)–(ii) of Section 2.1 (`main.tex:544-546`) for a nonnegative integer combination
`λ` of induced paths of `G` with respect to an integer vector `z*` and simplicial vertex `v`. -/
@[expose] def IsPathValid {V : Type*} [Fintype V] (G : SimpleGraph V) (z_star : ExtIntVec G)
    (v : V) (lam : Finset V → ℕ) : Prop :=
  (∀ P : Finset V, 0 < lam P → IsInducedPath G P) ∧
  (∀ idx : ExtIdx G, pathCombInt G lam idx ≤ z_star idx) ∧
  (∀ x : V, x ≠ v → pathCombInt G lam (.inl x) = z_star (.inl x)) ∧
  (∀ e : G.edgeSet, v ∉ e.1 → pathCombInt G lam (.inr e) = z_star (.inr e))

/-- Edge slack `Δ_{uv}(λ, Ψ) = y*_{uv} - y'_{uv}` for an edge incident to `v`. -/
@[expose] noncomputable def deltaEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z_star : ExtIntVec G) (v : V) (lam : Finset V → ℕ) (u : V) : ℤ :=
  edgeIntVal z_star u v - edgeIntVal (pathCombInt G lam) u v

theorem deltaEdge_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (z_star : ExtIntVec G)
    (v : V) (lam : Finset V → ℕ) (u : V) :
    deltaEdge G z_star v lam u =
      edgeIntVal z_star u v - edgeIntVal (pathCombInt G lam) u v := by rfl

/-- Total slack `Δ(λ, Ψ) = ∑_{e ∈ δ(v)} Δ_e(λ, Ψ)` (`main.tex:547-550`). -/
@[expose] noncomputable def totalDelta {V : Type*} [Fintype V] (G : SimpleGraph V)
    (z_star : ExtIntVec G) (v : V) (lam : Finset V → ℕ) : ℤ := by
  classical
  exact ∑ u ∈ G.neighborFinset v, deltaEdge G z_star v lam u

/-- Conditions (i)–(iii) of Section 2.1 (`main.tex:544-551`): `λ` satisfies (i)–(ii) and minimizes
`Δ(λ, Ψ)` among all valid combinations. -/
@[expose] def IsPathMinimizer {V : Type*} [Fintype V] (G : SimpleGraph V) (z_star : ExtIntVec G)
    (v : V) (lam : Finset V → ℕ) : Prop :=
  IsPathValid G z_star v lam ∧
  ∀ lam' : Finset V → ℕ, IsPathValid G z_star v lam' →
    totalDelta G z_star v lam ≤ totalDelta G z_star v lam'

/-- `Ψ^u`: paths in the support of `λ` having `u` as an extremity and containing no other vertex
of `N[v]` (`main.tex:564`). -/
noncomputable def psiU {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P ↦
    0 < lam P ∧ IsPathExtremity G P u ∧ v ∉ P ∧ ∀ w ∈ P, w ≠ u → ¬ G.Adj v w

/-- `Ψ_2^u`: paths in the support of `λ` having `u` as an extremity and containing another vertex
`w ∈ N(v)` (`main.tex:565`). -/
noncomputable def psi2U {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P ↦
    0 < lam P ∧ IsPathExtremity G P u ∧ v ∉ P ∧ ∃ w ∈ P, w ≠ u ∧ G.Adj v w

/-- `Ψ_{I_2}^u`: paths in the support of `λ` having `u` in their interior and containing another
vertex `w ∈ N(v)` (`main.tex:566`). -/
noncomputable def psiI2U {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P ↦
    0 < lam P ∧ IsPathInterior G P u ∧ v ∉ P ∧ ∃ w ∈ P, w ≠ u ∧ G.Adj v w

/-- `Ψ_{I_1}^u`: paths in the support of `λ` having `u` in their interior and containing no other
vertex of `N[v]` (`main.tex:567`). -/
noncomputable def psiI1U {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P ↦
    0 < lam P ∧ IsPathInterior G P u ∧ v ∉ P ∧ ∀ w ∈ P, w ≠ u → ¬ G.Adj v w

/-- `Ψ_u^v`: paths in the support of `λ` containing both `u` and `v` (`main.tex:568`). -/
noncomputable def psiUV {V : Type*} [Fintype V] (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun P ↦ 0 < lam P ∧ u ∈ P ∧ v ∈ P

/-- `K_2^u := {w ∈ N(v) \ {u} : ∃ P ∈ Ψ_2^u, w ∈ P}` (`main.tex:611`). -/
noncomputable def K2U {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (lam : Finset V → ℕ)
    (u : V) : Finset V := by
  classical
  exact ((G.neighborFinset v).erase u).filter fun w ↦ ∃ P ∈ psi2U G v lam u, w ∈ P

theorem mem_psiU_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} {lam : Finset V → ℕ}
    {P : Finset V} :
    P ∈ psiU G v lam u ↔
      0 < lam P ∧ IsPathExtremity G P u ∧ v ∉ P ∧ ∀ w ∈ P, w ≠ u → ¬ G.Adj v w := by
  classical simp [psiU]

theorem mem_psi2U_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} {lam : Finset V → ℕ}
    {P : Finset V} :
    P ∈ psi2U G v lam u ↔
      0 < lam P ∧ IsPathExtremity G P u ∧ v ∉ P ∧ ∃ w ∈ P, w ≠ u ∧ G.Adj v w := by
  classical simp [psi2U]

theorem mem_psiI2U_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} {lam : Finset V → ℕ}
    {P : Finset V} :
    P ∈ psiI2U G v lam u ↔
      0 < lam P ∧ IsPathInterior G P u ∧ v ∉ P ∧ ∃ w ∈ P, w ≠ u ∧ G.Adj v w := by
  classical simp [psiI2U]

theorem mem_psiI1U_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} {lam : Finset V → ℕ}
    {P : Finset V} :
    P ∈ psiI1U G v lam u ↔
      0 < lam P ∧ IsPathInterior G P u ∧ v ∉ P ∧ ∀ w ∈ P, w ≠ u → ¬ G.Adj v w := by
  classical simp [psiI1U]

theorem mem_psiUV_iff {V : Type*} [Fintype V] {v u : V} {lam : Finset V → ℕ} {P : Finset V} :
    P ∈ psiUV v lam u ↔ 0 < lam P ∧ u ∈ P ∧ v ∈ P := by
  classical simp [psiUV]

theorem mem_K2U_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v u w : V} {lam : Finset V → ℕ} :
    w ∈ K2U G v lam u ↔ w ≠ u ∧ G.Adj v w ∧ ∃ P ∈ psi2U G v lam u, w ∈ P := by
  classical
  simp [K2U, SimpleGraph.mem_neighborFinset, and_assoc]

/-! ### Shared Algebraic & Structural Helpers -/

theorem pathCombInt_inl {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : Finset V → ℕ)
    (x : V) [DecidablePred fun W : Finset V ↦ x ∈ W] :
    pathCombInt G lam (.inl x) = ∑ W : Finset V, if x ∈ W then (lam W : ℤ) else 0 := by
  simp only [pathCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [extIncidenceInt_inl]
  split_ifs <;> simp

theorem edgeIntVal_pathCombInt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) {a b : V} (hab : G.Adj a b)
    [DecidablePred fun W : Finset V ↦ a ∈ W ∧ b ∈ W] :
    edgeIntVal (pathCombInt G lam) a b =
      ∑ W : Finset V, if a ∈ W ∧ b ∈ W then (lam W : ℤ) else 0 := by
  rw [edgeIntVal_of_adj _ hab]
  simp only [pathCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  have hiff : (∀ z ∈ s(a, b), z ∈ W) ↔ a ∈ W ∧ b ∈ W := by
    simp only [Sym2.mem_iff]
    exact ⟨fun h ↦ ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩,
      fun ⟨ha, hb⟩ z hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
  by_cases h : a ∈ W ∧ b ∈ W
  · rw [extIncidenceInt_inr_of_mem G (hiff.mpr h), ite_eq_left h, mul_one]
  · rw [extIncidenceInt_inr_of_notMem G (mt hiff.mp h), ite_eq_right h, mul_zero]

/-- Increment the coefficient of path `Q` in `λ` by `1`. -/
@[expose] def lamAdd {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) (Q : Finset V) :
    Finset V → ℕ :=
  fun W ↦ if W = Q then lam W + 1 else lam W

theorem lamAdd_apply {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) (Q W : Finset V) :
    lamAdd lam Q W = if W = Q then lam W + 1 else lam W := by rfl

/-- Decrement the coefficient of path `Q` in `λ` by `1`. -/
@[expose] def lamSub {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) (Q : Finset V) :
    Finset V → ℕ :=
  fun W ↦ if W = Q then lam W - 1 else lam W

theorem lamSub_apply {V : Type*} [DecidableEq V] (lam : Finset V → ℕ) (Q W : Finset V) :
    lamSub lam Q W = if W = Q then lam W - 1 else lam W := by rfl

theorem pathCombInt_lamAdd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) (Q : Finset V) :
    pathCombInt G (lamAdd lam Q) = pathCombInt G lam + extIncidenceInt G Q := by
  funext idx
  simp only [pathCombInt, lamAdd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ f : Finset V → ℤ,
      ∑ W : Finset V, f W = f Q + ∑ W ∈ Finset.univ.erase Q, f W :=
    fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ Q)).symm
  rw [hsplit (fun W ↦ ((if W = Q then lam W + 1 else lam W : ℕ) : ℤ) * extIncidenceInt G W idx),
    hsplit (fun W ↦ (lam W : ℤ) * extIncidenceInt G W idx)]
  have hrest : ∑ W ∈ Finset.univ.erase Q,
        ((if W = Q then lam W + 1 else lam W : ℕ) : ℤ) * extIncidenceInt G W idx =
      ∑ W ∈ Finset.univ.erase Q, (lam W : ℤ) * extIncidenceInt G W idx := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    simp [(Finset.mem_erase.mp hW).1]
  rw [hrest]
  simp only [ite_true, Nat.cast_add, Nat.cast_one]
  ring

theorem pathCombInt_lamSub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) {Q : Finset V} (hQ : 0 < lam Q) :
    pathCombInt G (lamSub lam Q) = pathCombInt G lam - extIncidenceInt G Q := by
  funext idx
  simp only [pathCombInt, lamSub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ f : Finset V → ℤ,
      ∑ W : Finset V, f W = f Q + ∑ W ∈ Finset.univ.erase Q, f W :=
    fun f ↦ (Finset.add_sum_erase Finset.univ f (Finset.mem_univ Q)).symm
  rw [hsplit (fun W ↦ ((if W = Q then lam W - 1 else lam W : ℕ) : ℤ) * extIncidenceInt G W idx),
    hsplit (fun W ↦ (lam W : ℤ) * extIncidenceInt G W idx)]
  have hrest : ∑ W ∈ Finset.univ.erase Q,
        ((if W = Q then lam W - 1 else lam W : ℕ) : ℤ) * extIncidenceInt G W idx =
      ∑ W ∈ Finset.univ.erase Q, (lam W : ℤ) * extIncidenceInt G W idx := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    simp [(Finset.mem_erase.mp hW).1]
  rw [hrest]
  have hsub : ((lam Q - 1 : ℕ) : ℤ) = (lam Q : ℤ) - 1 := by omega
  simp only [ite_true, hsub]
  ring

private theorem supp_lamAdd {V : Type*} [DecidableEq V] {G : SimpleGraph V} {lam : Finset V → ℕ}
    {P : Finset V} (hlam : ∀ Q, 0 < lam Q → IsInducedPath G Q) (hP : IsInducedPath G P) :
    ∀ Q, 0 < lamAdd lam P Q → IsInducedPath G Q := fun Q hQ ↦ by
  by_cases h : Q = P
  · exact h ▸ hP
  · exact hlam Q (by simpa [lamAdd, h] using hQ)

private theorem supp_lamSub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {lam : Finset V → ℕ}
    (P : Finset V) (hlam : ∀ Q, 0 < lam Q → IsInducedPath G Q) :
    ∀ Q, 0 < lamSub lam P Q → IsInducedPath G Q := fun Q hQ ↦ by
  apply hlam Q
  by_cases h : Q = P
  · subst h; simp only [lamSub, ite_true] at hQ; omega
  · simp only [lamSub, h, ite_false] at hQ; exact hQ

theorem isPathExtremity_or_isPathInterior {V : Type*} {G : SimpleGraph V}
    {P : Finset V} {u : V} (huP : u ∈ P) :
    IsPathExtremity G P u ∨ IsPathInterior G P u := by
  by_cases h : ∀ a ∈ P, ∀ b ∈ P, G.Adj u a → G.Adj u b → a = b
  · exact Or.inl (isPathExtremity_iff.mpr ⟨huP, h⟩)
  · push Not at h
    obtain ⟨a, ha, b, hb, hua, hub, hab⟩ := h
    exact Or.inr (isPathInterior_iff.mpr ⟨huP, a, ha, b, hb, hab, hua, hub⟩)

theorem not_isPathExtremity_and_isPathInterior {V : Type*} {G : SimpleGraph V}
    {P : Finset V} {u : V} (hext : IsPathExtremity G P u) (hint : IsPathInterior G P u) :
    False := by
  obtain ⟨_, huniq⟩ := isPathExtremity_iff.mp hext
  obtain ⟨_, a, ha, b, hb, hab, hua, hub⟩ := isPathInterior_iff.mp hint
  exact hab (huniq a ha b hb hua hub)

theorem isClique_closedNeighborhood {V : Type*} {G : SimpleGraph V} {v : V}
    (hvsimp : G.IsSimplicial v) : G.IsClique (insert v (G.neighborSet v)) := by
  intro a ha b hb hab
  rcases Set.mem_insert_iff.mp ha with rfl | haN <;>
  rcases Set.mem_insert_iff.mp hb with rfl | hbN
  · exact absurd rfl hab
  · exact hbN
  · exact haN.symm
  · exact hvsimp haN hbN hab

/-- Fundamental incidence-vector identity for attaching a leaf `v ∉ P` to a unique neighbor
`u ∈ P`: `ξ^{insert v P} + ξ^{{u}} = ξ^P + ξ^{{u, v}}`. -/
private theorem extIncidenceInt_insert_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {v u : V} (hvP : v ∉ P) (huP : u ∈ P) (hvu : G.Adj v u)
    (huniq : ∀ w ∈ P, G.Adj v w → w = u) :
    extIncidenceInt G (insert v P) + extIncidenceInt G {u} =
      extIncidenceInt G P + extIncidenceInt G ({u, v} : Finset V) := by
  funext idx
  simp only [Pi.add_apply]
  cases idx with
  | inl x =>
    rw [extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl]
    by_cases hxv : x = v
    · subst hxv
      have hvu_ne : x ≠ u := hvu.ne
      simp [hvP, hvu_ne]
    · by_cases hxu : x = u
      · subst hxu; simp [huP]
      · simp [hxv, hxu]
  | inr e =>
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hall : ∀ S : Finset V, (∀ z ∈ s(a, b), z ∈ S) ↔ a ∈ S ∧ b ∈ S := fun S ↦ by
        simp only [Sym2.mem_iff]
        exact ⟨fun h ↦ ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩,
          fun ⟨ha, hb⟩ z hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
      have hsing : extIncidenceInt G {u} (.inr ⟨s(a, b), he⟩) = 0 :=
        extIncidenceInt_inr_of_notMem G fun h ↦
          G.ne_of_adj he ((Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))).trans
            (Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))).symm)
      rw [hsing, add_zero]
      by_cases huv_eq : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · have h1 : a ∈ insert v P ∧ b ∈ insert v P := by
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huP]
        have h2 : ¬ (a ∈ P ∧ b ∈ P) := by
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro h <;> exact hvP (by tauto)
        have h3 : a ∈ ({u, v} : Finset V) ∧ b ∈ ({u, v} : Finset V) := by
          rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [extIncidenceInt_inr_of_mem G ((hall (insert v P)).mpr h1),
          extIncidenceInt_inr_of_notMem G (mt (hall P).mp h2),
          extIncidenceInt_inr_of_mem G ((hall ({u, v} : Finset V)).mpr h3), zero_add]
      · have h3 : ¬ (a ∈ ({u, v} : Finset V) ∧ b ∈ ({u, v} : Finset V)) := by
          rintro ⟨ha, hb⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact G.loopless.irrefl _ he
          · exact huv_eq (Or.inl ⟨rfl, rfl⟩)
          · exact huv_eq (Or.inr ⟨rfl, rfl⟩)
          · exact G.loopless.irrefl _ he
        rw [extIncidenceInt_inr_of_notMem (W := ({u, v} : Finset V)) G
          (mt (hall ({u, v} : Finset V)).mp h3), add_zero]
        have hiff : (a ∈ insert v P ∧ b ∈ insert v P) ↔ (a ∈ P ∧ b ∈ P) := by
          constructor
          · rintro ⟨ha, hb⟩
            rcases Finset.mem_insert.mp ha with rfl | haP
            · rcases Finset.mem_insert.mp hb with rfl | hbP
              · exact absurd he (G.loopless.irrefl _)
              · exact absurd (Or.inr ⟨rfl, huniq b hbP he⟩) huv_eq
            · rcases Finset.mem_insert.mp hb with rfl | hbP
              · exact absurd (Or.inl ⟨huniq a haP he.symm, rfl⟩) huv_eq
              · exact ⟨haP, hbP⟩
          · rintro ⟨haP, hbP⟩
            exact ⟨Finset.mem_insert_of_mem haP, Finset.mem_insert_of_mem hbP⟩
        by_cases hP : a ∈ P ∧ b ∈ P
        · rw [extIncidenceInt_inr_of_mem G ((hall (insert v P)).mpr (hiff.mpr hP)),
            extIncidenceInt_inr_of_mem G ((hall P).mpr hP)]
        · rw [extIncidenceInt_inr_of_notMem G (mt (hall (insert v P)).mp (mt hiff.mp hP)),
            extIncidenceInt_inr_of_notMem G (mt (hall P).mp hP)]

/-- Key identity at a simplicial vertex `v`: `x'_v = λ_{v} + y'(δ(v))`. -/
private theorem pathCombInt_simplicial_vertex_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] (hvsimp : G.IsSimplicial v)
    {lam : Finset V → ℕ} (hsupp : ∀ P, 0 < lam P → IsInducedPath G P) :
    pathCombInt G lam (.inl v) =
      (lam {v} : ℤ) + ∑ u ∈ G.neighborFinset v, edgeIntVal (pathCombInt G lam) u v := by
  classical
  have hcl := isClique_closedNeighborhood hvsimp
  have hsum_edges : ∑ u ∈ G.neighborFinset v, edgeIntVal (pathCombInt G lam) u v =
      ∑ P : Finset V,
        ∑ u ∈ G.neighborFinset v, if u ∈ P ∧ v ∈ P then (lam P : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    exact edgeIntVal_pathCombInt G lam ((G.mem_neighborFinset v u).mp hu).symm
  rw [hsum_edges, pathCombInt_inl]
  have hsplit : ∑ P : Finset V, (if v ∈ P then (lam P : ℤ) else 0) =
      (lam {v} : ℤ) + ∑ P ∈ Finset.univ.erase {v}, (if v ∈ P then (lam P : ℤ) else 0) := by
    have h := (Finset.add_sum_erase Finset.univ
      (fun P : Finset V ↦ if v ∈ P then (lam P : ℤ) else 0) (Finset.mem_univ {v})).symm
    rw [h]
    simp
  have hsplit2 : ∑ P : Finset V,
        (∑ u ∈ G.neighborFinset v, if u ∈ P ∧ v ∈ P then (lam P : ℤ) else 0) =
      0 + ∑ P ∈ Finset.univ.erase {v},
        (∑ u ∈ G.neighborFinset v, if u ∈ P ∧ v ∈ P then (lam P : ℤ) else 0) := by
    have := (Finset.add_sum_erase Finset.univ
      (fun P : Finset V ↦ ∑ u ∈ G.neighborFinset v, if u ∈ P ∧ v ∈ P then (lam P : ℤ) else 0)
      (Finset.mem_univ {v})).symm
    rw [this]
    congr 1
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hne : u ≠ v := ((G.mem_neighborFinset v u).mp hu).ne.symm
    simp [hne]
  rw [hsplit, hsplit2, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun P hP_er ↦ ?_
  have hP_ne : P ≠ {v} := (Finset.mem_erase.mp hP_er).1
  by_cases hlam0 : lam P = 0
  · simp [hlam0]
  · have hlam_pos : 0 < lam P := Nat.pos_of_ne_zero hlam0
    have hP : IsInducedPath G P := hsupp P hlam_pos
    by_cases hvP : v ∈ P
    · rw [ite_eq_left hvP]
      have hvext : IsPathExtremity G P v := by
        rw [isPathExtremity_iff]
        refine ⟨hvP, fun a ha b hb hva hvb ↦ ?_⟩
        rcases hP.isInducedTree.inter_clique_le_two hcl hvP ha hb
          (Set.mem_insert v _) (Set.mem_insert_of_mem v hva) (Set.mem_insert_of_mem v hvb) with
          h | h | h
        · exact absurd h hva.ne
        · exact absurd h hvb.ne
        · exact h
      obtain ⟨w, ⟨hwP, hvw⟩, hw_uniq⟩ := hP.exists_unique_neighbor_of_extremity hvext hP_ne
      have hwN : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      rw [Finset.sum_eq_single w]
      · simp [hwP, hvP]
      · intro u hu huw
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        have huNot : ¬ (u ∈ P ∧ v ∈ P) := fun ⟨huP, _⟩ ↦ huw (hw_uniq u ⟨huP, hvu⟩)
        simp [huNot]
      · intro hnot; exact absurd hwN hnot
    · simp [hvP]

/-- Reusable contradiction principle for Section 2.1: if `λ` minimizes `Δ`, `Δ_{uv} > 0`, and
`λ₁` has induced-path support, `λ {v} ≤ λ₁ {v}`, and vector `pathCombInt G λ + ξ^{{u,v}} - ξ^{{u}}`,
then `False`. -/
private theorem not_minimizer_of_exists_augment_uv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {z_star : ExtIntVec G} {v u : V} {lam lam₁ : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) (hpos : 0 < deltaEdge G z_star v lam u)
    (hsupp₁ : ∀ P, 0 < lam₁ P → IsInducedPath G P)
    (hlv : lam {v} ≤ lam₁ {v})
    (hvec₁ : pathCombInt G lam₁ =
      pathCombInt G lam + extIncidenceInt G ({u, v} : Finset V) - extIncidenceInt G {u}) :
    False := by
  classical
  have hvalid := hmin.1
  have htree : intToReal z_star ∈ treeCone G := pathCone_subset_treeCone G hz
  have hsum_star_le : ∑ w ∈ G.neighborFinset v, edgeIntVal z_star w v ≤ z_star (.inl v) := by
    let Kv : Finset V := insert v (G.neighborFinset v)
    have hcl : G.IsClique (Kv : Set V) := by
      simpa [Kv, Finset.coe_insert, SimpleGraph.coe_neighborFinset] using
        isClique_closedNeighborhood hvsimp
    have hreal := sum_edgeVal_le_of_mem_treeCone htree (Finset.mem_insert_self v _) hcl
    have hcast : ∑ w ∈ Kv, edgeVal (intToReal z_star) v w =
        ((∑ w ∈ G.neighborFinset v, edgeIntVal z_star w v : ℤ) : ℝ) := by
      rw [Finset.sum_insert (G.notMem_neighborFinset_self v),
        edgeVal_of_not_adj _ (G.loopless.irrefl v), zero_add, Int.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [edgeVal_intToReal, edgeIntVal_symm]
    rw [hcast, intToReal_apply] at hreal
    exact_mod_cast hreal
  have hdelta_nonneg : ∀ w ∈ G.neighborFinset v, 0 ≤ deltaEdge G z_star v lam w := by
    intro w hw
    have hvw : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
    simp only [deltaEdge, edgeIntVal_of_adj _ hvw]
    have := hvalid.2.1 (.inr ⟨s(w, v), hvw⟩)
    omega
  have hsum_prime_lt :
      ∑ w ∈ G.neighborFinset v, edgeIntVal (pathCombInt G lam) w v + 1 ≤ z_star (.inl v) := by
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have htot : 1 ≤ ∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam w := by
      have h1 : deltaEdge G z_star v lam u ≤ ∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam w :=
        Finset.single_le_sum hdelta_nonneg huN
      omega
    have hdiff : ∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam w =
        (∑ w ∈ G.neighborFinset v, edgeIntVal z_star w v) -
        ∑ w ∈ G.neighborFinset v, edgeIntVal (pathCombInt G lam) w v := by
      simp [deltaEdge, Finset.sum_sub_distrib]
    omega
  have hdiff_inl : ∀ x : V,
      extIncidenceInt G ({u, v} : Finset V) (.inl x) - extIncidenceInt G {u} (.inl x) =
        if x = v then 1 else 0 := by
    intro x
    rw [extIncidenceInt_inl, extIncidenceInt_inl]
    by_cases hxv : x = v
    · subst hxv; simp [huv.ne.symm]
    · by_cases hxu : x = u
      · subst hxu; simp [huv.ne]
      · simp [hxv, hxu]
  have hdiff_inr : ∀ e : G.edgeSet,
      extIncidenceInt G ({u, v} : Finset V) (.inr e) - extIncidenceInt G {u} (.inr e) =
        if e.1 = s(u, v) then 1 else 0 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hsing : extIncidenceInt G {u} (.inr ⟨s(a, b), he⟩) = 0 :=
        extIncidenceInt_inr_of_notMem G fun h ↦
          G.ne_of_adj he ((Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))).trans
            (Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))).symm)
      rw [hsing, sub_zero]
      by_cases hEq : s(a, b) = s(u, v)
      · rw [ite_eq_left hEq]
        refine extIncidenceInt_inr_of_mem G fun z hz ↦ ?_
        change z ∈ s(a, b) at hz
        rw [hEq, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> simp
      · rw [ite_eq_right hEq]
        refine extIncidenceInt_inr_of_notMem G fun h ↦ hEq ?_
        have ha : a = u ∨ a = v := by simpa using h a (Sym2.mem_mk_left a b)
        have hb : b = u ∨ b = v := by simpa using h b (Sym2.mem_mk_right a b)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd he (G.loopless.irrefl _)
        · rfl
        · exact Sym2.eq_swap
        · exact absurd he (G.loopless.irrefl _)
  have hdel_ge : pathCombInt G lam (.inr ⟨s(u, v), huv⟩) + 1 ≤ z_star (.inr ⟨s(u, v), huv⟩) := by
    simp only [deltaEdge, edgeIntVal_of_adj _ huv] at hpos; omega
  have hsym_iff : ∀ w : V, G.Adj w v → (s(w, v) = s(u, v) ↔ w = u) := by
    intro w hwv
    rw [Sym2.eq_iff]
    exact ⟨fun h ↦ by
        rcases h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hwv (G.loopless.irrefl _),
      fun h ↦ Or.inl ⟨h, rfl⟩⟩
  have hfinal : ∃ lam' : Finset V → ℕ,
      IsPathValid G z_star v lam' ∧
      (∀ w ∈ G.neighborFinset v,
        edgeIntVal (pathCombInt G lam') w v =
          edgeIntVal (pathCombInt G lam) w v + if w = u then 1 else 0) := by
    by_cases hlt : pathCombInt G lam (.inl v) + 1 ≤ z_star (.inl v)
    · refine ⟨lam₁, ⟨hsupp₁, ?_, ?_, ?_⟩, ?_⟩
      · intro idx
        rw [hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        cases idx with
        | inl x =>
          have hd := hdiff_inl x
          by_cases hxv : x = v
          · subst hxv; simp only [ite_true] at hd; linarith
          · simp only [hxv, ite_false] at hd; have := hvalid.2.1 (.inl x); linarith
        | inr e =>
          have hd := hdiff_inr e
          by_cases heq : e.1 = s(u, v)
          · simp only [heq, ite_true] at hd
            have he_eq : e = ⟨s(u, v), huv⟩ := Subtype.ext heq
            rw [he_eq] at hd ⊢; linarith
          · simp only [heq, ite_false] at hd; have := hvalid.2.1 (.inr e); linarith
      · intro x hxv
        rw [hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        have hd := hdiff_inl x; simp only [hxv, ite_false] at hd
        have := hvalid.2.2.1 x hxv; linarith
      · intro e hve
        rw [hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        have heq : e.1 ≠ s(u, v) := fun h ↦ hve (h ▸ Sym2.mem_mk_right u v)
        have hd := hdiff_inr e; simp only [heq, ite_false] at hd
        have := hvalid.2.2.2 e hve; linarith
      · intro w hw
        have hwv : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
        rw [edgeIntVal_of_adj _ hwv, edgeIntVal_of_adj _ hwv, hvec₁]
        simp only [Pi.sub_apply, Pi.add_apply]
        have hd := hdiff_inr ⟨s(w, v), hwv⟩
        by_cases hwu : w = u
        · subst hwu; simp only [ite_true] at hd ⊢; linarith
        · have hne : (⟨s(w, v), hwv⟩ : G.edgeSet).1 ≠ s(u, v) := mt (hsym_iff w hwv).mp hwu
          simp only [hne, hwu, ite_false] at hd ⊢; linarith
    · have hv_eq : pathCombInt G lam (.inl v) = z_star (.inl v) := by
        have := hvalid.2.1 (.inl v); omega
      have hident := pathCombInt_simplicial_vertex_eq hvsimp hvalid.1
      have hlamv_pos : 0 < lam₁ {v} := by omega
      let lam₂ := lamSub lam₁ {v}
      have hvec₂ : pathCombInt G lam₂ = pathCombInt G lam₁ - extIncidenceInt G {v} :=
        pathCombInt_lamSub G lam₁ hlamv_pos
      have hsv_e : ∀ e : G.edgeSet, extIncidenceInt G {v} (.inr e) = 0 := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          exact extIncidenceInt_inr_of_notMem G fun h ↦
            G.ne_of_adj he ((Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))).trans
              (Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))).symm)
      refine ⟨lam₂, ⟨fun P hP ↦ hsupp₁ P (by
        by_cases hPv : P = {v}
        · subst hPv; exact hlamv_pos
        · simpa [lam₂, lamSub, hPv] using hP), ?_, ?_, ?_⟩, ?_⟩
      · intro idx
        rw [hvec₂, hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        cases idx with
        | inl x =>
          have hd := hdiff_inl x
          by_cases hxv : x = v
          · subst hxv
            simp only [ite_true] at hd
            rw [extIncidenceInt_inl_of_mem (W := {x}) G (Finset.mem_singleton_self x)]
            linarith
          · simp only [hxv, ite_false] at hd
            rw [extIncidenceInt_inl_of_notMem (W := {v}) G (by simp [hxv])]
            have := hvalid.2.1 (.inl x); linarith
        | inr e =>
          have hd := hdiff_inr e
          rw [hsv_e e, sub_zero]
          by_cases heq : e.1 = s(u, v)
          · simp only [heq, ite_true] at hd
            have he_eq : e = ⟨s(u, v), huv⟩ := Subtype.ext heq
            rw [he_eq] at hd ⊢; linarith
          · simp only [heq, ite_false] at hd; have := hvalid.2.1 (.inr e); linarith
      · intro x hxv
        rw [hvec₂, hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        have hd := hdiff_inl x; simp only [hxv, ite_false] at hd
        rw [extIncidenceInt_inl_of_notMem (W := {v}) G (by simp [hxv])]
        have := hvalid.2.2.1 x hxv; linarith
      · intro e hve
        rw [hvec₂, hvec₁]; simp only [Pi.sub_apply, Pi.add_apply]
        have heq : e.1 ≠ s(u, v) := fun h ↦ hve (h ▸ Sym2.mem_mk_right u v)
        have hd := hdiff_inr e; simp only [heq, ite_false] at hd
        rw [hsv_e e]
        have := hvalid.2.2.2 e hve; linarith
      · intro w hw
        have hwv : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
        rw [edgeIntVal_of_adj _ hwv, edgeIntVal_of_adj _ hwv, hvec₂, hvec₁]
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hsv_e ⟨s(w, v), hwv⟩, sub_zero]
        have hd := hdiff_inr ⟨s(w, v), hwv⟩
        by_cases hwu : w = u
        · subst hwu; simp only [ite_true] at hd ⊢; linarith
        · have hne : (⟨s(w, v), hwv⟩ : G.edgeSet).1 ≠ s(u, v) := mt (hsym_iff w hwv).mp hwu
          simp only [hne, hwu, ite_false] at hd ⊢; linarith
  obtain ⟨lam', hval', hedges'⟩ := hfinal
  have htot_lt : totalDelta G z_star v lam' = totalDelta G z_star v lam - 1 := by
    have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have h1 : ∀ w ∈ G.neighborFinset v,
        deltaEdge G z_star v lam' w =
          deltaEdge G z_star v lam w - if w = u then 1 else 0 := by
      intro w hw
      simp only [deltaEdge, hedges' w hw]; ring
    have hsum : ∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam' w =
        (∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam w) -
          ∑ w ∈ G.neighborFinset v, (if w = u then (1 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl h1
    have hsum_ite : ∑ w ∈ G.neighborFinset v, (if w = u then (1 : ℤ) else 0) = 1 := by
      simp [huN]
    change ∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam' w =
      (∑ w ∈ G.neighborFinset v, deltaEdge G z_star v lam w) - 1
    rw [hsum, hsum_ite]
  have hle := hmin.2 lam' hval'
  omega

/-- Preserving `pathCombInt` preserves `IsPathMinimizer` and `deltaEdge`. -/
theorem isPathMinimizer_of_pathCombInt_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {z_star : ExtIntVec G} {v : V} {lam lam' : Finset V → ℕ}
    (hmin : IsPathMinimizer G z_star v lam)
    (hsupp' : ∀ P, 0 < lam' P → IsInducedPath G P)
    (heq : pathCombInt G lam' = pathCombInt G lam) :
    IsPathMinimizer G z_star v lam' ∧
      ∀ u : V, deltaEdge G z_star v lam' u = deltaEdge G z_star v lam u := by
  have hdel : ∀ u : V, deltaEdge G z_star v lam' u = deltaEdge G z_star v lam u := by
    intro u; simp [deltaEdge, heq]
  have htot : totalDelta G z_star v lam' = totalDelta G z_star v lam := by
    classical
    change ∑ u ∈ G.neighborFinset v, deltaEdge G z_star v lam' u =
      ∑ u ∈ G.neighborFinset v, deltaEdge G z_star v lam u
    exact Finset.sum_congr rfl fun u _ ↦ hdel u
  refine ⟨⟨⟨hsupp', ?_, ?_, ?_⟩, ?_⟩, hdel⟩
  · intro idx; rw [heq]; exact hmin.1.2.1 idx
  · intro x hx; rw [heq]; exact hmin.1.2.2.1 x hx
  · intro e he; rw [heq]; exact hmin.1.2.2.2 e he
  · intro lam'' hval''; rw [htot]; exact hmin.2 lam'' hval''

/-- Decomposition of `x'_u` across the 4 remaining path classes when `Ψ^u = ∅` (Equation (10)). -/
theorem pathCombInt_u_decomp {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V}
    {lam : Finset V → ℕ} (hpsiU : psiU G v lam u = ∅) :
    pathCombInt G lam (.inl u) =
      (∑ P ∈ psi2U G v lam u, (lam P : ℤ)) + (∑ P ∈ psiI2U G v lam u, (lam P : ℤ)) +
      (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) + (∑ P ∈ psiUV v lam u, (lam P : ℤ)) := by
  classical
  rw [pathCombInt_inl]
  let S : Finset (Finset V) := Finset.univ.filter fun P ↦ 0 < lam P ∧ u ∈ P
  have hS : ∑ P : Finset V, (if u ∈ P then (lam P : ℤ) else 0) = ∑ P ∈ S, (lam P : ℤ) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases h1 : 0 < lam P <;> by_cases h2 : u ∈ P <;> simp [h1, h2]
    have : lam P = 0 := by omega
    simp [this]
  rw [hS]
  have hd1 : Disjoint (psi2U G v lam u) (psiI2U G v lam u) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h1).2.1
      (mem_psiI2U_iff.mp h2).2.1
  have hd2 : Disjoint (psi2U G v lam u ∪ psiI2U G v lam u) (psiI1U G v lam u) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    have h2' := mem_psiI1U_iff.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h1).2.1 h2'.2.1
    · obtain ⟨w, hwP, hwu, hvw⟩ := (mem_psiI2U_iff.mp h1).2.2.2
      exact h2'.2.2.2 w hwP hwu hvw
  have hd3 : Disjoint (psi2U G v lam u ∪ psiI2U G v lam u ∪ psiI1U G v lam u)
      (psiUV v lam u) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hvP := (mem_psiUV_iff.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · exact (mem_psi2U_iff.mp h1).2.2.1 hvP
      · exact (mem_psiI2U_iff.mp h1).2.2.1 hvP
    · exact (mem_psiI1U_iff.mp h1).2.2.1 hvP
  have hU : S = psi2U G v lam u ∪ psiI2U G v lam u ∪ psiI1U G v lam u ∪ psiUV v lam u := by
    ext P
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_psi2U_iff, mem_psiI2U_iff, mem_psiI1U_iff, mem_psiUV_iff]
    constructor
    · rintro ⟨hpos, huP⟩
      by_cases hvP : v ∈ P
      · exact Or.inr ⟨hpos, huP, hvP⟩
      · left
        rcases isPathExtremity_or_isPathInterior (G := G) huP with hext | hint
        · by_cases hex : ∃ w ∈ P, w ≠ u ∧ G.Adj v w
          · exact Or.inl (Or.inl ⟨hpos, hext, hvP, hex⟩)
          · exfalso
            push Not at hex
            have hmem : P ∈ psiU G v lam u := mem_psiU_iff.mpr ⟨hpos, hext, hvP, hex⟩
            rw [hpsiU] at hmem
            exact Finset.notMem_empty P hmem
        · by_cases hex : ∃ w ∈ P, w ≠ u ∧ G.Adj v w
          · exact Or.inl (Or.inr ⟨hpos, hint, hvP, hex⟩)
          · push Not at hex
            exact Or.inr ⟨hpos, hint, hvP, hex⟩
    · rintro (((⟨hpos, hext, _, _⟩ | ⟨hpos, hint, _, _⟩) | ⟨hpos, hint, _, _⟩) | ⟨hpos, huP, _⟩)
      · exact ⟨hpos, (isPathExtremity_iff.mp hext).1⟩
      · exact ⟨hpos, (isPathInterior_iff.mp hint).1⟩
      · exact ⟨hpos, (isPathInterior_iff.mp hint).1⟩
      · exact ⟨hpos, huP⟩
  rw [hU, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]

/-- Equation (9): `y'_{uv} = λ(Ψ_u^v)`. -/
theorem edgeIntVal_uv_eq_sum_psiUV {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V}
    {lam : Finset V → ℕ} (huv : G.Adj u v) :
    edgeIntVal (pathCombInt G lam) u v = ∑ P ∈ psiUV v lam u, (lam P : ℤ) := by
  classical
  rw [edgeIntVal_pathCombInt G lam huv]
  symm
  rw [psiUV, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases h1 : 0 < lam P <;> by_cases h2 : u ∈ P ∧ v ∈ P <;> simp [h1, h2]
  have : lam P = 0 := by omega
  simp [this]

/-- If `P` is an induced path containing both `u` and simplicial `v` (`u ~ v`) and `P ≠ {u, v}`,
then `u` has a neighbor `z ∈ P` with `z ≠ v`. -/
theorem exists_neighbor_ne_of_psiUV {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v u : V}
    (hvsimp : G.IsSimplicial v) (huv : G.Adj u v) {P : Finset V} (hP : IsInducedPath G P)
    (huP : u ∈ P) (hvP : v ∈ P) (hne : P ≠ ({u, v} : Finset V)) :
    ∃ z ∈ P, z ≠ v ∧ G.Adj u z := by
  have hvext : IsPathExtremity G P v := by
    rw [isPathExtremity_iff]
    refine ⟨hvP, fun a ha b hb hva hvb ↦ ?_⟩
    rcases hP.isInducedTree.inter_clique_le_two (isClique_closedNeighborhood hvsimp) hvP ha hb
      (Set.mem_insert v _) (Set.mem_insert_of_mem v hva) (Set.mem_insert_of_mem v hvb) with
      h | h | h
    · exact absurd h hva.ne
    · exact absurd h hvb.ne
    · exact h
  obtain ⟨hPer, huext_er⟩ := isInducedPath_erase_extremity hP hvext huP huv.symm
  have her_ne : P.erase v ≠ {u} := fun h ↦ hne (by
    ext x
    by_cases hxv : x = v
    · subst hxv; simp [hvP]
    · have : x ∈ P.erase v ↔ x ∈ ({u} : Finset V) := by rw [h]
      simp only [Finset.mem_erase, hxv, ne_eq, not_false_eq_true, true_and,
        Finset.mem_singleton] at this
      simp [this, hxv])
  obtain ⟨z, ⟨hz_er, huz⟩, _⟩ := hPer.exists_unique_neighbor_of_extremity huext_er her_ne
  obtain ⟨hzv, hzP⟩ := Finset.mem_erase.mp hz_er
  exact ⟨z, hzP, hzv, huz⟩

/-! ### Lemmas 2.5–2.10 and Case-1 Counterexample for Literal Lemma 2.7 -/

private theorem deltaEdge_zero_or_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ} {P : Prop}
    (huv : G.Adj u v) (hmin : IsPathMinimizer G z_star v lam)
    (h : deltaEdge G z_star v lam u ≠ 0 → 0 < deltaEdge G z_star v lam u → P) :
    deltaEdge G z_star v lam u = 0 ∨ P := by
  by_cases hdel : deltaEdge G z_star v lam u = 0
  · exact Or.inl hdel
  · right
    have hge : 0 ≤ deltaEdge G z_star v lam u := by
      simp only [deltaEdge, edgeIntVal_of_adj _ huv]
      have := hmin.1.2.1 (.inr ⟨s(u, v), huv⟩); omega
    exact h hdel (by omega)

/-- **Lemma 2.5** (`lem:psiuemptyR`, `main.tex:620-622`):
Given a minimizer `λ` at a simplicial vertex `v` and `u ∈ N(v)`, either `Δ_{uv}(λ, Ψ) = 0`
or `Ψ^u = ∅`. -/
theorem delta_eq_zero_or_psiU_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨ psiU G v lam u = ∅ := by
  classical
  refine deltaEdge_zero_or_of_pos huv hmin fun _ hpos ↦ ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hPmem
  obtain ⟨hlamP, huext, hvnotP, hnoN⟩ := mem_psiU_iff.mp hPmem
  have hP : IsInducedPath G P := hmin.1.1 P hlamP
  have huniq : ∀ w ∈ P, G.Adj v w → w = u := fun w hwP hvw ↦ by
    by_contra hwu; exact hnoN w hwP hwu hvw
  have hins : IsInducedPath G (insert v P) :=
    isInducedPath_insert_of_unique_neighbor_extremity hP hvnotP huext huv.symm huniq
  let lam₁ := lamAdd (lamSub lam P) (insert v P)
  have hP_ne_v : P ≠ {v} := fun h ↦ hvnotP (h ▸ Finset.mem_singleton_self v)
  have hsupp₁ := supp_lamAdd (supp_lamSub P hmin.1.1) hins
  have hlv : lam {v} ≤ lam₁ {v} := by
    have h1 : ({v} : Finset V) ≠ insert v P := fun h ↦ by
      have : u ∈ ({v} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (isPathExtremity_iff.mp huext).1
      exact huv.ne (Finset.mem_singleton.mp this)
    simp [lam₁, lamAdd, lamSub, h1, hP_ne_v.symm]
  have hvec₁ : pathCombInt G lam₁ =
      pathCombInt G lam + extIncidenceInt G ({u, v} : Finset V) - extIncidenceInt G {u} := by
    rw [pathCombInt_lamAdd, pathCombInt_lamSub G lam hlamP]
    have hid := extIncidenceInt_insert_unique hvnotP (isPathExtremity_iff.mp huext).1 huv.symm
      huniq
    funext idx
    have := congrFun hid idx
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  exact not_minimizer_of_exists_augment_uv hz hvsimp huv hmin hpos hsupp₁ hlv hvec₁

/-- **Lemma 2.6** (`lem:psiuI1nonempty`, `main.tex:632-634`):
Given a minimizer `λ` at a simplicial vertex `v` and `u ∈ N(v)`, either `Δ_{uv}(λ, Ψ) = 0`
or `Ψ_{I_1}^u` is nonempty. -/
theorem delta_eq_zero_or_psiI1_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨ (psiI1U G v lam u).Nonempty := by
  classical
  refine deltaEdge_zero_or_of_pos huv hmin fun hdel hpos ↦ ?_
  by_contra hnotne
  have hI1_empty : psiI1U G v lam u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnotne
  have hpsiU_empty : psiU G v lam u = ∅ :=
    (delta_eq_zero_or_psiU_empty hz hvsimp huv hmin).resolve_left hdel
  let K : Finset V := insert v ((G.neighborFinset v).erase u)
  have hKsub : (K : Set V) ⊆ G.neighborSet u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact huv
    · obtain ⟨hxu, hvx⟩ := Finset.mem_erase.mp hx'
      exact hvsimp huv.symm ((G.mem_neighborFinset v x).mp hvx) hxu.symm
  have hcl := isClique_closedNeighborhood hvsimp
  have hKcl : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    have ha' : a ∈ insert v (G.neighborSet v) := by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Set.mem_insert a _
      · exact Set.mem_insert_of_mem v ((G.mem_neighborFinset v a).mp (Finset.mem_erase.mp ha').2)
    have hb' : b ∈ insert v (G.neighborSet v) := by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Set.mem_insert b _
      · exact Set.mem_insert_of_mem v ((G.mem_neighborFinset v b).mp (Finset.mem_erase.mp hb').2)
    exact hcl ha' hb' hab
  have hineq := (mem_pathCone_iff.mp hz).2.2 u K hKsub hKcl
  rw [pathInequalityLHS_eq] at hineq
  have hC_nn : 0 ≤ ∑ w ∈ commonNeighborsFinset G (insert u (K : Set V)),
      edgeVal (intToReal z_star) u w :=
    Finset.sum_nonneg fun w _ ↦ edgeVal_nonneg (mem_pathCone_iff.mp hz).2.1 u w
  have hsumK_le : ∑ w ∈ K, edgeIntVal z_star u w ≤ z_star (.inl u) := by
    have hreal : ∑ w ∈ K, edgeVal (intToReal z_star) u w ≤ intToReal z_star (.inl u) := by
      linarith
    have hcast : ∑ w ∈ K, edgeVal (intToReal z_star) u w =
        ((∑ w ∈ K, edgeIntVal z_star u w : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun w _ ↦ edgeVal_intToReal z_star u w
    rw [hcast, intToReal_apply] at hreal
    exact_mod_cast hreal
  have hvnot : v ∉ (G.neighborFinset v).erase u := fun h ↦
    G.notMem_neighborFinset_self v (Finset.mem_erase.mp h).2
  have hKsplit : ∑ w ∈ K, edgeIntVal z_star u w =
      edgeIntVal z_star u v +
        ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (pathCombInt G lam) u w := by
    rw [Finset.sum_insert hvnot]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp hw
    have hvw' : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
    have huw : G.Adj u w := hvsimp huv.symm hvw' hwu.symm
    rw [edgeIntVal_of_adj _ huw, edgeIntVal_of_adj _ huw]
    have hvnot_e : v ∉ s(u, w) := by
      rw [Sym2.mem_iff]; push Not
      exact ⟨huv.ne.symm, hvw'.ne⟩
    exact (hmin.1.2.2.2 ⟨s(u, w), huw⟩ hvnot_e).symm
  have hsumN : ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (pathCombInt G lam) u w =
      (∑ P ∈ psi2U G v lam u, (lam P : ℤ)) + ∑ P ∈ psiI2U G v lam u, (lam P : ℤ) := by
    have hcomm : ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (pathCombInt G lam) u w =
        ∑ P : Finset V, ∑ w ∈ (G.neighborFinset v).erase u,
          if u ∈ P ∧ w ∈ P then (lam P : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp hw
      exact edgeIntVal_pathCombInt G lam
        (hvsimp huv.symm ((G.mem_neighborFinset v w).mp hvw) hwu.symm)
    rw [hcomm]
    have hdisj : Disjoint (psi2U G v lam u) (psiI2U G v lam u) := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      exact not_isPathExtremity_and_isPathInterior (mem_psi2U_iff.mp h1).2.1
        (mem_psiI2U_iff.mp h2).2.1
    rw [← Finset.sum_union hdisj]
    have hinner : ∀ P : Finset V,
        (∑ w ∈ (G.neighborFinset v).erase u, if u ∈ P ∧ w ∈ P then (lam P : ℤ) else 0) =
          if P ∈ psi2U G v lam u ∪ psiI2U G v lam u then (lam P : ℤ) else 0 := by
      intro P
      by_cases hlam0 : lam P = 0
      · simp [hlam0]
      · have hlamP : 0 < lam P := Nat.pos_of_ne_zero hlam0
        have hP : IsInducedPath G P := hmin.1.1 P hlamP
        by_cases hmem : P ∈ psi2U G v lam u ∪ psiI2U G v lam u
        · rw [ite_eq_left hmem]
          have hinfo : u ∈ P ∧ v ∉ P ∧ ∃ w ∈ P, w ≠ u ∧ G.Adj v w := by
            rcases Finset.mem_union.mp hmem with h1 | h2
            · obtain ⟨_, hext, hvP, hex⟩ := mem_psi2U_iff.mp h1
              exact ⟨(isPathExtremity_iff.mp hext).1, hvP, hex⟩
            · obtain ⟨_, hint, hvP, hex⟩ := mem_psiI2U_iff.mp h2
              exact ⟨(isPathInterior_iff.mp hint).1, hvP, hex⟩
          obtain ⟨huP, _, w, hwP, hwu, hvw⟩ := hinfo
          have hwE : w ∈ (G.neighborFinset v).erase u :=
            Finset.mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr hvw⟩
          rw [Finset.sum_eq_single w]
          · simp [huP, hwP]
          · intro y hy hyw
            obtain ⟨hyu, hvy⟩ := Finset.mem_erase.mp hy
            have hnot : ¬ (u ∈ P ∧ y ∈ P) := fun ⟨_, hyP⟩ ↦ by
              rcases hP.isInducedTree.inter_clique_le_two hcl huP hwP hyP
                (Set.mem_insert_of_mem v huv.symm) (Set.mem_insert_of_mem v hvw)
                (Set.mem_insert_of_mem v ((G.mem_neighborFinset v y).mp hvy)) with h | h | h
              · exact hwu h.symm
              · exact hyu h.symm
              · exact hyw h.symm
            simp [hnot]
          · intro hnot; exact absurd hwE hnot
        · rw [ite_eq_right hmem]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          obtain ⟨hwu, hvw⟩ := Finset.mem_erase.mp hw
          have hvw' : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
          have hnot : ¬ (u ∈ P ∧ w ∈ P) := fun ⟨huP, hwP⟩ ↦ by
            by_cases hvP : v ∈ P
            · rcases hP.isInducedTree.inter_clique_le_two hcl hvP huP hwP
                (Set.mem_insert v _) (Set.mem_insert_of_mem v huv.symm)
                (Set.mem_insert_of_mem v hvw') with h | h | h
              · exact huv.ne.symm h
              · exact hvw'.ne h
              · exact hwu h.symm
            · rcases isPathExtremity_or_isPathInterior (G := G) huP with hext | hint
              · exact hmem (Finset.mem_union_left _
                  (mem_psi2U_iff.mpr ⟨hlamP, hext, hvP, w, hwP, hwu, hvw'⟩))
              · exact hmem (Finset.mem_union_right _
                  (mem_psiI2U_iff.mpr ⟨hlamP, hint, hvP, w, hwP, hwu, hvw'⟩))
          simp [hnot]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hxu_eq : z_star (.inl u) = pathCombInt G lam (.inl u) :=
    (hmin.1.2.2.1 u huv.ne).symm
  have hdecomp := pathCombInt_u_decomp hpsiU_empty
  have huv_eq := edgeIntVal_uv_eq_sum_psiUV (lam := lam) huv
  rw [hI1_empty, Finset.sum_empty, add_zero] at hdecomp
  have : edgeIntVal z_star u v ≤ edgeIntVal (pathCombInt G lam) u v := by
    linarith
  simp only [deltaEdge] at hpos
  omega

/-- Counterexample graph for literal **Lemma 2.7** (`lem:psiuI1complete`, `main.tex:640`):
a 5-vertex chordal graph consisting of triangle `{0, 1, 2}` (`v = 0, u = 1, w = 2`) plus two leaves
`3, 4` attached to `u = 1`. -/
def lem27CounterexampleGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b ↦
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4)

/-- **Case-1 Source Note Witness for Lemma 2.7** (`lem:psiuI1complete`, `main.tex:640`):
without the disjunct `Δ_{uv}(λ, Ψ) = 0`, Lemma 2.7 fails on the 5-vertex chordal graph
`lem27CounterexampleGraph` (`v = 0` simplicial, `u = 1 ∈ N(v)`, `z* = ξ^{{3, 1, 4}} + ξ^{{1, 2}}`):
`λ` is an exact minimizer (`Δ = 0`), `{3, 1, 4} ∈ Ψ_{I_1}^u`, `2 ∈ K_2^u`, and `3` is a neighbor
of `u` in `{3, 1, 4}`, yet `3` is not adjacent to `2`. -/
theorem lemma_psiuI1complete_counterexample :
    let G := lem27CounterexampleGraph
    let z_star : ExtIntVec G :=
      extIncidenceInt G ({3, 1, 4} : Finset (Fin 5)) + extIncidenceInt G ({1, 2} : Finset (Fin 5))
    let lam : Finset (Fin 5) → ℕ :=
      fun P ↦ (if P = ({3, 1, 4} : Finset (Fin 5)) then 1 else 0) +
        (if P = ({1, 2} : Finset (Fin 5)) then 1 else 0)
    G.IsChordal ∧ G.IsSimplicial 0 ∧ G.Adj 1 0 ∧
      intToReal z_star ∈ pathCone G ∧
      IsPathMinimizer G z_star 0 lam ∧
      ({3, 1, 4} : Finset (Fin 5)) ∈ psiI1U G 0 lam 1 ∧
      (2 : Fin 5) ∈ K2U G 0 lam 1 ∧
      (3 : Fin 5) ∈ ({3, 1, 4} : Finset (Fin 5)) ∧ G.Adj 1 3 ∧ ¬ G.Adj 3 2 := by
  intro G z_star lam
  have hadj_iff : ∀ a b : Fin 5, G.Adj a b ↔
      a ≠ b ∧ (((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
        (a = 1 ∧ b = 4)) ∨ ((b = 0 ∧ a = 1) ∨ (b = 0 ∧ a = 2) ∨ (b = 1 ∧ a = 2) ∨
        (b = 1 ∧ a = 3) ∨ (b = 1 ∧ a = 4))) := fun a b ↦ Iff.rfl
  have hG_chordal : G.IsChordal := by
    intro u c hc hlen _
    have hget_s : ∀ {a b : Fin 5} (p : G.Walk a b) {k : ℕ} (hk : k < p.support.length),
        p.support[k]'hk = p.getVert k := by
      intro a b p; induction p with
      | nil => intro k hk; cases k with | zero => rfl | succ _ => simp at hk
      | cons _ _ ih =>
        intro k hk; cases k with | zero => rfl | succ _ => exact ih (by simpa using hk)
    have hnd := hc.support_nodup
    have hlen_t : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hget_t : ∀ k (hk : k < c.support.tail.length),
        c.support.tail[k]'hk = c.getVert (k + 1) := fun k hk ↦ by
      rw [List.getElem_tail, hget_s c]
    have hdeg1 : ∀ a b : Fin 5,
        (G.Adj 3 a → G.Adj 3 b → a = b) ∧ (G.Adj 4 a → G.Adj 4 b → a = b) := fun a b ↦ by
      rw [hadj_iff, hadj_iff, hadj_iff, hadj_iff]; fin_cases a <;> fin_cases b <;> simp_all
    have hsub : c.support.tail.toFinset ⊆ ({0, 1, 2} : Finset (Fin 5)) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      rw [hget_t j hj] at hxj
      have hne_tail : ∀ a b : ℕ, (ha : a < c.length) → (hb : b < c.length) → a ≠ b →
          c.getVert (a + 1) ≠ c.getVert (b + 1) := by
        intro a b ha hb hab heq
        have hi := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, by omega⟩)
          (a₂ := ⟨b, by omega⟩) (by
            dsimp only
            rw [hget_t a (by omega), hget_t b (by omega)]
            exact heq)
        exact hab (congrArg Fin.val hi)
      have hex2 : ∃ a b : Fin 5, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
        by_cases hjl : j + 1 = c.length
        · have h1 : x = c.getVert 0 := by rw [← hxj, hjl, Walk.getVert_length, Walk.getVert_zero]
          refine ⟨c.getVert 1, c.getVert j, ?_, ?_, ?_⟩
          · simpa [show j - 1 + 1 = j by omega] using
              hne_tail 0 (j - 1) (by omega) (by omega) (by omega)
          · rw [h1]; simpa [Walk.getVert_zero] using Walk.adj_getVert_succ c (i := 0) (by omega)
          · have hst := Walk.adj_getVert_succ c (i := j) (by omega)
            rw [hjl, Walk.getVert_length] at hst
            rw [h1, Walk.getVert_zero]
            exact hst.symm
        · refine ⟨c.getVert j, c.getVert (j + 2), ?_, ?_, ?_⟩
          · by_cases hj0 : j = 0
            · subst hj0
              have h0 : c.getVert 0 = c.getVert c.length := by simp
              rw [h0]
              simpa [show c.length - 1 + 1 = c.length by omega] using
                hne_tail (c.length - 1) 1 (by omega) (by omega) (by omega)
            · simpa [show j - 1 + 1 = j by omega] using
                hne_tail (j - 1) (j + 1) (by omega) (by omega) (by omega)
          · rw [← hxj]; exact (Walk.adj_getVert_succ c (i := j) (by omega)).symm
          · rw [← hxj]; exact Walk.adj_getVert_succ c (i := j + 1) (by omega)
      obtain ⟨a, b, hab, hxa, hxb⟩ := hex2
      fin_cases x
      · exact by decide
      · exact by decide
      · exact by decide
      · exact absurd ((hdeg1 a b).1 hxa hxb) hab
      · exact absurd ((hdeg1 a b).2 hxa hxb) hab
    have hcard : c.support.tail.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hnd, hlen_t]
    have hle := Finset.card_le_card hsub
    have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
    omega
  have hvsimp : G.IsSimplicial 0 := by
    intro a ha b hb hab
    simp only [SimpleGraph.mem_neighborSet] at ha hb
    rw [hadj_iff] at ha hb ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  have h10 : G.Adj 1 0 := (hadj_iff 1 0).mpr (by decide)
  have h12 : G.Adj 1 2 := (hadj_iff 1 2).mpr (by decide)
  have h13 : G.Adj 1 3 := (hadj_iff 1 3).mpr (by decide)
  have h14 : G.Adj 1 4 := (hadj_iff 1 4).mpr (by decide)
  have hnot32 : ¬ G.Adj 3 2 := by rw [hadj_iff]; decide
  have hP12 : IsInducedPath G ({1, 2} : Finset (Fin 5)) := isInducedPath_pair h12
  have hext_pair : ∀ {a b : Fin 5}, G.Adj a b → IsPathExtremity G ({a, b} : Finset (Fin 5)) a := by
    intro a b _
    rw [isPathExtremity_iff]
    refine ⟨Finset.mem_insert_self a _, fun x hx y hy hax hay ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl; · exact absurd hax (G.loopless.irrefl _)
    rcases hy with rfl | rfl; · exact absurd hay (G.loopless.irrefl _)
    rfl
  have hP314 : IsInducedPath G ({3, 1, 4} : Finset (Fin 5)) := by
    rw [show ({3, 1, 4} : Finset (Fin 5)) = ({1, 3} : Finset (Fin 5)) ∪ {1, 4} by decide]
    refine (isInducedPath_union_of_common_extremity (isInducedPath_pair h13)
      (isInducedPath_pair h14) (hext_pair h13) (hext_pair h14) ?_).1
    intro x hx hx1 y hy hy1
    have hx3 : x = 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
    have hy4 : y = 4 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hy; tauto
    subst hx3; subst hy4; exact ⟨by decide, by rw [hadj_iff]; decide⟩
  have hne_sets : ({3, 1, 4} : Finset (Fin 5)) ≠ ({1, 2} : Finset (Fin 5)) := by decide
  have hlam_eq : lam = lamAdd (lamAdd (fun _ ↦ 0) ({3, 1, 4} : Finset (Fin 5)))
      ({1, 2} : Finset (Fin 5)) := by
    funext P
    by_cases h1 : P = ({3, 1, 4} : Finset (Fin 5))
    · subst h1; simp [lam, lamAdd, hne_sets]
    · by_cases h2 : P = ({1, 2} : Finset (Fin 5))
      · subst h2; simp [lam, lamAdd, hne_sets.symm]
      · simp [lam, lamAdd, h1, h2]
  have hcomb : pathCombInt G lam = z_star := by
    rw [hlam_eq, pathCombInt_lamAdd, pathCombInt_lamAdd,
      show pathCombInt G (fun _ ↦ 0) = 0 from funext fun _ ↦ by simp [pathCombInt], zero_add]
  have hzC : intToReal z_star ∈ pathCone G := by
    have h1 := extIncidence_mem_pathCone hP314
    have h2 := extIncidence_mem_pathCone hP12
    have hadd : intToReal z_star =
        extIncidence G ({3, 1, 4} : Finset (Fin 5)) + extIncidence G ({1, 2} : Finset (Fin 5)) := by
      funext idx; cases idx with
      | inl x => simp [z_star, intToReal_apply, extIncidenceInt_inl, extIncidence_inl]
      | inr e => simp [z_star, intToReal_apply, extIncidenceInt_inr, extIncidence_inr]
    rw [hadd]
    obtain ⟨h1v, h1e, h1c⟩ := mem_pathCone_iff.mp h1
    obtain ⟨h2v, h2e, h2c⟩ := mem_pathCone_iff.mp h2
    refine mem_pathCone_iff.mpr ⟨fun x ↦ add_nonneg (h1v x) (h2v x),
      fun e ↦ add_nonneg (h1e e) (h2e e), fun w K hKsub hKcl ↦ ?_⟩
    have hlhs : pathInequalityLHS G w K
        (extIncidence G ({3, 1, 4} : Finset (Fin 5)) + extIncidence G ({1, 2} : Finset (Fin 5))) =
        pathInequalityLHS G w K (extIncidence G ({3, 1, 4} : Finset (Fin 5))) +
        pathInequalityLHS G w K (extIncidence G ({1, 2} : Finset (Fin 5))) := by
      simp only [pathInequalityLHS_eq, edgeVal_add, Finset.sum_add_distrib]; ring
    rw [hlhs]; have := h1c w K hKsub hKcl; have := h2c w K hKsub hKcl
    simp only [Pi.add_apply]; linarith
  have hmin : IsPathMinimizer G z_star 0 lam := by
    refine ⟨⟨?_, fun idx ↦ by rw [hcomb], fun x _ ↦ by rw [hcomb], fun e _ ↦ by rw [hcomb]⟩, ?_⟩
    · intro P hP
      by_cases h1 : P = ({1, 2} : Finset (Fin 5)); · exact h1 ▸ hP12
      by_cases h2 : P = ({3, 1, 4} : Finset (Fin 5)); · exact h2 ▸ hP314
      simp [lam, h1, h2] at hP
    · intro lam' hval'
      have h0 : totalDelta G z_star 0 lam = 0 := by
        classical
        exact Finset.sum_eq_zero fun u _ ↦ by simp [deltaEdge, hcomb]
      rw [h0]; classical
      refine Finset.sum_nonneg fun u hu ↦ ?_
      have hu0 : G.Adj u 0 := ((G.mem_neighborFinset 0 u).mp hu).symm
      simp only [deltaEdge, edgeIntVal_of_adj _ hu0]
      have := hval'.2.1 (.inr ⟨s(u, 0), hu0⟩); omega
  have h314_mem : ({3, 1, 4} : Finset (Fin 5)) ∈ psiI1U G 0 lam 1 := by
    rw [mem_psiI1U_iff]
    refine ⟨by simp [lam, hne_sets], isPathInterior_iff.mpr
      ⟨by decide, 3, by decide, 4, by decide, by decide, h13, h14⟩, by decide, fun w hw hw1 ↦ ?_⟩
    rw [hadj_iff]; fin_cases w <;> simp_all
  have h12_mem : ({1, 2} : Finset (Fin 5)) ∈ psi2U G 0 lam 1 :=
    mem_psi2U_iff.mpr ⟨by simp [lam, hne_sets.symm], hext_pair h12, by decide, 2, by decide,
      by decide, (hadj_iff 0 2).mpr (by decide)⟩
  exact ⟨hG_chordal, hvsimp, h10, hzC, hmin, h314_mem,
    mem_K2U_iff.mpr ⟨by decide, (hadj_iff 0 2).mpr (by decide), _, h12_mem, by decide⟩,
    by decide, h13, hnot32⟩

/-- Repaired **Lemma 2.7** (`lem:psiuI1complete`, `main.tex:640-642`):
Given a minimizer `λ` at a simplicial vertex `v` of a chordal graph `G` and `u ∈ N(v)`,
either `Δ_{uv}(λ, Ψ) = 0` or every neighbor of `u` in any path `P ∈ Ψ_{I_1}^u` is adjacent to
every vertex of `K_2^u` (and to `u`). -/
theorem delta_eq_zero_or_psiI1_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨
      ∀ P ∈ psiI1U G v lam u, ∀ u₁ ∈ P, G.Adj u u₁ → ∀ u₂ ∈ K2U G v lam u, G.Adj u₁ u₂ := by
  classical
  refine deltaEdge_zero_or_of_pos huv hmin fun _ hpos ↦ ?_
  intro P hPmem u₁ hu₁P huu₁ u₂ hu₂K
  by_contra hnotadj
  obtain ⟨hlamP, huint, hvnotP, hnoNP⟩ := mem_psiI1U_iff.mp hPmem
  obtain ⟨hu₂ne, hvu₂, P₂, hP₂mem, hu₂P₂⟩ := mem_K2U_iff.mp hu₂K
  obtain ⟨hlamP₂, huext₂, hvnotP₂, _⟩ := mem_psi2U_iff.mp hP₂mem
  have hP : IsInducedPath G P := hmin.1.1 P hlamP
  have hP₂ : IsInducedPath G P₂ := hmin.1.1 P₂ hlamP₂
  obtain ⟨P₁, P', hP₁, hP', hPunion, _, huext₁, huext', hu₁P₁, _, _, _, hPinc⟩ :=
    hP.split_at_interior huint hu₁P huu₁
  have hu₁ne₂ : u₁ ≠ u₂ := fun h ↦ hnoNP u₁ hu₁P huu₁.ne.symm (h ▸ hvu₂)
  have huu₂ : G.Adj u u₂ := hvsimp huv.symm hvu₂ hu₂ne.symm
  have hdisj12 := disjoint_no_edges_of_common_extremity_not_adj hG hP₁ hP₂ huext₁ huext₂
    hu₁P₁ hu₂P₂ huu₁ huu₂ hu₁ne₂ hnotadj
  obtain ⟨hP12, hP12inc⟩ := isInducedPath_union_of_common_extremity hP₁ hP₂ huext₁ huext₂ hdisj12
  have hP'_sub : P' ⊆ P := by rw [← hPunion]; exact Finset.subset_union_right
  have hvnotP' : v ∉ P' := fun h ↦ hvnotP (hP'_sub h)
  have huniq' : ∀ w ∈ P', G.Adj v w → w = u := fun w hw hvw ↦ by
    by_contra hwu; exact hnoNP w (hP'_sub hw) hwu hvw
  have hP'v : IsInducedPath G (insert v P') :=
    isInducedPath_insert_of_unique_neighbor_extremity hP' hvnotP' huext' huv.symm huniq'
  have hP'v_inc := extIncidenceInt_insert_unique hvnotP' (isPathExtremity_iff.mp huext').1
    huv.symm huniq'
  have hP_ne_P₂ : P ≠ P₂ := fun h ↦
    not_isPathExtremity_and_isPathInterior (h ▸ huext₂) huint
  have hP_ne_v : P ≠ {v} := fun h ↦ hvnotP (h ▸ Finset.mem_singleton_self v)
  have hP₂_ne_v : P₂ ≠ {v} := fun h ↦ hvnotP₂ (h ▸ Finset.mem_singleton_self v)
  let lam₁ := lamAdd (lamAdd (lamSub (lamSub lam P) P₂) (P₁ ∪ P₂)) (insert v P')
  have hlamP₂' : 0 < lamSub lam P P₂ := by simp [lamSub, hP_ne_P₂.symm, hlamP₂]
  have hsupp₁ := supp_lamAdd (supp_lamAdd (supp_lamSub P₂ (supp_lamSub P hmin.1.1)) hP12) hP'v
  have hlv : lam {v} ≤ lam₁ {v} := by
    have hne1 : ({v} : Finset V) ≠ P := hP_ne_v.symm
    have hne2 : ({v} : Finset V) ≠ P₂ := hP₂_ne_v.symm
    simp only [lam₁, lamAdd, lamSub, hne1, hne2, ite_false]
    split_ifs <;> omega
  have hvec₁ : pathCombInt G lam₁ =
      pathCombInt G lam + extIncidenceInt G ({u, v} : Finset V) - extIncidenceInt G {u} := by
    rw [pathCombInt_lamAdd, pathCombInt_lamAdd, pathCombInt_lamSub G _ hlamP₂',
      pathCombInt_lamSub G lam hlamP]
    funext idx
    have h1 := congrFun hPinc idx
    have h2 := congrFun hP12inc idx
    have h3 := congrFun hP'v_inc idx
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 ⊢
    linarith
  exact not_minimizer_of_exists_augment_uv hz hvsimp huv hmin hpos hsupp₁ hlv hvec₁

/-- **Lemma 2.8** (`lem:lambdauvzero`, `main.tex:650-652`):
Given a minimizer `λ` at a simplicial vertex `v` and `u ∈ N(v)`, either `Δ_{uv}(λ, Ψ) = 0`
or `λ({u, v}) = 0`. -/
theorem delta_eq_zero_or_lambda_uv_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨ lam ({u, v} : Finset V) = 0 := by
  classical
  by_cases hdel : deltaEdge G z_star v lam u = 0
  · exact Or.inl hdel
  · right
    by_contra hlam_ne
    have hlam_uv : 0 < lam ({u, v} : Finset V) := Nat.pos_of_ne_zero hlam_ne
    obtain ⟨P, hPmem⟩ := (delta_eq_zero_or_psiI1_nonempty hz hvsimp huv hmin).resolve_left hdel
    obtain ⟨hlamP, huint, hvnotP, hnoNP⟩ := mem_psiI1U_iff.mp hPmem
    have hP : IsInducedPath G P := hmin.1.1 P hlamP
    obtain ⟨a, _, haP, _, _, hua, _, _, _⟩ := hP.exists_two_neighbors_of_interior huint
    obtain ⟨P₁, P₂, hP₁, hP₂, hPunion, _, huext₁, huext₂, _, _, _, _, hPinc⟩ :=
      hP.split_at_interior huint haP hua
    have hP₁_sub : P₁ ⊆ P := by rw [← hPunion]; exact Finset.subset_union_left
    have hP₂_sub : P₂ ⊆ P := by rw [← hPunion]; exact Finset.subset_union_right
    have hvnotP₁ : v ∉ P₁ := fun h ↦ hvnotP (hP₁_sub h)
    have hvnotP₂ : v ∉ P₂ := fun h ↦ hvnotP (hP₂_sub h)
    have huniq₁ : ∀ w ∈ P₁, G.Adj v w → w = u := fun w hw hvw ↦ by
      by_contra hwu; exact hnoNP w (hP₁_sub hw) hwu hvw
    have hP₁v : IsInducedPath G (insert v P₁) :=
      isInducedPath_insert_of_unique_neighbor_extremity hP₁ hvnotP₁ huext₁ huv.symm huniq₁
    have hP₁v_inc := extIncidenceInt_insert_unique hvnotP₁ (isPathExtremity_iff.mp huext₁).1
      huv.symm huniq₁
    have hP_ne_uv : P ≠ ({u, v} : Finset V) := fun h ↦ hvnotP (h ▸ by simp)
    let lam' := lamAdd (lamAdd (lamSub (lamSub lam P) ({u, v} : Finset V)) (insert v P₁)) P₂
    have hlam_uv' : 0 < lamSub lam P ({u, v} : Finset V) := by
      simp [lamSub, hP_ne_uv.symm, hlam_uv]
    have hsupp' :=
      supp_lamAdd (supp_lamAdd (supp_lamSub ({u, v} : Finset V) (supp_lamSub P hmin.1.1)) hP₁v) hP₂
    have hvec' : pathCombInt G lam' = pathCombInt G lam := by
      rw [pathCombInt_lamAdd, pathCombInt_lamAdd, pathCombInt_lamSub G _ hlam_uv',
        pathCombInt_lamSub G lam hlamP]
      funext idx
      have h1 := congrFun hPinc idx
      have h2 := congrFun hP₁v_inc idx
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      linarith
    obtain ⟨hmin', hdel'⟩ := isPathMinimizer_of_pathCombInt_eq hmin hsupp' hvec'
    have hP₂_in_psiU : P₂ ∈ psiU G v lam' u := by
      rw [mem_psiU_iff]
      refine ⟨by simp [lam', lamAdd], huext₂, hvnotP₂,
        fun w hw hwu ↦ hnoNP w (hP₂_sub hw) hwu⟩
    rcases delta_eq_zero_or_psiU_empty hz hvsimp huv hmin' with h0 | hempty
    · exact hdel ((hdel' u).symm.trans h0)
    · rw [hempty] at hP₂_in_psiU
      exact Finset.notMem_empty P₂ hP₂_in_psiU

/-- **Lemma 2.9** (`main.tex:661-663`):
Given a minimizer `λ` at a simplicial vertex `v` and `u ∈ N(v)`, either `Δ_{uv}(λ, Ψ) = 0`
or `K_2^u` is nonempty. -/
theorem delta_eq_zero_or_K2u_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨ (K2U G v lam u).Nonempty := by
  classical
  refine deltaEdge_zero_or_of_pos huv hmin fun hdel hpos ↦ ?_
  by_contra hKempty
  have hpsi2_empty : psi2U G v lam u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    obtain ⟨_, _, _, w, hwP, hwu, hvw⟩ := mem_psi2U_iff.mp hP
    exact hKempty ⟨w, mem_K2U_iff.mpr ⟨hwu, hvw, P, hP, hwP⟩⟩
  have hpsiU_empty : psiU G v lam u = ∅ :=
    (delta_eq_zero_or_psiU_empty hz hvsimp huv hmin).resolve_left hdel
  have hlam_uv : lam ({u, v} : Finset V) = 0 :=
    (delta_eq_zero_or_lambda_uv_zero hz hvsimp huv hmin).resolve_left hdel
  have hineq := (mem_pathCone_iff.mp hz).2.2 u ∅ (by simp) (by simp)
  rw [pathInequalityLHS_eq] at hineq
  have hC_eq : commonNeighborsFinset G (insert u ((∅ : Finset V) : Set V)) =
      G.neighborFinset u := by
    ext x
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff, SimpleGraph.mem_neighborFinset]
    simp only [Finset.coe_empty, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
      forall_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h.ne.symm, h.symm⟩⟩
  rw [hC_eq, Finset.sum_empty, mul_zero, add_zero] at hineq
  have hsum_le : ∑ z ∈ G.neighborFinset u, edgeIntVal z_star u z ≤ 2 * z_star (.inl u) := by
    have hcast : ∑ z ∈ G.neighborFinset u, edgeVal (intToReal z_star) u z =
        ((∑ z ∈ G.neighborFinset u, edgeIntVal z_star u z : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun z _ ↦ edgeVal_intToReal z_star u z
    rw [hcast, intToReal_apply] at hineq
    exact_mod_cast hineq
  have hvNu : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hsplit : ∑ z ∈ G.neighborFinset u, edgeIntVal z_star u z =
      edgeIntVal z_star u v +
        ∑ z ∈ (G.neighborFinset u).erase v, edgeIntVal (pathCombInt G lam) u z := by
    rw [← Finset.add_sum_erase _ _ hvNu]
    congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hzv, huz⟩ := Finset.mem_erase.mp hz
    have huz' : G.Adj u z := (G.mem_neighborFinset u z).mp huz
    rw [edgeIntVal_of_adj _ huz', edgeIntVal_of_adj _ huz']
    have hvnot_e : v ∉ s(u, z) := by
      rw [Sym2.mem_iff]; push Not; exact ⟨huv.ne.symm, hzv.symm⟩
    exact (hmin.1.2.2.2 ⟨s(u, z), huz'⟩ hvnot_e).symm
  have hcomm : ∑ z ∈ (G.neighborFinset u).erase v, edgeIntVal (pathCombInt G lam) u z =
      ∑ P : Finset V, ∑ z ∈ (G.neighborFinset u).erase v,
        if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦
      edgeIntVal_pathCombInt G lam ((G.mem_neighborFinset u z).mp (Finset.mem_erase.mp hz).2)
  have hinner_ge : ∀ P : Finset V,
      (if P ∈ psiUV v lam u then (lam P : ℤ)
       else if P ∈ psiI1U G v lam u ∪ psiI2U G v lam u then 2 * (lam P : ℤ) else 0) ≤
      ∑ z ∈ (G.neighborFinset u).erase v, if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0 := by
    intro P
    by_cases h1 : P ∈ psiUV v lam u
    · rw [ite_eq_left h1]
      obtain ⟨hlamP, huP, hvP⟩ := mem_psiUV_iff.mp h1
      have hP : IsInducedPath G P := hmin.1.1 P hlamP
      have hP_ne_uv : P ≠ ({u, v} : Finset V) := fun h ↦ by subst h; omega
      obtain ⟨z, hzP, hzv, huz⟩ := exists_neighbor_ne_of_psiUV hvsimp huv hP huP hvP hP_ne_uv
      have hzE : z ∈ (G.neighborFinset u).erase v :=
        Finset.mem_erase.mpr ⟨hzv, (G.mem_neighborFinset u z).mpr huz⟩
      calc (lam P : ℤ) = (if u ∈ P ∧ z ∈ P then (lam P : ℤ) else 0) := by simp [huP, hzP]
        _ ≤ ∑ x ∈ (G.neighborFinset u).erase v, if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 :=
          Finset.single_le_sum (f := fun x ↦ if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0)
            (fun x _ ↦ by split_ifs <;> omega) hzE
    · rw [ite_eq_right h1]
      by_cases h2 : P ∈ psiI1U G v lam u ∪ psiI2U G v lam u
      · rw [ite_eq_left h2]
        have hinfo : 0 < lam P ∧ IsPathInterior G P u ∧ v ∉ P := by
          rcases Finset.mem_union.mp h2 with h | h
          · obtain ⟨a, b, c, _⟩ := mem_psiI1U_iff.mp h; exact ⟨a, b, c⟩
          · obtain ⟨a, b, c, _⟩ := mem_psiI2U_iff.mp h; exact ⟨a, b, c⟩
        obtain ⟨_, huint, hvnotP⟩ := hinfo
        obtain ⟨huP, a, haP, b, hbP, hab, hua, hub⟩ := isPathInterior_iff.mp huint
        have haE : a ∈ (G.neighborFinset u).erase v :=
          Finset.mem_erase.mpr ⟨fun h ↦ hvnotP (h ▸ haP), (G.mem_neighborFinset u a).mpr hua⟩
        have hbE : b ∈ (G.neighborFinset u).erase v :=
          Finset.mem_erase.mpr ⟨fun h ↦ hvnotP (h ▸ hbP), (G.mem_neighborFinset u b).mpr hub⟩
        have hpair_sub : ({a, b} : Finset V) ⊆ (G.neighborFinset u).erase v := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haE
          · exact (Finset.mem_singleton.mp hx') ▸ hbE
        calc 2 * (lam P : ℤ)
            = ∑ x ∈ ({a, b} : Finset V), if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 := by
              rw [Finset.sum_pair hab]; simp [huP, haP, hbP]; ring
          _ ≤ ∑ x ∈ (G.neighborFinset u).erase v, if u ∈ P ∧ x ∈ P then (lam P : ℤ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ by split_ifs <;> omega
      · rw [ite_eq_right h2]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
  have hdisj_I : Disjoint (psiI1U G v lam u) (psiI2U G v lam u) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨w, hwP, hwu, hvw⟩ := (mem_psiI2U_iff.mp h2).2.2.2
    exact (mem_psiI1U_iff.mp h1).2.2.2 w hwP hwu hvw
  have hdisj_V : Disjoint (psiUV v lam u) (psiI1U G v lam u ∪ psiI2U G v lam u) := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hvP := (mem_psiUV_iff.mp h1).2.2
    rcases Finset.mem_union.mp h2 with h | h
    · exact (mem_psiI1U_iff.mp h).2.2.1 hvP
    · exact (mem_psiI2U_iff.mp h).2.2.1 hvP
  have hlower :
      (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
      2 * (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) +
      2 * (∑ P ∈ psiI2U G v lam u, (lam P : ℤ)) ≤
      ∑ z ∈ (G.neighborFinset u).erase v, edgeIntVal (pathCombInt G lam) u z := by
    rw [hcomm]
    calc (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
          2 * (∑ P ∈ psiI1U G v lam u, (lam P : ℤ)) +
          2 * (∑ P ∈ psiI2U G v lam u, (lam P : ℤ))
        = (∑ P ∈ psiUV v lam u, (lam P : ℤ)) +
          ∑ P ∈ psiI1U G v lam u ∪ psiI2U G v lam u, 2 * (lam P : ℤ) := by
          rw [Finset.sum_union hdisj_I, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = ∑ P : Finset V,
            (if P ∈ psiUV v lam u then (lam P : ℤ)
             else if P ∈ psiI1U G v lam u ∪ psiI2U G v lam u then 2 * (lam P : ℤ) else 0) := by
          have h1 : ∀ P : Finset V,
              (if P ∈ psiUV v lam u then (lam P : ℤ)
               else if P ∈ psiI1U G v lam u ∪ psiI2U G v lam u then 2 * (lam P : ℤ) else 0) =
              (if P ∈ psiUV v lam u then (lam P : ℤ) else 0) +
              (if P ∈ psiI1U G v lam u ∪ psiI2U G v lam u then 2 * (lam P : ℤ) else 0) := by
            intro P
            by_cases hA : P ∈ psiUV v lam u
            · have hB : P ∉ psiI1U G v lam u ∪ psiI2U G v lam u :=
                Finset.disjoint_left.mp hdisj_V hA
              simp [hA, hB]
            · simp [hA]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ _ := Finset.sum_le_sum fun P _ ↦ hinner_ge P
  have hxu_eq : z_star (.inl u) = pathCombInt G lam (.inl u) :=
    (hmin.1.2.2.1 u huv.ne).symm
  have hdecomp := pathCombInt_u_decomp hpsiU_empty
  rw [hpsi2_empty, Finset.sum_empty, zero_add] at hdecomp
  have huv_eq := edgeIntVal_uv_eq_sum_psiUV (lam := lam) huv
  simp only [deltaEdge] at hpos
  linarith

/-- **Lemma 2.10** (`lem:psiuvcomplete`, `main.tex:672-674`):
Given a minimizer `λ` at a simplicial vertex `v` of a chordal graph `G` and `u ∈ N(v)`,
either `Δ_{uv}(λ, Ψ) = 0` or every neighbor of `u` in any path `P ∈ Ψ_u^v` is adjacent to
every vertex of `K_2^u` (and to `u`). -/
theorem delta_eq_zero_or_psiUV_complete {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) {z_star : ExtIntVec G} {v u : V} {lam : Finset V → ℕ}
    (hz : intToReal z_star ∈ pathCone G) (hvsimp : G.IsSimplicial v) (huv : G.Adj u v)
    (hmin : IsPathMinimizer G z_star v lam) :
    deltaEdge G z_star v lam u = 0 ∨
      ∀ P ∈ psiUV v lam u, ∀ u₁ ∈ P, G.Adj u u₁ → ∀ u₂ ∈ K2U G v lam u, G.Adj u₁ u₂ := by
  classical
  by_cases hdel : deltaEdge G z_star v lam u = 0
  · exact Or.inl hdel
  · right
    intro P hPmem u₁ hu₁P huu₁ u₂ hu₂K
    obtain ⟨hu₂ne, hvu₂, P₂, hP₂mem, hu₂P₂⟩ := mem_K2U_iff.mp hu₂K
    by_cases hu₁v : u₁ = v
    · exact hu₁v ▸ hvu₂
    · by_contra hnotadj
      obtain ⟨hlamP, huP, hvP⟩ := mem_psiUV_iff.mp hPmem
      obtain ⟨hlamP₂, huext₂, hvnotP₂, _⟩ := mem_psi2U_iff.mp hP₂mem
      have hP : IsInducedPath G P := hmin.1.1 P hlamP
      have hP₂ : IsInducedPath G P₂ := hmin.1.1 P₂ hlamP₂
      have hcl := isClique_closedNeighborhood hvsimp
      have hvext : IsPathExtremity G P v := by
        rw [isPathExtremity_iff]
        refine ⟨hvP, fun a ha b hb hva hvb ↦ ?_⟩
        rcases hP.isInducedTree.inter_clique_le_two hcl hvP ha hb
          (Set.mem_insert v _) (Set.mem_insert_of_mem v hva) (Set.mem_insert_of_mem v hvb) with
          h | h | h
        · exact absurd h hva.ne
        · exact absurd h hvb.ne
        · exact h
      let P₁ := P.erase v
      obtain ⟨hP₁, huext₁⟩ := isInducedPath_erase_extremity hP hvext huP huv.symm
      have hu₁P₁ : u₁ ∈ P₁ := Finset.mem_erase.mpr ⟨hu₁v, hu₁P⟩
      have hu₁ne₂ : u₁ ≠ u₂ := fun h ↦ by
        rcases hP.isInducedTree.inter_clique_le_two hcl hvP huP hu₁P
          (Set.mem_insert v _) (Set.mem_insert_of_mem v huv.symm)
          (Set.mem_insert_of_mem v (h ▸ hvu₂)) with h' | h' | h'
        · exact huv.ne.symm h'
        · exact hu₁v h'.symm
        · exact huu₁.ne h'
      have huu₂ : G.Adj u u₂ := hvsimp huv.symm hvu₂ hu₂ne.symm
      have hdisj12 := disjoint_no_edges_of_common_extremity_not_adj hG hP₁ hP₂ huext₁ huext₂
        hu₁P₁ hu₂P₂ huu₁ huu₂ hu₁ne₂ hnotadj
      obtain ⟨hP12, hP12inc⟩ :=
        isInducedPath_union_of_common_extremity hP₁ hP₂ huext₁ huext₂ hdisj12
      have hP_eq_ins : insert v P₁ = P := Finset.insert_erase hvP
      have hvnotP₁ : v ∉ P₁ := Finset.notMem_erase v P
      have huniq₁ : ∀ w ∈ P₁, G.Adj v w → w = u := fun w hw hvw ↦
        (isPathExtremity_iff.mp hvext).2 w (Finset.mem_erase.mp hw).2 u huP hvw huv.symm
      have hPinc := extIncidenceInt_insert_unique hvnotP₁ (Finset.mem_erase.mpr ⟨huv.ne, huP⟩)
        huv.symm huniq₁
      rw [hP_eq_ins] at hPinc
      have hP_ne_P₂ : P ≠ P₂ := fun h ↦ hvnotP₂ (h ▸ hvP)
      let lam' := lamAdd (lamAdd (lamSub (lamSub lam P) P₂) (P₁ ∪ P₂)) ({u, v} : Finset V)
      have hlamP₂' : 0 < lamSub lam P P₂ := by simp [lamSub, hP_ne_P₂.symm, hlamP₂]
      have hsupp' := supp_lamAdd (supp_lamAdd (supp_lamSub P₂ (supp_lamSub P hmin.1.1)) hP12)
        (isInducedPath_pair huv)
      have hvec' : pathCombInt G lam' = pathCombInt G lam := by
        rw [pathCombInt_lamAdd, pathCombInt_lamAdd, pathCombInt_lamSub G _ hlamP₂',
          pathCombInt_lamSub G lam hlamP]
        funext idx
        have h1 := congrFun hPinc idx
        have h2 := congrFun hP12inc idx
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        linarith
      obtain ⟨hmin', hdel'⟩ := isPathMinimizer_of_pathCombInt_eq hmin hsupp' hvec'
      have hlam'_uv : 0 < lam' ({u, v} : Finset V) := by simp [lam', lamAdd]
      rcases delta_eq_zero_or_lambda_uv_zero hz hvsimp huv hmin' with h0 | h0
      · exact hdel ((hdel' u).symm.trans h0)
      · exact absurd h0 (Nat.ne_of_gt hlam'_uv)

end Papers.arxiv_2512_08554
