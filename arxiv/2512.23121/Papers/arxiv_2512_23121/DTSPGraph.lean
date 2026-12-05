module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23121.MatchingCompat
public import Papers.arxiv_2512_23121.TropicalCircuits

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Traveling Salesperson Problem Lower Bound (Section 5.1 of `arXiv:2512.23121`)

This module formalizes Section 5.1 (`tsp.tex`) of Kluk and Nederlof (`arXiv:2512.23121`):

* Directed Hamiltonian cycles (`IsDirHamCycle`) and the multilinear homogeneous tropical
  polynomial `dtspPoly G` ($DTSP_G$) over edge variables `V × V`, with proof of equivalence to
  vertex-sequence Hamiltonian cycles (`isDirHamCycle_iff_exists_seq`).
* The layered directed graph `dtspGraph n k` ($G_{n, k}$) on `Fin n × Fin k` and its pathwidth
  bound `dtspGraph_pathwidth_le` ($\mathrm{pw}(G_{n, k}) \le 3k$).
* Exact bijection between directed Hamiltonian cycles of $G_{n, k}$ and permutation tuples
  $(\rho_0, \dots, \rho_{n-1}) \in S_k^n$ with $\rho_{n-1} \cdots \rho_0 \in \bar{\mathcal{S}}_k$,
  yielding `card_dtspPoly` ($|DTSP_{G_{n, k}}| = (k - 1)! \cdot (k!)^{n-1}$).
* Degree-balanced rectangle bound `dtsp_rect_bound` (repaired Claim 5.2, `lem:dtsp_rect_bound`,
  using Jukna Lemma 3.4 degree-balanced rectangles for $k \ge 2$ and $n > 3k$), together with the
  compiled counterexample `literal_dtsp_rect_bound_false` showing that the literal support-balanced
  bound in `tsp.tex:49–54` fails for $h = \{0\}$ and $g$ avoiding $\bar{E}$.
* Lemma 5.1 (`lem:main_dtsp`): for every $k \ge 2$ and $n > 3k$, any `(min, +)` or `(max, +)`
  tropical circuit calculating $DTSP_{G_{n, k}}$ satisfies
  `C_k ≤ Γ.size * (2 * k * Real.log k)`.

## Main definitions

* `Papers.arxiv_2512_23121.IsDirHamCycle`, `Papers.arxiv_2512_23121.dtspPoly`: directed
  Hamiltonian cycles and the polynomial $DTSP_G$.
* `Papers.arxiv_2512_23121.DTSPVertex`, `Papers.arxiv_2512_23121.dtspGraph`: the layered
  digraph $G_{n, k}$.
* `Papers.arxiv_2512_23121.layerProd`, `Papers.arxiv_2512_23121.tupleToPerm`: encoding of
  Hamiltonian cycles of $G_{n, k}$ by $n$-tuples of permutations (with permutation cancellation
  helpers `perm_apply_inv` and `perm_inv_apply`).

## Main results

* `Papers.arxiv_2512_23121.dtspGraph_pathwidth_le`: $\mathrm{pw}(G_{n, k}) \le 3k$.
* `Papers.arxiv_2512_23121.card_dtspPoly`: $|DTSP_{G_{n, k}}| = (k - 1)! \cdot (k!)^{n - 1}$.
* `Papers.arxiv_2512_23121.dtsp_rect_bound`: repaired Claim 5.2 (`lem:dtsp_rect_bound`).
* `Papers.arxiv_2512_23121.literal_dtsp_rect_bound_false`: counterexample to the literal
  support-balanced statement of Claim 5.2.
* `Papers.arxiv_2512_23121.lem_main_dtsp`, `Papers.arxiv_2512_23121.lem_main_dtsp_min`:
  Lemma 5.1 (`lem:main_dtsp`) for `(max, +)` and `(min, +)` tropical circuits.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

lemma perm_apply_inv {α : Type*} (π : Perm α) (x : α) : π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

lemma perm_inv_apply {α : Type*} (π : Perm α) (x : α) : π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-! ### Directed Hamiltonian Cycles and $DTSP_G$ -/

/-- A permutation `π : Perm V` represents a directed Hamiltonian cycle of `G` iff `π` is a single
cycle covering all vertices of `V` and every arc `(u, π u)` belongs to `G`. -/
@[expose] def IsDirHamCycle {V : Type*} (G : Digraph V) (π : Perm V) : Prop :=
  (∀ u v : V, π.SameCycle u v) ∧ ∀ u : V, G.Adj u (π u)

/-- Directed edge set of a permutation `π : Perm V`: `{(u, π u) | u ∈ V}`. -/
noncomputable def permEdgeSet {V : Type*} [Fintype V] (π : Perm V) : Finset (V × V) := by
  classical
  exact Finset.univ.image fun u => (u, π u)

lemma mem_permEdgeSet {V : Type*} [Fintype V] {π : Perm V} {e : V × V} :
    e ∈ permEdgeSet π ↔ π e.1 = e.2 := by
  classical
  simp only [permEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu⟩
    cases hu; rfl
  · intro h
    exact ⟨e.1, Prod.ext rfl h⟩

lemma card_permEdgeSet {V : Type*} [Fintype V] (π : Perm V) :
    (permEdgeSet π).card = Fintype.card V := by
  classical
  rw [permEdgeSet, Finset.card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1),
    Finset.card_univ]

lemma permEdgeSet_injective {V : Type*} [Fintype V] :
    Function.Injective (permEdgeSet (V := V)) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro u
  have hmem : (u, π₁ u) ∈ permEdgeSet π₂ := h ▸ mem_permEdgeSet.mpr rfl
  exact (mem_permEdgeSet.mp hmem).symm

/-- Equivalence between permutation-encoded directed Hamiltonian cycles and vertex-sequence
Hamiltonian cycles `(u_0, u_1, ..., u_{N-1}, u_0)` (`intro.tex:45`). -/
theorem isDirHamCycle_iff_exists_seq {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V)
    (G : Digraph V) (π : Perm V) :
    IsDirHamCycle G π ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        (∀ i : Fin (Fintype.card V),
          G.Adj (f i) (f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩)) ∧
        ∀ i : Fin (Fintype.card V),
          π (f i) = f ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ := by
  classical
  set N := Fintype.card V
  constructor
  · rintro ⟨hsc, hadj⟩
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    -- Since `π` is a single cycle on `N` elements, `i ↦ (π ^ i) v₀` is a bijection `Fin N ≃ V`.
    let g : Fin N → V := fun i => (π ^ i.val) v₀
    have hsurj : Function.Surjective g := by
      intro w
      obtain ⟨z, rfl⟩ := hsc v₀ w
      -- `π` has order dividing `N`? Better: `Finset.univ.image g` is `π`-invariant and nonempty!
      have hcard_lt : ∀ m : ℕ, (∀ i j : Fin m, i ≠ j → (π ^ i.val) v₀ ≠ (π ^ j.val) v₀) →
          m ≤ N := by
        intro m hinj
        have h1 : (Finset.univ.image fun i : Fin m => (π ^ i.val) v₀).card = m := by
          rw [Finset.card_image_of_injective _ (fun i j h => by
            by_contra hne'; exact hinj i j hne' h), Finset.card_univ, Fintype.card_fin]
        exact h1 ▸ Finset.card_le_univ _
      -- Order of `v₀` under `π`: minimal `p ≥ 1` with `(π ^ p) v₀ = v₀`.
      have hex_per : ∃ p : ℕ, 1 ≤ p ∧ (π ^ p) v₀ = v₀ := by
        by_contra hno
        have hinj : Function.Injective (fun t : ℕ => (π ^ t) v₀) := by
          intro a b hab
          wlog hle : a ≤ b generalizing a b
          · exact (this hab.symm (le_of_not_ge hle)).symm
          by_contra hne'
          have hpos : 1 ≤ b - a := by omega
          have hba : (π ^ (b - a)) v₀ = v₀ := by
            apply (π ^ a).injective
            change ((π ^ a) * (π ^ (b - a))) v₀ = (π ^ a) v₀
            rw [← pow_add, Nat.add_sub_of_le hle]
            exact hab.symm
          exact hno ⟨b - a, hpos, hba⟩
        have hlt := hcard_lt (N + 1) (fun i j hne' h => hne' (Fin.ext (hinj h)))
        omega
      let p := Nat.find hex_per
      have hp1 : 1 ≤ p := (Nat.find_spec hex_per).1
      have hpp : (π ^ p) v₀ = v₀ := (Nat.find_spec hex_per).2
      have hpow_mod : ∀ z' : ℤ, (π ^ z') v₀ = (π ^ (z' % (p : ℤ)).toNat) v₀ := by
        intro z'
        have hdiv : z' = (p : ℤ) * (z' / (p : ℤ)) + z' % (p : ℤ) :=
          (Int.mul_ediv_add_emod z' (p : ℤ)).symm
        have hmod_nn : 0 ≤ z' % (p : ℤ) := Int.emod_nonneg z' (by omega)
        have hmod_eq : ((z' % (p : ℤ)).toNat : ℤ) = z' % (p : ℤ) :=
          Int.toNat_of_nonneg hmod_nn
        have hstep : ∀ q : ℤ, (π ^ ((p : ℤ) * q)) v₀ = v₀ := by
          intro q
          rw [zpow_mul, zpow_natCast]
          induction q using Int.induction_on with
          | zero => simp
          | succ m ih =>
            rw [add_comm (m : ℤ) 1, zpow_one_add]
            change (π ^ p) (((π ^ p) ^ (m : ℤ)) v₀) = v₀
            rw [ih, hpp]
          | pred m ih =>
            rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by omega, zpow_add, zpow_neg_one]
            change (π ^ p)⁻¹ (((π ^ p) ^ (-(m : ℤ))) v₀) = v₀
            rw [ih]
            apply (π ^ p).injective
            rw [perm_apply_inv, hpp]
        conv_lhs => rw [hdiv, add_comm, zpow_add]
        change (π ^ (z' % (p : ℤ))) ((π ^ ((p : ℤ) * (z' / (p : ℤ)))) v₀) = _
        rw [hstep]
        conv_lhs => rw [← hmod_eq, zpow_natCast]
      have hp_eq : p = N := by
        have hle : p ≤ N := hcard_lt p (fun i j hne' h => by
          wlog hlt : i.val < j.val generalizing i j
          · exact this j i hne'.symm h.symm (lt_of_le_of_ne (not_lt.mp hlt)
              (fun heq => hne' (Fin.ext heq.symm)))
          have hba : (π ^ (j.val - i.val)) v₀ = v₀ := by
            apply (π ^ i.val).injective
            change ((π ^ i.val) * (π ^ (j.val - i.val))) v₀ = (π ^ i.val) v₀
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact h.symm
          exact Nat.find_min hex_per (by omega : j.val - i.val < p) ⟨by omega, hba⟩)
        have hge : N ≤ p := by
          have hsub : (Finset.univ : Finset V) ⊆
              Finset.univ.image (fun i : Fin p => (π ^ i.val) v₀) := by
            intro u _
            obtain ⟨z', rfl⟩ := hsc v₀ u
            rw [Finset.mem_image]
            have hlt_p : (z' % (p : ℤ)).toNat < p := by
              have h1 := Int.emod_lt_of_pos z' (by omega : (0 : ℤ) < p)
              have h2 := Int.emod_nonneg z' (by omega : (p : ℤ) ≠ 0)
              omega
            exact ⟨⟨(z' % (p : ℤ)).toNat, hlt_p⟩, Finset.mem_univ _, (hpow_mod z').symm⟩
          have hc := Finset.card_le_card hsub
          calc N = (Finset.univ : Finset V).card := (Finset.card_univ).symm
            _ ≤ (Finset.univ.image fun i : Fin p => (π ^ i.val) v₀).card := hc
            _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
            _ = p := by simp
        omega
      have hlt_N : (z % (p : ℤ)).toNat < N := by
        have h1 := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < p)
        have h2 := Int.emod_nonneg z (by omega : (p : ℤ) ≠ 0)
        omega
      exact ⟨⟨(z % (p : ℤ)).toNat, hlt_N⟩, (hpow_mod z).symm⟩
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by simp [N]⟩
    let f : Fin N ≃ V := Equiv.ofBijective g hbij
    have hpowN : (π ^ N) v₀ = v₀ := by
      -- Since `g` is bijective and `π` preserves `univ`, `(π ^ N) v₀` equals `g i` for some `i`.
      obtain ⟨i, hi⟩ := hsurj ((π ^ N) v₀)
      by_cases hi0 : i.val = 0
      · simpa [g, hi0] using hi.symm
      · exfalso
        have hstep : (π ^ (N - i.val)) v₀ = v₀ := by
          apply (π ^ i.val).injective
          change ((π ^ i.val) * (π ^ (N - i.val))) v₀ = (π ^ i.val) v₀
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
          exact hi.symm
        have hlt : N - i.val < N := by omega
        have heq : g ⟨N - i.val, hlt⟩ = g ⟨0, by omega⟩ := by simpa [g] using hstep
        have hfin := hbij.1 heq
        have : N - i.val = 0 := congrArg Fin.val hfin
        omega
    have hstep_f : ∀ i : Fin N,
        π (f i) = f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      change π ((π ^ i.val) v₀) = (π ^ ((i.val + 1) % N)) v₀
      have hl : π ((π ^ i.val) v₀) = (π ^ (i.val + 1)) v₀ := by
        rw [_root_.pow_succ']; rfl
      rw [hl]
      by_cases hlast : i.val + 1 = N
      · rw [hlast, Nat.mod_self, pow_zero, hpowN]; rfl
      · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨f, fun i => by rw [← hstep_f i]; exact hadj (f i), hstep_f⟩
  · rintro ⟨f, hadj, hstep⟩
    refine ⟨?_, ?_⟩
    · intro u v
      have hpow : ∀ t : ℕ, ∀ i : Fin N,
          (π ^ t) (f i) = f ⟨(i.val + t) % N, Nat.mod_lt _ (by omega)⟩ := by
        intro t
        induction t with
        | zero =>
          intro i
          simp [Nat.mod_eq_of_lt i.isLt]
        | succ t ih =>
          intro i
          rw [_root_.pow_succ']
          change π ((π ^ t) (f i)) = _
          rw [ih i, hstep]
          congr 1; ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      let iu := f.symm u
      let iv := f.symm v
      let t := (iv.val + N - iu.val) % N
      refine ⟨(t : ℤ), ?_⟩
      rw [zpow_natCast]
      have hu : f iu = u := f.apply_symm_apply u
      have hv : f iv = v := f.apply_symm_apply v
      rw [← hu, hpow t iu, ← hv]
      congr 1; ext; dsimp [t]
      have hiu : iu.val < N := iu.isLt
      have hiv : iv.val < N := iv.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : iu.val + (iv.val + N - iu.val) = iv.val + N := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiv]
    · intro u
      have hu : f (f.symm u) = u := f.apply_symm_apply u
      rw [← hu, hstep]
      exact hadj (f.symm u)

/-- The Directed TSP tropical polynomial $DTSP_G$ over directed edge variables `V × V`. -/
noncomputable def dtspPoly {V : Type*} [Fintype V] (G : Digraph V) : TropicalPoly (V × V) := by
  classical
  exact (Finset.univ.filter fun π : Perm V => IsDirHamCycle G π).image
    fun π => finsetMonomial (permEdgeSet π)

lemma mem_dtspPoly {V : Type*} [Fintype V] {G : Digraph V} {m : Monomial (V × V)} :
    m ∈ dtspPoly G ↔ ∃ π : Perm V, IsDirHamCycle G π ∧ m = finsetMonomial (permEdgeSet π) := by
  classical
  simp only [dtspPoly, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

lemma dtspPoly_isMultilinear {V : Type*} [Fintype V] (G : Digraph V) :
    (dtspPoly G).IsMultilinear := by
  rw [TropicalPoly.isMultilinear_iff]
  intro m hm
  obtain ⟨π, _, rfl⟩ := mem_dtspPoly.mp hm
  exact isMultilinear_finsetMonomial _

lemma dtspPoly_isHomogeneous {V : Type*} [Fintype V] (G : Digraph V) :
    (dtspPoly G).IsHomogeneous (Fintype.card V) := by
  rw [TropicalPoly.isHomogeneous_iff]
  intro m hm
  obtain ⟨π, _, rfl⟩ := mem_dtspPoly.mp hm
  rw [monomialDeg_finsetMonomial, card_permEdgeSet]

lemma card_dtspPoly_eq_card_cycles {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidablePred (IsDirHamCycle G)] :
    (dtspPoly G).card =
      (Finset.univ.filter fun π : Perm V => IsDirHamCycle G π).card := by
  classical
  have hfilt : (dtspPoly G) = (Finset.univ.filter fun π : Perm V => IsDirHamCycle G π).image
      fun π => finsetMonomial (permEdgeSet π) := by
    ext m
    simp only [mem_dtspPoly, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, eq_comm]
  rw [hfilt, Finset.card_image_of_injective _
    (fun π₁ π₂ h => permEdgeSet_injective (finsetMonomial_injective h))]

/-! ### Layered Digraph $G_{n, k}$ and Pathwidth Bound -/

/-- Vertex type of $G_{n, k}$: `Fin n × Fin k`, where `(c, r)` represents $v_{c, r}$. -/
abbrev DTSPVertex (n k : ℕ) := Fin n × Fin k

/-- The layered directed graph $G_{n, k}$ of Section 5.1 (`tsp.tex:6–13`): edges go from
every vertex in column `c` to every vertex in column `(c + 1) % n`. -/
@[expose] def dtspGraph (n k : ℕ) : Digraph (DTSPVertex n k) where
  Adj u v := v.1.val = (u.1.val + 1) % n

/-- The pathwidth of $G_{n, k}$ is at most $3k$ (`tsp.tex:16`). -/
theorem dtspGraph_pathwidth_le (n k : ℕ) : digraphPathwidth (dtspGraph n k) ≤ 3 * k := by
  classical
  rw [digraphPathwidth_le_iff, digraphHasPathwidthLe_iff]
  by_cases hn2 : 2 ≤ n
  · -- `n - 1` bags: bag `t` holds `V_0 ∪ V_t ∪ V_{t+1}`, of size `≤ 3k ≤ 3k + 1`.
    let X : Fin (n - 1) → Set (DTSPVertex n k) := fun t =>
      {v | v.1.val = 0 ∨ v.1.val = t.val ∨ v.1.val = t.val + 1}
    refine ⟨n - 1, X, ⟨by omega, ?_, ?_, ?_⟩, fun t => ?_⟩
    · ext ⟨c, r⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
      by_cases hc : c.val < n - 1
      · exact ⟨⟨c.val, hc⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨⟨n - 2, by omega⟩, Or.inr (Or.inr (by dsimp; omega))⟩
    · intro u v hadj
      rw [digraphUnderlying_adj] at hadj
      have hstep : v.1.val = (u.1.val + 1) % n ∨ u.1.val = (v.1.val + 1) % n := hadj.2
      have hdir : ∀ a b : DTSPVertex n k, b.1.val = (a.1.val + 1) % n →
          ∃ t : Fin (n - 1), a ∈ X t ∧ b ∈ X t := by
        intro a b hab
        by_cases ha : a.1.val < n - 1
        · refine ⟨⟨a.1.val, ha⟩, ?_, ?_⟩
          · simp [X]
          · simp only [X, Set.mem_ofPred_eq]
            right; right
            rw [hab, Nat.mod_eq_of_lt (by omega)]
        · have ha_eq : a.1.val = n - 1 := by have := a.1.isLt; omega
          have hb_eq : b.1.val = 0 := by
            rw [hab, ha_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
          exact ⟨⟨n - 2, by omega⟩, Or.inr (Or.inr (by dsimp; omega)), Or.inl hb_eq⟩
      rcases hstep with h1 | h2
      · exact hdir u v h1
      · obtain ⟨t, hv, hu⟩ := hdir v u h2
        exact ⟨t, hu, hv⟩
    · intro t₁ t₂ t₃ h12 h23 v ⟨hv1, hv3⟩
      simp only [X, Set.mem_ofPred_eq] at hv1 hv3 ⊢
      have h1 := Fin.le_def.mp h12
      have h2 := Fin.le_def.mp h23
      omega
    · refine ⟨Set.toFinite (X t), ?_⟩
      rw [Set.ncard_eq_toFinset_card' (X t)]
      let cols : Finset (Fin n) :=
        {⟨0, by omega⟩, ⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩}
      have hsub : (X t).toFinset ⊆ cols ×ˢ (Finset.univ : Finset (Fin k)) := by
        intro v hv
        simp only [Set.mem_toFinset, X, Set.mem_ofPred_eq] at hv
        rw [Finset.mem_product]
        refine ⟨?_, Finset.mem_univ _⟩
        simp only [cols, Finset.mem_insert, Finset.mem_singleton]
        rcases hv with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      have hcols : cols.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      calc
        (X t).toFinset.card ≤ (cols ×ˢ (Finset.univ : Finset (Fin k))).card :=
          Finset.card_le_card hsub
        _ = cols.card * k := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ 3 * k := Nat.mul_le_mul_right k hcols
        _ ≤ 3 * k + 1 := Nat.le_succ _
  · -- `n ≤ 1`: at most `k` vertices total, trivial 1-bag decomposition.
    refine ⟨1, fun _ => Set.univ, ⟨le_rfl, by ext v; simp, fun _ _ _ => ⟨0, trivial, trivial⟩,
      fun _ _ _ _ _ _ _ => trivial⟩, fun _ => ⟨Set.toFinite _, ?_⟩⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    have : n ≤ 1 := by omega
    nlinarith

/-! ### Encoding Hamiltonian Cycles of $G_{n, k}$ by Permutation Tuples -/

/-- Partial composition $\rho_{m-1} \cdots \rho_1 \rho_0$ of the first `m` layers of `ρ`. -/
@[expose] def prefixProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) : (m : ℕ) → m ≤ n → Perm (Fin k)
  | 0, _ => 1
  | m + 1, hm => ρ ⟨m, hm⟩ * prefixProd ρ m (Nat.le_of_succ_le hm)

/-- Product $\rho_{n-1} \cdots \rho_1 \rho_0$ of all `n` layers of `ρ`. -/
@[expose] def layerProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) : Perm (Fin k) :=
  prefixProd ρ n le_rfl

lemma prefixProd_zero {n k : ℕ} (ρ : Fin n → Perm (Fin k)) (h0 : 0 ≤ n) :
    prefixProd ρ 0 h0 = 1 := rfl

lemma prefixProd_succ {n k : ℕ} (ρ : Fin n → Perm (Fin k)) (m : ℕ) (hm : m + 1 ≤ n) :
    prefixProd ρ (m + 1) hm = ρ ⟨m, hm⟩ * prefixProd ρ m (Nat.le_of_succ_le hm) := rfl

lemma prefixProd_self {n k : ℕ} (ρ : Fin n → Perm (Fin k)) (hm : n ≤ n) :
    prefixProd ρ n hm = layerProd ρ := rfl

/-- Partial composition $\rho_{b-1} \cdots \rho_a$ for `a ≤ b ≤ n`. -/
@[expose] def segProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) (a : ℕ) : (b : ℕ) → b ≤ n → Perm (Fin k)
  | 0, _ => 1
  | b + 1, hb =>
      if a ≤ b then ρ ⟨b, hb⟩ * segProd ρ a b (Nat.le_of_succ_le hb) else 1

lemma segProd_zero_eq_prefixProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) (m : ℕ) (hm : m ≤ n) :
    segProd ρ 0 m hm = prefixProd ρ m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [segProd, Nat.zero_le, ↓reduceIte, prefixProd, ih]

lemma layerProd_eq_segProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) :
    layerProd ρ = segProd ρ 0 n le_rfl :=
  (segProd_zero_eq_prefixProd ρ n le_rfl).symm

lemma segProd_eq_one_of_le {n k : ℕ} (ρ : Fin n → Perm (Fin k)) {a b : ℕ} (hb : b ≤ n)
    (hba : b ≤ a) : segProd ρ a b hb = 1 := by
  cases b with
  | zero => rfl
  | succ b =>
    have hnot : ¬ a ≤ b := by omega
    simp [segProd, hnot]

lemma segProd_mul_segProd {n k : ℕ} (ρ : Fin n → Perm (Fin k)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n) :
    segProd ρ b c hc * segProd ρ a b (hbc.trans hc) = segProd ρ a c hc := by
  induction c with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [segProd]
  | succ c ih =>
    by_cases hbc' : b ≤ c
    · have hac' : a ≤ c := hab.trans hbc'
      simp only [segProd, hbc', hac', ↓reduceIte, mul_assoc]
      rw [ih hbc' (Nat.le_of_succ_le hc)]
    · have hbeq : b = c + 1 := by omega
      subst hbeq
      rw [segProd_eq_one_of_le ρ hc le_rfl, one_mul]

lemma segProd_succ_eq {n k : ℕ} (ρ : Fin n → Perm (Fin k)) {a : ℕ} (ha : a + 1 ≤ n) :
    segProd ρ a (a + 1) ha = ρ ⟨a, ha⟩ := by
  simp [segProd, segProd_eq_one_of_le ρ (Nat.le_of_succ_le ha) le_rfl]

lemma segProd_congr {n k : ℕ} {ρ₁ ρ₂ : Fin n → Perm (Fin k)} {a b : ℕ} (hb : b ≤ n)
    (h : ∀ i : Fin n, a ≤ i.val → i.val < b → ρ₁ i = ρ₂ i) :
    segProd ρ₁ a b hb = segProd ρ₂ a b hb := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [segProd]
    split_ifs with hab
    · rw [h ⟨b, hb⟩ hab (by dsimp; omega),
        ih (Nat.le_of_succ_le hb) (fun i hi1 hi2 => h i hi1 (by omega))]
    · rfl

/-- Splitting `layerProd ρ` at two layers `i_g < i_h` yields a conjugate product
`ρ i_h * (mid * ρ i_g * outer)` where `mid` and `outer` depend only on layers `≠ i_g, i_h`. -/
lemma layerProd_split_conj {n k : ℕ} (ρ : Fin n → Perm (Fin k)) {ig ih : Fin n} (hlt : ig < ih) :
    ∃ mid outer : Perm (Fin k),
      mid = segProd ρ (ig.val + 1) ih.val (le_of_lt ih.isLt) ∧
      outer = prefixProd ρ ig.val (le_of_lt ig.isLt) * segProd ρ (ih.val + 1) n le_rfl ∧
      (layerProd ρ ∈ singleCyclePerms k ↔
        ρ ih * (mid * ρ ig * outer) ∈ singleCyclePerms k) := by
  let P₁ := prefixProd ρ ig.val (le_of_lt ig.isLt)
  let M := segProd ρ (ig.val + 1) ih.val (le_of_lt ih.isLt)
  let S := segProd ρ (ih.val + 1) n le_rfl
  refine ⟨M, P₁ * S, rfl, rfl, ?_⟩
  have hltv : ig.val < ih.val := hlt
  have hprod : layerProd ρ = S * ρ ih * M * ρ ig * P₁ := by
    rw [layerProd, ← segProd_zero_eq_prefixProd]
    have h1 : segProd ρ 0 n le_rfl = S * segProd ρ 0 (ih.val + 1) ih.isLt :=
      (segProd_mul_segProd ρ (Nat.zero_le _) ih.isLt le_rfl).symm
    have h2 : segProd ρ 0 (ih.val + 1) ih.isLt =
        segProd ρ ih.val (ih.val + 1) ih.isLt * segProd ρ 0 ih.val (le_of_lt ih.isLt) :=
      (segProd_mul_segProd ρ (Nat.zero_le _) (Nat.le_succ _) ih.isLt).symm
    have h3 : segProd ρ 0 ih.val (le_of_lt ih.isLt) =
        M * segProd ρ 0 (ig.val + 1) (by omega) :=
      (segProd_mul_segProd ρ (Nat.zero_le _) (by omega) (le_of_lt ih.isLt)).symm
    have h4 : segProd ρ 0 (ig.val + 1) (by omega) =
        segProd ρ ig.val (ig.val + 1) (by omega) * segProd ρ 0 ig.val (le_of_lt ig.isLt) :=
      (segProd_mul_segProd ρ (Nat.zero_le _) (Nat.le_succ _) (by omega)).symm
    rw [h1, h2, h3, h4, segProd_succ_eq, segProd_succ_eq, segProd_zero_eq_prefixProd]
    simp only [Fin.eta, P₁, mul_assoc]
  rw [hprod]
  -- Conjugate by `S` (`S⁻¹ * (S * X) * S = X * S`)!
  have hconj : S⁻¹ * (S * ρ ih * M * ρ ig * P₁) * S = ρ ih * (M * ρ ig * (P₁ * S)) := by
    group
  rw [← hconj]
  exact ⟨fun h => singleCyclePerms_conj S⁻¹ h, fun h => by
    have h' := singleCyclePerms_conj S h
    simpa [mul_assoc] using h'⟩

private lemma mod_succ_pred {n a : ℕ} (ha : a < n) : ((a + 1) % n + n - 1) % n = a := by
  by_cases hlast : a + 1 = n
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : a + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, show a + 1 + n - 1 = a + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma mod_pred_succ {n a : ℕ} (ha : a < n) : ((a + n - 1) % n + 1) % n = a := by
  by_cases h0 : a = 0
  · rw [h0, zero_add]
    have hlt : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hlt : a - 1 < n := by omega
    rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha]

/-- The permutation on `Fin n × Fin k` induced by an `n`-tuple `ρ : Fin n → Perm (Fin k)`. -/
@[expose] def tupleToPerm {n k : ℕ} (hn : 1 ≤ n) (ρ : Fin n → Perm (Fin k)) :
    Perm (DTSPVertex n k) where
  toFun p := (⟨(p.1.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ p.1 p.2)
  invFun q :=
    let c' : Fin n := ⟨(q.1.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    (c', (ρ c')⁻¹ q.2)
  left_inv p := by
    have hprev : ((p.1.val + 1) % n + n - 1) % n = p.1.val := mod_succ_pred p.1.isLt
    have hc : (⟨((p.1.val + 1) % n + n - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = p.1 :=
      Fin.ext hprev
    ext
    · exact hprev
    · dsimp only
      rw [hc, perm_inv_apply]
  right_inv q := by
    have hnext : ((q.1.val + n - 1) % n + 1) % n = q.1.val := mod_pred_succ q.1.isLt
    ext
    · exact hnext
    · dsimp only
      rw [perm_apply_inv]

lemma tupleToPerm_apply {n k : ℕ} (hn : 1 ≤ n) (ρ : Fin n → Perm (Fin k))
    (p : DTSPVertex n k) :
    tupleToPerm hn ρ p = (⟨(p.1.val + 1) % n, Nat.mod_lt _ (by omega)⟩, ρ p.1 p.2) := rfl

lemma tupleToPerm_injective {n k : ℕ} (hn : 1 ≤ n) :
    Function.Injective (tupleToPerm (k := k) hn) := by
  intro ρ₁ ρ₂ h
  funext c
  apply Equiv.ext
  intro r
  have := congrArg (fun π => (π (c, r)).2) h
  simpa [tupleToPerm] using this

lemma tupleToPerm_adj {n k : ℕ} (hn : 1 ≤ n) (ρ : Fin n → Perm (Fin k)) (u : DTSPVertex n k) :
    (dtspGraph n k).Adj u (tupleToPerm hn ρ u) := rfl

lemma exists_tupleToPerm_of_adj {n k : ℕ} (hn : 1 ≤ n) {π : Perm (DTSPVertex n k)}
    (hadj : ∀ u, (dtspGraph n k).Adj u (π u)) :
    ∃ ρ : Fin n → Perm (Fin k), π = tupleToPerm hn ρ := by
  have hprev_eq : ∀ u : DTSPVertex n k,
      (π⁻¹ u).1.val = (u.1.val + n - 1) % n := by
    intro u
    have h := hadj (π⁻¹ u)
    rw [perm_apply_inv] at h
    rw [h]
    exact (mod_succ_pred (π⁻¹ u).1.isLt).symm
  let ρ : Fin n → Perm (Fin k) := fun c =>
    { toFun := fun r => (π (c, r)).2
      invFun := fun r => (π⁻¹ (⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r)).2
      left_inv := fun r => by
        dsimp only
        have h1 : (π (c, r)).1 = ⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (hadj (c, r))
        have h2 : (⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩, (π (c, r)).2) = π (c, r) :=
          Prod.ext h1.symm rfl
        rw [h2, perm_inv_apply]
      right_inv := fun r => by
        dsimp only
        let q : DTSPVertex n k := (⟨(c.val + 1) % n, Nat.mod_lt _ (by omega)⟩, r)
        have h1 : (π⁻¹ q).1 = c := by
          apply Fin.ext
          rw [hprev_eq q]
          exact mod_succ_pred c.isLt
        have h2 : (c, (π⁻¹ q).2) = π⁻¹ q := Prod.ext h1.symm rfl
        change (π (c, (π⁻¹ q).2)).2 = r
        rw [h2, perm_apply_inv] }
  refine ⟨ρ, Equiv.ext fun ⟨c, r⟩ => Prod.ext (Fin.ext (hadj (c, r))) rfl⟩

/-- `tupleToPerm hn ρ` is a directed Hamiltonian cycle of $G_{n, k}$ iff
`layerProd ρ ∈ singleCyclePerms k` (`tsp.tex:33–40`). -/
theorem isDirHamCycle_tupleToPerm_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ρ : Fin n → Perm (Fin k)) :
    IsDirHamCycle (dtspGraph n k) (tupleToPerm hn ρ) ↔ layerProd ρ ∈ singleCyclePerms k := by
  set π := tupleToPerm hn ρ
  have hpow_pref : ∀ (m : ℕ) (hm : m ≤ n) (r : Fin k),
      (π ^ m) (⟨0, by omega⟩, r) = (⟨m % n, Nat.mod_lt _ (by omega)⟩, prefixProd ρ m hm r) := by
    intro m
    induction m with
    | zero =>
      intro _ r
      simp [prefixProd, Nat.zero_mod]
    | succ m ih =>
      intro hm r
      rw [_root_.pow_succ']
      change π ((π ^ m) (⟨0, by omega⟩, r)) = _
      rw [ih (Nat.le_of_succ_le hm) r]
      have hmod : m % n = m := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨m % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hmod
      refine Prod.ext (Fin.ext ?_) ?_
      · dsimp [π, tupleToPerm]; rw [hmod]
      · dsimp [π, tupleToPerm, prefixProd]; rw [hfin]
  have hpow_n : ∀ r : Fin k, (π ^ n) (⟨0, by omega⟩, r) = (⟨0, by omega⟩, layerProd ρ r) := by
    intro r
    have h := hpow_pref n le_rfl r
    simpa [layerProd, Nat.mod_self] using h
  have hzpow_mul_n : ∀ (q : ℤ) (r : Fin k),
      (π ^ ((n : ℤ) * q)) (⟨0, by omega⟩, r) = (⟨0, by omega⟩, (layerProd ρ ^ q) r) := by
    intro q
    induction q using Int.induction_on with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [mul_add, mul_one, add_comm ((n : ℤ) * m) n, zpow_add, zpow_natCast,
        add_comm (m : ℤ) 1, zpow_one_add]
      change (π ^ n) ((π ^ ((n : ℤ) * m)) (⟨0, by omega⟩, r)) = _
      rw [ih r, hpow_n]
      rfl
    | pred m ih =>
      intro r
      rw [show (n : ℤ) * (-(m : ℤ) - 1) = -(n : ℤ) + (n : ℤ) * -(m : ℤ) by ring, zpow_add,
        zpow_neg, zpow_natCast, show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
      change (π ^ n)⁻¹ ((π ^ ((n : ℤ) * -(m : ℤ))) (⟨0, by omega⟩, r)) = _
      rw [ih r]
      apply (π ^ n).injective
      rw [perm_apply_inv, hpow_n]
      exact Prod.ext rfl (perm_apply_inv _ _).symm
  have hfst_zpow : ∀ (z : ℤ) (p : DTSPVertex n k),
      (((π ^ z) p).1.val : ℤ) % (n : ℤ) = ((p.1.val : ℤ) + z) % (n : ℤ) := by
    intro z
    induction z using Int.induction_on with
    | zero => intro p; simp
    | succ m ih =>
      intro p
      rw [add_comm (m : ℤ) 1, zpow_one_add]
      set q := (π ^ (m : ℤ)) p
      have hstep : (π q).1.val = (q.1.val + 1) % n := rfl
      change ((π q).1.val : ℤ) % (n : ℤ) = _
      rw [hstep, Int.natCast_emod, Int.emod_emod]
      push_cast
      rw [Int.add_emod, ih p, ← Int.add_emod]
      congr 1; ring
    | pred m ih =>
      intro p
      rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
      set q := (π ^ (-(m : ℤ))) p
      have hstep : (π⁻¹ q).1.val = (q.1.val + n - 1) % n := rfl
      change ((π⁻¹ q).1.val : ℤ) % (n : ℤ) = _
      rw [hstep, Int.natCast_emod, Int.emod_emod]
      have hsub : ((q.1.val + n - 1 : ℕ) : ℤ) = (q.1.val : ℤ) - 1 + (n : ℤ) := by omega
      rw [hsub, Int.add_emod_right, show (q.1.val : ℤ) - 1 = (q.1.val : ℤ) + (-1) by ring,
        Int.add_emod, ih p, ← Int.add_emod]
      congr 1; ring
  rw [mem_singleCyclePerms_iff_sameCycle hk]
  constructor
  · rintro ⟨hsc, _⟩ r₁ r₂
    obtain ⟨z, hz⟩ := hsc (⟨0, by omega⟩, r₁) (⟨0, by omega⟩, r₂)
    have hmod := hfst_zpow z (⟨0, by omega⟩, r₁)
    rw [hz] at hmod
    simp only [Nat.cast_zero, zero_add, Int.zero_emod] at hmod
    have hdvd : (n : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hmod.symm
    obtain ⟨q, rfl⟩ := hdvd
    rw [hzpow_mul_n q r₁] at hz
    exact ⟨q, (Prod.mk.inj hz).2⟩
  · intro hsc
    refine ⟨?_, tupleToPerm_adj hn ρ⟩
    have hreach0 : ∀ p : DTSPVertex n k, ∃ r : Fin k, π.SameCycle (⟨0, by omega⟩, r) p := by
      intro ⟨c, r⟩
      let r₀ := (prefixProd ρ c.val (le_of_lt c.isLt))⁻¹ r
      refine ⟨r₀, (c.val : ℤ), ?_⟩
      rw [zpow_natCast, hpow_pref c.val (le_of_lt c.isLt) r₀]
      refine Prod.ext (Fin.ext (Nat.mod_eq_of_lt c.isLt)) ?_
      dsimp only [r₀]
      exact perm_apply_inv _ r
    intro u v
    obtain ⟨ru, hu⟩ := hreach0 u
    obtain ⟨rv, hv⟩ := hreach0 v
    obtain ⟨q, hq⟩ := hsc ru rv
    have h0 : π.SameCycle (⟨0, by omega⟩, ru) (⟨0, by omega⟩, rv) :=
      ⟨(n : ℤ) * q, by rw [hzpow_mul_n q ru, hq]⟩
    exact hu.symm.trans (h0.trans hv)

/-- Exact count of directed Hamiltonian cycles in $G_{n, k}$:
$|DTSP_{G_{n, k}}| = (k - 1)! \cdot (k!)^{n - 1}$ (`tsp.tex:41`). -/
theorem card_dtspPoly {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (dtspPoly (dtspGraph n k)).card = (k - 1)! * (k !) ^ (n - 1) := by
  classical
  rw [card_dtspPoly_eq_card_cycles]
  let T : Finset (Fin n → Perm (Fin k)) :=
    Finset.univ.filter fun ρ => layerProd ρ ∈ singleCyclePerms k
  have hbij_card : (Finset.univ.filter fun π => IsDirHamCycle (dtspGraph n k) π).card = T.card := by
    refine Finset.card_bij (fun π hπ => (exists_tupleToPerm_of_adj hn
        (Finset.mem_filter.mp hπ).2.2).choose) ?_ ?_ ?_
    · intro π hπ
      have hspec := (exists_tupleToPerm_of_adj hn (Finset.mem_filter.mp hπ).2.2).choose_spec
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← isDirHamCycle_tupleToPerm_iff hn hk, ← hspec]
      exact (Finset.mem_filter.mp hπ).2
    · intro π₁ h₁ π₂ h₂ heq
      have hs1 := (exists_tupleToPerm_of_adj hn (Finset.mem_filter.mp h₁).2.2).choose_spec
      have hs2 := (exists_tupleToPerm_of_adj hn (Finset.mem_filter.mp h₂).2.2).choose_spec
      rw [hs1, hs2, heq]
    · intro ρ hρ
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      have hcyc : IsDirHamCycle (dtspGraph n k) (tupleToPerm hn ρ) :=
        (isDirHamCycle_tupleToPerm_iff hn hk ρ).mpr hρ
      refine ⟨tupleToPerm hn ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩, ?_⟩
      exact tupleToPerm_injective hn
        ((exists_tupleToPerm_of_adj hn hcyc.2).choose_spec).symm
  rw [hbij_card]
  -- Biject `T` with `singleCyclePerms k × ({i : Fin n // i.val ≠ 0} → Perm (Fin k))`!
  let Rest := {i : Fin n // i.val ≠ 0} → Perm (Fin k)
  let tailProd (τ : Rest) : Perm (Fin k) :=
    segProd (fun i => if h : i.val ≠ 0 then τ ⟨i, h⟩ else 1) 1 n le_rfl
  have hsplit : ∀ ρ : Fin n → Perm (Fin k),
      layerProd ρ = tailProd (fun i => ρ i.1) * ρ ⟨0, by omega⟩ := by
    intro ρ
    rw [layerProd, ← segProd_zero_eq_prefixProd]
    have h1 := (segProd_mul_segProd ρ (Nat.zero_le 1) hn le_rfl).symm
    rw [h1, segProd_succ_eq]
    congr 1
    exact segProd_congr le_rfl (fun i hi1 _ => by
      have hne : i.val ≠ 0 := by omega
      simp [hne])
  have hT_card : T.card = (singleCyclePerms k).card * Fintype.card Rest := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij
      (fun ρ _ => (layerProd ρ, fun i : {i : Fin n // i.val ≠ 0} => ρ i.1)) ?_ ?_ ?_
    · intro ρ hρ
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hρ).2, Finset.mem_univ _⟩
    · intro ρ₁ _ ρ₂ _ heq
      have hlp := (Prod.mk.inj heq).1
      have hrest : ∀ i : {i : Fin n // i.val ≠ 0}, ρ₁ i.1 = ρ₂ i.1 :=
        congrFun (Prod.mk.inj heq).2
      have h0 : ρ₁ ⟨0, by omega⟩ = ρ₂ ⟨0, by omega⟩ := by
        rw [hsplit ρ₁, hsplit ρ₂] at hlp
        have htp : tailProd (fun i => ρ₁ i.1) = tailProd (fun i => ρ₂ i.1) :=
          congrArg tailProd (funext hrest)
        rw [htp] at hlp
        exact mul_left_cancel hlp
      funext i
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this, h0]
      · exact hrest ⟨i, hi⟩
    · intro ⟨σ, τ⟩ hστ
      have hσ : σ ∈ singleCyclePerms k := (Finset.mem_product.mp hστ).1
      let ρ : Fin n → Perm (Fin k) := fun i =>
        if h : i.val ≠ 0 then τ ⟨i, h⟩ else (tailProd τ)⁻¹ * σ
      have hlp : layerProd ρ = σ := by
        rw [hsplit ρ]
        have hfun : (fun i : {i : Fin n // i.val ≠ 0} => ρ i.1) = τ :=
          funext fun ⟨i, hi⟩ => by simp [ρ, hi]
        rw [hfun]
        simp [ρ]
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlp ▸ hσ⟩, Prod.ext hlp ?_⟩
      funext i
      simp [ρ, i.2]
  rw [hT_card, card_singleCyclePerms hk]
  congr 1
  simp only [Rest, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  congr 1
  have hsub_card : Fintype.card {i : Fin n // i.val ≠ 0} = n - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin n => i.val ≠ 0) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext i; simp [Fin.ext_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact hsub_card

lemma dtspPoly_nonempty {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (dtspPoly (dtspGraph n k)).Nonempty := by
  rw [← Finset.card_pos, card_dtspPoly hn hk]
  positivity


end Papers.arxiv_2512_23121
