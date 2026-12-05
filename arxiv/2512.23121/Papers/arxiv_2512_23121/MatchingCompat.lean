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

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_23121.Prelims

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Compatibility Matrices (Section 4 of `arXiv:2512.23121`)

This module formalizes Section 4 (`comcom.tex`) of Kluk and Nederlof (`arXiv:2512.23121`):

* The bipartite matching compatibility matrix `matchingCompatMatrix k` ($\mathcal{M}_k$) and its
  1-rectangle cover number `matchingCoverNumber k` ($C_k$), directly reusing
  `Cslib.Communication.Nondeterministic.coverNumberFun` from `CslibFrontier`.
* An elementary 1-step vertex-contraction lower bound `four_pow_le_mul_matchingCoverNumber`
  ($4^{k-1} \le k \cdot C_k$, yielding $C_k \ge 2$ for $k \ge 2$ and $C_k \ge 6$ for $k \ge 3$).
* Claim 4.3 (`clm:mm_rect_cover_duality`): random-conjugation rectangle-to-cover duality for
  $\mathcal{M}_k$.
* Lemma 4.4 (`lem:mm_size_bound`): for every $k \ge 2$, every 1-rectangle in $\mathcal{M}_k$ has
  size at most $k!(k-1)! \cdot C_k^{-1} \cdot 2k \ln k$, together with the compiled counterexample
  `literal_mm_size_bound_false_at_one` at $k = 1$ (where $\ln 1 = 0$).
* The clique matching compatibility matrix `cliqueCompatMatrix k` ($\mathcal{M}^*_k$) and
  Lemma 4.5 (`lem:mm*_size_bound`): for every $k \ge 2$, every 1-rectangle in $\mathcal{M}^*_k$
  has size at most $(2k - 1)! \cdot C_k^{-1} \cdot 2k \ln k$.

## Main definitions

* `Papers.arxiv_2512_23121.matchingCompatMatrix`: $\mathcal{M}_k$.
* `Papers.arxiv_2512_23121.matchingCoverNumber`: $C_k \in \mathbb{N}_\infty$.
* `Papers.arxiv_2512_23121.matchingCoverNumberNat`: $C_k \in \mathbb{N}$.
* `Papers.arxiv_2512_23121.IsMatchingRect`: 1-rectangle predicate for $\mathcal{M}_k$.
* `Papers.arxiv_2512_23121.cliqueCompatMatrix`: $\mathcal{M}^*_k$.
* `Papers.arxiv_2512_23121.IsCliqueMatchingRect`: 1-rectangle predicate for $\mathcal{M}^*_k$.

## Main results

* `Papers.arxiv_2512_23121.mm_rect_cover_duality`: Claim 4.3 (`clm:mm_rect_cover_duality`).
* `Papers.arxiv_2512_23121.mm_size_bound`: Lemma 4.4 (`lem:mm_size_bound`) for $k \ge 2$.
* `Papers.arxiv_2512_23121.literal_mm_size_bound_false_at_one`: counterexample at $k = 1$.
* `Papers.arxiv_2512_23121.mm_star_size_bound`: Lemma 4.5 (`lem:mm*_size_bound`) for $k \ge 2$.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat Cslib.Communication.Nondeterministic

/-! ### Bipartite Matching Compatibility Matrix $\mathcal{M}_k$ and $C_k$ -/

/-- The matching compatibility matrix $\mathcal{M}_k$: entry `(ρ₁, ρ₂)` is `true` iff
`ρ₂ * ρ₁ ∈ singleCyclePerms k`. -/
def matchingCompatMatrix (k : ℕ) (ρ₁ ρ₂ : Perm (Fin k)) : Bool :=
  decide (ρ₂ * ρ₁ ∈ singleCyclePerms k)

/-- A pair of sets `(P₁, P₂)` forms a 1-rectangle in $\mathcal{M}_k$ iff
`ρ₂ * ρ₁ ∈ singleCyclePerms k` for all `ρ₁ ∈ P₁, ρ₂ ∈ P₂`. -/
@[expose] def IsMatchingRect {k : ℕ} (P₁ P₂ : Finset (Perm (Fin k))) : Prop :=
  ∀ ρ₁ ∈ P₁, ∀ ρ₂ ∈ P₂, ρ₂ * ρ₁ ∈ singleCyclePerms k

/-- The 1-rectangle cover number $C_k$ of $\mathcal{M}_k$ in `ℕ∞`, defined directly via
`Cslib.Communication.Nondeterministic.coverNumberFun`. -/
noncomputable def matchingCoverNumber (k : ℕ) : ℕ∞ :=
  coverNumberFun true (matchingCompatMatrix k) Set.univ Set.univ

/-- The trivial cover of $\mathcal{M}_k$ by `k!` singleton-row rectangles shows `C_k ≤ k!`. -/
theorem matchingCoverNumber_le_factorial (k : ℕ) : matchingCoverNumber k ≤ (k ! : ℕ) := by
  classical
  let C : Perm (Fin k) → Set (Perm (Fin k)) × Set (Perm (Fin k)) :=
    fun ρ₁ => ({ρ₁}, {ρ₂ | ρ₂ * ρ₁ ∈ singleCyclePerms k})
  have hcov : IsCover true (fun x y b => matchingCompatMatrix k x y = b) Set.univ Set.univ C := by
    refine ⟨fun ρ₁ x _ hx y _ hy => ?_, fun x _ y _ hxy => ?_⟩
    · simp only [C, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx hy
      subst hx
      simp [matchingCompatMatrix, hy]
    · refine ⟨x, ?_, ?_⟩
      · simp [C]
      · simp only [C, Set.mem_ofPred_eq]
        simpa [matchingCompatMatrix] using hxy
  have hle := hcov.coverNumberFun_le
  simpa [matchingCoverNumber, Fintype.card_perm, Fintype.card_fin] using hle

/-- Natural-number value of $C_k$ (`ENat.toNat (matchingCoverNumber k)`). -/
noncomputable def matchingCoverNumberNat (k : ℕ) : ℕ :=
  (matchingCoverNumber k).toNat

theorem matchingCoverNumber_eq_coe (k : ℕ) :
    matchingCoverNumber k = (matchingCoverNumberNat k : ℕ∞) := by
  have hne : matchingCoverNumber k ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (matchingCoverNumber_le_factorial k)
  exact (ENat.natCast_toNat hne).symm

theorem matchingCoverNumberNat_le_iff {k r : ℕ} :
    matchingCoverNumberNat k ≤ r ↔
      ∃ C : Fin r → Set (Perm (Fin k)) × Set (Perm (Fin k)),
        IsCover true (fun x y b => matchingCompatMatrix k x y = b) Set.univ Set.univ C := by
  rw [← Nat.cast_le (α := ℕ∞), ← matchingCoverNumber_eq_coe, matchingCoverNumber,
    coverNumberFun_le_iff]

theorem matchingCoverNumberNat_le_factorial (k : ℕ) : matchingCoverNumberNat k ≤ k ! := by
  rw [← Nat.cast_le (α := ℕ∞), ← matchingCoverNumber_eq_coe]
  exact matchingCoverNumber_le_factorial k

/-- If every 1-rectangle of $\mathcal{M}_k$ has size at most `M`, then `k! * (k - 1)! ≤ C_k * M`. -/
theorem card_ones_le_cover_mul_max_rect {k M : ℕ} (hk : 1 ≤ k)
    (hM : ∀ P₁ P₂ : Finset (Perm (Fin k)), IsMatchingRect P₁ P₂ → P₁.card * P₂.card ≤ M) :
    k ! * (k - 1)! ≤ matchingCoverNumberNat k * M := by
  classical
  obtain ⟨C, hC⟩ := matchingCoverNumberNat_le_iff.mp le_rfl
  let Q : Finset (Perm (Fin k) × Perm (Fin k)) :=
    Finset.univ.filter fun p => p.2 * p.1 ∈ singleCyclePerms k
  have hQcard : Q.card = k ! * (k - 1)! := by
    have hbij : Q.card = ∑ ρ₁ : Perm (Fin k),
        (Finset.univ.filter fun ρ₂ : Perm (Fin k) => ρ₂ * ρ₁ ∈ singleCyclePerms k).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨ρ₁, ρ₂⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(ρ₁, ρ₂), by simp [Q, h], rfl⟩
    rw [hbij]
    have hterm : ∀ ρ₁ : Perm (Fin k),
        (Finset.univ.filter fun ρ₂ : Perm (Fin k) => ρ₂ * ρ₁ ∈ singleCyclePerms k).card =
          (k - 1)! := by
      intro ρ₁
      rw [← card_singleCyclePerms hk]
      refine Finset.card_bij (fun ρ₂ _ => ρ₂ * ρ₁) ?_ ?_ ?_
      · intro ρ₂ h; simpa using h
      · intro a _ b _ h; exact mul_right_cancel h
      · intro σ hσ; exact ⟨σ * ρ₁⁻¹, by simp [hσ], by simp⟩
    simp [hterm, Fintype.card_perm, Fintype.card_fin]
  have hcov : Q ⊆ Finset.univ.biUnion fun i : Fin (matchingCoverNumberNat k) =>
      (Finset.univ.filter fun x => x ∈ (C i).1) ×ˢ (Finset.univ.filter fun y => y ∈ (C i).2) := by
    intro ⟨x, y⟩ hxy
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨i, hx, hy⟩ := hC.2 x trivial y trivial (by simp [matchingCompatMatrix, hxy])
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩⟩
  calc
    k ! * (k - 1)! = Q.card := hQcard.symm
    _ ≤ (Finset.univ.biUnion fun i : Fin (matchingCoverNumberNat k) =>
          (Finset.univ.filter fun x => x ∈ (C i).1) ×ˢ
            (Finset.univ.filter fun y => y ∈ (C i).2)).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin (matchingCoverNumberNat k),
          ((Finset.univ.filter fun x => x ∈ (C i).1) ×ˢ
            (Finset.univ.filter fun y => y ∈ (C i).2)).card := Finset.card_biUnion_le
    _ = ∑ i : Fin (matchingCoverNumberNat k),
          ((Finset.univ.filter fun x => x ∈ (C i).1).card *
            (Finset.univ.filter fun y => y ∈ (C i).2).card) :=
        Finset.sum_congr rfl fun i _ => Finset.card_product _ _
    _ ≤ ∑ _i : Fin (matchingCoverNumberNat k), M := by
        refine Finset.sum_le_sum fun i _ => hM _ _ fun x hx y hy => ?_
        have h1 := hC.1 i x trivial (Finset.mem_filter.mp hx).2 y trivial
          (Finset.mem_filter.mp hy).2
        simpa [matchingCompatMatrix] using h1
    _ = matchingCoverNumberNat k * M := by simp

theorem matchingCoverNumberNat_pos {k : ℕ} (hk : 1 ≤ k) : 0 < matchingCoverNumberNat k := by
  by_contra h0
  have hz : matchingCoverNumberNat k = 0 := by omega
  have hle := card_ones_le_cover_mul_max_rect hk (M := k ! * k !) (fun P₁ P₂ _ => by
    have h1 : P₁.card ≤ k ! := by
      simpa [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ P₁
    have h2 : P₂.card ≤ k ! := by
      simpa [Fintype.card_perm, Fintype.card_fin] using Finset.card_le_univ P₂
    exact Nat.mul_le_mul h1 h2)
  rw [hz, zero_mul] at hle
  have hpos : 0 < k ! * (k - 1)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
  omega

/-! ### Elementary 1-step vertex-contraction lower bound (`4^{k-1} ≤ k * C_k`) -/

/-- Contracting an edge `(u, w)` on a permutation `τ : Perm (Fin (m + 1))` with `τ w ≠ u`
(equivalently `τ⁻¹ u ≠ w`): on `x ≠ w`, if `τ x = u` redirect to `τ w`, else keep `τ x`,
conjugated into `Perm (Fin m)` via `Fin.succAbove`.
Here we contract `u = 0` paired with `w = 0` (after pre-conjugating so `a(0) = 0`, where `a ∈ P₁`
and `b ∈ P₂` satisfy `b * a ∈ singleCyclePerms (m + 1)` — so `b 0 ≠ 0` and `b⁻¹ 0 ≠ 0`). -/
private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private def contractZero {m : ℕ} (b : Perm (Fin (m + 1))) (hb : b 0 ≠ 0) : Perm (Fin m) :=
  let f : Fin m → Fin m := fun i =>
    let y := b i.succ
    if h : y = 0 then (b 0).pred hb else y.pred h
  let g : Fin m → Fin m := fun j =>
    let x := b⁻¹ j.succ
    if h : x = 0 then (b⁻¹ 0).pred (fun h0 => hb (by
      have := congrArg b h0; simpa [perm_apply_inv] using this.symm)) else x.pred h
  { toFun := f
    invFun := g
    left_inv := fun i => by
      dsimp only [f, g]
      by_cases hy : b i.succ = 0
      · simp only [hy, ↓reduceDIte, Fin.succ_pred, perm_inv_apply]
        have hbi : b⁻¹ 0 = i.succ := by rw [← hy, perm_inv_apply]
        ext
        simp only [Fin.val_pred, hbi, Fin.val_succ, Nat.add_sub_cancel]
      · simp only [hy, ↓reduceDIte, Fin.succ_pred, perm_inv_apply]
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [hne, ↓reduceDIte]
        exact Fin.ext (by simp only [Fin.val_pred, Fin.val_succ, Nat.add_sub_cancel])
    right_inv := fun j => by
      dsimp only [f, g]
      by_cases hx : b⁻¹ j.succ = 0
      · simp only [hx, ↓reduceDIte, Fin.succ_pred, perm_apply_inv]
        have hbj : b 0 = j.succ := by rw [← hx, perm_apply_inv]
        ext
        simp only [Fin.val_pred, hbj, Fin.val_succ, Nat.add_sub_cancel]
      · simp only [hx, ↓reduceDIte, Fin.succ_pred, perm_apply_inv]
        have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp only [hne, ↓reduceDIte]
        exact Fin.ext (by simp only [Fin.val_pred, Fin.val_succ, Nat.add_sub_cancel]) }

private lemma contractZero_succ_eq {m : ℕ} {b : Perm (Fin (m + 1))} (hb : b 0 ≠ 0) (i : Fin m) :
    (contractZero b hb i).succ = if b i.succ = 0 then b 0 else b i.succ := by
  simp only [contractZero, Equiv.coe_fn_mk]
  split_ifs with h <;> simp [Fin.succ_pred]

/-- Restricting a permutation `a` with `a 0 = 0` to `Fin m`. -/
private def restrictZero {m : ℕ} (a : Perm (Fin (m + 1))) (ha : a 0 = 0) : Perm (Fin m) where
  toFun i := (a i.succ).pred (fun h => Fin.succ_ne_zero i (a.injective (h.trans ha.symm)))
  invFun j := (a⁻¹ j.succ).pred (fun h => Fin.succ_ne_zero j (a⁻¹.injective (by
    rw [h]; exact ((Equiv.Perm.inv_eq_iff_eq).mpr ha.symm).symm)))
  left_inv i := by simp [Fin.succ_pred]
  right_inv j := by simp [Fin.succ_pred]

private lemma restrictZero_succ_eq {m : ℕ} {a : Perm (Fin (m + 1))} (ha : a 0 = 0) (i : Fin m) :
    (restrictZero a ha i).succ = a i.succ := by
  simp [restrictZero, Fin.succ_pred]

/-- Contraction preserves single-cycle compatibility! -/
private lemma contractZero_mul_restrictZero_mem {m : ℕ} (hm : 1 ≤ m)
    {a b : Perm (Fin (m + 1))} (ha : a 0 = 0) (hab : b * a ∈ singleCyclePerms (m + 1)) :
    ∃ hb : b 0 ≠ 0, contractZero b hb * restrictZero a ha ∈ singleCyclePerms m := by
  have hb : b 0 ≠ 0 := by
    intro hb0
    have hsc := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp hab
    obtain ⟨z, hz⟩ := hsc 0 ⟨1, by omega⟩
    have hfix : (b * a) 0 = 0 := by simp [ha, hb0]
    have hpow : ∀ n : ℤ, ((b * a) ^ n) 0 = 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred n ih =>
        have hinv : (b * a)⁻¹ 0 = 0 := (Equiv.Perm.inv_eq_iff_eq).mpr hfix.symm
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    rw [hpow z] at hz
    have hv := congrArg Fin.val hz
    simp at hv
  refine ⟨hb, (mem_singleCyclePerms_iff_sameCycle hm).mpr fun i j => ?_⟩
  set g := b * a
  set g' := contractZero b hb * restrictZero a ha
  -- Show that every step of `g` outside `0` agrees with `g'`, and passing through `0` jumps
  -- `x → 0 → b 0 = g 0` in 2 steps of `g` = 1 step of `g'`!
  have hstep : ∀ x : Fin m,
      (g' x).succ = if g x.succ = 0 then g (g x.succ) else g x.succ := by
    intro x
    simp only [g', Equiv.Perm.mul_apply, contractZero_succ_eq hb, restrictZero_succ_eq ha]
    change (if g x.succ = 0 then b 0 else g x.succ) = _
    by_cases h : g x.succ = 0
    · simp only [h, ↓reduceIte, g, Equiv.Perm.mul_apply, ha]
    · simp only [h, ↓reduceIte]
  -- Prove by induction on `n : ℕ` that for any `x : Fin m`, if `(g ^ n) x.succ = y.succ`, then
  -- `g'.SameCycle x y`!
  have hsc_g := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp hab
  obtain ⟨z, hz⟩ := hsc_g i.succ j.succ
  set n : ℕ := (z % (orderOf g : ℤ)).toNat
  have hn : (g ^ n) i.succ = j.succ := by
    have hpos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
    have hnn : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z hpos.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf, hz]
  -- Strong induction on `n` for all `x : Fin m`:
  suffices h : ∀ (t : ℕ) (x : Fin m), (g ^ t) x.succ = j.succ → g'.SameCycle x j from h n i hn
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro x hxt
    rcases t with _ | t
    · simp only [pow_zero, Equiv.Perm.one_apply] at hxt
      have hxj : x = j := Fin.succ_injective _ hxt
      subst hxj
      exact Equiv.Perm.SameCycle.refl g' x
    · by_cases h0 : g x.succ = 0
      · rcases t with _ | t
        · rw [pow_one] at hxt
          exact (Fin.succ_ne_zero j (hxt.symm.trans h0)).elim
        · have hgx : (g' x).succ = g (g x.succ) := by
            rw [hstep x]; simp only [h0, ↓reduceIte]
          have hnext : (g ^ t) (g' x).succ = j.succ := by
            rw [hgx]
            simpa [pow_succ, Equiv.Perm.mul_apply] using hxt
          exact (Equiv.Perm.SameCycle.symm ⟨-1, by simp⟩).trans (ih t (by omega) (g' x) hnext)
      · have hgx : (g' x).succ = g x.succ := by
          rw [hstep x]; simp only [h0, ↓reduceIte]
        have hnext : (g ^ t) (g' x).succ = j.succ := by
          rw [hgx]
          simpa [pow_succ, Equiv.Perm.mul_apply] using hxt
        exact (Equiv.Perm.SameCycle.symm ⟨-1, by simp⟩).trans (ih t (by omega) (g' x) hnext)

/-- Elementary 1-step vertex-contraction bound: every 1-rectangle `P₁ × P₂` of $\mathcal{M}_k$
satisfies `4 ^ (k - 1) * (P₁.card * P₂.card) ≤ (k !) ^ 2`. -/
theorem card_matching_rect_le_four_pow {k : ℕ} (hk : 1 ≤ k) {P₁ P₂ : Finset (Perm (Fin k))}
    (hR : IsMatchingRect P₁ P₂) :
    4 ^ (k - 1) * (P₁.card * P₂.card) ≤ (k !) ^ 2 := by
  classical
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : P₁.card ≤ 1 := by simpa [Fintype.card_perm] using Finset.card_le_univ P₁
      have h2 : P₂.card ≤ 1 := by simpa [Fintype.card_perm] using Finset.card_le_univ P₂
      have hfact : (0 + 1)! = 1 := rfl
      rw [hfact]
      simp only [Nat.sub_self, pow_zero, one_mul, one_pow]
      nlinarith
    · have hm1 : 1 ≤ m := by omega
      by_cases hP₁e : P₁.Nonempty
      · by_cases hP₂e : P₂.Nonempty
        · let NA : Finset (Fin (m + 1)) := P₁.image fun a => a 0
          let NB : Finset (Fin (m + 1)) := P₂.image fun b => b⁻¹ 0
          have hdisj : _root_.Disjoint NA NB := by
            rw [Finset.disjoint_left]
            intro w hwA hwB
            rw [Finset.mem_image] at hwA hwB
            obtain ⟨a, ha, rfl⟩ := hwA
            obtain ⟨b, hb, hba⟩ := hwB
            have hba0 : (b * a) 0 = 0 := by
              rw [Equiv.Perm.mul_apply, ← hba, perm_apply_inv]
            have hsc := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp (hR a ha b hb)
            obtain ⟨z, hz⟩ := hsc 0 ⟨1, by omega⟩
            have hpow : ∀ n : ℤ, ((b * a) ^ n) 0 = 0 := by
              intro n
              induction n with
              | zero => simp
              | succ n ihn => rw [zpow_add_one, Equiv.Perm.mul_apply, hba0, ihn]
              | pred n ihn =>
                have hinv : (b * a)⁻¹ 0 = 0 := (Equiv.Perm.inv_eq_iff_eq).mpr hba0.symm
                rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ihn]
            rw [hpow z] at hz
            have hv := congrArg Fin.val hz
            simp at hv
          have hsum_le : NA.card + NB.card ≤ m + 1 := by
            rw [← Finset.card_union_of_disjoint hdisj]
            simpa [Fintype.card_fin] using Finset.card_le_univ (NA ∪ NB)
          have h4prod : 4 * (NA.card * NB.card) ≤ (m + 1) ^ 2 := by
            have : (NA.card + NB.card) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hsum_le 2
            nlinarith [sq_nonneg ((NA.card : ℤ) - (NB.card : ℤ))]
          have hNAne : NA.Nonempty := hP₁e.image _
          obtain ⟨w, hwNA, hwmax⟩ :=
            Finset.exists_max_image NA (fun w => (P₁.filter fun a => a 0 = w).card) hNAne
          let P₁w := P₁.filter fun a => a 0 = w
          have hP₁_le : P₁.card ≤ NA.card * P₁w.card := by
            have hsum : P₁.card = ∑ w' ∈ NA, (P₁.filter fun a => a 0 = w').card := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext a
                simp only [Finset.mem_biUnion, Finset.mem_filter, NA, Finset.mem_image]
                exact ⟨fun ha => ⟨a 0, ⟨a, ha, rfl⟩, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
              · intro w₁ _ w₂ _ hne
                change _root_.Disjoint _ _
                rw [Finset.disjoint_left]
                intro a h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hsum]
            calc
              ∑ w' ∈ NA, (P₁.filter fun a => a 0 = w').card
                  ≤ ∑ _w' ∈ NA, P₁w.card := Finset.sum_le_sum fun w' hw' => hwmax w' hw'
              _ = NA.card * P₁w.card := by simp
          let s : Perm (Fin (m + 1)) := Equiv.swap 0 w
          have hss : s * s = 1 := Equiv.swap_mul_self 0 w
          have hQ₁_zero : ∀ a ∈ P₁w, (s * a) 0 = 0 := by
            intro a ha
            rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp ha).2, Equiv.swap_apply_right]
          have hQ₂_ne : ∀ b ∈ P₂, (b * s) 0 ≠ 0 := by
            intro b hb h0
            have hbw : b w = 0 := by simpa [s, Equiv.Perm.mul_apply] using h0
            have hwB : w ∈ NB := Finset.mem_image.mpr ⟨b, hb, by
              rw [← hbw, perm_inv_apply]⟩
            exact Finset.disjoint_left.mp hdisj hwNA hwB
          let A' : Finset (Perm (Fin m)) :=
            P₁w.attach.image fun a => restrictZero (s * a.1) (hQ₁_zero a.1 a.2)
          let B' : Finset (Perm (Fin m)) :=
            P₂.attach.image fun b => contractZero (b.1 * s) (hQ₂_ne b.1 b.2)
          have hA'card : A'.card = P₁w.card := by
            dsimp only [A']
            rw [Finset.card_image_of_injective]
            · exact Finset.card_attach
            · intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
              ext1
              apply mul_left_cancel (a := s)
              apply Equiv.ext
              intro x
              rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
              · rw [hQ₁_zero a₁ ha₁, hQ₁_zero a₂ ha₂]
              · have := congrArg (fun p : Perm (Fin m) => (p i).succ) heq
                rwa [restrictZero_succ_eq, restrictZero_succ_eq] at this
          have hB'card : P₂.card ≤ NB.card * B'.card := by
            have hinj : Function.Injective (fun b : P₂ =>
                (contractZero (b.1 * s) (hQ₂_ne b.1 b.2), b.1⁻¹ 0)) := by
              intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
              have hceq : contractZero (b₁ * s) (hQ₂_ne b₁ hb₁) =
                  contractZero (b₂ * s) (hQ₂_ne b₂ hb₂) := congrArg Prod.fst heq
              have h0eq : b₁⁻¹ 0 = b₂⁻¹ 0 := congrArg Prod.snd heq
              ext1
              apply mul_right_cancel (b := s)
              have hinv0 : (b₁ * s)⁻¹ 0 = (b₂ * s)⁻¹ 0 := by
                simp only [mul_inv_rev, Equiv.Perm.mul_apply, h0eq]
              have h0_eq_b : (b₁ * s) 0 = (b₂ * s) 0 := by
                have hxne : (b₁ * s)⁻¹ 0 ≠ 0 := fun h => hQ₂_ne b₁ hb₁ (by
                  have := congrArg (b₁ * s) h; simpa [perm_apply_inv] using this.symm)
                obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hxne
                have h1 : (b₁ * s) i.succ = 0 := by rw [← hi, perm_apply_inv]
                have h2 : (b₂ * s) i.succ = 0 := by rw [← hi, hinv0, perm_apply_inv]
                have hci := congrArg (fun p : Perm (Fin m) => (p i).succ) hceq
                rw [contractZero_succ_eq, contractZero_succ_eq] at hci
                simpa [h1, h2] using hci
              apply Equiv.ext
              intro x
              rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
              · exact h0_eq_b
              · have hci := congrArg (fun p : Perm (Fin m) => (p i).succ) hceq
                rw [contractZero_succ_eq, contractZero_succ_eq] at hci
                by_cases h1 : (b₁ * s) i.succ = 0
                · have h2 : (b₂ * s) i.succ = 0 := by
                    have : i.succ = (b₁ * s)⁻¹ 0 := by rw [← h1, perm_inv_apply]
                    rw [this, hinv0, perm_apply_inv]
                  rw [h1, h2]
                · have h2 : (b₂ * s) i.succ ≠ 0 := by
                    intro h2
                    have : i.succ = (b₂ * s)⁻¹ 0 := by rw [← h2, perm_inv_apply]
                    rw [this, ← hinv0, perm_apply_inv] at h1
                    exact h1 rfl
                  simp only [h1, h2, ↓reduceIte] at hci
                  exact hci
            have hsub : P₂.attach.image (fun b =>
                (contractZero (b.1 * s) (hQ₂_ne b.1 b.2), b.1⁻¹ 0)) ⊆ B' ×ˢ NB := by
              intro p hp
              rw [Finset.mem_image] at hp
              obtain ⟨⟨b, hb⟩, _, rfl⟩ := hp
              exact Finset.mem_product.mpr
                ⟨Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩,
                 Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
            calc
              P₂.card = P₂.attach.card := Finset.card_attach.symm
              _ = (P₂.attach.image fun b =>
                    (contractZero (b.1 * s) (hQ₂_ne b.1 b.2), b.1⁻¹ 0)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (B' ×ˢ NB).card := Finset.card_le_card hsub
              _ = NB.card * B'.card := by rw [Finset.card_product, mul_comm]
          have hR' : IsMatchingRect A' B' := by
            intro a' ha' b' hb'
            rw [Finset.mem_image] at ha' hb'
            obtain ⟨⟨a, ha⟩, _, rfl⟩ := ha'
            obtain ⟨⟨b, hb⟩, _, rfl⟩ := hb'
            have hab : (b * s) * (s * a) ∈ singleCyclePerms (m + 1) := by
              have : (b * s) * (s * a) = b * a := by
                rw [mul_assoc, ← mul_assoc s s, hss, one_mul]
              rw [this]
              exact hR a (Finset.mem_filter.mp ha).1 b hb
            obtain ⟨_, hmem⟩ := contractZero_mul_restrictZero_mem hm1 (hQ₁_zero a ha) hab
            exact hmem
          have hIH := ih hm1 hR'
          have hpow : 4 ^ (m + 1 - 1) = 4 * 4 ^ (m - 1) := by
            have : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [this, _root_.pow_succ']
          rw [hpow, Nat.factorial_succ, mul_pow]
          have hstep1 : P₁.card * P₂.card ≤ (NA.card * NB.card) * (A'.card * B'.card) := by
            rw [hA'card]
            calc
              P₁.card * P₂.card ≤ (NA.card * P₁w.card) * (NB.card * B'.card) :=
                Nat.mul_le_mul hP₁_le hB'card
              _ = (NA.card * NB.card) * (P₁w.card * B'.card) := by ring
          calc
            4 * 4 ^ (m - 1) * (P₁.card * P₂.card)
                ≤ 4 * 4 ^ (m - 1) * ((NA.card * NB.card) * (A'.card * B'.card)) :=
                  Nat.mul_le_mul_left _ hstep1
            _ = (4 * (NA.card * NB.card)) * (4 ^ (m - 1) * (A'.card * B'.card)) := by ring
            _ ≤ (m + 1) ^ 2 * m ! ^ 2 := Nat.mul_le_mul h4prod hIH
        · rw [Finset.not_nonempty_iff_eq_empty.mp hP₂e]; simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp hP₁e]; simp

/-- Elementary exponential lower bound on $C_k$: $4^{k-1} \le k \cdot C_k$ for all $k \ge 1$. -/
theorem four_pow_le_mul_matchingCoverNumber {k : ℕ} (hk : 1 ≤ k) :
    4 ^ (k - 1) ≤ k * matchingCoverNumberNat k := by
  have h1 := card_ones_le_cover_mul_max_rect hk
    (M := (k !) ^ 2 / 4 ^ (k - 1)) (fun P₁ P₂ hR => by
      have h := card_matching_rect_le_four_pow hk hR
      exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by linarith))
  have hmul : 4 ^ (k - 1) * (k ! * (k - 1)!) ≤
      (k * matchingCoverNumberNat k) * (k ! * (k - 1)!) := by
    have hkfact : k ! = k * (k - 1)! := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    calc
      4 ^ (k - 1) * (k ! * (k - 1)!)
          ≤ 4 ^ (k - 1) * (matchingCoverNumberNat k * ((k !) ^ 2 / 4 ^ (k - 1))) :=
            Nat.mul_le_mul_left _ h1
      _ = matchingCoverNumberNat k * (4 ^ (k - 1) * ((k !) ^ 2 / 4 ^ (k - 1))) := by ring
      _ ≤ matchingCoverNumberNat k * (k !) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = (k * matchingCoverNumberNat k) * (k ! * (k - 1)!) := by
            rw [sq, hkfact]
            ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _))

lemma two_le_matchingCoverNumber {k : ℕ} (hk : 2 ≤ k) : 2 ≤ matchingCoverNumberNat k := by
  have h := four_pow_le_mul_matchingCoverNumber (by omega : 1 ≤ k)
  by_cases hk2 : k = 2
  · subst hk2; omega
  · have h3 : 3 ≤ k := by omega
    -- Show `2 * k ≤ 4 ^ (k - 1)` for `k ≥ 3`
    have hpow : ∀ n, 3 ≤ n → 2 * n ≤ 4 ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 2
        · subst hm; norm_num
        · have ih' := ih (by omega)
          have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [hsub, pow_succ]
          omega
    have := hpow k h3
    nlinarith

lemma two_mul_lt_three_mul_matchingCoverNumber {k : ℕ} (hk : 3 ≤ k) :
    2 * k < 3 * matchingCoverNumberNat k := by
  have h := four_pow_le_mul_matchingCoverNumber (by omega : 1 ≤ k)
  have hpow : ∀ n, 3 ≤ n → 2 * n * n < 3 * 4 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 2
      · subst hm; norm_num
      · have ih' := ih (by omega)
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, pow_succ]
        nlinarith
  have hlt := hpow k hk
  nlinarith

/-! ### Claim 4.3 (`clm:mm_rect_cover_duality`) and Lemma 4.4 (`lem:mm_size_bound`) -/

/-- Claim 4.3 (`clm:mm_rect_cover_duality`, exact finite counting form):
if `P₁ × P₂` is a 1-rectangle in $\mathcal{M}_k$ ($k \ge 1$) and `ℓ : ℕ` satisfies
`(1 - |P₁||P₂| / (k! (k - 1)!))^ℓ * (k! (k - 1)!) < 1`, then `C_k ≤ ℓ`. -/
theorem mm_rect_cover_duality {k ℓ : ℕ} (hk : 1 ≤ k)
    {P₁ P₂ : Finset (Perm (Fin k))} (hR : IsMatchingRect P₁ P₂)
    (hℓ : ((1 : ℝ) - (P₁.card * P₂.card : ℝ) / (k ! * (k - 1)! : ℝ)) ^ ℓ *
        (k ! * (k - 1)! : ℝ) < 1) :
    matchingCoverNumberNat k ≤ ℓ := by
  classical
  let Q : Finset (Perm (Fin k) × Perm (Fin k)) :=
    Finset.univ.filter fun p => p.2 * p.1 ∈ singleCyclePerms k
  have hQcard : Q.card = k ! * (k - 1)! := by
    have hbij : Q.card = ∑ ρ₁ : Perm (Fin k),
        (Finset.univ.filter fun ρ₂ : Perm (Fin k) => ρ₂ * ρ₁ ∈ singleCyclePerms k).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [hp]
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · intro ⟨ρ₁, ρ₂⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(ρ₁, ρ₂), by simp [Q, h], rfl⟩
    rw [hbij]
    have hterm : ∀ ρ₁ : Perm (Fin k),
        (Finset.univ.filter fun ρ₂ : Perm (Fin k) => ρ₂ * ρ₁ ∈ singleCyclePerms k).card =
          (k - 1)! := by
      intro ρ₁
      rw [← card_singleCyclePerms hk]
      refine Finset.card_bij (fun ρ₂ _ => ρ₂ * ρ₁) ?_ ?_ ?_
      · intro ρ₂ h; simpa using h
      · intro a _ b _ h; exact mul_right_cancel h
      · intro σ hσ; exact ⟨σ * ρ₁⁻¹, by simp [hσ], by simp⟩
    simp [hterm, Fintype.card_perm, Fintype.card_fin]
  -- Transformation `μ_{α, β}(ρ₁, ρ₂) = (α * ρ₁ * β, β⁻¹ * ρ₂ * α⁻¹)`
  let μ : Perm (Fin k) × Perm (Fin k) → Perm (Fin k) × Perm (Fin k) → Perm (Fin k) × Perm (Fin k) :=
    fun ab p => (ab.1 * p.1 * ab.2, ab.2⁻¹ * p.2 * ab.1⁻¹)
  have hμ_mem : ∀ ab p, p ∈ Q → μ ab p ∈ Q := by
    intro ⟨α, β⟩ ⟨ρ₁, ρ₂⟩ hp
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, μ] at hp ⊢
    have heq : β⁻¹ * ρ₂ * α⁻¹ * (α * ρ₁ * β) = β⁻¹ * (ρ₂ * ρ₁) * β := by group
    rw [heq]
    exact conj_mem_singleCyclePerms hp
  -- For any fixed `q = (σ₁, σ₂) ∈ Q`, count pairs `(α, β)` with `q ∈ μ (α, β) '' (P₁ ×ˢ P₂)`!
  have hhit_card : ∀ q ∈ Q,
      (Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
        ∃ p ∈ P₁ ×ˢ P₂, μ ab p = q).card = k * (P₁.card * P₂.card) := by
    intro ⟨σ₁, σ₂⟩ hq
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    -- Disjoint union over `p = (ρ₁, ρ₂) ∈ P₁ ×ˢ P₂`!
    have hdisj : Set.PairwiseDisjoint ((P₁ ×ˢ P₂ : Finset _) : Set _)
        (fun p => Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
          μ ab p = (σ₁, σ₂)) := by
      intro p₁ _ p₂ _ hne
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have heq := h1.trans h2.symm
      apply hne
      rcases p₁ with ⟨r₁, r₂⟩; rcases p₂ with ⟨s₁, s₂⟩; rcases ab with ⟨α, β⟩
      simp only [μ, Prod.mk.injEq] at heq
      have h1' : r₁ = s₁ := mul_left_cancel (a := α) (mul_right_cancel (b := β) heq.1)
      have h2' : r₂ = s₂ := mul_left_cancel (a := β⁻¹) (mul_right_cancel (b := α⁻¹) heq.2)
      exact Prod.ext h1' h2'
    have hunion : (Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
        ∃ p ∈ P₁ ×ˢ P₂, μ ab p = (σ₁, σ₂)) =
        (P₁ ×ˢ P₂).biUnion fun p =>
          Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) => μ ab p = (σ₁, σ₂) := by
      ext ab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [hunion, Finset.card_biUnion hdisj]
    have hsingle : ∀ p ∈ P₁ ×ˢ P₂,
        (Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
          μ ab p = (σ₁, σ₂)).card = k := by
      intro ⟨ρ₁, ρ₂⟩ hp
      have hρ := hR ρ₁ (Finset.mem_product.mp hp).1 ρ₂ (Finset.mem_product.mp hp).2
      -- Biject `(α, β)` with `μ (α, β) (ρ₁, ρ₂) = (σ₁, σ₂)` to `β` conjugating `ρ₂ * ρ₁`.
      have hbij_β : (Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
          μ ab (ρ₁, ρ₂) = (σ₁, σ₂)).card =
          (Finset.univ.filter fun β : Perm (Fin k) => β⁻¹ * (ρ₂ * ρ₁) * β = σ₂ * σ₁).card := by
        refine Finset.card_bij (fun ab _ => ab.2) ?_ ?_ ?_
        · intro ⟨α, β⟩ hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ, Prod.mk.injEq] at hab ⊢
          calc
            β⁻¹ * (ρ₂ * ρ₁) * β = (β⁻¹ * ρ₂ * α⁻¹) * (α * ρ₁ * β) := by group
            _ = σ₂ * σ₁ := by rw [hab.1, hab.2]
        · intro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 hβ
          dsimp only at hβ; subst hβ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ, Prod.mk.injEq] at h1 h2
          have hα : α₁ = α₂ := mul_right_cancel (b := ρ₁ * β₁) (by
            simpa [mul_assoc] using h1.1.trans h2.1.symm)
          exact Prod.ext hα rfl
        · intro β hβ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
          refine ⟨(σ₂⁻¹ * β⁻¹ * ρ₂, β), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ, Prod.mk.injEq]
          constructor
          · calc
              σ₂⁻¹ * β⁻¹ * ρ₂ * ρ₁ * β = σ₂⁻¹ * (β⁻¹ * (ρ₂ * ρ₁) * β) := by group
              _ = σ₂⁻¹ * (σ₂ * σ₁) := by rw [hβ]
              _ = σ₁ := by group
          · group
      rw [hbij_β]
      have hcls : σ₂ * σ₁ ∈ cycleClass (ρ₂ * ρ₁) := by
        rw [mem_cycleClass, Nat.Partition.ext_iff, mem_singleCyclePerms.mp hq,
          mem_singleCyclePerms.mp hρ]
      have hcc_eq : cycleClass (ρ₂ * ρ₁) = singleCyclePerms k := by
        ext τ
        rw [mem_cycleClass, Nat.Partition.ext_iff, mem_singleCyclePerms, mem_singleCyclePerms.mp hρ]
      rw [card_conj_fiber hcls, hcc_eq, card_singleCyclePerms hk]
      have hkfact : k ! = k * (k - 1)! := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      rw [hkfact, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_comm]
  -- Count bad tuples `f : Fin ℓ → Perm (Fin k) × Perm (Fin k)` that miss some `q ∈ Q`!
  let Ω := Fin ℓ → Perm (Fin k) × Perm (Fin k)
  let miss (q : Perm (Fin k) × Perm (Fin k)) : Finset Ω :=
    Finset.univ.filter fun f : Ω => ∀ i : Fin ℓ, ¬ ∃ p ∈ P₁ ×ˢ P₂, μ (f i) p = q
  have hmiss_card : ∀ q ∈ Q, (miss q).card = ((k ! * k !) - k * (P₁.card * P₂.card)) ^ ℓ := by
    intro q hq
    let good1 : Finset (Perm (Fin k) × Perm (Fin k)) :=
      Finset.univ.filter fun ab => ¬ ∃ p ∈ P₁ ×ˢ P₂, μ ab p = q
    have hgood1 : good1.card = (k ! * k !) - k * (P₁.card * P₂.card) := by
      have htot : (Finset.univ : Finset (Perm (Fin k) × Perm (Fin k))).card = k ! * k ! := by
        simp [Fintype.card_perm, Fintype.card_fin]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Perm (Fin k) × Perm (Fin k))))
        (p := fun ab => ∃ p ∈ P₁ ×ˢ P₂, μ ab p = q)
      rw [hhit_card q hq, htot] at hpart
      change k * (P₁.card * P₂.card) + good1.card = k ! * k ! at hpart
      omega
    have hmiss_eq : miss q = Fintype.piFinset fun _ : Fin ℓ => good1 := by
      ext f
      rw [Fintype.mem_piFinset]
      simp [miss, good1]
    rw [hmiss_eq, Fintype.card_piFinset_const, hgood1]
  have hcard_Ω : (Finset.univ : Finset Ω).card = (k ! * k !) ^ ℓ := by
    simp [Ω, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hsub_le : k * (P₁.card * P₂.card) ≤ k ! * k ! := by
    have hsc_ne : (singleCyclePerms k).Nonempty :=
      (singleCyclePerms k).nonempty_iff_ne_empty.mpr (by
        intro he; have := card_singleCyclePerms hk; rw [he] at this
        exact (Nat.factorial_pos _).ne' this.symm)
    let q₀ : Perm (Fin k) × Perm (Fin k) := (1, hsc_ne.choose)
    have hq₀ : q₀ ∈ Q := by
      simp only [Q, q₀, Finset.mem_filter, Finset.mem_univ, true_and, mul_one]
      exact hsc_ne.choose_spec
    have h1 := hhit_card q₀ hq₀
    have h2 : (Finset.univ.filter fun ab : Perm (Fin k) × Perm (Fin k) =>
        ∃ p ∈ P₁ ×ˢ P₂, μ ab p = q₀).card ≤
        (Finset.univ : Finset (Perm (Fin k) × Perm (Fin k))).card :=
      Finset.card_le_univ _
    rw [h1] at h2
    simpa [Fintype.card_perm, Fintype.card_fin] using h2
  have hbad_lt : (Q.biUnion miss).card < (Finset.univ : Finset Ω).card := by
    have hle1 : (Q.biUnion miss).card ≤ ∑ q ∈ Q, (miss q).card := Finset.card_biUnion_le
    rw [Finset.sum_congr rfl hmiss_card, Finset.sum_const, smul_eq_mul, hQcard] at hle1
    rw [hcard_Ω]
    -- Cast to `ℝ` and use `hℓ`!
    have hltR : ((k ! * (k - 1)! * ((k ! * k !) - k * (P₁.card * P₂.card)) ^ ℓ : ℕ) : ℝ) <
        (((k ! * k !) ^ ℓ : ℕ) : ℝ) := by
      have hkfact : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) := by
        have : k ! = k * (k - 1)! := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        exact_mod_cast this
      have hpos_kk : (0 : ℝ) < (k ! * k ! : ℝ) := by positivity
      have hpos_pow : (0 : ℝ) < ((k ! * k ! : ℝ) ^ ℓ) := pow_pos hpos_kk ℓ
      have hfrac : (((k ! * k !) - k * (P₁.card * P₂.card) : ℕ) : ℝ) / (k ! * k ! : ℝ) =
          1 - (P₁.card * P₂.card : ℝ) / (k ! * (k - 1)! : ℝ) := by
        rw [Nat.cast_sub hsub_le]
        push_cast
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkf0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hkm0 : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [sub_div, div_self (by positivity)]
        congr 1
        rw [hkfact]
        field_simp
      have hmul_lt := mul_lt_mul_of_pos_right hℓ hpos_pow
      rw [one_mul] at hmul_lt
      calc
        ((k ! * (k - 1)! * ((k ! * k !) - k * (P₁.card * P₂.card)) ^ ℓ : ℕ) : ℝ)
            = (k ! * (k - 1)! : ℝ) *
                ((((k ! * k !) - k * (P₁.card * P₂.card) : ℕ) : ℝ) ^ ℓ) := by
              push_cast; ring
        _ = (k ! * (k - 1)! : ℝ) *
              (((((k ! * k !) - k * (P₁.card * P₂.card) : ℕ) : ℝ) / (k ! * k ! : ℝ)) ^ ℓ *
                ((k ! * k ! : ℝ) ^ ℓ)) := by
              rw [div_pow, div_mul_cancel₀ _ hpos_pow.ne']
        _ = ((1 - (P₁.card * P₂.card : ℝ) / (k ! * (k - 1)! : ℝ)) ^ ℓ *
              (k ! * (k - 1)! : ℝ)) * ((k ! * k ! : ℝ) ^ ℓ) := by rw [hfrac]; ring
        _ < ((k ! * k ! : ℝ) ^ ℓ) := hmul_lt
        _ = (((k ! * k !) ^ ℓ : ℕ) : ℝ) := by push_cast; ring
    exact lt_of_le_of_lt hle1 (Nat.cast_lt.mp hltR)
  -- Pick `f : Ω` outside `Q.biUnion miss`, yielding a cover of size `ℓ`!
  have hex : ∃ f : Ω, f ∉ Q.biUnion miss := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset Ω) ⊆ Q.biUnion miss := fun f _ => hall f
    exact not_le_of_gt hbad_lt (Finset.card_le_card hsub)
  obtain ⟨f, hf⟩ := hex
  rw [matchingCoverNumberNat_le_iff]
  let C : Fin ℓ → Set (Perm (Fin k)) × Set (Perm (Fin k)) := fun i =>
    ({x | ∃ ρ₁ ∈ P₁, (f i).1 * ρ₁ * (f i).2 = x},
     {y | ∃ ρ₂ ∈ P₂, (f i).2⁻¹ * ρ₂ * (f i).1⁻¹ = y})
  refine ⟨C, fun i x _ hx y _ hy => ?_, fun x _ y _ hxy => ?_⟩
  · obtain ⟨ρ₁, hρ₁, rfl⟩ := hx
    obtain ⟨ρ₂, hρ₂, rfl⟩ := hy
    have h1 := hR ρ₁ hρ₁ ρ₂ hρ₂
    have h2 : (f i).2⁻¹ * ρ₂ * (f i).1⁻¹ * ((f i).1 * ρ₁ * (f i).2) =
        (f i).2⁻¹ * (ρ₂ * ρ₁) * (f i).2 := by group
    simp only [matchingCompatMatrix, h2, decide_eq_true_eq]
    exact conj_mem_singleCyclePerms h1
  · have hq : (x, y) ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [matchingCompatMatrix] using hxy
    have hnot : f ∉ miss (x, y) := fun h => hf (Finset.mem_biUnion.mpr ⟨(x, y), hq, h⟩)
    simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    obtain ⟨i, ⟨ρ₁, ρ₂⟩, hp, hμ⟩ := hnot
    simp only [Finset.mem_product] at hp
    simp only [μ, Prod.mk.injEq] at hμ
    exact ⟨i, ⟨ρ₁, hp.1, hμ.1⟩, ⟨ρ₂, hp.2, hμ.2⟩⟩

/-- Helper factorial bound: for all `k ≥ 3`, `k! * (k - 1)! ≤ k ^ (2 * k - 3)`. -/
private lemma factorial_mul_pred_le_pow {k : ℕ} (hk : 3 ≤ k) :
    k ! * (k - 1)! ≤ k ^ (2 * k - 3) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; norm_num
    · have ih' := ih (by omega)
      have hsub : 2 * (m + 1) - 3 = (2 * m - 3) + 2 := by omega
      rw [hsub, pow_add, sq]
      have hfact : (m + 1)! * m ! = (m + 1) * m * (m ! * (m - 1)!) := by
        have hm1 : m ! = m * (m - 1)! := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        rw [Nat.factorial_succ, hm1]
        ring
      rw [Nat.add_sub_cancel, hfact]
      have h1 : m ^ (2 * m - 3) ≤ (m + 1) ^ (2 * m - 3) :=
        Nat.pow_le_pow_left (Nat.le_succ m) _
      have h2 : (m + 1) * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
      calc
        (m + 1) * m * (m ! * (m - 1)!)
            ≤ ((m + 1) * (m + 1)) * (m + 1) ^ (2 * m - 3) :=
              Nat.mul_le_mul h2 (ih'.trans h1)
        _ = (m + 1) ^ (2 * m - 3) * ((m + 1) * (m + 1)) := by ring

/-- Lemma 4.4 (`lem:mm_size_bound`): for every $k \ge 2$, every 1-rectangle `P₁ × P₂` in
$\mathcal{M}_k$ has size at most $k! (k - 1)! \cdot C_k^{-1} \cdot 2 k \ln k$. -/
theorem mm_size_bound {k : ℕ} (hk : 2 ≤ k) {P₁ P₂ : Finset (Perm (Fin k))}
    (hR : IsMatchingRect P₁ P₂) :
    (P₁.card * P₂.card : ℝ) ≤
      (k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
  by_cases hk2 : k = 2
  · subst hk2
    have h4 := card_matching_rect_le_four_pow (by omega) hR
    have hR1 : P₁.card * P₂.card ≤ 1 := by norm_num at h4; omega
    have hC2 : matchingCoverNumberNat 2 ≤ 2 := by
      simpa using matchingCoverNumberNat_le_factorial 2
    have hC2pos : (0 : ℝ) < matchingCoverNumberNat 2 :=
      Nat.cast_pos.mpr (matchingCoverNumberNat_pos (by omega))
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hC2le : (matchingCoverNumberNat 2 : ℝ) ≤ 2 := by exact_mod_cast hC2
    have hinv : (1 : ℝ) / 2 ≤ (matchingCoverNumberNat 2 : ℝ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hC2pos hC2le
    have hR1R : (P₁.card * P₂.card : ℝ) ≤ 1 := by exact_mod_cast hR1
    have hnum : (2 ! * (2 - 1)! : ℝ) = 2 := by norm_num
    rw [hnum]
    nlinarith
  · have hk3 : 3 ≤ k := by omega
    by_contra hgt
    push Not at hgt
    -- Set `ℓ := C_k - 1 ≥ 1`; derive `C_k ≤ ℓ` via `mm_rect_cover_duality`, contradiction!
    set C := matchingCoverNumberNat k
    have hC2 : 2 ≤ C := two_le_matchingCoverNumber hk
    have h3C : 2 * k < 3 * C := two_mul_lt_three_mul_matchingCoverNumber hk3
    set ℓ : ℕ := C - 1
    have hCpos : (0 : ℝ) < C := by positivity
    have hQpos : (0 : ℝ) < (k ! * (k - 1)! : ℝ) := by positivity
    set p : ℝ := (P₁.card * P₂.card : ℝ) / (k ! * (k - 1)! : ℝ)
    have hp_gt : (C : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) < p := by
      rw [lt_div_iff₀ hQpos]
      linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have h1mp_nn : 0 ≤ 1 - p := by
      rw [sub_nonneg]
      have hle : P₁.card * P₂.card ≤ k ! * (k - 1)! := by
        have h4 := card_matching_rect_le_four_pow (by omega) hR
        have hkfact : k ! = k * (k - 1)! := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        have hk4 : k ≤ 4 ^ (k - 1) := by
          have := two_mul_lt_three_mul_matchingCoverNumber hk3
          have hpow : ∀ n, 1 ≤ n → n ≤ 4 ^ (n - 1) := by
            intro n hn
            induction n with
            | zero => omega
            | succ m ihm =>
              by_cases hm : m = 0
              · subst hm; norm_num
              · have := ihm (by omega)
                have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
                rw [hsub, pow_succ]
                omega
          exact hpow k (by omega)
        have hmul : k * (P₁.card * P₂.card) ≤ k * (k ! * (k - 1)!) := by
          calc
            k * (P₁.card * P₂.card) ≤ 4 ^ (k - 1) * (P₁.card * P₂.card) :=
              Nat.mul_le_mul_right _ hk4
            _ ≤ (k !) ^ 2 := h4
            _ = k * (k ! * (k - 1)!) := by rw [sq, hkfact]; ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      rw [div_le_one hQpos]
      exact_mod_cast hle
    -- `1 - p ≤ exp (-p)`, so `(1 - p)^ℓ ≤ exp (-ℓ * p)`!
    have h1mp_exp : (1 - p) ^ ℓ ≤ Real.exp (-(ℓ : ℝ) * p) := by
      have h1 : 1 - p ≤ Real.exp (-p) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
      calc
        (1 - p) ^ ℓ ≤ (Real.exp (-p)) ^ ℓ := pow_le_pow_left₀ h1mp_nn h1 ℓ
        _ = Real.exp ((ℓ : ℝ) * (-p)) := (Real.exp_nat_mul (-p) ℓ).symm
        _ = Real.exp (-(ℓ : ℝ) * p) := by ring_nf
    -- Show `Real.log (k! * (k - 1)!) < (ℓ : ℝ) * p`!
    have hlog_lt : Real.log (k ! * (k - 1)! : ℝ) < (ℓ : ℝ) * p := by
      have hfac := factorial_mul_pred_le_pow hk3
      have hlog_le : Real.log (k ! * (k - 1)! : ℝ) ≤ (2 * (k : ℝ) - 3) * Real.log (k : ℝ) := by
        have hcast : (k ! * (k - 1)! : ℝ) ≤ (k : ℝ) ^ (2 * k - 3) := by exact_mod_cast hfac
        have h1 := Real.log_le_log hQpos hcast
        rw [Real.log_pow] at h1
        have hsub : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rwa [hsub] at h1
      have hℓ_eq : (ℓ : ℝ) = (C : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (2 * (k : ℝ) - 3) * Real.log (k : ℝ) <
          (ℓ : ℝ) * ((C : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log (k : ℝ))) := by
        have hcoeff : 2 * (k : ℝ) - 3 < ((C : ℝ) - 1) * (C : ℝ)⁻¹ * (2 * (k : ℝ)) := by
          have h3CR : 2 * (k : ℝ) < 3 * (C : ℝ) := by exact_mod_cast h3C
          have hCne : (C : ℝ) ≠ 0 := hCpos.ne'
          rw [sub_mul, one_mul, mul_inv_cancel₀ hCne, sub_mul, one_mul]
          have hlt : (C : ℝ)⁻¹ * (2 * (k : ℝ)) < 3 := by
            rw [inv_mul_lt_iff₀ hCpos]; linarith
          linarith
        rw [hℓ_eq]
        have := mul_lt_mul_of_pos_right hcoeff hlogk_pos
        linarith
      exact lt_of_le_of_lt hlog_le (lt_trans hstep (mul_lt_mul_of_pos_left hp_gt hℓ_pos))
    have hduality_hyp : (1 - p) ^ ℓ * (k ! * (k - 1)! : ℝ) < 1 := by
      calc
        (1 - p) ^ ℓ * (k ! * (k - 1)! : ℝ)
            ≤ Real.exp (-(ℓ : ℝ) * p) * (k ! * (k - 1)! : ℝ) :=
              mul_le_mul_of_nonneg_right h1mp_exp hQpos.le
        _ = Real.exp (-(ℓ : ℝ) * p) * Real.exp (Real.log (k ! * (k - 1)! : ℝ)) := by
              rw [Real.exp_log hQpos]
        _ = Real.exp (Real.log (k ! * (k - 1)! : ℝ) - (ℓ : ℝ) * p) := by
              rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hCle := mm_rect_cover_duality (by omega) hR hduality_hyp
    omega

/-- Counterexample showing that the literal statement of Lemma 4.4 (`lem:mm_size_bound`) in
`comcom.tex:71–74` fails at `k = 1`, where `P₁ = P₂ = {1}` is a 1-rectangle of size `1` while
`1! * 0! * C_1⁻¹ * (2 * 1 * ln 1) = 0`. -/
theorem literal_mm_size_bound_false_at_one :
    let P₁ : Finset (Perm (Fin 1)) := {1}
    let P₂ : Finset (Perm (Fin 1)) := {1}
    IsMatchingRect P₁ P₂ ∧
    ¬ ((P₁.card * P₂.card : ℝ) ≤
        ((1 : ℕ)! * (1 - 1)! : ℝ) * (matchingCoverNumberNat 1 : ℝ)⁻¹ *
          (2 * (1 : ℝ) * Real.log (1 : ℕ))) := by
  refine ⟨?_, ?_⟩
  · intro ρ₁ h1 ρ₂ h2
    simp only [Finset.mem_singleton] at h1 h2
    subst h1; subst h2
    simp [singleCyclePerms_one]
  · simp [Real.log_one]

/-! ### Clique Matching Compatibility Matrix $\mathcal{M}^*_k$ and Lemma 4.5 (`lem:mm*_size_bound`)
-/

/-- The clique matching compatibility matrix $\mathcal{M}^*_k$ on $\mathcal{S}_{2k}^2$:
entry `(ρ₁, ρ₂)` is `true` iff `ρ₂ * ρ₁ ∈ twoCyclePerms k`. -/
def cliqueCompatMatrix (k : ℕ)
    (ρ₁ ρ₂ : {ρ : Perm (Fin (2 * k)) // ρ ∈ matchingPerms k}) : Bool :=
  decide (ρ₂.1 * ρ₁.1 ∈ twoCyclePerms k)

/-- A pair `(P₁, P₂)` of subsets of $\mathcal{S}_{2k}^2$ forms a 1-rectangle in $\mathcal{M}^*_k$
iff `ρ₂ * ρ₁ ∈ twoCyclePerms k` for all `ρ₁ ∈ P₁, ρ₂ ∈ P₂`. -/
@[expose] def IsCliqueMatchingRect {k : ℕ} (P₁ P₂ : Finset (Perm (Fin (2 * k)))) : Prop :=
  (∀ ρ₁ ∈ P₁, ρ₁ ∈ matchingPerms k) ∧
  (∀ ρ₂ ∈ P₂, ρ₂ ∈ matchingPerms k) ∧
  (∀ ρ₁ ∈ P₁, ∀ ρ₂ ∈ P₂, ρ₂ * ρ₁ ∈ twoCyclePerms k)

/-- Permutations in $\mathcal{S}_{2k}^2$ that map every element of `C` outside `C` (equivalently,
every edge of the matching has one endpoint in `C` and one in `Cᶜ`). -/
private def bipartiteMatchingPerms {k : ℕ} (C : Finset (Fin (2 * k))) :
    Finset (Perm (Fin (2 * k))) :=
  (matchingPerms k).filter fun ρ => ∀ x ∈ C, ρ x ∉ C

/-- Every pair `(ρ₁, ρ₂) ∈ P₁ × P₂` of a 1-rectangle in $\mathcal{M}^*_k$ lies in
`bipartiteMatchingPerms C` for a `k`-subset `C` containing `0`. -/
private lemma exists_bipartite_cut_containing_zero {k : ℕ} (hk : 1 ≤ k)
    {ρ₁ ρ₂ : Perm (Fin (2 * k))}
    (h1 : ρ₁ ∈ matchingPerms k) (h2 : ρ₂ ∈ matchingPerms k)
    (h12 : ρ₂ * ρ₁ ∈ twoCyclePerms k) :
    ∃ C : Finset (Fin (2 * k)),
      C.card = k ∧ (⟨0, by omega⟩ : Fin (2 * k)) ∈ C ∧
      ρ₁ ∈ bipartiteMatchingPerms C ∧ ρ₂ ∈ bipartiteMatchingPerms C := by
  classical
  set g : Perm (Fin (2 * k)) := ρ₂ * ρ₁
  set x₀ : Fin (2 * k) := ⟨0, by omega⟩
  let C : Finset (Fin (2 * k)) := Finset.univ.filter fun y => g.SameCycle x₀ y
  have hsq1 : ρ₁ * ρ₁ = 1 := (mem_matchingPerms_iff_sq_and_no_fixed.mp h1).1
  have hsq2 : ρ₂ * ρ₂ = 1 := (mem_matchingPerms_iff_sq_and_no_fixed.mp h2).1
  have hinv1 : ρ₁⁻¹ = ρ₁ := inv_eq_of_mul_eq_one_right hsq1
  have hinv2 : ρ₂⁻¹ = ρ₂ := inv_eq_of_mul_eq_one_right hsq2
  have hconj1 : ρ₁ * g * ρ₁ = g⁻¹ := by
    calc
      ρ₁ * (ρ₂ * ρ₁) * ρ₁ = ρ₁ * ρ₂ * (ρ₁ * ρ₁) := by group
      _ = ρ₁ * ρ₂ := by rw [hsq1, mul_one]
      _ = ρ₁⁻¹ * ρ₂⁻¹ := by rw [hinv1, hinv2]
      _ = (ρ₂ * ρ₁)⁻¹ := by group
  have hdiff1 : ∀ x : Fin (2 * k), ¬ g.SameCycle x (ρ₁ x) := by
    intro x ⟨m, hm⟩
    have hconj_zpow : ∀ z : ℤ, ρ₁ * g ^ z * ρ₁ = g ^ (-z) := by
      intro z
      have := (conj_zpow (i := z) (a := ρ₁) (b := g)).symm
      rw [hinv1, hconj1, inv_zpow, ← zpow_neg] at this
      exact this
    have hstep : ∀ z : ℤ, ρ₁ ((g ^ z) x) = (g ^ (m - z)) x := by
      intro z
      have hz := congrArg (fun p : Perm (Fin (2 * k)) => p (ρ₁ x)) (hconj_zpow z)
      simp only [Equiv.Perm.mul_apply] at hz
      have hrr : ρ₁ (ρ₁ x) = x := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Perm (Fin (2 * k)) => p x) hsq1
      rw [hrr] at hz
      rw [hz, ← hm, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]
    rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hfix := hstep q
      rw [show m - q = q by omega] at hfix
      exact (mem_matchingPerms_iff_sq_and_no_fixed.mp h1).2 _ hfix
    · have hfix := hstep q
      rw [show m - q = 1 + q by omega, zpow_one_add, Equiv.Perm.mul_apply] at hfix
      exact (mem_matchingPerms_iff_sq_and_no_fixed.mp h2).2 _ hfix.symm
  have hdiff2 : ∀ x : Fin (2 * k), ¬ g.SameCycle x (ρ₂ x) := by
    intro x hsc
    have : ρ₂ x = g (ρ₁ x) := by
      change ρ₂ x = (ρ₂ * ρ₁) (ρ₁ x)
      rw [Equiv.Perm.mul_apply]
      have hrr : ρ₁ (ρ₁ x) = x := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Perm (Fin (2 * k)) => p x) hsq1
      rw [hrr]
    exact hdiff1 x (hsc.trans (by rw [this]; exact ⟨-1, by simp⟩))
  have hCcard : C.card = k := by
    by_cases hk2 : 2 ≤ k
    · have hct : g.cycleType = {k, k} := (mem_twoCyclePerms_iff_cycleType hk2).mp h12
      have hsupp : g.support = Finset.univ := by
        apply Finset.eq_univ_of_card
        have := Equiv.Perm.sum_cycleType g
        rw [hct] at this
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
        simpa [Fintype.card_fin] using (show #g.support = 2 * k by omega)
      have hne : g x₀ ≠ x₀ := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ x₀)
      have hcf : g.cycleOf x₀ ∈ g.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (by rw [hsupp]; exact Finset.mem_univ x₀)
      have hmem : #(g.cycleOf x₀).support ∈ g.cycleType := by
        rw [Equiv.Perm.cycleType_def]
        exact Multiset.mem_map.mpr ⟨g.cycleOf x₀, Finset.mem_val.mpr hcf, rfl⟩
      rw [hct] at hmem
      have hlen : #(g.cycleOf x₀).support = k := by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact h
      have hfilt_eq : C = (g.cycleOf x₀).support := by
        ext y
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.Perm.mem_support_cycleOf_iff' hne]
      rw [hfilt_eq, hlen]
    · have hk1 : k = 1 := by omega
      subst hk1
      have hg1 : g = 1 := Finset.mem_singleton.mp (twoCyclePerms_one ▸ h12)
      have hfilt : C = {x₀} := by
        ext y; simp [C, hg1, Equiv.Perm.SameCycle, eq_comm]
      rw [hfilt, Finset.card_singleton]
  refine ⟨C, hCcard, by simp [C, Equiv.Perm.SameCycle.refl], ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨h1, fun x hx hrx => ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx hrx
    exact hdiff1 x (hx.symm.trans hrx)
  · refine Finset.mem_filter.mpr ⟨h2, fun x hx hrx => ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx hrx
    exact hdiff2 x (hx.symm.trans hrx)

/-- Lemma 4.5 (`lem:mm*_size_bound`): for every $k \ge 2$, every 1-rectangle `(P₁, P₂)` in
$\mathcal{M}^*_k$ has size at most $(2k - 1)! \cdot C_k^{-1} \cdot 2k \ln k$. -/
theorem mm_star_size_bound {k : ℕ} (hk : 2 ≤ k) {P₁ P₂ : Finset (Perm (Fin (2 * k)))}
    (hR : IsCliqueMatchingRect P₁ P₂) :
    (P₁.card * P₂.card : ℝ) ≤
      ((2 * k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
  classical
  -- Family of `k`-subsets of `Fin (2 * k)` containing `0`: cardinality `choose (2k - 1) (k - 1)`!
  let Cuts : Finset (Finset (Fin (2 * k))) :=
    (Finset.univ.powersetCard k).filter fun C => (⟨0, by omega⟩ : Fin (2 * k)) ∈ C
  have hCuts_card : Cuts.card = Nat.choose (2 * k - 1) (k - 1) := by
    let x₀ : Fin (2 * k) := ⟨0, by omega⟩
    let rest : Finset (Fin (2 * k)) := Finset.univ.erase x₀
    have hrest_card : rest.card = 2 * k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hrest_card, ← Finset.card_powersetCard (k - 1) rest]
    refine Finset.card_bij (fun C _ => C.erase x₀) ?_ ?_ ?_
    · intro C hC
      simp only [Cuts, Finset.mem_filter, Finset.mem_powersetCard] at hC
      rw [Finset.mem_powersetCard]
      refine ⟨fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
      rw [Finset.card_erase_of_mem hC.2, hC.1.2]
    · intro C₁ h₁ C₂ h₂ heq
      simp only [Cuts, Finset.mem_filter] at h₁ h₂
      rw [← Finset.insert_erase h₁.2, ← Finset.insert_erase h₂.2, heq]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hxS : x₀ ∉ S := fun hx => (Finset.mem_erase.mp (hS.1 hx)).1 rfl
      refine ⟨insert x₀ S, ?_, Finset.erase_insert hxS⟩
      simp only [Cuts, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hxS, hS.2]
      omega
  -- Cover `P₁ ×ˢ P₂` by `⋃_{C ∈ Cuts} (P₁ ∩ S_C) ×ˢ (P₂ ∩ S_C)`!
  have hcov : P₁ ×ˢ P₂ ⊆ Cuts.biUnion fun C =>
      (P₁ ∩ bipartiteMatchingPerms C) ×ˢ (P₂ ∩ bipartiteMatchingPerms C) := by
    intro ⟨ρ₁, ρ₂⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨C, hCk, hC0, h1C, h2C⟩ :=
      exists_bipartite_cut_containing_zero (by omega) (hR.1 ρ₁ hp.1) (hR.2.1 ρ₂ hp.2)
        (hR.2.2 ρ₁ hp.1 ρ₂ hp.2)
    refine Finset.mem_biUnion.mpr ⟨C, ?_, Finset.mem_product.mpr
      ⟨Finset.mem_inter.mpr ⟨hp.1, h1C⟩, Finset.mem_inter.mpr ⟨hp.2, h2C⟩⟩⟩
    simp only [Cuts, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hCk⟩, hC0⟩
  -- For each `C ∈ Cuts`, bound `(P₁ ∩ S_C).card * (P₂ ∩ S_C).card` by `mm_size_bound`!
  have hslice : ∀ C ∈ Cuts,
      ((P₁ ∩ bipartiteMatchingPerms C).card * (P₂ ∩ bipartiteMatchingPerms C).card : ℝ) ≤
        (k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k) := by
    intro C hC
    simp only [Cuts, Finset.mem_filter, Finset.mem_powersetCard] at hC
    have hCk : C.card = k := hC.1.2
    let D : Finset (Fin (2 * k)) := Cᶜ
    have hDk : D.card = k := by
      dsimp only [D]; rw [Finset.card_compl, Fintype.card_fin, hCk]; omega
    let eC : Fin k ≃ C := (Fintype.equivFinOfCardEq (by simpa using hCk)).symm
    let eD : Fin k ≃ D := (Fintype.equivFinOfCardEq (by simpa using hDk)).symm
    have hmapD : ∀ {ρ : Perm (Fin (2 * k))}, ρ ∈ bipartiteMatchingPerms C →
        ∀ x : C, ρ x.1 ∈ D := fun hρ x =>
      Finset.mem_compl.mpr ((Finset.mem_filter.mp hρ).2 x.1 x.2)
    have hmapC : ∀ {ρ : Perm (Fin (2 * k))}, ρ ∈ bipartiteMatchingPerms C →
        ∀ y : D, ρ y.1 ∈ C := by
      intro ρ hρ y
      by_contra hnot
      have hsq : ρ * ρ = 1 :=
        (mem_matchingPerms_iff_sq_and_no_fixed.mp (Finset.mem_filter.mp hρ).1).1
      have himg : C.image ρ = D := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rw [Finset.mem_image] at hz
          obtain ⟨x, hx, rfl⟩ := hz
          exact Finset.mem_compl.mpr ((Finset.mem_filter.mp hρ).2 x hx)
        · rw [Finset.card_image_of_injective _ ρ.injective, hCk, hDk]
      have hyimg : y.1 ∈ C.image ρ := himg.symm ▸ y.2
      rw [Finset.mem_image] at hyimg
      obtain ⟨x, hx, hxy⟩ := hyimg
      have hρy : ρ y.1 = x := by
        rw [← hxy]
        simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Perm (Fin (2 * k)) => p x) hsq
      exact hnot (hρy ▸ hx)
    let toP1 (ρ : {p : Perm (Fin (2 * k)) // p ∈ bipartiteMatchingPerms C}) : Perm (Fin k) :=
      { toFun := fun i => eD.symm ⟨ρ.1 (eC i).1, hmapD ρ.2 (eC i)⟩
        invFun := fun j => eC.symm ⟨ρ.1 (eD j).1, hmapC ρ.2 (eD j)⟩
        left_inv := fun i => by
          have hsq : ρ.1 * ρ.1 = 1 :=
            (mem_matchingPerms_iff_sq_and_no_fixed.mp (Finset.mem_filter.mp ρ.2).1).1
          dsimp only
          rw [Equiv.apply_symm_apply]
          have hrr : ρ.1 (ρ.1 (eC i).1) = (eC i).1 := by
            simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Perm (Fin (2 * k)) => p _) hsq
          have : (⟨ρ.1 (ρ.1 (eC i).1), hmapC ρ.2 ⟨ρ.1 (eC i).1, hmapD ρ.2 (eC i)⟩⟩ : C) = eC i :=
            Subtype.ext hrr
          rw [this, Equiv.symm_apply_apply]
        right_inv := fun j => by
          have hsq : ρ.1 * ρ.1 = 1 :=
            (mem_matchingPerms_iff_sq_and_no_fixed.mp (Finset.mem_filter.mp ρ.2).1).1
          dsimp only
          rw [Equiv.apply_symm_apply]
          have hrr : ρ.1 (ρ.1 (eD j).1) = (eD j).1 := by
            simpa [Equiv.Perm.mul_apply] using congrArg (fun p : Perm (Fin (2 * k)) => p _) hsq
          have : (⟨ρ.1 (ρ.1 (eD j).1), hmapD ρ.2 ⟨ρ.1 (eD j).1, hmapC ρ.2 (eD j)⟩⟩ : D) = eD j :=
            Subtype.ext hrr
          rw [this, Equiv.symm_apply_apply] }
    let toP2 (ρ : {p : Perm (Fin (2 * k)) // p ∈ bipartiteMatchingPerms C}) : Perm (Fin k) :=
      (toP1 ρ)⁻¹
    have htoP1_inj : Function.Injective toP1 := by
      intro ⟨ρ₁, h1⟩ ⟨ρ₂, h2⟩ heq
      ext1
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ C
      · set i := eC.symm ⟨x, hx⟩
        have h12 := congrArg (fun p : Perm (Fin k) => (eD (p i)).1) heq
        simp only [toP1, Equiv.coe_fn_mk, Equiv.apply_symm_apply, i] at h12
        exact h12
      · have hx' : x ∈ D := Finset.mem_compl.mpr hx
        set j := eD.symm ⟨x, hx'⟩
        have h12 := congrArg (fun p : Perm (Fin k) => (eC (p⁻¹ j)).1) heq
        simp only [toP1, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, j] at h12
        exact h12
    have htoP2_inj : Function.Injective toP2 := fun a b h => htoP1_inj (inv_injective h)
    let S₁ := P₁ ∩ bipartiteMatchingPerms C
    let S₂ := P₂ ∩ bipartiteMatchingPerms C
    let Q₁ : Finset (Perm (Fin k)) :=
      S₁.attach.image fun x => toP1 ⟨x.1, (Finset.mem_inter.mp x.2).2⟩
    let Q₂ : Finset (Perm (Fin k)) :=
      S₂.attach.image fun x => toP2 ⟨x.1, (Finset.mem_inter.mp x.2).2⟩
    have hQ₁_card : Q₁.card = S₁.card := by
      dsimp only [Q₁]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        exact Subtype.ext (congrArg (fun x : {x // x ∈ bipartiteMatchingPerms C} => x.1)
          (htoP1_inj hab))
    have hQ₂_card : Q₂.card = S₂.card := by
      dsimp only [Q₂]
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        exact Subtype.ext (congrArg (fun x : {x // x ∈ bipartiteMatchingPerms C} => x.1)
          (htoP2_inj hab))
    have hQR : IsMatchingRect Q₁ Q₂ := by
      intro q₁ hq₁ q₂ hq₂
      rw [Finset.mem_image] at hq₁ hq₂
      obtain ⟨⟨ρ₁, hρ₁⟩, _, rfl⟩ := hq₁
      obtain ⟨⟨ρ₂, hρ₂⟩, _, rfl⟩ := hq₂
      have h12 := hR.2.2 ρ₁ (Finset.mem_inter.mp hρ₁).1 ρ₂ (Finset.mem_inter.mp hρ₂).1
      have h1S := (Finset.mem_inter.mp hρ₁).2
      have h2S := (Finset.mem_inter.mp hρ₂).2
      set σ := toP2 ⟨ρ₂, h2S⟩ * toP1 ⟨ρ₁, h1S⟩
      have hσ_apply : ∀ i : Fin k, (eC (σ i)).1 = (ρ₂ * ρ₁) (eC i).1 := by
        intro i
        simp only [σ, toP2, toP1, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
      rw [mem_singleCyclePerms_iff_sameCycle (by omega)]
      intro i j
      set g := ρ₂ * ρ₁
      have hgpow : ∀ (z : ℤ) (u : Fin k), (eC ((σ ^ z) u)).1 = (g ^ z) (eC u).1 := by
        intro z u
        induction z with
        | zero => simp
        | succ z ih =>
          rw [add_comm (z : ℤ) 1, zpow_one_add, zpow_one_add]
          change (eC (σ ((σ ^ (z : ℤ)) u))).1 = g ((g ^ (z : ℤ)) (eC u).1)
          rw [hσ_apply, ih]
        | pred z ih =>
          rw [show -(z : ℤ) - 1 = -1 + -(z : ℤ) by omega, zpow_add, zpow_neg_one, zpow_add,
            zpow_neg_one]
          change (eC (σ⁻¹ ((σ ^ (-(z : ℤ))) u))).1 = g⁻¹ ((g ^ (-(z : ℤ))) (eC u).1)
          apply g.injective
          rw [perm_apply_inv, ← hσ_apply, perm_apply_inv, ih]
      let O : Finset (Fin (2 * k)) := Finset.univ.filter fun y => g.SameCycle (eC i).1 y
      have hO_sub : O ⊆ C := by
        intro y hy
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        obtain ⟨z, rfl⟩ := hy
        rw [← hgpow z i]
        exact (eC ((σ ^ z) i)).2
      have hO_card : O.card = k := by
        have hct : g.cycleType = {k, k} := (mem_twoCyclePerms_iff_cycleType hk).mp h12
        have hsupp : g.support = Finset.univ := by
          apply Finset.eq_univ_of_card
          have := Equiv.Perm.sum_cycleType g
          rw [hct] at this
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
          simpa [Fintype.card_fin] using (show #g.support = 2 * k by omega)
        have hne : g (eC i).1 ≠ (eC i).1 :=
          Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ _)
        have hcf : g.cycleOf (eC i).1 ∈ g.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (by rw [hsupp]; exact Finset.mem_univ _)
        have hmem : #(g.cycleOf (eC i).1).support ∈ g.cycleType := by
          rw [Equiv.Perm.cycleType_def]
          exact Multiset.mem_map.mpr ⟨g.cycleOf (eC i).1, Finset.mem_val.mpr hcf, rfl⟩
        rw [hct] at hmem
        have hlen : #(g.cycleOf (eC i).1).support = k := by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          rcases hmem with h | h <;> exact h
        have hfilt_eq : O = (g.cycleOf (eC i).1).support := by
          ext y
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.Perm.mem_support_cycleOf_iff' hne]
        rw [hfilt_eq, hlen]
      have hO_eq : O = C := Finset.eq_of_subset_of_card_le hO_sub (by rw [hO_card, hCk])
      have hjO : (eC j).1 ∈ O := hO_eq.symm ▸ (eC j).2
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hjO
      obtain ⟨z, hz⟩ := hjO
      refine ⟨z, eC.injective (Subtype.ext ?_)⟩
      rw [hgpow z i, hz]
    rw [← hQ₁_card, ← hQ₂_card]
    exact mm_size_bound hk hQR
  -- Sum over `C ∈ Cuts` and apply `choose (2k - 1) (k - 1) * k! * (k - 1)! = (2k - 1)!`!
  have hcard_le : P₁.card * P₂.card ≤ ∑ C ∈ Cuts,
      (P₁ ∩ bipartiteMatchingPerms C).card * (P₂ ∩ bipartiteMatchingPerms C).card := by
    calc
      P₁.card * P₂.card = (P₁ ×ˢ P₂).card := (Finset.card_product P₁ P₂).symm
      _ ≤ (Cuts.biUnion fun C =>
            (P₁ ∩ bipartiteMatchingPerms C) ×ˢ (P₂ ∩ bipartiteMatchingPerms C)).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ C ∈ Cuts,
            ((P₁ ∩ bipartiteMatchingPerms C) ×ˢ (P₂ ∩ bipartiteMatchingPerms C)).card :=
          Finset.card_biUnion_le
      _ = ∑ C ∈ Cuts, ((P₁ ∩ bipartiteMatchingPerms C).card *
            (P₂ ∩ bipartiteMatchingPerms C).card) :=
          Finset.sum_congr rfl fun C _ => Finset.card_product _ _
  have hbinom_id : Nat.choose (2 * k - 1) (k - 1) * (k ! * (k - 1)!) = (2 * k - 1)! := by
    have hle : k - 1 ≤ 2 * k - 1 := by omega
    have hsub : 2 * k - 1 - (k - 1) = k := by omega
    have h := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at h
    linarith
  calc
    (P₁.card * P₂.card : ℝ)
        ≤ ∑ C ∈ Cuts, ((P₁ ∩ bipartiteMatchingPerms C).card *
            (P₂ ∩ bipartiteMatchingPerms C).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ _C ∈ Cuts, ((k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k)) := Finset.sum_le_sum hslice
    _ = (Cuts.card : ℝ) * ((k ! * (k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ *
          (2 * (k : ℝ) * Real.log k)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Nat.choose (2 * k - 1) (k - 1) * (k ! * (k - 1)!) : ℕ) : ℝ) *
          (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
        rw [hCuts_card]; push_cast; ring
    _ = ((2 * k - 1)! : ℝ) * (matchingCoverNumberNat k : ℝ)⁻¹ * (2 * (k : ℝ) * Real.log k) := by
        rw [hbinom_id]

end Papers.arxiv_2512_23121
