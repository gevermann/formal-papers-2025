module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.MonotoneMinimax
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Planted Perfect Matching Example (`sec:gen_example`) (`arxiv-2503.15723`)

Formalizes Section 4.2 (`\label{sec:gen_example}`, `non-sparse_iz.tex:440-499`): the planted
perfect matching model on `2 * m` vertices (`Fin (2 * m)`), establishing:

1. Exact combinatorial enumeration of perfect matchings (`(perfectMatchingFamily m).ncard =
   doubleFactOdd m = (2 * m - 1)!!`) and partial-matching extensions via fixed-point-free
   involutions, together with the binomial-double-factorial identity of `non-sparse_iz.tex:477-485`.
2. Exact non-asymptotic bounds on `psiThresh m (perfectMatchingFamily m) q` for every `m ≥ 1` and
   `q ∈ [0, 1)`:
   `((2 * doubleFactOdd m : ℝ) ^ (-1 / m)) ≤ psiThresh m (perfectMatchingFamily m) q ≤
   ((doubleFactOdd m : ℝ) ^ (-1 / m))`.
3. Exact Stirling asymptotic `psiThresh m (perfectMatchingFamily m) q / (e / (2 * m)) → 1`
   (`non-sparse_iz.tex:453, 496`) and `ψ_q = Θ(1 / m)`.
4. Sharp minimax and uniform-prior MMSE phase-transition corollaries (`non-sparse_iz.tex:454-456`):
   - if `p_m * (2 * m) → 0`, then `minimaxRate → 0`, `plantedSubgraphMMSE → 0`, and
     `plantedSubsetMMSE → 0` for every sequence of priors supported on perfect matchings;
   - if `p_m * (2 * m) → +∞`, then `minimaxRate → 1` and `plantedSubgraphMMSE → 1`.

## Main declarations

- `Papers.«arxiv-2503.15723».doubleFactOdd`, `doubleFactOdd_eq_doubleFactorial`,
  `doubleFactOdd_mul_two_pow_factorial`, `choose_mul_doubleFactOdd_eq`
- `Papers.«arxiv-2503.15723».perfectMatchingGraph`, `perfectMatchingFamily`,
  `perfectMatchingGraph_edgeSet_ncard`, `perfectMatchingFamily_ncard`
- `Papers.«arxiv-2503.15723».psiThresh_perfectMatching_bounds`
- `Papers.«arxiv-2503.15723».tendsto_psiThresh_perfectMatching_div`,
  `isEquivalent_psiThresh_perfectMatching`, `isTheta_psiThresh_perfectMatching`
- `Papers.«arxiv-2503.15723».minimaxRate_perfectMatching_eq_mmse`,
  `tendsto_perfectMatching_subcritical`, `tendsto_plantedSubsetMMSE_perfectMatching_of_subcritical`,
  `tendsto_perfectMatching_supercritical`

## Source correspondence

- `non-sparse_iz.tex:440-499` (`\label{sec:gen_example}`).

## Formalization notes

None (at the boundary `q = 1`, `non-sparse_iz.tex:403` sets `ψ_1 := 0` by convention, whereas
`non-sparse_iz.tex:453` states `ψ_q = (1 + o(1)) e / n` for `q ∈ (0, 1)` and the proof establishes
it for all `q ∈ [0, 1)`).
-/

public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics ENNReal Nat ProbabilityTheory

/-! ### 1. Odd Double Factorial `(2m - 1)!!` and Mean Inequalities -/

/-- Odd double factorial `doubleFactOdd m = 1 · 3 · 5 ⋯ (2m - 1)` (`(2m - 1)!!`, with
`doubleFactOdd 0 = 1`), counting perfect matchings on `2 * m` vertices
(`non-sparse_iz.tex:477-488`). -/
def doubleFactOdd : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * doubleFactOdd m

/-- Unfolding lemma for `doubleFactOdd 0`. -/
@[simp]
lemma doubleFactOdd_zero : doubleFactOdd 0 = 1 := by unfold doubleFactOdd; rfl

/-- Unfolding lemma for `doubleFactOdd (m + 1)`. -/
@[simp]
lemma doubleFactOdd_succ (m : ℕ) :
    doubleFactOdd (m + 1) = (2 * m + 1) * doubleFactOdd m := by
  conv_lhs => unfold doubleFactOdd

/-- Strict positivity `0 < doubleFactOdd m` for all `m : ℕ`. -/
lemma doubleFactOdd_pos (m : ℕ) : 0 < doubleFactOdd m := by
  induction m with
  | zero => decide
  | succ m ih => rw [doubleFactOdd_succ]; exact Nat.mul_pos (by omega) ih

/-- Agreement of `doubleFactOdd m` with `Nat.doubleFactorial (2 * m - 1)`. -/
theorem doubleFactOdd_eq_doubleFactorial (m : ℕ) : doubleFactOdd m = (2 * m - 1)‼ := by
  induction m with
  | zero => rw [doubleFactOdd_zero]; rfl
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [doubleFactOdd_succ, ih, show 2 * (k + 2) - 1 = (2 * k + 1) + 2 by omega,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
      ring

/-- Factorial identity `(2m - 1)!! · 2^m · m! = (2m)!`. -/
theorem doubleFactOdd_mul_two_pow_factorial (m : ℕ) :
    doubleFactOdd m * (2 ^ m * m.factorial) = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [doubleFactOdd_succ, pow_succ, Nat.factorial_succ, show 2 * (m + 1) = 2 * m + 2 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    calc (2 * m + 1) * doubleFactOdd m * (2 ^ m * 2 * ((m + 1) * m.factorial))
        = (2 * m + 2) * (2 * m + 1) * (doubleFactOdd m * (2 ^ m * m.factorial)) := by ring
      _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by rw [ih, mul_assoc]

/-- Exact algebraic identity behind `non-sparse_iz.tex:477-485`:
`C(m, r) * (2m - 1)!! = C(2m, 2r) * (2r - 1)!! * (2(m - r) - 1)!!` for `r ≤ m`. -/
theorem choose_mul_doubleFactOdd_eq {m r : ℕ} (hr : r ≤ m) :
    m.choose r * doubleFactOdd m =
      (2 * m).choose (2 * r) * doubleFactOdd r * doubleFactOdd (m - r) := by
  have hpos : 0 < 2 ^ m * (r.factorial * (m - r).factorial) := Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (m - r)))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hpow : 2 ^ m = 2 ^ r * 2 ^ (m - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
  have h1 : m.choose r * doubleFactOdd m * (2 ^ m * (r.factorial * (m - r).factorial)) =
      (2 * m).factorial := by
    calc m.choose r * doubleFactOdd m * (2 ^ m * (r.factorial * (m - r).factorial))
        = doubleFactOdd m * (2 ^ m * (m.choose r * r.factorial * (m - r).factorial)) := by ring
      _ = doubleFactOdd m * (2 ^ m * m.factorial) := by
            rw [Nat.choose_mul_factorial_mul_factorial hr]
      _ = (2 * m).factorial := doubleFactOdd_mul_two_pow_factorial m
  have h2 : (2 * m).choose (2 * r) * doubleFactOdd r * doubleFactOdd (m - r) *
        (2 ^ m * (r.factorial * (m - r).factorial)) = (2 * m).factorial := by
    calc (2 * m).choose (2 * r) * doubleFactOdd r * doubleFactOdd (m - r) *
          (2 ^ m * (r.factorial * (m - r).factorial))
        = (2 * m).choose (2 * r) * (doubleFactOdd r * (2 ^ r * r.factorial)) *
            (doubleFactOdd (m - r) * (2 ^ (m - r) * (m - r).factorial)) := by rw [hpow]; ring
      _ = (2 * m).choose (2 * r) * (2 * r).factorial * (2 * m - 2 * r).factorial := by
            rw [doubleFactOdd_mul_two_pow_factorial, doubleFactOdd_mul_two_pow_factorial,
              show 2 * m - 2 * r = 2 * (m - r) by omega]
      _ = (2 * m).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
  exact h1.trans h2.symm

private lemma doubleFactOdd_le_pow {r m : ℕ} (hrm : r ≤ m) :
    doubleFactOdd r ≤ (2 * m + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [doubleFactOdd_succ, pow_succ']; exact Nat.mul_le_mul (by omega) (ih (by omega))

private lemma doubleFactOdd_pow_le_pow {m r : ℕ} (hrm : r ≤ m) :
    doubleFactOdd r ^ m ≤ doubleFactOdd m ^ r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · exact le_rfl
    · have hle : r ≤ m := Nat.lt_succ_iff.mp hlt
      calc doubleFactOdd r ^ (m + 1) = doubleFactOdd r ^ m * doubleFactOdd r := by rw [pow_succ]
        _ ≤ doubleFactOdd m ^ r * (2 * m + 1) ^ r :=
              Nat.mul_le_mul (ih hle) (doubleFactOdd_le_pow hle)
        _ = doubleFactOdd (m + 1) ^ r := by rw [← mul_pow, mul_comm, doubleFactOdd_succ]

private lemma two_mul_doubleFactOdd_le_pow {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    2 * doubleFactOdd r ≤ (2 * m + 1) ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp; omega
    | succ k =>
      rw [doubleFactOdd_succ, pow_succ']
      calc 2 * ((2 * (k + 1) + 1) * doubleFactOdd (k + 1))
          = (2 * (k + 1) + 1) * (2 * doubleFactOdd (k + 1)) := by ring
        _ ≤ (2 * m + 1) * (2 * m + 1) ^ (k + 1) :=
              Nat.mul_le_mul (by omega) (ih (by omega) (by omega))

private lemma two_mul_doubleFactOdd_pow_le_pow {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (2 * doubleFactOdd r) ^ m ≤ (2 * doubleFactOdd m) ^ r := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · exact le_rfl
    · have hle : r ≤ m := Nat.lt_succ_iff.mp hlt
      calc (2 * doubleFactOdd r) ^ (m + 1)
          = (2 * doubleFactOdd r) ^ m * (2 * doubleFactOdd r) := by rw [pow_succ]
        _ ≤ (2 * doubleFactOdd m) ^ r * (2 * m + 1) ^ r :=
              Nat.mul_le_mul (ih hle) (two_mul_doubleFactOdd_le_pow hr1 hle)
        _ = (2 * doubleFactOdd (m + 1)) ^ r := by
              rw [← mul_pow, doubleFactOdd_succ]; congr 1; ring

private lemma two_mul_doubleFactOdd_neg_inv_rpow_anti {r m : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    (2 * (doubleFactOdd m : ℝ)) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      (2 * (doubleFactOdd r : ℝ)) ^ (-(1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hr1.trans hrm)
  have hBr_pos : (0 : ℝ) < 2 * (doubleFactOdd r : ℝ) := by have := doubleFactOdd_pos r; positivity
  have hBm_pos : (0 : ℝ) < 2 * (doubleFactOdd m : ℝ) := by have := doubleFactOdd_pos m; positivity
  have hnat : (2 * (doubleFactOdd r : ℝ)) ^ m ≤ (2 * (doubleFactOdd m : ℝ)) ^ r := by
    exact_mod_cast two_mul_doubleFactOdd_pow_le_pow hr1 hrm
  have hrpow := Real.rpow_le_rpow (by positivity) hnat
    (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) * (m : ℝ)))
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hBr_pos.le,
    ← Real.rpow_mul hBm_pos.le,
    show (m : ℝ) * (1 / ((r : ℝ) * (m : ℝ))) = 1 / (r : ℝ) by field_simp [hm_pos.ne'],
    show (r : ℝ) * (1 / ((r : ℝ) * (m : ℝ))) = 1 / (m : ℝ) by field_simp [hr_pos.ne']] at hrpow
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hBr_pos _) hrpow
  rwa [← Real.rpow_neg hBr_pos.le, ← Real.rpow_neg hBm_pos.le, neg_div', neg_div'] at hinv

private lemma doubleFactOdd_sub_div_le_rpow_pow {m t : ℕ} (hm : 1 ≤ m) (htm : t ≤ m) :
    (doubleFactOdd (m - t) : ℝ) / (doubleFactOdd m : ℝ) ≤
      ((doubleFactOdd m : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) ^ t := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hM_pos : (0 : ℝ) < (doubleFactOdd m : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos m)
  have hnat : doubleFactOdd (m - t) ^ m * doubleFactOdd m ^ t ≤ doubleFactOdd m ^ m :=
    (Nat.mul_le_mul_right _ (doubleFactOdd_pow_le_pow (Nat.sub_le m t))).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel htm])
  have hcast : ((doubleFactOdd (m - t) : ℝ) ^ m) * ((doubleFactOdd m : ℝ) ^ t) ≤
      (doubleFactOdd m : ℝ) ^ m := by exact_mod_cast hnat
  have hrpow := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul hM_pos.le,
    ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
  rw [div_le_iff₀ hM_pos, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
    show -(1 : ℝ) / (m : ℝ) * (t : ℝ) = -((t : ℝ) * (1 / (m : ℝ))) by ring,
    Real.rpow_neg hM_pos.le, mul_comm]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hM_pos _)).mpr hrpow

/-! ### 2. Perfect Matching Graph, Family, and Extension Enumeration -/

/-- Canonical perfect matching on `Fin (2 * m)`, pairing `2 * i` with `2 * i + 1` for
`0 ≤ i < m` (`sec:gen_example`, `non-sparse_iz.tex:451`). -/
def perfectMatchingGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧ u.1 / 2 = v.1 / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `perfectMatchingGraph m`. -/
@[simp]
lemma perfectMatchingGraph_adj {m : ℕ} (u v : Fin (2 * m)) :
    (perfectMatchingGraph m).Adj u v ↔ u ≠ v ∧ u.1 / 2 = v.1 / 2 := by
  unfold perfectMatchingGraph; rfl

/-- The `m`-uniform family of edge-sets of all perfect matchings on `Fin (2 * m)`
(`sec:gen_example`, `non-sparse_iz.tex:451`). -/
noncomputable def perfectMatchingFamily (m : ℕ) :
    Set (Finset (BooleanFunction.GraphEdge (Fin (2 * m)))) :=
  graphEdgeFinset '' isoCopies (perfectMatchingGraph m)

/-- Unfolding lemma for `perfectMatchingFamily m`. -/
lemma perfectMatchingFamily_def (m : ℕ) :
    perfectMatchingFamily m = graphEdgeFinset '' isoCopies (perfectMatchingGraph m) := by
  unfold perfectMatchingFamily; rfl

private def mateVertex (m : ℕ) (u : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if u.1 % 2 = 0 then u.1 + 1 else u.1 - 1, by split_ifs <;> omega⟩

private lemma mateVertex_invol (m : ℕ) (u : Fin (2 * m)) : mateVertex m (mateVertex m u) = u := by
  ext; dsimp [mateVertex]; split_ifs <;> omega

private lemma mateVertex_ne_self (m : ℕ) (u : Fin (2 * m)) : mateVertex m u ≠ u := fun h ↦ by
  have hval := congrArg Fin.val h; dsimp [mateVertex] at hval; split_ifs at hval <;> omega

private lemma perfectMatchingGraph_adj_iff_mate (m : ℕ) (u v : Fin (2 * m)) :
    (perfectMatchingGraph m).Adj u v ↔ v = mateVertex m u := by
  rw [perfectMatchingGraph_adj]
  refine ⟨fun ⟨hne, hdiv⟩ ↦ ?_, fun h ↦ h ▸ ⟨(mateVertex_ne_self m u).symm, ?_⟩⟩
  · have : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
    ext; dsimp [mateVertex]; split_ifs <;> omega
  · dsimp [mateVertex]; split_ifs <;> omega

/-- `perfectMatchingGraph m` has `m` edges. -/
@[simp]
theorem perfectMatchingGraph_edgeSet_ncard (m : ℕ) :
    (perfectMatchingGraph m).edgeSet.ncard = m := by
  have hbij : Set.BijOn (fun i : Fin m ↦ s((⟨2 * i.1, by omega⟩ : Fin (2 * m)),
      (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m)))) Set.univ (perfectMatchingGraph m).edgeSet := by
    refine ⟨fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_, fun e he ↦ ?_⟩
    · simp only [SimpleGraph.mem_edgeSet, perfectMatchingGraph_adj, ne_eq, Fin.ext_iff]; omega
    · rw [Sym2.eq_iff] at hij; simp only [Fin.ext_iff] at hij; ext; omega
    · induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, perfectMatchingGraph_adj, ne_eq, Fin.ext_iff] at he
      refine ⟨⟨u.1 / 2, by omega⟩, Set.mem_univ _, ?_⟩
      rw [Sym2.eq_iff]; simp only [Fin.ext_iff]; omega
  rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_fin]

/-- `perfectMatchingFamily m` is nonempty for all `m : ℕ`. -/
lemma perfectMatchingFamily_nonempty (m : ℕ) : (perfectMatchingFamily m).Nonempty := by
  rw [perfectMatchingFamily_def]
  exact ⟨graphEdgeFinset (perfectMatchingGraph m), _, self_mem_isoCopies _, rfl⟩

/-- Every `A ∈ perfectMatchingFamily m` has cardinality `m`. -/
lemma perfectMatchingFamily_uniform (m : ℕ) : ∀ A ∈ perfectMatchingFamily m, A.card = m := by
  rw [perfectMatchingFamily_def]
  rintro A ⟨G, hG, rfl⟩; obtain ⟨iso⟩ := mem_isoCopies_iff.mp hG
  rw [card_graphEdgeFinset, ← iso_edgeSet_ncard_eq iso, perfectMatchingGraph_edgeSet_ncard]

private abbrev FPFInv (V : Type*) : Type _ :=
  {σ : V → V // (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v)}

private def graphOfFPFInv {V : Type*} (σ : FPFInv V) : SimpleGraph V where
  Adj u v := v = σ.1 u
  symm := ⟨fun _ _ h ↦ by subst h; exact (σ.2.1 _).symm⟩
  loopless := ⟨fun u h ↦ σ.2.2 u h.symm⟩

private lemma graphOfFPFInv_injective {V : Type*} :
    Function.Injective (graphOfFPFInv (V := V)) := fun σ₁ σ₂ h ↦ by
  ext u; have hadj : (graphOfFPFInv σ₁).Adj u (σ₁.1 u) := rfl; rwa [h] at hadj

private def fpfInvFiberEquiv {V : Type*} [DecidableEq V] (v₀ : V) (w : {u : V // u ≠ v₀}) :
    {σ : FPFInv V // σ.1 v₀ = w.1} ≃ FPFInv {x : V // x ≠ v₀ ∧ x ≠ w.1} where
  toFun := fun ⟨σ, hσ⟩ ↦
    ⟨fun x ↦ ⟨σ.1 x.1,
      fun h0 ↦ x.2.2 ((σ.2.1 x.1).symm.trans ((congrArg σ.1 h0).trans hσ)),
      fun hw ↦ x.2.1 ((σ.2.1 x.1).symm.trans ((congrArg σ.1 (hw.trans hσ.symm)).trans
        (σ.2.1 v₀)))⟩,
    ⟨fun x ↦ Subtype.ext (σ.2.1 x.1), fun x hx ↦ σ.2.2 x.1 (congrArg Subtype.val hx)⟩⟩
  invFun := fun τ ↦
    let f : V → V := fun u ↦
      if hu0 : u = v₀ then w.1 else if huw : u = w.1 then v₀ else (τ.1 ⟨u, hu0, huw⟩).1
    ⟨⟨f, ⟨fun u ↦ by
        dsimp only [f]
        by_cases hu0 : u = v₀
        · subst hu0; simp [w.2]
        · by_cases huw : u = w.1
          · subst huw; simp [hu0]
          · simp only [hu0, huw, ↓reduceDIte, (τ.1 ⟨u, hu0, huw⟩).2.1, (τ.1 ⟨u, hu0, huw⟩).2.2]
            exact congrArg Subtype.val (τ.2.1 ⟨u, hu0, huw⟩),
      fun u ↦ by
        dsimp only [f]
        by_cases hu0 : u = v₀
        · subst hu0; simpa using w.2
        · by_cases huw : u = w.1
          · subst huw; simpa [hu0] using w.2.symm
          · simp only [hu0, huw, ↓reduceDIte]
            exact fun h ↦ τ.2.2 ⟨u, hu0, huw⟩ (Subtype.ext h)⟩⟩, by simp [f]⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    ext u; dsimp only
    by_cases hu0 : u = v₀
    · subst hu0; simp [hσ]
    · by_cases huw : u = w.1
      · subst huw; simp [← hσ, σ.2.1]
      · simp [hu0, huw]
  right_inv := fun τ ↦ by ext x; dsimp only; simp [x.2.1, x.2.2]

private lemma card_fpfInv_and_iso (r : ℕ) :
    ∀ (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = 2 * r →
      Fintype.card (FPFInv V) = doubleFactOdd r ∧
        ∀ σ : FPFInv V, Nonempty (perfectMatchingGraph r ≃g graphOfFPFInv σ) := by
  induction r with
  | zero =>
    intro V _ _ hcard
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    refine ⟨Fintype.card_eq_one_iff.mpr ⟨⟨isEmptyElim, ⟨fun v ↦ False.elim (hempty.false v),
        fun v ↦ False.elim (hempty.false v)⟩⟩,
        fun _ ↦ Subtype.ext (funext fun v ↦ False.elim (hempty.false v))⟩, fun _ ↦ ?_⟩
    exact ⟨{ toEquiv := { toFun := fun a ↦ False.elim (Nat.not_lt_zero a.1 a.2)
                          invFun := isEmptyElim
                          left_inv := fun a ↦ False.elim (Nat.not_lt_zero a.1 a.2)
                          right_inv := isEmptyElim }
             map_rel_iff' := fun {a} ↦ False.elim (Nat.not_lt_zero a.1 a.2) }⟩
  | succ r ih =>
    intro V _ _ hcard
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hcard_w : Fintype.card {u : V // u ≠ v₀} = 2 * r + 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun u : V ↦ u ≠ v₀) =
        Finset.univ.erase v₀ by ext; simp, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard]; omega
    have hcard_rest : ∀ w : {u : V // u ≠ v₀},
        Fintype.card {x : V // x ≠ v₀ ∧ x ≠ w.1} = 2 * r := fun w ↦ by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun x : V ↦ x ≠ v₀ ∧ x ≠ w.1) =
        (Finset.univ.erase v₀).erase w.1 by ext; simp [and_comm],
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega
    refine ⟨?_, fun σ ↦ ?_⟩
    · rw [Fintype.card_congr (Equiv.sigmaFiberEquiv
        (fun σ : FPFInv V ↦ (⟨σ.1 v₀, σ.2.2 v₀⟩ : {u : V // u ≠ v₀}))).symm, Fintype.card_sigma]
      have hterm : ∀ w : {u : V // u ≠ v₀},
          Fintype.card {σ : FPFInv V // (⟨σ.1 v₀, σ.2.2 v₀⟩ : {u : V // u ≠ v₀}) = w} =
            doubleFactOdd r := fun w ↦ by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff),
          Fintype.card_congr (fpfInvFiberEquiv v₀ w), (ih _ (hcard_rest w)).1]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard_w, smul_eq_mul, doubleFactOdd_succ]
    · let w : {u : V // u ≠ v₀} := ⟨σ.1 v₀, σ.2.2 v₀⟩
      let τ : FPFInv {x : V // x ≠ v₀ ∧ x ≠ w.1} := fpfInvFiberEquiv v₀ w ⟨σ, rfl⟩
      obtain ⟨iso'⟩ := (ih _ (hcard_rest w)).2 τ
      let g : Fin (2 * (r + 1)) → V := fun i ↦
        if hi : i.1 < 2 * r then (iso' ⟨i.1, hi⟩).1 else if i.1 = 2 * r then v₀ else w.1
      have hg_inj : Function.Injective g := fun i j hij ↦ by
        by_cases hi : i.1 < 2 * r <;> by_cases hj : j.1 < 2 * r
        · simp only [g, hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (Fin.val (n := 2 * r)) (iso'.injective (Subtype.ext hij)))
        · simp only [g, hi, hj, ↓reduceDIte] at hij; split_ifs at hij
          exacts [False.elim ((iso' ⟨i.1, hi⟩).2.1 hij), False.elim ((iso' ⟨i.1, hi⟩).2.2 hij)]
        · simp only [g, hi, hj, ↓reduceDIte] at hij; split_ifs at hij
          exacts [False.elim ((iso' ⟨j.1, hj⟩).2.1 hij.symm),
            False.elim ((iso' ⟨j.1, hj⟩).2.2 hij.symm)]
        · simp only [g, hi, hj, ↓reduceDIte] at hij
          by_cases hi2 : i.1 = 2 * r <;> by_cases hj2 : j.1 = 2 * r <;>
            simp only [hi2, hj2, ↓reduceIte] at hij
          exacts [Fin.ext (by omega), False.elim (w.2 hij.symm), False.elim (w.2 hij),
            Fin.ext (by omega)]
      have hg_mate : ∀ i : Fin (2 * (r + 1)), g (mateVertex (r + 1) i) = σ.1 (g i) := fun i ↦ by
        by_cases hi : i.1 < 2 * r
        · have hm : (mateVertex (r + 1) i).1 < 2 * r := by dsimp [mateVertex]; split_ifs <;> omega
          have hmeq : (⟨(mateVertex (r + 1) i).1, hm⟩ : Fin (2 * r)) = mateVertex r ⟨i.1, hi⟩ := by
            ext; dsimp [mateVertex]
          have hadj' : (graphOfFPFInv τ).Adj (iso' ⟨i.1, hi⟩) (iso' (mateVertex r ⟨i.1, hi⟩)) :=
            iso'.map_rel_iff.mpr ((perfectMatchingGraph_adj_iff_mate r _ _).mpr rfl)
          simp only [g, hm, hi, ↓reduceDIte, hmeq]; exact congrArg Subtype.val hadj'
        · have hirr : ¬ 2 * r < 2 * r := Nat.lt_irrefl _
          by_cases hi2 : i.1 = 2 * r
          · have hm1 : ¬ (mateVertex (r + 1) i).1 < 2 * r := by dsimp [mateVertex]; simp [hi2]
            have hm2 : ¬ (mateVertex (r + 1) i).1 = 2 * r := by dsimp [mateVertex]; simp [hi2]
            simp only [g, hm1, hm2, hi2, hirr, ↓reduceDIte, ↓reduceIte]; rfl
          · have hi3 : i.1 = 2 * r + 1 := by omega
            have hm2 : (mateVertex (r + 1) i).1 = 2 * r := by dsimp [mateVertex]; simp [hi3]
            simp only [g, hm2, hi, hi2, hirr, ↓reduceDIte, ↓reduceIte]; exact (σ.2.1 v₀).symm
      refine ⟨{ toEquiv := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
                  ⟨hg_inj, by rw [Fintype.card_fin, hcard]⟩)
                map_rel_iff' := fun {i j} ↦ ?_ }⟩
      change g j = σ.1 (g i) ↔ _; rw [perfectMatchingGraph_adj_iff_mate, ← hg_mate i, hg_inj.eq_iff]

private lemma mem_isoCopies_perfectMatching_iff (m : ℕ) (G : SimpleGraph (Fin (2 * m))) :
    G ∈ isoCopies (perfectMatchingGraph m) ↔ ∃ σ : FPFInv (Fin (2 * m)), G = graphOfFPFInv σ := by
  refine ⟨fun ⟨iso⟩ ↦ ?_, fun ⟨σ, hG⟩ ↦ hG ▸ (card_fpfInv_and_iso m _ (Fintype.card_fin _)).2 σ⟩
  refine ⟨⟨fun v ↦ iso (mateVertex m (iso.symm v)), ⟨fun v ↦ by simp [mateVertex_invol],
    fun v hv ↦ mateVertex_ne_self m (iso.symm v) (iso.injective (by simpa using hv))⟩⟩, ?_⟩
  ext u v; rw [← iso.symm.map_rel_iff, perfectMatchingGraph_adj_iff_mate]; dsimp [graphOfFPFInv]
  exact ⟨fun h ↦ by simpa using congrArg iso h, fun h ↦ by simpa using congrArg iso.symm h⟩

/-- The number of perfect matchings on `Fin (2 * m)` is `doubleFactOdd m = (2m - 1)!!`. -/
theorem perfectMatchingFamily_ncard (m : ℕ) :
    (perfectMatchingFamily m).ncard = doubleFactOdd m := by
  have himg : perfectMatchingFamily m =
      Set.range (fun σ : FPFInv (Fin (2 * m)) ↦ graphEdgeFinset (graphOfFPFInv σ)) := by
    ext A; simp only [perfectMatchingFamily_def, Set.mem_image, mem_isoCopies_perfectMatching_iff,
      Set.mem_range]
    exact ⟨fun ⟨G, ⟨σ, hG⟩, hA⟩ ↦ ⟨σ, hG ▸ hA⟩, fun ⟨σ, hA⟩ ↦ ⟨graphOfFPFInv σ, ⟨σ, rfl⟩, hA⟩⟩
  have hinj : Function.Injective
      (fun σ : FPFInv (Fin (2 * m)) ↦ graphEdgeFinset (graphOfFPFInv σ)) :=
    fun _ _ h ↦ graphOfFPFInv_injective ((graphEdgeEquiv (Fin (2 * m))).injective h)
  rw [himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  convert (card_fpfInv_and_iso m (Fin (2 * m)) (Fintype.card_fin _)).1

private lemma ncard_extensions_of_subset_perfectMatching (m : ℕ)
    {S A₀ : Finset (BooleanFunction.GraphEdge (Fin (2 * m)))}
    (hA₀ : A₀ ∈ perfectMatchingFamily m) (hSA₀ : S ⊆ A₀) :
    {A ∈ perfectMatchingFamily m | S ⊆ A}.ncard = doubleFactOdd (m - S.card) := by
  classical
  obtain ⟨G₀, hG₀, rfl⟩ := perfectMatchingFamily_def m ▸ hA₀
  obtain ⟨σ₀, rfl⟩ := (mem_isoCopies_perfectMatching_iff m G₀).mp hG₀
  let GS : SimpleGraph (Fin (2 * m)) := (graphEdgeEquiv (Fin (2 * m))).symm S
  have hGS_eq : graphEdgeFinset GS = S := (graphEdgeEquiv (Fin (2 * m))).apply_symm_apply S
  have hGS_le : GS ≤ graphOfFPFInv σ₀ := by rwa [← graphEdgeFinset_le_iff, hGS_eq]
  let M : Finset (Fin (2 * m)) := Finset.univ.filter (fun u ↦ GS.Adj u (σ₀.1 u))
  have hM_iff : ∀ u, u ∈ M ↔ ∃ v, GS.Adj u v := fun u ↦ by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨σ₀.1 u, h⟩, fun ⟨v, hv⟩ ↦ (hGS_le hv : v = σ₀.1 u) ▸ hv⟩
  have hM_card : M.card = 2 * S.card := by
    let toEdge : Fin (2 * m) → Sym2 (Fin (2 * m)) := fun u ↦ s(u, σ₀.1 u)
    have hfib : ∀ e ∈ S, (M.filter (fun u ↦ toEdge u = e.1)).card = 2 := fun ⟨e₁, he₁⟩ he ↦ by
      have he' : e₁ ∈ GS.edgeSet := (mem_graphEdgeFinset_iff GS ⟨e₁, he₁⟩).mp (hGS_eq ▸ he)
      induction e₁ using Sym2.ind with | _ a b =>
      have hab : GS.Adj a b := he'; have hb : b = σ₀.1 a := hGS_le hab
      have hset : M.filter (fun u ↦ toEdge u = s(a, b)) = ({a, b} : Finset (Fin (2 * m))) := by
        ext u; simp only [Finset.mem_filter, M, Finset.mem_univ, true_and, toEdge, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.left, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hb ▸ hab, Or.inl ⟨rfl, hb.symm⟩⟩
        · subst hb; exact ⟨by rw [σ₀.2.1]; exact hab.symm, Or.inr ⟨rfl, σ₀.2.1 a⟩⟩
      rw [hset, Finset.card_pair hab.ne]
    have himg : S.image Subtype.val = M.image toEdge := by
      ext e₁; simp only [Finset.mem_image, M, Finset.mem_filter, Finset.mem_univ, true_and, toEdge]
      refine ⟨fun ⟨⟨e', he'⟩, hmem, hEq⟩ ↦ ?_, fun ⟨u, hu, hEq⟩ ↦ ?_⟩
      · subst hEq; have hadj := (mem_graphEdgeFinset_iff GS ⟨e', he'⟩).mp (hGS_eq ▸ hmem)
        induction e' using Sym2.ind with | _ a b =>
        have hb : b = σ₀.1 a := hGS_le hadj; exact ⟨a, hb ▸ hadj, hb ▸ rfl⟩
      · subst hEq; exact ⟨⟨s(u, σ₀.1 u), GS.not_isDiag_of_mem_edgeSet hu⟩,
          by rwa [← hGS_eq, mem_graphEdgeFinset_iff], rfl⟩
    rw [Finset.card_eq_sum_card_image toEdge M, ← himg,
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hScard_le : S.card ≤ m := (Finset.card_le_card hSA₀).trans_eq <|
    perfectMatchingFamily_uniform m _ (perfectMatchingFamily_def m ▸
      ⟨graphOfFPFInv σ₀, (mem_isoCopies_perfectMatching_iff _ _).mpr ⟨σ₀, rfl⟩, rfl⟩)
  let U : Finset (Fin (2 * m)) := Mᶜ
  have hU_card : Fintype.card U = 2 * (m - S.card) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hM_card]; omega
  have hσ₀_M : ∀ u, u ∈ M ↔ σ₀.1 u ∈ M := fun u ↦ by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [σ₀.2.1]; exact h.symm, fun h ↦ by rw [σ₀.2.1] at h; exact h.symm⟩
  let extEquiv : {σ : FPFInv (Fin (2 * m)) // GS ≤ graphOfFPFInv σ} ≃ FPFInv U :=
    { toFun := fun ⟨σ, hle⟩ ↦ ⟨fun u ↦ ⟨σ.1 u.1, Finset.mem_compl.mpr fun hmem ↦ by
          have h1 : GS.Adj (σ.1 u.1) (σ₀.1 (σ.1 u.1)) := (Finset.mem_filter.mp hmem).2
          have h3 : u.1 = σ₀.1 (σ.1 u.1) := by
            have := congrArg σ.1 (hle h1.symm); rwa [σ.2.1, σ.2.1] at this
          have h4 : GS.Adj u.1 (σ.1 u.1) := by rw [← h3] at h1; exact h1.symm
          exact Finset.mem_compl.mp u.2 ((hM_iff u.1).mpr ⟨σ.1 u.1, h4⟩)⟩,
        ⟨fun u ↦ Subtype.ext (σ.2.1 u.1), fun u h ↦ σ.2.2 u.1 (congrArg Subtype.val h)⟩⟩
      invFun := fun τ ↦
        let f : Fin (2 * m) → Fin (2 * m) := fun u ↦
          if hu : u ∈ U then (τ.1 ⟨u, hu⟩).1 else σ₀.1 u
        ⟨⟨f, ⟨fun u ↦ by
            dsimp only [f]; by_cases hu : u ∈ U
            · simp only [hu, ↓reduceDIte, (τ.1 ⟨u, hu⟩).2]
              exact congrArg Subtype.val (τ.2.1 ⟨u, hu⟩)
            · have huM : u ∈ M := by simpa [U] using hu
              have hσu : σ₀.1 u ∉ U := by simpa [U] using (hσ₀_M u).mp huM
              simp [hu, hσu, σ₀.2.1],
          fun u ↦ by
            dsimp only [f]; by_cases hu : u ∈ U
            · simp only [hu, ↓reduceDIte]; exact fun h ↦ τ.2.2 ⟨u, hu⟩ (Subtype.ext h)
            · simp [hu, σ₀.2.2 u]⟩⟩,
          fun u v huv ↦ by
            have huU : u ∉ U := by simpa [U] using (hM_iff u).mpr ⟨v, huv⟩
            change v = f u; simp only [f, huU, ↓reduceDIte]; exact hGS_le huv⟩
      left_inv := fun ⟨σ, hle⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun u ↦ by
        dsimp only; by_cases hu : u ∈ U
        · simp [hu]
        · have huM : u ∈ M := by simpa [U] using hu
          simp only [hu, ↓reduceDIte]; exact hle (Finset.mem_filter.mp huM).2
      right_inv := fun τ ↦ Subtype.ext <| funext fun u ↦ Subtype.ext <| by dsimp only; simp [u.2] }
  have hset : {A ∈ perfectMatchingFamily m | S ⊆ A} =
      Set.range (fun σ : {σ : FPFInv (Fin (2 * m)) // GS ≤ graphOfFPFInv σ} ↦
        graphEdgeFinset (graphOfFPFInv σ.1)) := by
    ext A; simp only [Set.mem_ofPred_eq, perfectMatchingFamily_def, Set.mem_image,
      mem_isoCopies_perfectMatching_iff, Set.mem_range]
    constructor
    · rintro ⟨⟨_, ⟨σ, rfl⟩, rfl⟩, hSA⟩
      exact ⟨⟨σ, by rwa [← graphEdgeFinset_le_iff, hGS_eq]⟩, rfl⟩
    · rintro ⟨⟨σ, hle⟩, rfl⟩
      exact ⟨⟨_, ⟨σ, rfl⟩, rfl⟩, by rwa [← hGS_eq, graphEdgeFinset_le_iff]⟩
  have hinj : Function.Injective
      (fun σ : {σ : FPFInv (Fin (2 * m)) // GS ≤ graphOfFPFInv σ} ↦
        graphEdgeFinset (graphOfFPFInv σ.1)) := fun _ _ h ↦
    Subtype.ext (graphOfFPFInv_injective ((graphEdgeEquiv (Fin (2 * m))).injective h))
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_congr extEquiv, (card_fpfInv_and_iso (m - S.card) U hU_card).1]

/-! ### 3. Exact Non-Asymptotic Bounds on `psiThresh` -/

private lemma psiThresh_perfectMatching_ge {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (2 * (doubleFactOdd m : ℝ)) ^ (-(1 : ℝ) / (m : ℝ)) ≤
      psiThresh m (perfectMatchingFamily m) q := by
  classical
  let X := BooleanFunction.GraphEdge (Fin (2 * m)); let 𝒜 := perfectMatchingFamily m
  rw [psiThresh_of_lt_one m 𝒜 hq.2]
  refine le_csInf (Set.Nonempty.image _ ⟨∅, by simp [mul_nonneg hq.1 (Nat.cast_nonneg m)]⟩) ?_
  rintro _ ⟨S, hS, rfl⟩
  have hWb : BddAbove ((fracCoverHalfThresh S) '' {w : Finset X → ℝ | IsQFracCover m 𝒜 q S w}) :=
    ⟨1, by rintro _ ⟨w, _, rfl⟩; exact fracCoverHalfThresh_le_one S w⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hS_lt : S.card < m := by
    exact_mod_cast lt_of_le_of_lt hS ((mul_lt_iff_lt_one_left hm_pos).mpr hq.2)
  by_cases hex : ∃ A₀ ∈ 𝒜, S ⊆ A₀
  · obtain ⟨A₀, hA₀, hSA₀⟩ := hex; let r₀ := m - S.card
    have hr₀_ge1 : 1 ≤ r₀ := by omega
    have hr₀_le : r₀ ≤ m := Nat.sub_le m S.card
    let p₀ : ℝ := (2 * (doubleFactOdd r₀ : ℝ)) ^ (-(1 : ℝ) / (r₀ : ℝ))
    have hBr_ge1 : (1 : ℝ) ≤ 2 * (doubleFactOdd r₀ : ℝ) := by
      have := doubleFactOdd_pos r₀; exact_mod_cast (by omega : 1 ≤ 2 * doubleFactOdd r₀)
    have hp₀_mem : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
      Real.rpow_le_one_of_one_le_of_nonpos hBr_ge1
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg r₀))⟩
    let w₁ : Finset X → ℝ := fun T ↦ if S ⊆ T ∧ T ∈ 𝒜 then 1 else 0
    have hw₁ : IsQFracCover m 𝒜 q S w₁ :=
      isQFracCover_indicator_univ (perfectMatchingFamily_uniform m) hq.2
    have henergy : fracCoverEnergy S w₁ p₀ ≤ 1 / 2 := by
      let ℰf := Finset.univ.filter (fun T : Finset X ↦ T ∈ 𝒜 ∧ S ⊆ T)
      have hcardℰ : ℰf.card = doubleFactOdd r₀ := by
        rw [← Set.ncard_coe_finset, show (ℰf : Set (Finset X)) = {A ∈ 𝒜 | S ⊆ A} by
          ext T; simp only [Finset.mem_coe, ℰf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Iff.rfl]
        exact ncard_extensions_of_subset_perfectMatching m hA₀ hSA₀
      rw [fracCoverEnergy_def, ← Finset.sum_subset (Finset.subset_univ ℰf) fun T _ hT ↦ by
        have hnot : ¬ (S ⊆ T ∧ T ∈ 𝒜) := fun h ↦
          hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, h.1⟩)
        simp [w₁, hnot]]
      have hsum : (∑ T ∈ ℰf, w₁ T * p₀ ^ (T \ S).card) = (doubleFactOdd r₀ : ℝ) * p₀ ^ r₀ := by
        refine (Finset.sum_congr rfl (g := fun _ ↦ p₀ ^ r₀) fun T hT ↦ ?_).trans
          (by rw [Finset.sum_const, hcardℰ, nsmul_eq_mul])
        obtain ⟨_, hTA, hST⟩ := Finset.mem_filter.mp hT
        have hcard_diff : (T \ S).card = r₀ := by
          rw [Finset.card_sdiff_of_subset hST, perfectMatchingFamily_uniform m T hTA]
        simp [w₁, hST, hTA, hcard_diff]
      have hr₀_pos : (0 : ℝ) < r₀ := by exact_mod_cast hr₀_ge1
      have hM_pos : (0 : ℝ) < (doubleFactOdd r₀ : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos r₀)
      have hp₀_pow : p₀ ^ r₀ = (2 * (doubleFactOdd r₀ : ℝ))⁻¹ := by
        dsimp only [p₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show -(1 : ℝ) / (r₀ : ℝ) * (r₀ : ℝ) = -1 by field_simp [hr₀_pos.ne'], Real.rpow_neg_one]
      rw [hsum, hp₀_pow]; exact le_of_eq (by field_simp [hM_pos.ne'])
    have hp₀_le : p₀ ≤ fracCoverHalfThresh S w₁ :=
      fracCoverHalfThresh_def S w₁ ▸ le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
        BddAbove {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w₁ p ≤ 1 / 2})
        ⟨hp₀_mem, henergy⟩
    exact (two_mul_doubleFactOdd_neg_inv_rpow_anti hr₀_ge1 hr₀_le).trans
      (hp₀_le.trans (le_csSup hWb ⟨w₁, hw₁, rfl⟩))
  · push Not at hex; let w₀ : Finset X → ℝ := fun _ ↦ 0
    have hw₀ : IsQFracCover m 𝒜 q S w₀ :=
      (isQFracCover_def m 𝒜 q S w₀).mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩,
        fun _ h ↦ absurd rfl h, fun A hA hSA ↦ False.elim (hex A hA hSA)⟩
    have h1_le : (1 : ℝ) ≤ fracCoverHalfThresh S w₀ :=
      fracCoverHalfThresh_def S w₀ ▸ le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
        BddAbove {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy S w₀ p ≤ 1 / 2})
        ⟨⟨zero_le_one, le_rfl⟩, by rw [fracCoverEnergy_def]; dsimp only [w₀]; norm_num⟩
    have hBm_ge1 : (1 : ℝ) ≤ 2 * (doubleFactOdd m : ℝ) := by
      have := doubleFactOdd_pos m; exact_mod_cast (by omega : 1 ≤ 2 * doubleFactOdd m)
    exact (Real.rpow_le_one_of_one_le_of_nonpos hBm_ge1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg m))).trans
      (h1_le.trans (le_csSup hWb ⟨w₀, hw₀, rfl⟩))

private lemma psiThresh_perfectMatching_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    psiThresh m (perfectMatchingFamily m) q ≤
      (doubleFactOdd m : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
  classical
  let X := BooleanFunction.GraphEdge (Fin (2 * m)); let 𝒜 := perfectMatchingFamily m
  let pStar : ℝ := (doubleFactOdd m : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
  have hpStar_nn : 0 ≤ pStar := by positivity
  rw [psiThresh_of_lt_one m 𝒜 hq.2]
  have hB : BddBelow ((fun S : Finset X ↦ sSup ((fracCoverHalfThresh S) ''
      {w | IsQFracCover m 𝒜 q S w})) '' {S : Finset X | (S.card : ℝ) ≤ q * (m : ℝ)}) :=
    ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦
      hw ▸ fracCoverHalfThresh_nonneg _ w⟩
  refine (csInf_le hB ⟨∅, by simp [mul_nonneg hq.1 (Nat.cast_nonneg m)], rfl⟩).trans ?_
  refine Real.sSup_le (fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ ?_) hpStar_nn
  rw [fracCoverHalfThresh_def]; refine Real.sSup_le (fun p hp ↦ ?_) hpStar_nn
  by_contra hlt; push Not at hlt
  obtain ⟨hw_Icc, _, hw_cov⟩ := (isQFracCover_def m 𝒜 q ∅ w).mp hw
  have hen_mono : fracCoverEnergy ∅ w pStar ≤ fracCoverEnergy ∅ w p := by
    rw [fracCoverEnergy_def, fracCoverEnergy_def]
    exact Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpStar_nn hlt.le _) (hw_Icc T).1
  let 𝒜f : Finset (Finset X) := Finset.univ.filter (· ∈ 𝒜)
  have h𝒜f_card : 𝒜f.card = doubleFactOdd m := by
    rw [← Set.ncard_coe_finset, show (𝒜f : Set (Finset X)) = 𝒜 by ext A; simp [𝒜f],
      perfectMatchingFamily_ncard]
  have hM_pos : (0 : ℝ) < (doubleFactOdd m : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos m)
  have havg : (doubleFactOdd m : ℝ) ≤
      ∑ T : Finset X, w T * ((𝒜f.filter (fun A ↦ T ⊆ A)).card : ℝ) := by
    calc (doubleFactOdd m : ℝ) = ∑ _A ∈ 𝒜f, (1 : ℝ) := by
            rw [Finset.sum_const, h𝒜f_card, nsmul_eq_mul, mul_one]
      _ ≤ ∑ A ∈ 𝒜f, ∑ T ∈ A.powerset, w T := Finset.sum_le_sum fun A hA ↦
            hw_cov A (Finset.mem_filter.mp hA).2 (Finset.empty_subset A)
      _ = ∑ A ∈ 𝒜f, ∑ T : Finset X, if T ⊆ A then w T else 0 := Finset.sum_congr rfl fun A _ ↦ by
            rw [← Finset.sum_filter, show Finset.univ.filter (· ⊆ A) = A.powerset by ext; simp]
      _ = ∑ T : Finset X, w T * ((𝒜f.filter (fun A ↦ T ⊆ A)).card : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h1_le_avg : (1 : ℝ) ≤
      ∑ T : Finset X, w T * (((𝒜f.filter (fun A ↦ T ⊆ A)).card : ℝ) / (doubleFactOdd m : ℝ)) := by
    have hdiv := (div_le_div_iff_of_pos_right hM_pos).mpr havg
    rw [div_self hM_pos.ne', Finset.sum_div] at hdiv
    exact hdiv.trans_eq (Finset.sum_congr rfl fun T _ ↦ mul_div_assoc _ _ _)
  have hterm_le : ∀ T : Finset X,
      ((𝒜f.filter (fun A ↦ T ⊆ A)).card : ℝ) / (doubleFactOdd m : ℝ) ≤ pStar ^ (T \ ∅).card := by
    intro T; rw [Finset.sdiff_empty]
    by_cases hex : ∃ A₀ ∈ 𝒜, T ⊆ A₀
    · obtain ⟨A₀, hA₀, hTA₀⟩ := hex
      have hTm : T.card ≤ m :=
        (Finset.card_le_card hTA₀).trans_eq (perfectMatchingFamily_uniform m A₀ hA₀)
      have hcnt : (𝒜f.filter (fun A ↦ T ⊆ A)).card = doubleFactOdd (m - T.card) := by
        rw [← Set.ncard_coe_finset,
          show ((𝒜f.filter (fun A ↦ T ⊆ A) : Finset (Finset X)) : Set (Finset X)) =
            {A ∈ 𝒜 | T ⊆ A} by
              ext A; simp only [Finset.mem_coe, Finset.mem_filter, 𝒜f, Finset.mem_univ, true_and]
              exact Iff.rfl]
        exact ncard_extensions_of_subset_perfectMatching m hA₀ hTA₀
      rw [hcnt]; exact doubleFactOdd_sub_div_le_rpow_pow hm hTm
    · push Not at hex
      rw [show 𝒜f.filter (fun A ↦ T ⊆ A) = ∅ by
        ext A; simp only [Finset.mem_filter, 𝒜f, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; exact hex A, Finset.card_empty, Nat.cast_zero, zero_div]
      exact pow_nonneg hpStar_nn _
  have h1_le_en : (1 : ℝ) ≤ fracCoverEnergy ∅ w pStar := by
    rw [fracCoverEnergy_def]
    exact h1_le_avg.trans (Finset.sum_le_sum fun T _ ↦
      mul_le_mul_of_nonneg_left (hterm_le T) (hw_Icc T).1)
  linarith [hp.2]

/-- Exact non-asymptotic sandwich for the `q`-modified fractional expectation threshold of a
perfect matching on `2 * m` vertices (`m ≥ 1`, `q ∈ [0, 1)`):
`((2 * (2m - 1)!!) : ℝ) ^ (-1 / m) ≤ ψ_q ≤ ((2m - 1)!! : ℝ) ^ (-1 / m)`
(`non-sparse_iz.tex:458-486`). -/
theorem psiThresh_perfectMatching_bounds {m : ℕ} (hm : 1 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (2 * (doubleFactOdd m : ℝ)) ^ (-(1 : ℝ) / (m : ℝ)) ≤
        psiThresh m (perfectMatchingFamily m) q ∧
      psiThresh m (perfectMatchingFamily m) q ≤
        (doubleFactOdd m : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) :=
  ⟨psiThresh_perfectMatching_ge hm hq, psiThresh_perfectMatching_le hm hq⟩

/-! ### 4. Stirling Asymptotics: `ψ_q = (1 + o(1)) e / (2m)` and `ψ_q = Θ(1 / m)` -/

private lemma tendsto_doubleFactOdd_rpow_div :
    Filter.Tendsto
      (fun m : ℕ ↦ ((doubleFactOdd m : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) /
        (Real.exp 1 / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlog_stirling : Filter.Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log hpi_pos.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog_2m : Filter.Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (2 * m)))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    hlog_stirling.comp (Filter.tendsto_atTop.mpr fun b ↦
      Filter.eventually_atTop.mpr ⟨b, fun m hm ↦ by omega⟩)
  have hinv0 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiff_zero : Filter.Tendsto
      (fun m : ℕ ↦ (-(Real.log 2 / 2 +
        (Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Stirling.stirlingSeq m)))) *
        ((m : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ -(Real.log 2 / 2 +
          (Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Stirling.stirlingSeq m))))
        Filter.atTop (nhds (-(Real.log 2 / 2 + 0))) :=
      Filter.Tendsto.neg (tendsto_const_nhds.add (by simpa using hlog_2m.sub hlog_stirling))
    simpa using h1.mul hinv0
  have hexp_one : Filter.Tendsto
      (fun m : ℕ ↦ Real.exp ((-(Real.log 2 / 2 +
        (Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Stirling.stirlingSeq m)))) *
        ((m : ℝ)⁻¹)))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hdiff_zero
  refine hexp_one.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (doubleFactOdd m : ℝ) := Nat.cast_pos.mpr (doubleFactOdd_pos m)
  have hfact_id : (doubleFactOdd m : ℝ) * ((2 : ℝ) ^ m * (m.factorial : ℝ)) =
      ((2 * m).factorial : ℝ) := by exact_mod_cast doubleFactOdd_mul_two_pow_factorial m
  have hlog_M : Real.log (doubleFactOdd m : ℝ) =
      Real.log ((2 * m).factorial : ℝ) - (m : ℝ) * Real.log 2 - Real.log (m.factorial : ℝ) := by
    have h1 := congrArg Real.log hfact_id
    rw [Real.log_mul hM_pos.ne' (by positivity), Real.log_mul (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne', Real.log_pow] at h1
    linarith
  have hs1 := Stirling.log_stirlingSeq_formula m
  have hs2 := Stirling.log_stirlingSeq_formula (2 * m)
  rw [Nat.cast_mul, Nat.cast_two] at hs2
  have hlog2m_div : Real.log (2 * (m : ℝ) / Real.exp 1) =
      Real.log 2 + Real.log ((m : ℝ) / Real.exp 1) := by
    rw [mul_div_assoc, Real.log_mul two_ne_zero (by positivity)]
  have hlog4m : Real.log (2 * (2 * (m : ℝ))) = Real.log 2 + Real.log (2 * (m : ℝ)) :=
    Real.log_mul two_ne_zero h2m_pos.ne'
  have hlog_simp : Real.log (doubleFactOdd m : ℝ) =
      (m : ℝ) * Real.log (2 * (m : ℝ) / Real.exp 1) + Real.log 2 / 2 +
        (Real.log (Stirling.stirlingSeq (2 * m)) - Real.log (Stirling.stirlingSeq m)) := by
    rw [hlog2m_div, hlog4m] at hs2; rw [hlog2m_div]; linear_combination hlog_M - hs2 + hs1
  rw [Real.rpow_def_of_pos hM_pos,
    show Real.exp 1 / (2 * (m : ℝ)) = Real.exp (Real.log (Real.exp 1 / (2 * (m : ℝ)))) from
      (Real.exp_log (by positivity)).symm, ← Real.exp_sub]
  congr 1
  rw [hlog_simp, show Real.log (Real.exp 1 / (2 * (m : ℝ))) =
    -Real.log (2 * (m : ℝ) / Real.exp 1) by rw [← Real.log_inv, inv_div]]
  field_simp [hm_pos.ne']; ring

/-- **Main perfect-matching threshold asymptotic (`sec:gen_example`, `non-sparse_iz.tex:453,
496`)**: for every `q ∈ [0, 1)`, `ψ_q / (e / (2 * m)) → 1` as `m → ∞` (where `n = 2 * m` is the
vertex count). -/
theorem tendsto_psiThresh_perfectMatching_div {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto
      (fun m : ℕ ↦ psiThresh m (perfectMatchingFamily m) q / (Real.exp 1 / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
  have h2_tendsto : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))
      Filter.atTop (nhds 1) := by
    have hexp0 : Filter.Tendsto (fun m : ℕ ↦ -(1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
      have hinv0 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [neg_div] using hinv0.neg
    simpa only [Function.comp_def, Real.rpow_zero] using
      ((Real.continuousAt_const_rpow two_ne_zero).tendsto.comp hexp0)
  have hlow_lim : Filter.Tendsto
      (fun m : ℕ ↦ ((2 * (doubleFactOdd m : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) /
        (Real.exp 1 / (2 * (m : ℝ))))
      Filter.atTop (nhds 1) := by
    have hmul := h2_tendsto.mul tendsto_doubleFactOdd_rpow_div
    rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _), mul_div_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_doubleFactOdd_rpow_div ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_le_div_of_nonneg_right (psiThresh_perfectMatching_bounds hm hq).1 (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_le_div_of_nonneg_right (psiThresh_perfectMatching_bounds hm hq).2 (by positivity)

/-- Asymptotic equivalence `ψ_q ~[atTop] e / (2 * m)` for every `q ∈ [0, 1)`
(`non-sparse_iz.tex:453, 496`). -/
theorem isEquivalent_psiThresh_perfectMatching {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (fun m : ℕ ↦ psiThresh m (perfectMatchingFamily m) q) ~[Filter.atTop]
      (fun m : ℕ ↦ Real.exp 1 / (2 * (m : ℝ))) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact tendsto_psiThresh_perfectMatching_div hq
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    positivity

/-- Exact order `ψ_q = Θ(1 / m)` (equivalently `Θ(1 / (2m))`) for every `q ∈ [0, 1)`. -/
theorem isTheta_psiThresh_perfectMatching {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (fun m : ℕ ↦ psiThresh m (perfectMatchingFamily m) q) =Θ[Filter.atTop]
      (fun m : ℕ ↦ 1 / (m : ℝ)) := by
  have htheta := (isEquivalent_psiThresh_perfectMatching hq).isTheta
  rw [show (fun m : ℕ ↦ Real.exp 1 / (2 * (m : ℝ))) =
    fun m : ℕ ↦ (Real.exp 1 / 2) * (1 / (m : ℝ)) by ext m; ring] at htheta
  exact htheta.trans ((Asymptotics.isTheta_const_mul_left
    (by positivity : Real.exp 1 / 2 ≠ 0)).mpr Asymptotics.isTheta_rfl)

/-! ### 5. Minimax and Planted-Subgraph MMSE Phase-Transition Corollaries -/

/-- For the planted perfect matching on `Fin (2 * m)`, the minimax rate over all priors supported
on perfect matchings equals the planted-subgraph MMSE under the uniform prior
(`non-sparse_iz.tex:451`, `lem:unif-is-worst-case`). -/
theorem minimaxRate_perfectMatching_eq_mmse (m : ℕ) (p : unitInterval) :
    minimaxRate m (perfectMatchingFamily m) p =
      plantedSubgraphMMSE (2 * m) (perfectMatchingGraph m) p := by
  simpa [perfectMatchingFamily_def, perfectMatchingGraph_edgeSet_ncard] using
    lem_unif_is_worst_case (2 * m) (perfectMatchingGraph m) p

/-- **Subcritical recovery phase (`non-sparse_iz.tex:454`)**: if `p_m * (2 * m) → 0`
(`p = o(1 / n)`), then both `minimaxRate m (perfectMatchingFamily m) (p m) → 0` and
`plantedSubgraphMMSE (2 * m) (perfectMatchingGraph m) (p m) → 0`. -/
theorem tendsto_perfectMatching_subcritical (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun m : ℕ ↦ (p m : ℝ) * (2 * (m : ℝ))) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ minimaxRate m (perfectMatchingFamily m) (p m))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ plantedSubgraphMMSE (2 * m) (perfectMatchingGraph m) (p m))
        Filter.atTop (nhds 0) := by
  have hminimax : Filter.Tendsto (fun m : ℕ ↦ minimaxRate m (perfectMatchingFamily m) (p m))
      Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun m ↦
      ha.trans_le (minimaxRate_nonneg m (perfectMatchingFamily m) (p m)), fun b hb ↦ ?_⟩
    let q : ℝ := max (1 / 2) (1 - b / 2)
    have hq : q ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_trans (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    have hpsi_inv : Filter.Tendsto
        (fun m : ℕ ↦ (psiThresh m (perfectMatchingFamily m) q /
          (Real.exp 1 / (2 * (m : ℝ))))⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_psiThresh_perfectMatching_div hq).inv₀ one_ne_zero
    have hratio : Filter.Tendsto
        (fun m : ℕ ↦ (p m : ℝ) / psiThresh m (perfectMatchingFamily m) q)
        Filter.atTop (nhds 0) := by
      have hprod : Filter.Tendsto
          (fun m : ℕ ↦ ((p m : ℝ) * (2 * (m : ℝ))) * (Real.exp 1)⁻¹ *
            (psiThresh m (perfectMatchingFamily m) q / (Real.exp 1 / (2 * (m : ℝ))))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using (hp.mul_const (Real.exp 1)⁻¹).mul hpsi_inv
      refine hprod.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hψ_pos := psiThresh_pos_of_uniform hm (perfectMatchingFamily_nonempty m)
        (perfectMatchingFamily_uniform m) hq
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hm_pos.ne', hψ_pos.ne', he_ne]
    have hls := thm_gen_upper (fun m ↦ m) (Filter.eventually_gt_atTop 0)
      perfectMatchingFamily perfectMatchingFamily_nonempty perfectMatchingFamily_uniform hq
      p hratio
    have h1q_lt : 1 - q < b := by have := le_max_right (1 / 2) (1 - b / 2); linarith
    exact Filter.eventually_lt_of_limsup_lt (hls.trans_lt h1q_lt)
      ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
        minimaxRate_le_one m (perfectMatchingFamily_uniform m) (p m))⟩
  exact ⟨hminimax, by simpa only [minimaxRate_perfectMatching_eq_mmse] using hminimax⟩

/-- Explicit arbitrary-prior form of the subcritical phase (`non-sparse_iz.tex:454`): if
`p_m * (2 * m) → 0`, then `plantedSubsetMMSE → 0` for every sequence of probability priors `π m`
supported on `perfectMatchingFamily m`. -/
theorem tendsto_plantedSubsetMMSE_perfectMatching_of_subcritical (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun m : ℕ ↦ (p m : ℝ) * (2 * (m : ℝ))) Filter.atTop (nhds 0))
    (π : ∀ m, Measure (Finset (BooleanFunction.GraphEdge (Fin (2 * m)))))
    [∀ m, IsProbabilityMeasure (π m)]
    (hπ : ∀ m, ∀ᵐ A ∂(π m), A ∈ perfectMatchingFamily m) :
    Filter.Tendsto
      (fun m : ℕ ↦ plantedSubsetMMSE (BooleanFunction.GraphEdge (Fin (2 * m))) m (π m) (p m))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun m ↦ plantedSubsetMMSE_nonneg _ m (π m) (p m)) (fun m ↦ ?_)
    (tendsto_perfectMatching_subcritical p hp).1
  rw [minimaxRate_def]
  exact le_csSup ⟨1, fun _ ⟨π', _, hπ', hEq⟩ ↦ hEq ▸ plantedSubsetMMSE_le_one _
    (ae_card_of_uniform_prior (perfectMatchingFamily_uniform m) hπ') (p m)⟩
    ⟨π m, inferInstance, hπ m, rfl⟩

/-- **Supercritical impossibility phase (`non-sparse_iz.tex:455`)**: if `p_m * (2 * m) → +∞`
(`p = ω(1 / n)`), then both `minimaxRate m (perfectMatchingFamily m) (p m) → 1` and the
uniform-prior `plantedSubgraphMMSE (2 * m) (perfectMatchingGraph m) (p m) → 1`. -/
theorem tendsto_perfectMatching_supercritical (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun m : ℕ ↦ (p m : ℝ) * (2 * (m : ℝ))) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ ↦ minimaxRate m (perfectMatchingFamily m) (p m))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ plantedSubgraphMMSE (2 * m) (perfectMatchingGraph m) (p m))
        Filter.atTop (nhds 1) := by
  have hminimax : Filter.Tendsto (fun m : ℕ ↦ minimaxRate m (perfectMatchingFamily m) (p m))
      Filter.atTop (nhds 1) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun m ↦
      (minimaxRate_le_one m (perfectMatchingFamily_uniform m) (p m)).trans_lt hb⟩
    let q : ℝ := min (1 / 2) ((1 - a) / 2)
    have h1a : 0 < 1 - a := sub_pos.mpr ha
    have hq : q ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hpsi_inv : Filter.Tendsto
        (fun m : ℕ ↦ (Real.exp 1)⁻¹ *
          (psiThresh m (perfectMatchingFamily m) q / (Real.exp 1 / (2 * (m : ℝ))))⁻¹)
        Filter.atTop (nhds ((Real.exp 1)⁻¹)) := by
      simpa using (tendsto_const_nhds (x := (Real.exp 1)⁻¹)).mul
        ((tendsto_psiThresh_perfectMatching_div hq).inv₀ one_ne_zero)
    have hratio : Filter.Tendsto
        (fun m : ℕ ↦ (p m : ℝ) / psiThresh m (perfectMatchingFamily m) q)
        Filter.atTop Filter.atTop := by
      have hprod := Filter.Tendsto.atTop_mul_pos (inv_pos.mpr (Real.exp_pos 1)) hp hpsi_inv
      refine hprod.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hψ_pos := psiThresh_pos_of_uniform hm (perfectMatchingFamily_nonempty m)
        (perfectMatchingFamily_uniform m) hq
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hm_pos.ne', hψ_pos.ne', he_ne]
    have hli := thm_gen_lower (fun m ↦ m) (Filter.eventually_gt_atTop 0)
      perfectMatchingFamily perfectMatchingFamily_nonempty perfectMatchingFamily_uniform hq
      p hratio
    have ha_lt : a < 1 - q := by have := min_le_right (1 / 2) ((1 - a) / 2); linarith
    exact Filter.eventually_lt_of_lt_liminf (ha_lt.trans_le hli)
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
        minimaxRate_nonneg m (perfectMatchingFamily m) (p m))⟩
  exact ⟨hminimax, by simpa only [minimaxRate_perfectMatching_eq_mmse] using hminimax⟩

end Papers.arxiv_2503_15723
