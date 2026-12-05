module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11595.ForwardRootOrdering

import Mathlib.Topology.MetricSpace.Basic

/-!
# Subtree Pole Asymptotics and Lemma 2.9 Counterexample (`arXiv:2512.11595`)

Formalizes Lemma 2.8 (`\label{lem: subtree roots to -infty}`) and the explicit counterexample
disproving Lemma 2.9 (`\label{lem: subtree roots to zero}`) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`), proved
under standard Lean axioms.

## Main declarations

* `subtreeRightPath`, `forwardVertex_subtreeRightPath`, `forwardPhi1_iter_phi0_eq`,
  `natDegree_subtreeRightPath`, `subtreeRightPoles`, `subtreeRightPoles_interlace`:
  Closed-form polynomial numerator/denominator and pole interlacing along `[N, a₁, ..., aₖ]_x`.
* `subtreeRightPoles_zero_lt_neg`, `tendsto_subtreeRightPoles_zero`,
  `tendsto_subtreeRightPoles_succ`: Lemma 2.8 (`ŝ₀(N) < -N → -∞` and `ŝᵢ₊₁(N) → sᵢ` for all
  `i : Fin n`, generalizing the printed `i < n` display to `1 ≤ i ≤ n`).
* `twoRepeatPath`, `forwardVertex_twoRepeatPath_append`, `twoRepeat_den_pos_and_rat_mem_Icc`,
  `twoRepeat_largestPole_lt`, `not_tendsto_twoRepeat_largestPole_zero`,
  `lemma2_9_statement_false`, `lemma2_9_standing_hypotheses_nonvacuous`:
  Explicit counterexample, quantified refutation, and standing-hypothesis non-vacuity witness
  showing `(Φ₁ ∘ Φ₀)^N` keeps largest poles below `-1/6`, disproving Lemma 2.9.
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial Filter Set
open scoped Topology

/-! ### Lemma 2.8: Pole asymptotics for `[N, a₁, ..., aₖ]_x` as `N → ∞` -/

/-- Tree path realizing `Φ₁^{N-1}(Φ₀(forwardVertex w))`. -/
def subtreeRightPath (w : List Bool) (N : ℕ) : List Bool :=
  List.replicate (N - 1) true ++ false :: w

theorem subtreeRightPath_def :
    subtreeRightPath = fun w N ↦ List.replicate (N - 1) true ++ false :: w := by rfl

@[simp] theorem subtreeRightPath_apply (w : List Bool) (N : ℕ) :
    subtreeRightPath w N = List.replicate (N - 1) true ++ false :: w := by rfl

theorem forwardVertex_subtreeRightPath (w : List Bool) (N : ℕ) :
    forwardVertex (subtreeRightPath w N) = forwardPhi1^[N - 1] (forwardPhi0 (forwardVertex w)) := by
  rw [subtreeRightPath_apply]
  induction (N - 1) with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, forwardVertex_cons_true, ih,
      Function.iterate_succ_apply']

private theorem forwardPhi1_phi0_eq_of_snd_eval_ne_zero {pq : ℤ[X] × ℤ[X]}
    (hq0 : pq.2.eval 0 ≠ 0) :
    forwardPhi1 (forwardPhi0 pq) = (X * pq.2, (X + 1) * pq.2 + pq.1) := by
  rcases pq with ⟨p, q⟩; dsimp only at hq0 ⊢
  by_cases hp0 : p.eval 0 = 0
  · rw [forwardPhi0_of_eval_zero (pq := (p, q)) hp0,
      forwardPhi1_of_eval_ne_zero (pq := (q, q + p.divX)) hq0]
    refine Prod.ext rfl ?_
    calc X * (q + p.divX) + q = (X + 1) * q + X * p.divX := by ring
      _ = (X + 1) * q + p := by rw [X_mul_divX_eq_of_eval_zero hp0]
  · rw [forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0,
      forwardPhi1_of_eval_zero (pq := (X * q, X * q + p)) (by simp), divX_X_mul_int]
    exact Prod.ext rfl (by ring)

/-- Exact closed form for `Φ₁^{N-1}(Φ₀(forwardVertex w))` when `N ≥ 2`. -/
theorem forwardPhi1_iter_phi0_eq (w : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    forwardPhi1^[N - 1] (forwardPhi0 (forwardVertex w)) =
      (X * (forwardVertex w).2,
        (X + C ((N : ℤ) - 1)) * (forwardVertex w).2 + (forwardVertex w).1) := by
  obtain ⟨m, hm⟩ : ∃ m, N - 1 = m + 1 := ⟨N - 2, by omega⟩
  have hmN : (m : ℤ) + 1 = (N : ℤ) - 1 := by omega
  rw [hm, ← hmN]; clear hN hm hmN
  induction m with
  | zero =>
    simp only [Function.iterate_one, Nat.cast_zero, zero_add, C_1]
    exact forwardPhi1_phi0_eq_of_snd_eval_ne_zero (forwardVertex_props w).eval_snd_zero_pos.ne'
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
      forwardPhi1_of_eval_zero (pq := (X * (forwardVertex w).2,
        (X + C ((m : ℤ) + 1)) * (forwardVertex w).2 + (forwardVertex w).1)) (by simp),
      divX_X_mul_int]
    refine Prod.ext rfl ?_
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

theorem natDegree_subtreeRightPath (w : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    (forwardVertex (subtreeRightPath w N)).2.natDegree = (forwardVertex w).2.natDegree + 1 := by
  have hred := forwardVertex_props w
  have hredN := forwardVertex_props (subtreeRightPath w N)
  rw [forwardVertex_subtreeRightPath, forwardPhi1_iter_phi0_eq w hN] at hredN ⊢
  rw [← hredN.natDegree_eq]
  exact Polynomial.natDegree_X_mul hred.monic_snd.ne_zero

/-- Ordered `(n + 1)` poles of `Φ₁^{N-1}(Φ₀(forwardVertex w))` for `N ≥ 2`. -/
noncomputable def subtreeRightPoles (w : List Bool) (N : ℕ) (hN : 2 ≤ N) :
    Fin ((forwardVertex w).2.natDegree + 1) → ℝ :=
  fun i ↦ vertexPoles (subtreeRightPath w N)
    ⟨i.1, (natDegree_subtreeRightPath w hN).symm ▸ i.2⟩

theorem subtreeRightPoles_def (w : List Bool) (N : ℕ) (hN : 2 ≤ N) :
    subtreeRightPoles w N hN = fun i ↦ vertexPoles (subtreeRightPath w N)
      ⟨i.1, (natDegree_subtreeRightPath w hN).symm ▸ i.2⟩ := by rfl

@[simp] theorem subtreeRightPoles_apply (w : List Bool) (N : ℕ) (hN : 2 ≤ N)
    (i : Fin ((forwardVertex w).2.natDegree + 1)) :
    subtreeRightPoles w N hN i = vertexPoles (subtreeRightPath w N)
      ⟨i.1, (natDegree_subtreeRightPath w hN).symm ▸ i.2⟩ := by rfl

private theorem subtreeRight_roots_eq (w : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    ∀ i : Fin ((forwardVertex w).2.natDegree + 1),
      vertexRoots (subtreeRightPath w N) ⟨i.1, (natDegree_subtreeRightPath w hN).symm ▸ i.2⟩ =
        if hi : i.1 < (forwardVertex w).2.natDegree then vertexPoles w ⟨i.1, hi⟩ else 0 := by
  let w' := subtreeRightPath w N
  let n := (forwardVertex w).2.natDegree
  have hn := (forwardVertex_props w).one_le_natDegree
  have hdeg := natDegree_subtreeRightPath w hN
  have hP' := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w')).1
  have hQ := ((IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.1
  have hfst : (forwardVertex w').1 = X * (forwardVertex w).2 := by
    rw [show w' = subtreeRightPath w N from rfl, forwardVertex_subtreeRightPath,
      forwardPhi1_iter_phi0_eq w hN]
  let r_exp : Fin (n + 1) → ℝ := fun i ↦
    if hi : i.1 < n then vertexPoles w ⟨i.1, hi⟩ else 0
  have hr_mono : StrictMono r_exp := strictMono_of_step fun i hi ↦ by
    by_cases hi1 : i.1 + 1 < n
    · simp only [r_exp, show i.1 < n by omega, hi1, ↓reduceDIte]
      exact vertexPoles_strictMono w (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    · have hi0 : i.1 < n := by omega
      have hlt0 : vertexPoles w ⟨i.1, hi0⟩ < 0 := lt_of_lt_of_le
        (((IsAlternatingRootOrdering_iff _ _ _ _).mp
          (isAlternatingRootOrdering_vertexPoles_vertexRoots w)).2.2.2.1 ⟨i.1, hi0⟩)
        (nonpos_roots_forwardVertex w (Or.inl ((evalIntPoly_fst_eq_zero_iff w _).mpr
          ⟨⟨i.1, hi0⟩, rfl⟩)))
      simp [r_exp, hi0, hi1, hlt0]
  let r_act : Fin (n + 1) → ℝ := fun i ↦ vertexRoots w' ⟨i.1, hdeg.symm ▸ i.2⟩
  have hact_mono : StrictMono r_act := fun a b hab ↦
    vertexRoots_strictMono w' (Fin.mk_lt_mk.mpr hab)
  have hprod_eq : (∏ i : Fin (n + 1), (X - C (r_act i))) =
      ∏ i : Fin (n + 1), (X - C (r_exp i)) := by
    have h1 : (∏ i : Fin (n + 1), (X - C (r_act i))) =
        (forwardVertex w').1.map (Int.castRingHom ℝ) := by
      rw [hP']
      exact (Finset.prod_equiv (Fin.castOrderIso hdeg).toEquiv (by simp) (by simp [r_act])).symm
    have h2 : (forwardVertex w').1.map (Int.castRingHom ℝ) =
        ∏ i : Fin (n + 1), (X - C (r_exp i)) := by
      rw [hfst, Polynomial.map_mul, Polynomial.map_X, hQ, mul_comm]
      symm
      rw [Fin.prod_univ_castSucc]
      congr 1
      · exact Finset.prod_congr rfl fun i _ ↦ by simp [r_exp, Fin.castSucc]
      · simp [r_exp]
    exact h1.trans h2
  have himg : ∀ x : ℝ, (∃ i : Fin (n + 1), x = r_act i) ↔ ∃ i : Fin (n + 1), x = r_exp i := by
    intro x
    have hev : (∏ i : Fin (n + 1), (X - C (r_act i))).eval x = 0 ↔
        (∏ i : Fin (n + 1), (X - C (r_exp i))).eval x = 0 := by rw [hprod_eq]
    simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using hev
  exact congrFun (eq_of_strictMono_range_eq hact_mono hr_mono himg)

/-- Strict pole interlacing between `forwardVertex w` and `subtreeRightPath w N` for `N ≥ 2`. -/
theorem subtreeRightPoles_interlace (w : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    subtreeRightPoles w N hN 0 <
      vertexPoles w ⟨0, (forwardVertex_props w).one_le_natDegree⟩ ∧
    (∀ i : Fin (forwardVertex w).2.natDegree, (hi : i.1 + 1 < (forwardVertex w).2.natDegree) →
      vertexPoles w i < subtreeRightPoles w N hN ⟨i.1 + 1, by omega⟩ ∧
      subtreeRightPoles w N hN ⟨i.1 + 1, by omega⟩ < vertexPoles w ⟨i.1 + 1, hi⟩) ∧
    vertexPoles w ⟨(forwardVertex w).2.natDegree - 1,
      Nat.sub_lt (forwardVertex_props w).one_le_natDegree Nat.one_pos⟩ <
      subtreeRightPoles w N hN ⟨(forwardVertex w).2.natDegree, Nat.lt_succ_self _⟩ ∧
    subtreeRightPoles w N hN ⟨(forwardVertex w).2.natDegree, Nat.lt_succ_self _⟩ < 0 := by
  let n := (forwardVertex w).2.natDegree
  have hn := (forwardVertex_props w).one_le_natDegree
  have hdeg := natDegree_subtreeRightPath w hN
  obtain ⟨_, _, _, hsr, hrs, _⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots (subtreeRightPath w N))
  have hroots := subtreeRight_roots_eq w hN
  refine ⟨?_, fun i hi ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hr0 := hroots 0
    have hn0 : 0 < (forwardVertex w).2.natDegree := hn
    simp only [Fin.val_zero, hn0, ↓reduceDIte] at hr0
    change subtreeRightPoles w N hN 0 < _
    have hsr0 := hsr ⟨0, by omega⟩
    simpa [subtreeRightPoles_apply, hr0] using hsr0
  · have hri := hroots ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    rw [dite_eq_left i.2] at hri
    have hi_deg : i.1 < (forwardVertex (subtreeRightPath w N)).2.natDegree := by omega
    have hi_succ :
        (⟨i.1, hi_deg⟩ : Fin (forwardVertex (subtreeRightPath w N)).2.natDegree).1 + 1 <
          (forwardVertex (subtreeRightPath w N)).2.natDegree := by
      dsimp only; omega
    have hrsi := hrs ⟨i.1, hi_deg⟩ hi_succ
    dsimp only at hri hrsi
    simpa [subtreeRightPoles_apply, hri] using hrsi
  · have hri1 := hroots ⟨i.1 + 1, Nat.lt_succ_of_lt hi⟩
    rw [dite_eq_left hi] at hri1
    have hsri := hsr ⟨i.1 + 1, by omega⟩
    dsimp only at hri1 hsri
    simpa [subtreeRightPoles_apply, hri1] using hsri
  · have hr_last := hroots ⟨n - 1, by omega⟩
    rw [dite_eq_left (Nat.sub_lt hn Nat.one_pos)] at hr_last
    have hlast_deg : n - 1 < (forwardVertex (subtreeRightPath w N)).2.natDegree := by omega
    have hlast_succ :
        (⟨n - 1, hlast_deg⟩ : Fin (forwardVertex (subtreeRightPath w N)).2.natDegree).1 + 1 <
          (forwardVertex (subtreeRightPath w N)).2.natDegree := by
      dsimp only; omega
    have hrs_last := hrs ⟨n - 1, hlast_deg⟩ hlast_succ
    have heq_last :
        (⟨(⟨n - 1, hlast_deg⟩ :
            Fin (forwardVertex (subtreeRightPath w N)).2.natDegree).1 + 1, hlast_succ⟩ :
          Fin (forwardVertex (subtreeRightPath w N)).2.natDegree) =
        ⟨(forwardVertex w).2.natDegree, hdeg.symm ▸ Nat.lt_succ_self _⟩ := by
      ext; dsimp only [n]; omega
    rw [heq_last] at hrs_last
    dsimp only at hr_last hrs_last
    simpa [subtreeRightPoles_apply, hr_last] using hrs_last
  · have hr_n := hroots ⟨n, Nat.lt_succ_self n⟩
    rw [dite_eq_right (lt_irrefl n)] at hr_n
    have hsr_n := hsr ⟨n, by omega⟩
    dsimp only at hr_n hsr_n
    simpa [subtreeRightPoles_apply, hr_n] using hsr_n

private theorem evalIntPoly_subtreeRightPath_snd (w : List Bool) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    evalIntPoly (forwardVertex (subtreeRightPath w N)).2 x =
      (x + (N : ℝ) - 1) * evalIntPoly (forwardVertex w).2 x +
        evalIntPoly (forwardVertex w).1 x := by
  rw [forwardVertex_subtreeRightPath, forwardPhi1_iter_phi0_eq w hN]
  simp only [evalIntPoly_add, evalIntPoly_mul, evalIntPoly_X, evalIntPoly_C, Int.cast_sub,
    Int.cast_natCast, Int.cast_one]
  ring

private theorem one_lt_prod_of_one_lt {m : ℕ} (hm : 1 ≤ m) {f : Fin m → ℝ}
    (hf : ∀ i : Fin m, 1 < f i) : 1 < ∏ i : Fin m, f i := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]; exact hf 0
    · have h1 := hf 0
      have h2 := ih hk (fun i ↦ hf i.succ)
      nlinarith

/-- Lemma 2.8(leftmost pole): `ŝ₀(N) < -N` for all `N ≥ 2`. -/
theorem subtreeRightPoles_zero_lt_neg (w : List Bool) {N : ℕ} (hN : 2 ≤ N) :
    subtreeRightPoles w N hN 0 < -(N : ℝ) := by
  let x := subtreeRightPoles w N hN 0
  have hx_root : evalIntPoly (forwardVertex (subtreeRightPath w N)).2 x = 0 := by
    dsimp only [x]; rw [subtreeRightPoles_apply, evalIntPoly_snd_eq_zero_iff]; exact ⟨_, rfl⟩
  rw [evalIntPoly_subtreeRightPath_snd w hN x] at hx_root
  have hx_lt_s0 := (subtreeRightPoles_interlace w hN).1
  obtain ⟨_, _, _, hsr, _, _⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp
    (isAlternatingRootOrdering_vertexPoles_vertexRoots w)
  have hQx : evalIntPoly (forwardVertex w).2 x ≠ 0 := by
    intro h0
    rw [evalIntPoly_snd_eq_zero_iff] at h0
    rcases h0 with ⟨i, hi⟩
    have hmon := (vertexPoles_strictMono w).monotone
      (show (⟨0, (forwardVertex_props w).one_le_natDegree⟩ : Fin (forwardVertex w).2.natDegree) ≤ i
        from Fin.le_def.mpr (Nat.zero_le i.1))
    linarith [hmon, hx_lt_s0, hi]
  have hv_gt_one : 1 < evalForwardTree x w := by
    rw [evalForwardTree_eq_prod_div]
    refine one_lt_prod_of_one_lt (forwardVertex_props w).one_le_natDegree fun i ↦ ?_
    have hsi : x < vertexPoles w i := lt_of_lt_of_le hx_lt_s0
      ((vertexPoles_strictMono w).monotone
        (show (⟨0, (forwardVertex_props w).one_le_natDegree⟩ :
          Fin (forwardVertex w).2.natDegree) ≤ i from Fin.le_def.mpr (Nat.zero_le i.1)))
    rw [lt_div_iff_of_neg (by linarith)]; linarith [hsr i]
  have hv_eq : evalForwardTree x w = -(x + (N : ℝ) - 1) := by
    rw [evalForwardTree_apply, evalIntRat_apply]; field_simp [hQx]; linarith [hx_root]
  linarith [hv_gt_one, hv_eq]

/-- Lemma 2.8(leftmost pole limit): `ŝ₀(N) → -∞` as `N → ∞`. -/
theorem tendsto_subtreeRightPoles_zero (w : List Bool) :
    Tendsto (fun k : ℕ ↦ subtreeRightPoles w (k + 2) (by omega) 0) atTop atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro M
  obtain ⟨K, hK⟩ := exists_nat_gt (-M)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlt := subtreeRightPoles_zero_lt_neg w (N := k + 2) (by omega)
  have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hlt; linarith

/-- Lemma 2.8(all remaining poles): for EVERY `i : Fin n` (covering all `1 ≤ i ≤ n` in the
paper's reverse notation), `ŝ_{i+1}(N) → sᵢ` as `N → ∞`. -/
theorem tendsto_subtreeRightPoles_succ (w : List Bool)
    (i : Fin (forwardVertex w).2.natDegree) :
    Tendsto
      (fun k : ℕ ↦ subtreeRightPoles w (k + 2) (by omega) ⟨i.1 + 1, by omega⟩)
      atTop (𝓝 (vertexPoles w i)) := by
  let n := (forwardVertex w).2.natDegree
  have hn := (forwardVertex_props w).one_le_natDegree
  have hord := isAlternatingRootOrdering_vertexPoles_vertexRoots w
  obtain ⟨hP, hQ, _, hsr, hrs, hr_last⟩ := (IsAlternatingRootOrdering_iff _ _ _ _).mp hord
  let upper : ℝ := if hi : i.1 + 1 < n then vertexPoles w ⟨i.1 + 1, hi⟩ else 0
  have hsi_lt_upper : vertexPoles w i < upper := by
    by_cases hi : i.1 + 1 < n
    · dsimp only [upper]; rw [dite_eq_left hi]
      exact vertexPoles_strictMono w (Fin.lt_def.mpr (by dsimp only; omega) : i < ⟨i.1 + 1, hi⟩)
    · have hle := (vertexRoots_strictMono w).monotone
        (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
      dsimp only [upper]; rw [dite_eq_right hi]
      exact lt_of_lt_of_le (hsr i) (le_trans hle hr_last)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) ((upper - vertexPoles w i) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hsi_lt_upper))
  let x₀ : ℝ := vertexPoles w i + δ
  have hx₀_gt : vertexPoles w i < x₀ := by linarith
  have hx₀_lt_upper : x₀ < upper := by
    linarith [min_le_right (ε / 2) ((upper - vertexPoles w i) / 2)]
  have hQx₀_ne : evalIntPoly (forwardVertex w).2 x₀ ≠ 0 := by
    intro h0
    rw [evalIntPoly_snd_eq_zero_iff] at h0
    rcases h0 with ⟨j, hj⟩
    rcases lt_or_ge i.1 j.1 with hij | hji
    · have hi1 : i.1 + 1 < n := Nat.lt_of_le_of_lt hij j.2
      have hup : upper ≤ vertexPoles w j := by
        simpa [upper, hi1] using (vertexPoles_strictMono w).monotone
          (show (⟨i.1 + 1, hi1⟩ : Fin n) ≤ j from Fin.le_def.mpr hij)
      linarith [hx₀_lt_upper]
    · linarith [(vertexPoles_strictMono w).monotone
        (show j ≤ i from Fin.le_def.mpr hji), hx₀_gt]
  have hsign_s : 0 < (-1 : ℝ) ^ (n - i.1) * evalIntPoly (forwardVertex w).1 (vertexPoles w i) := by
    rw [evalIntPoly_apply]
    exact eval_prod_sign_at_s (vertexPoles_strictMono w) (vertexRoots_strictMono w) hsr hrs hP i
  have hsign_Qx₀ : 0 < (-1 : ℝ) ^ (n - 1 - i.1) * evalIntPoly (forwardVertex w).2 x₀ := by
    rw [evalIntPoly_snd_eq_prod_sub]
    refine pos_neg_one_pow_mul_prod (n - 1 - i.1) (by omega) (fun m ↦ x₀ - vertexPoles w m) ?_ ?_
    · intro m hm
      have hm_le := (vertexPoles_strictMono w).monotone
        (show m ≤ i from Fin.le_def.mpr (by omega))
      linarith [hm_le, hx₀_gt]
    · intro m hm
      have hi1 : i.1 + 1 < n := by omega
      have hm_ge := (vertexPoles_strictMono w).monotone
        (show (⟨i.1 + 1, hi1⟩ : Fin n) ≤ m from Fin.le_def.mpr (by dsimp only; omega))
      have hup : upper ≤ vertexPoles w m := by simpa [upper, hi1] using hm_ge
      linarith [hx₀_lt_upper]
  let B : ℝ := 1 - x₀ - evalIntPoly (forwardVertex w).1 x₀ / evalIntPoly (forwardVertex w).2 x₀
  obtain ⟨K, hK⟩ := exists_nat_gt B
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  let N := k + 2
  have hN : 2 ≤ N := by omega
  let QN := ((forwardVertex (subtreeRightPath w N)).2).map (Int.castRingHom ℝ)
  have hQN_s : QN.eval (vertexPoles w i) = evalIntPoly (forwardVertex w).1 (vertexPoles w i) := by
    dsimp only [QN]
    rw [← evalIntPoly_apply, evalIntPoly_subtreeRightPath_snd w hN,
      (evalIntPoly_snd_eq_zero_iff w _).mpr ⟨i, rfl⟩, mul_zero, zero_add]
  have hQN_x₀ : 0 < (-1 : ℝ) ^ (n - 1 - i.1) * QN.eval x₀ := by
    dsimp only [QN]
    rw [← evalIntPoly_apply, evalIntPoly_subtreeRightPath_snd w hN]
    have hK_le : B < (N : ℝ) := by
      have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hcast : (N : ℝ) = (k : ℝ) + 2 := by push_cast [N]; ring
      linarith
    have hpos_fac : 0 < x₀ + (N : ℝ) - 1 +
        evalIntPoly (forwardVertex w).1 x₀ / evalIntPoly (forwardVertex w).2 x₀ := by
      dsimp [B] at hK_le; linarith
    have heq : (x₀ + (N : ℝ) - 1) * evalIntPoly (forwardVertex w).2 x₀ +
          evalIntPoly (forwardVertex w).1 x₀ =
        (x₀ + (N : ℝ) - 1 + evalIntPoly (forwardVertex w).1 x₀ /
          evalIntPoly (forwardVertex w).2 x₀) * evalIntPoly (forwardVertex w).2 x₀ := by
      field_simp [hQx₀_ne]
    rw [heq]
    nlinarith [mul_pos hpos_fac hsign_Qx₀]
  have hmul_neg : QN.eval (vertexPoles w i) * QN.eval x₀ < 0 := by
    rw [hQN_s]
    have h1 := hsign_s
    rw [show n - i.1 = (n - 1 - i.1) + 1 from by omega] at h1
    exact mul_neg_of_pow_sign_pos h1 hQN_x₀
  obtain ⟨c, hc_mem, hc_eval⟩ := exists_root_Ioo_of_mul_neg QN hx₀_gt hmul_neg
  obtain ⟨j, hj⟩ := (evalIntPoly_snd_eq_zero_iff (subtreeRightPath w N) c).mp
    (by simpa [QN, evalIntPoly_apply] using hc_eval)
  let j' : Fin (n + 1) := ⟨j.1, (natDegree_subtreeRightPath w hN) ▸ j.2⟩
  have hj_eq : subtreeRightPoles w N hN j' = c := by simp [subtreeRightPoles_apply, j', hj]
  have hj'_eq : j' = ⟨i.1 + 1, by omega⟩ := by
    have hint := subtreeRightPoles_interlace w hN
    rcases lt_trichotomy j'.1 (i.1 + 1) with hj_lt | hj_eq' | hj_gt
    · have hs_lt : subtreeRightPoles w N hN j' < vertexPoles w i := by
        by_cases hj0 : j'.1 = 0
        · rw [show j' = 0 from Fin.ext hj0]
          exact lt_of_lt_of_le hint.1
            ((vertexPoles_strictMono w).monotone
              (show (⟨0, hn⟩ : Fin n) ≤ i from Fin.le_def.mpr (Nat.zero_le _)))
        · have hj_pred_lt : j'.1 - 1 + 1 < n := by omega
          have hmid := (hint.2.1 ⟨j'.1 - 1, by omega⟩ hj_pred_lt).2
          have hcast : (⟨(⟨j'.1 - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ : Fin (n + 1)) = j' := by
            ext; dsimp only; omega
          rw [hcast] at hmid
          have hle_i : vertexPoles w ⟨j'.1 - 1 + 1, hj_pred_lt⟩ ≤ vertexPoles w i :=
            (vertexPoles_strictMono w).monotone
              (show (⟨j'.1 - 1 + 1, hj_pred_lt⟩ : Fin n) ≤ i from
                Fin.le_def.mpr (by dsimp only; omega))
          exact lt_of_lt_of_le hmid hle_i
      linarith [hc_mem.1, hj_eq]
    · exact Fin.ext hj_eq'
    · have hi1 : i.1 + 1 < n := by omega
      have hle_j : subtreeRightPoles w N hN ⟨i.1 + 2, by omega⟩ ≤
          subtreeRightPoles w N hN j' :=
        (vertexPoles_strictMono (subtreeRightPath w N)).monotone
          (show (⟨i.1 + 2, (natDegree_subtreeRightPath w hN).symm ▸ (by omega)⟩ :
              Fin (forwardVertex (subtreeRightPath w N)).2.natDegree) ≤
            ⟨j'.1, (natDegree_subtreeRightPath w hN).symm ▸ j'.2⟩ from Fin.le_def.mpr hj_gt)
      have hgt_up : upper < subtreeRightPoles w N hN ⟨i.1 + 2, by omega⟩ := by
        simp only [upper, hi1, ↓reduceDIte]
        by_cases hi2 : i.1 + 2 < n
        · exact (hint.2.1 ⟨i.1 + 1, hi1⟩ hi2).1
        · have hi1_eq : i.1 + 1 = n - 1 := by omega
          have heq1 : (⟨i.1 + 1, hi1⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
            ext; exact hi1_eq
          have heq2 : (⟨i.1 + 2, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
            ext; dsimp only; omega
          rw [heq1, heq2]; exact hint.2.2.1
      linarith [hc_mem.2, hx₀_lt_upper, hle_j, hgt_up, hj_eq]
  rw [← hj'_eq, hj_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
  linarith [hc_mem.2, min_le_left (ε / 2) ((upper - vertexPoles w i) / 2)]

/-! ### Lemma 2.9 Erratum Counterexample: `(Φ₁ ∘ Φ₀)^N (forwardRoot)` stays bounded below `-1/6` -/

/-- Binary path realizing `(Φ₁ ∘ Φ₀)^N (forwardRoot) = [2, ..., 2]_x`. -/
def twoRepeatPath : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: twoRepeatPath k

theorem twoRepeatPath_def :
    twoRepeatPath = fun N ↦ match N with
      | 0 => []
      | k + 1 => true :: false :: twoRepeatPath k := by
  funext N; cases N <;> rfl

@[simp] theorem twoRepeatPath_zero : twoRepeatPath 0 = [] := by rfl
@[simp] theorem twoRepeatPath_succ (k : ℕ) :
    twoRepeatPath (k + 1) = true :: false :: twoRepeatPath k := by rfl

theorem forwardVertex_twoRepeatPath (N : ℕ) :
    forwardVertex (twoRepeatPath N) = (forwardPhi1 ∘ forwardPhi0)^[N] forwardRoot := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [twoRepeatPath_succ, forwardVertex_cons_true, forwardVertex_cons_false, ih,
      Function.iterate_succ_apply']
    rfl

theorem natDegree_twoRepeatPath (N : ℕ) :
    (forwardVertex (twoRepeatPath N)).2.natDegree = N + 1 := by
  induction N with
  | zero => simp [forwardRoot_snd]
  | succ k ih =>
    have hred := forwardVertex_props (twoRepeatPath k)
    have hred1 := forwardVertex_props (twoRepeatPath (k + 1))
    have hstep := forwardPhi1_phi0_eq_of_snd_eval_ne_zero hred.eval_snd_zero_pos.ne'
    have hfv : forwardVertex (twoRepeatPath (k + 1)) =
        forwardPhi1 (forwardPhi0 (forwardVertex (twoRepeatPath k))) := by
      simp [twoRepeatPath_succ]
    rw [hfv, hstep] at hred1
    rw [hfv, hstep, ← ih, ← hred1.natDegree_eq]
    exact Polynomial.natDegree_X_mul hred.monic_snd.ne_zero

/-- Explicit counterexample to Lemma 2.9 (`\label{lem: subtree roots to zero}`): on `[-1/6, 0]`,
the denominator of `(Φ₁ ∘ Φ₀)^N (x / (x + 1))` remains strictly positive (`≥ (5/6) * (1/2)^N`)
and the rational function stays in `[-1/3, 0]`. -/
theorem twoRepeat_den_pos_and_rat_mem_Icc (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 / 6 : ℝ) 0) :
    (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ N ≤
        evalIntPoly ((forwardPhi1 ∘ forwardPhi0)^[N] forwardRoot).2 x ∧
      0 < evalIntPoly ((forwardPhi1 ∘ forwardPhi0)^[N] forwardRoot).2 x ∧
      evalIntRat ((forwardPhi1 ∘ forwardPhi0)^[N] forwardRoot) x ∈ Set.Icc (-1 / 3 : ℝ) 0 := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  induction N with
  | zero =>
    have hpos : 0 < x + 1 := by linarith
    have hrat_lo : -1 / 3 ≤ x / (x + 1) := by rw [le_div_iff₀ hpos]; linarith
    simpa [evalIntRat_apply, forwardRoot_fst, forwardRoot_snd] using
      ⟨by linarith, hpos, hrat_lo, div_nonpos_of_nonpos_of_nonneg hx_hi hpos.le⟩
  | succ k ih =>
    obtain ⟨hqk_lb, hqk_pos, hrat_lo, hrat_hi⟩ := ih
    let pq := (forwardPhi1 ∘ forwardPhi0)^[k] forwardRoot
    have hq_ne : pq.2.eval 0 ≠ 0 := by
      rw [show pq = forwardVertex (twoRepeatPath k) from (forwardVertex_twoRepeatPath k).symm]
      exact (forwardVertex_props (twoRepeatPath k)).eval_snd_zero_pos.ne'
    have hstep : (forwardPhi1 ∘ forwardPhi0)^[k + 1] forwardRoot =
        (X * pq.2, (X + 1) * pq.2 + pq.1) := by
      rw [Function.iterate_succ_apply', Function.comp_apply]
      exact forwardPhi1_phi0_eq_of_snd_eval_ne_zero hq_ne
    rw [hstep]
    have hp_lo : (-1 / 3 : ℝ) * evalIntPoly pq.2 x ≤ evalIntPoly pq.1 x := by
      rwa [evalIntRat_apply, le_div_iff₀ hqk_pos] at hrat_lo
    have hp_hi : evalIntPoly pq.1 x ≤ 0 := by
      have hdiv : evalIntPoly pq.1 x / evalIntPoly pq.2 x ≤ 0 := by
        simpa [evalIntRat_apply] using hrat_hi
      have hmul := mul_le_mul_of_nonneg_right hdiv hqk_pos.le
      rwa [div_mul_cancel₀ _ hqk_pos.ne', zero_mul] at hmul
    have hq_next : (1 / 2 : ℝ) * evalIntPoly pq.2 x ≤
        evalIntPoly ((X + 1) * pq.2 + pq.1) x := by
      simp only [evalIntPoly_add, evalIntPoly_mul, evalIntPoly_X, evalIntPoly_one]
      have hx1 : (5 / 6 : ℝ) * evalIntPoly pq.2 x ≤ (x + 1) * evalIntPoly pq.2 x :=
        mul_le_mul_of_nonneg_right (by linarith) hqk_pos.le
      linarith
    have hq_lb' : (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤
        evalIntPoly ((X + 1) * pq.2 + pq.1) x := by
      have : (5 / 6 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) =
          (1 / 2 : ℝ) * ((5 / 6 : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
      linarith [hqk_lb, hq_next]
    have hq_pos' : 0 < evalIntPoly ((X + 1) * pq.2 + pq.1) x :=
      lt_of_lt_of_le (by positivity) hq_lb'
    have hrat_lo' : -1 / 3 ≤ evalIntRat (X * pq.2, (X + 1) * pq.2 + pq.1) x := by
      rw [evalIntRat_apply, le_div_iff₀ hq_pos', evalIntPoly_mul, evalIntPoly_X]
      have h2 : (-1 / 6 : ℝ) * evalIntPoly pq.2 x ≤ x * evalIntPoly pq.2 x :=
        mul_le_mul_of_nonneg_right hx_lo hqk_pos.le
      linarith [hq_next]
    have hrat_hi' : evalIntRat (X * pq.2, (X + 1) * pq.2 + pq.1) x ≤ 0 := by
      rw [evalIntRat_apply, evalIntPoly_mul, evalIntPoly_X]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx_hi hqk_pos.le)
        hq_pos'.le
    exact ⟨hq_lb', hq_pos', hrat_lo', hrat_hi'⟩

/-- Every real pole of `(Φ₁ ∘ Φ₀)^N (forwardRoot)` lies strictly below `-1/6`. -/
theorem twoRepeat_all_poles_lt (N : ℕ) {s : ℝ}
    (hs : evalIntPoly ((forwardPhi1 ∘ forwardPhi0)^[N] forwardRoot).2 s = 0) : s < -1 / 6 := by
  by_contra hge
  have hs_le : s ≤ 0 := by
    rw [← forwardVertex_twoRepeatPath] at hs
    exact nonpos_roots_forwardVertex (twoRepeatPath N) (Or.inr hs)
  linarith [(twoRepeat_den_pos_and_rat_mem_Icc N ⟨le_of_not_gt hge, hs_le⟩).2.1]

/-- The largest pole of `(Φ₁ ∘ Φ₀)^N (forwardRoot)` stays strictly below `-1/6` for all `N`. -/
theorem twoRepeat_largestPole_lt (N : ℕ) :
    vertexPoles (twoRepeatPath N)
      ⟨(forwardVertex (twoRepeatPath N)).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props (twoRepeatPath N)).one_le_natDegree Nat.one_pos⟩ <
      -1 / 6 := by
  refine twoRepeat_all_poles_lt N ?_
  rw [← forwardVertex_twoRepeatPath, evalIntPoly_snd_eq_zero_iff]
  exact ⟨_, rfl⟩

/-- Explicit counterexample disproving Lemma 2.9 (`\label{lem: subtree roots to zero}`): the
largest pole of `(Φ₁ ∘ Φ₀)^N (x / (x + 1))` never converges to `0`. -/
theorem not_tendsto_twoRepeat_largestPole_zero :
    ¬ Tendsto (fun N : ℕ ↦ vertexPoles (twoRepeatPath N)
      ⟨(forwardVertex (twoRepeatPath N)).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props (twoRepeatPath N)).one_le_natDegree Nat.one_pos⟩)
      atTop (𝓝 0) := by
  intro htend
  obtain ⟨N, hN⟩ := (htend.eventually (eventually_gt_nhds (by norm_num : (-1 / 6 : ℝ) < 0))).exists
  exact absurd hN (not_lt.mpr (twoRepeat_largestPole_lt N).le)

/-- Prepending `twoRepeatPath N` to a binary path `w` realizes `(Φ₁ ∘ Φ₀)^N (forwardVertex w)`. -/
theorem forwardVertex_twoRepeatPath_append (N : ℕ) (w : List Bool) :
    forwardVertex (twoRepeatPath N ++ w) =
      (forwardPhi1 ∘ forwardPhi0)^[N] (forwardVertex w) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [twoRepeatPath_succ, List.cons_append, List.cons_append, forwardVertex_cons_true,
      forwardVertex_cons_false, ih, Function.iterate_succ_apply']
    rfl

private theorem twoRepeatPath_append_one (N : ℕ) :
    twoRepeatPath N ++ [true, false] = twoRepeatPath (N + 1) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [twoRepeatPath_succ k, List.cons_append, List.cons_append, ih, ← twoRepeatPath_succ]

private theorem largestPole_congr {w₁ w₂ : List Bool} (hw : w₁ = w₂) :
    vertexPoles w₁
        ⟨(forwardVertex w₁).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w₁).one_le_natDegree Nat.one_pos⟩ =
      vertexPoles w₂
        ⟨(forwardVertex w₂).2.natDegree - 1,
          Nat.sub_lt (forwardVertex_props w₂).one_le_natDegree Nat.one_pos⟩ := by
  subst hw; rfl

/-- Direct refutation of the universally quantified Lemma 2.9
(`\label{lem: subtree roots to zero}`, `FirstDraft.tex:668-670`): it is false that for every
vertex `w : List Bool`, the largest pole of `(Φ₁ ∘ Φ₀)^N (forwardVertex w)` converges to `0` as
`N → ∞`. -/
theorem lemma2_9_statement_false :
    ¬ (∀ w : List Bool,
      Tendsto (fun N : ℕ ↦
        vertexPoles (twoRepeatPath N ++ w)
          ⟨(forwardVertex (twoRepeatPath N ++ w)).2.natDegree - 1,
            Nat.sub_lt (forwardVertex_props (twoRepeatPath N ++ w)).one_le_natDegree
              Nat.one_pos⟩)
        atTop (𝓝 0)) := by
  intro h
  have hnil : Tendsto (fun N : ℕ ↦ vertexPoles (twoRepeatPath N)
      ⟨(forwardVertex (twoRepeatPath N)).2.natDegree - 1,
        Nat.sub_lt (forwardVertex_props (twoRepeatPath N)).one_le_natDegree Nat.one_pos⟩)
      atTop (𝓝 0) :=
    (h []).congr fun N ↦ largestPole_congr (List.append_nil (twoRepeatPath N))
  exact not_tendsto_twoRepeat_largestPole_zero hnil

/-- Non-vacuity of all Section 1–2.3 standing hypotheses on the Lemma 2.9 counterexample
witnesses (`FirstDraft.tex:432-489, 668-670`): both `[2]_x = forwardVertex []` and the degree-`2`
length-`2` vertex `[2, 2]_x = forwardVertex [true, false]` simultaneously satisfy `p(0) = 0`,
`IsReducedFareyPair`, `IsFareyWronskianPair`, `IsAlternatingRootOrdering`, and `v(x) ∈ (0, 1)` for
`x > 0`, while `(Φ₁ ∘ Φ₀)^N` keeps their largest poles strictly below `-1 / 6` for every `N`. -/
theorem lemma2_9_standing_hypotheses_nonvacuous :
    (forwardVertex [] = forwardBracket [2] ∧
      (forwardVertex []).1.eval 0 = 0 ∧
      1 ≤ (forwardVertex []).2.natDegree ∧
      IsReducedFareyPair (forwardVertex []) ∧
      IsFareyWronskianPair (forwardVertex []) ∧
      IsAlternatingRootOrdering (forwardVertex_props []).one_le_natDegree
        (forwardVertex []) (vertexPoles []) (vertexRoots []) ∧
      (∀ x : ℝ, 0 < x → evalForwardTree x [] ∈ Set.Ioo 0 1)) ∧
    (forwardVertex [true, false] = forwardBracket [2, 2] ∧
      (forwardVertex [true, false]).1.eval 0 = 0 ∧
      2 ≤ (forwardVertex [true, false]).2.natDegree ∧
      IsReducedFareyPair (forwardVertex [true, false]) ∧
      IsFareyWronskianPair (forwardVertex [true, false]) ∧
      IsAlternatingRootOrdering (forwardVertex_props [true, false]).one_le_natDegree
        (forwardVertex [true, false])
        (vertexPoles [true, false]) (vertexRoots [true, false]) ∧
      (∀ x : ℝ, 0 < x → evalForwardTree x [true, false] ∈ Set.Ioo 0 1) ∧
      ∀ N : ℕ,
        vertexPoles (twoRepeatPath N ++ [true, false])
          ⟨(forwardVertex (twoRepeatPath N ++ [true, false])).2.natDegree - 1,
            Nat.sub_lt
              (forwardVertex_props (twoRepeatPath N ++ [true, false])).one_le_natDegree
              Nat.one_pos⟩ < -1 / 6) := by
  have h22 : forwardVertex [true, false] = forwardBracket [2, 2] := by
    rw [forwardBracket_cons_cons, forwardBracket_two]
    simp
  have hdeg22 : (forwardVertex [true, false]).2.natDegree = 2 := by
    simpa [twoRepeatPath] using natDegree_twoRepeatPath 1
  have hp0_22 : (forwardVertex [true, false]).1.eval 0 = 0 := by
    have hstep := forwardPhi1_phi0_eq_of_snd_eval_ne_zero
      (forwardVertex_props []).eval_snd_zero_pos.ne'
    have hv : forwardVertex [true, false] = forwardPhi1 (forwardPhi0 (forwardVertex [])) := by simp
    rw [hv, hstep]
    simp
  refine ⟨⟨forwardVertex_nil.trans forwardBracket_two.symm, by simp [forwardRoot_fst],
      (forwardVertex_props []).one_le_natDegree, forwardVertex_props [],
      forwardVertex_wronskian [], isAlternatingRootOrdering_vertexPoles_vertexRoots [],
      fun x hx ↦ evalForwardTree_mem_Ioo hx []⟩,
    ⟨h22, hp0_22, by omega, forwardVertex_props [true, false],
      forwardVertex_wronskian [true, false],
      isAlternatingRootOrdering_vertexPoles_vertexRoots [true, false],
      fun x hx ↦ evalForwardTree_mem_Ioo hx [true, false], fun N ↦ ?_⟩⟩
  rw [largestPole_congr (twoRepeatPath_append_one N)]
  exact twoRepeat_largestPole_lt (N + 1)

end Papers.arxiv_2512_11595
