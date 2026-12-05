module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_21039.Appendix
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.DynamicKKT
public import Papers.arxiv_2503_21039.GeodesicWardrop
public import Papers.arxiv_2503_21039.TimeExtended
public import Papers.arxiv_2503_21039.TwoRoads
public import Papers.arxiv_2503_21039.TwoRoadsLocal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_21039.Poincare
import Papers.arxiv_2503_21039.Smirnov

/-!
# Two-Road Quadratic KKT Characterization, Wardrop Link, and Coordinate Descent

Completion of Section 5.2 (`arXiv:2503.21039v1`, lines 2648–2782) of Chang-Lara and Zapeta-Tzul,
"A dynamic model of congestion", proved under standard Lean axioms. Establishes the repaired
Euler–Lagrange KKT equivalence `eq:eq_2roads2`, existence and uniqueness of minimizers for
`|\gamma| < 1`, coordinate-wise marginal convexity/optimality, efficient Wardrop equilibrium
construction on `depositDigraph twoRoadDigraph T` and `timeDigraph twoRoadDigraph T`, and the
monotone energy-decreasing coordinate descent step (`alg:2roads`) with boundary complementarity
for `\gamma > 1`.

## Main declarations

- `twoRoadQuad_kkt_iff`, `twoRoadQuad_existsUnique_minimizer`, `twoRoadQuad_coord_minimizer`,
  `twoRoadQuad_wardrop_equilibrium`
- `twoRoadCoordUpdate`, `twoRoadFunctional_coordUpdate_sub`,
  `twoRoadCoordUpdate_preserves_monotone_and_decreases`,
  `twoRoadCoordUpdate_boundary_complementarity`
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

private lemma twoRoadQuad_eulerLagrange_eq {T : ℕ} (ε γ : ℝ) (j : Fin 2 → ℕ → ℝ) (k : Fin 2)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t + 1 ≤ T)
    (hm : ∀ s ∈ Finset.Icc 1 T, twoRoadStateVec j s ∈ orthant (Edge twoRoadDigraph)) :
    -diffFwd (twoRoadDldj (twoRoadQuadPot ε γ) j k) t +
        twoRoadDlj (twoRoadQuadPot ε γ) j k t =
      -laplacian1D (j k) t + γ * (-laplacian1D (j (1 - k)) t) + ε := by
  have hdiff (s : ℕ) (hs : twoRoadStateVec j s ∈ orthant (Edge twoRoadDigraph)) :
      twoRoadDldj (twoRoadQuadPot ε γ) j k s = diffBack (j k) s + γ * diffBack (j (1 - k)) s ∧
      twoRoadDlj (twoRoadQuadPot ε γ) j k s = ε := by
    rw [twoRoadDldj_apply, twoRoadDlj_apply, twoRoadQuadPot_gradWithin ε γ hs (twoRoadAB k),
      twoRoadQuadPot_gradWithin ε γ hs (twoRoadAA k)]
    have hb01 : twoRoadAB 0 ≠ twoRoadAB 1 := twoRoadAB_injective.ne (by decide)
    have hna (a b : Fin 2) : twoRoadAB a ≠ twoRoadAA b := (twoRoadAA_ne_twoRoadAB b a).symm
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
    rcases hk01 with rfl | rfl
    · have h10 : (1 : Fin 2) - 0 = 1 := rfl
      rw [h10]
      simp [hna, twoRoadStateVec_apply]
      ring
    · have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [h11]
      simp [hna, hb01.symm, twoRoadStateVec_apply]
      ring
  rw [diffFwd_apply, (hdiff t (hm t (Finset.mem_Icc.2 ⟨ht1, by omega⟩))).2,
    (hdiff t (hm t (Finset.mem_Icc.2 ⟨ht1, by omega⟩))).1,
    (hdiff (t + 1) (hm (t + 1) (Finset.mem_Icc.2 ⟨by omega, htT⟩))).1,
    laplacian1D_apply, laplacian1D_apply, diffBack_apply, diffBack_apply, diffBack_apply,
    diffBack_apply, Nat.add_sub_cancel]; ring

/-- Repaired Euler–Lagrange KKT characterization for the quadratic two-road problem
(`eq:eq_2roads2`, lines 2651–2655 of `arXiv:2503.21039v1`): for $1 \le T$, $|\gamma| \le 1$, and
admissible $j \in \text{twoRoadAdmissibleSeq}\;T\;m$, $j$ minimizes
`twoRoadFunctional (twoRoadQuadPot ε γ) T` over `twoRoadAdmissibleSeq T m` if and only if there
exist half-integer multipliers $\alpha$ satisfying
$(-\Delta) j_k(t) + \gamma (-\Delta) j_{1-k}(t) + \varepsilon = D\alpha_k(t)$ on
$\{1, \ldots, T - 1\}$ and $\min(-D^+ j_k(s), \alpha_k(s)) = 0$ on $\mathrm{Fin}\,T$. -/
theorem twoRoadQuad_kkt_iff {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ) (ε : ℝ) {γ : ℝ}
    (hγ : |γ| ≤ 1) {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T m) :
    IsMinOn (twoRoadFunctional (twoRoadQuadPot ε γ) T) (twoRoadAdmissibleSeq T m) j ↔
      ∃ α : Fin 2 → Fin T → ℝ,
        (∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
          -laplacian1D (j k) t + γ * (-laplacian1D (j (1 - k)) t) + ε =
            twoRoadGradAlpha α k t ht) ∧
        (∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (j k) s.val) (α k s) = 0) := by
  have hm : ∀ s ∈ Finset.Icc 1 T, twoRoadStateVec j s ∈ orthant (Edge twoRoadDigraph) :=
    fun s hs ↦ twoRoadStateVec_mem_orthant_of_admissible hj_adm hs
  have hEL : ∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
      -diffFwd (twoRoadDldj (twoRoadQuadPot ε γ) j k) t +
          twoRoadDlj (twoRoadQuadPot ε γ) j k t =
        -laplacian1D (j k) t + γ * (-laplacian1D (j (1 - k)) t) + ε := fun k t ht ↦
    twoRoadQuad_eulerLagrange_eq ε γ j k (Finset.mem_Icc.1 ht).1
      (by have := (Finset.mem_Icc.1 ht).2; omega) hm
  constructor
  · intro hj_min
    obtain ⟨α, heq, hcomp⟩ := twoRoad_kkt_necessity hT m (twoRoadQuadPot_contDiffOn ε γ)
      hj_adm hj_min
    exact ⟨α, fun k t ht ↦ (hEL k t ht).symm.trans (heq k t ht), hcomp⟩
  · rintro ⟨α, heq, hcomp⟩
    exact twoRoad_kkt_sufficiency_of_convex hT m (twoRoadQuadPot_contDiffOn ε γ)
      ((twoRoadQuadPot_convexOn_iff ε γ).2 hγ) hj_adm α
      (fun k t ht ↦ (hEL k t ht).trans (heq k t ht)) hcomp

private lemma admissible_le_mass {T : ℕ} {m : Fin 2 → ℝ} {j : Fin 2 → ℕ → ℝ}
    (hj : j ∈ twoRoadAdmissibleSeq T m) (k : Fin 2) : ∀ t ≤ T, j k t ≤ m k := by
  intro t ht
  induction t with
  | zero => rw [hj.1 k]
  | succ s ih =>
    have hdb := hj.2.2 k (s + 1) (Finset.mem_Icc.2 ⟨by omega, ht⟩)
    rw [diffBack_apply, Nat.add_sub_cancel] at hdb
    linarith [ih (by omega)]

private lemma twoRoadIntExtend_eq_zero_of_not_mem {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    (x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) (k : Fin 2) {t : ℕ}
    (ht0 : t ≠ 0) (ht : t ∉ Finset.Icc 1 (T - 1)) : twoRoadIntExtend m x k t = 0 := by
  have hle : T ≤ t := by
    simp only [Finset.mem_Icc, not_and, not_le] at ht
    have := ht (Nat.pos_of_ne_zero ht0); omega
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact twoRoadIntExtend_top hT m x k
  · exact twoRoadIntExtend_of_gt m x k hlt

private lemma continuous_twoRoadIntExtend {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    (k : Fin 2) (s : ℕ) :
    Continuous fun x : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ ↦
      twoRoadIntExtend m x k s := by
  by_cases hs0 : s = 0
  · subst hs0; exact continuous_const.congr fun x ↦ (twoRoadIntExtend_zero m x k).symm
  · by_cases hsin : s ∈ Finset.Icc 1 (T - 1)
    · exact (continuous_apply (k, ⟨s, hsin⟩)).congr
        fun x ↦ (twoRoadIntExtend_interior m x k hsin).symm
    · exact continuous_const.congr
        fun x ↦ (twoRoadIntExtend_eq_zero_of_not_mem hT m x k hs0 hsin).symm

private lemma twoRoadIntExtend_add_smul {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ)
    (x y : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)} → ℝ) {a b : ℝ} (hab : a + b = 1)
    (k : Fin 2) (s : ℕ) :
    twoRoadIntExtend m (a • x + b • y) k s =
      a * twoRoadIntExtend m x k s + b * twoRoadIntExtend m y k s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [twoRoadIntExtend_zero, twoRoadIntExtend_zero, twoRoadIntExtend_zero,
      ← add_mul, hab, one_mul]
  · by_cases hsin : s ∈ Finset.Icc 1 (T - 1)
    · rw [twoRoadIntExtend_interior _ _ _ hsin, twoRoadIntExtend_interior _ _ _ hsin,
        twoRoadIntExtend_interior _ _ _ hsin, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
    · rw [twoRoadIntExtend_eq_zero_of_not_mem hT _ _ _ hs0 hsin,
        twoRoadIntExtend_eq_zero_of_not_mem hT _ _ _ hs0 hsin,
        twoRoadIntExtend_eq_zero_of_not_mem hT _ _ _ hs0 hsin, mul_zero, mul_zero, add_zero]

/-- Existence and uniqueness of minimizers for the quadratic two-road functional when $|\gamma| < 1$
and $m_k \ge 0$ (Section 5.2, lines 2664–2668): there exists an admissible minimizer $j^*$ vanishing
for $t > T$, and any admissible minimizer $j$ agrees with $j^*$ on $\{0, \ldots, T\}$. -/
theorem twoRoadQuad_existsUnique_minimizer {T : ℕ} (hT : 1 ≤ T) {m : Fin 2 → ℝ}
    (hm : ∀ k : Fin 2, 0 ≤ m k) (ε : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    ∃ jStar ∈ twoRoadAdmissibleSeq T m,
      IsMinOn (twoRoadFunctional (twoRoadQuadPot ε γ) T) (twoRoadAdmissibleSeq T m) jStar ∧
      (∀ k : Fin 2, ∀ t, T < t → jStar k t = 0) ∧
      (∀ j ∈ twoRoadAdmissibleSeq T m,
        IsMinOn (twoRoadFunctional (twoRoadQuadPot ε γ) T) (twoRoadAdmissibleSeq T m) j →
          ∀ k : Fin 2, ∀ t ≤ T, j k t = jStar k t) := by
  let jZero : Fin 2 → ℕ → ℝ := fun k t ↦ if t = 0 then m k else 0
  have hjZero_adm : jZero ∈ twoRoadAdmissibleSeq T m := by
    refine ⟨fun k ↦ by simp [jZero], fun k ↦ by simp [jZero, show T ≠ 0 by omega],
      fun k t ht ↦ ?_⟩
    have ht1 := (Finset.mem_Icc.1 ht).1
    rcases eq_or_ne t 1 with rfl | ht_gt
    · simp [jZero, diffBack_apply, hm k]
    · simp [jZero, diffBack_apply, show t ≠ 0 by omega, show t - 1 ≠ 0 by omega]
  rcases eq_or_lt_of_le hT with rfl | hT2
  · refine ⟨jZero, hjZero_adm, isMinOn_iff.2 fun j hj ↦ ?_,
      fun k t ht ↦ by simp [jZero, show t ≠ 0 by omega], fun j hj _ k t ht ↦ ?_⟩
    · have hid : ∀ f ∈ twoRoadAdmissibleSeq 1 m, ∀ t ∈ Finset.Icc 1 1,
          twoRoadStateVec f t = twoRoadStateVec jZero t := fun f hf t ht ↦ by
        have ht1 : t = 1 := by have := Finset.mem_Icc.1 ht; omega
        subst ht1
        ext e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
          simp [twoRoadStateVec_apply, diffBack_apply, hf.1 0, hf.1 1, hf.2.1 0,
            hf.2.1 1, jZero]
      exact le_of_eq (Finset.sum_congr rfl fun t ht ↦ congrArg _ (hid j hj t ht)).symm
    · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp [jZero, hj.1 k]
      · simp [jZero, hj.2.1 k]
  · let IntIdx := Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 (T - 1)}
    let C : Set (IntIdx → ℝ) := {x | twoRoadIntExtend m x ∈ twoRoadAdmissibleSeq T m}
    let F : (IntIdx → ℝ) → ℝ :=
      fun x ↦ twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadIntExtend m x)
    have hzero_eq (k : Fin 2) {s : ℕ} (hs0 : s ≠ 0) :
        twoRoadIntExtend m (0 : IntIdx → ℝ) k s = 0 := by
      by_cases hsin : s ∈ Finset.Icc 1 (T - 1)
      · rw [twoRoadIntExtend_interior m 0 k hsin]; rfl
      · exact twoRoadIntExtend_eq_zero_of_not_mem (by omega) m 0 k hs0 hsin
    have hx0_mem : (0 : IntIdx → ℝ) ∈ C := by
      refine ⟨twoRoadIntExtend_zero m 0, twoRoadIntExtend_top (by omega) m 0,
        fun k t ht ↦ ?_⟩
      have ht1 := (Finset.mem_Icc.1 ht).1
      rw [diffBack_apply]
      rcases eq_or_ne t 1 with ht_eq | ht_gt
      · rw [ht_eq, hzero_eq k one_ne_zero, Nat.sub_self, twoRoadIntExtend_zero]
        linarith [hm k]
      · rw [hzero_eq k (by omega), hzero_eq k (by omega)]; norm_num
    have hC_sub : C ⊆ Set.univ.pi fun p : IntIdx ↦ Set.Icc (0 : ℝ) (m p.1) := by
      intro x hx p _
      have hnn := (twoRoadFlowOfSeq_mem_orthant_of_admissible hx).1 p.1 p.2.1
        (by have := (Finset.mem_Icc.1 p.2.2).2; omega)
      have hle := admissible_le_mass hx p.1 p.2.1 (by have := (Finset.mem_Icc.1 p.2.2).2; omega)
      have heq : twoRoadIntExtend m x p.1 p.2.1 = x p :=
        twoRoadIntExtend_interior m x p.1 p.2.2
      rw [← heq]; exact ⟨hnn, hle⟩
    have hC_closed : IsClosed C := by
      have heq : C = ⋂ (p : Fin 2 × {t : ℕ // t ∈ Finset.Icc 1 T}),
          {x : IntIdx → ℝ |
            twoRoadIntExtend m x p.1 p.2.1 - twoRoadIntExtend m x p.1 (p.2.1 - 1) ≤ 0} := by
        ext x
        simp only [C, Set.mem_ofPred_eq, mem_twoRoadAdmissibleSeq_iff, Set.mem_iInter,
          Prod.forall, Subtype.forall]
        refine ⟨fun ⟨_, _, h⟩ k t ht ↦ ?_,
          fun h ↦ ⟨twoRoadIntExtend_zero m x, twoRoadIntExtend_top (by omega) m x,
            fun k t ht ↦ ?_⟩⟩
        · have ht_le := h k t ht; rwa [diffBack_apply] at ht_le
        · rw [diffBack_apply]; exact h k t ht
      rw [heq]
      refine isClosed_iInter fun ⟨k, t, _⟩ ↦
        isClosed_le ((continuous_twoRoadIntExtend (by omega) m k t).sub
          (continuous_twoRoadIntExtend (by omega) m k (t - 1))) continuous_const
    have hC_compact : IsCompact C :=
      IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hC_closed hC_sub
    have hF_cont : Continuous F := by
      have hterm (t : ℕ) : Continuous fun x : IntIdx → ℝ ↦
          twoRoadQuadPot ε γ (twoRoadStateVec (twoRoadIntExtend m x) t) := by
        have hstate_cont :
            Continuous fun x : IntIdx → ℝ ↦ twoRoadStateVec (twoRoadIntExtend m x) t := by
          refine continuous_pi fun e ↦ ?_
          have h_eval := fun k s ↦ continuous_twoRoadIntExtend (by omega : 1 ≤ T) m k s
          rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl
          · simpa only [twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero] using h_eval 0 t
          · simpa only [twoRoadStateVec_apply, twoRoadEdgeVec_AA_one] using h_eval 1 t
          · simp only [twoRoadStateVec_apply, twoRoadEdgeVec_AB_zero, diffBack_apply]
            exact ((h_eval 0 t).sub (h_eval 0 (t - 1))).neg
          · simp only [twoRoadStateVec_apply, twoRoadEdgeVec_AB_one, diffBack_apply]
            exact ((h_eval 1 t).sub (h_eval 1 (t - 1))).neg
        have hpot_cont : Continuous (twoRoadQuadPot ε γ) := by
          rw [twoRoadQuadPot_def ε γ]
          exact (((continuous_const.mul ((continuous_apply (twoRoadAB 0)).pow 2)).add
            (continuous_const.mul (continuous_apply (twoRoadAA 0)))).add
            (continuous_const.mul ((continuous_apply (twoRoadAB 1)).pow 2))).add
            (continuous_const.mul (continuous_apply (twoRoadAA 1))) |>.add
            ((continuous_const.mul (continuous_apply (twoRoadAB 0))).mul
              (continuous_apply (twoRoadAB 1)))
        exact hpot_cont.comp hstate_cont
      have hsum (S : Finset ℕ) : Continuous fun x : IntIdx → ℝ ↦
          ∑ t ∈ S, twoRoadQuadPot ε γ (twoRoadStateVec (twoRoadIntExtend m x) t) :=
        Finset.induction_on S continuous_const fun a s ha ih ↦ by
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
      dsimp only [F]; rw [twoRoadFunctional_def]
      exact hsum (Finset.Icc 1 T)
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
      hC_compact.exists_isMinOn ⟨0, hx0_mem⟩ hF_cont.continuousOn
    have hF_sc : StrictConvexOn ℝ C F :=
      (twoRoadQuadFunctional_strictConvexOn_iff hT2 m ε γ).2 hγ |>.subset (Set.subset_univ C)
        (fun x hx y hy a b ha hb hab ↦ by
          refine ⟨twoRoadIntExtend_zero m _, twoRoadIntExtend_top (by omega) m _,
            fun k s hs ↦ ?_⟩
          rw [diffBack_apply, twoRoadIntExtend_add_smul (by omega) m x y hab k s,
            twoRoadIntExtend_add_smul (by omega) m x y hab k (s - 1)]
          have hx_le := hx.2.2 k s hs; have hy_le := hy.2.2 k s hs
          rw [diffBack_apply] at hx_le hy_le
          nlinarith)
    have hrest (j : Fin 2 → ℕ → ℝ) (hj : j ∈ twoRoadAdmissibleSeq T m) :
        let x : IntIdx → ℝ := fun p ↦ j p.1 p.2.1
        x ∈ C ∧ (∀ k : Fin 2, ∀ t ≤ T, twoRoadIntExtend m x k t = j k t) ∧
        twoRoadFunctional (twoRoadQuadPot ε γ) T j = F x := by
      let x : IntIdx → ℝ := fun p ↦ j p.1 p.2.1
      have h_eq : ∀ k : Fin 2, ∀ t ≤ T, twoRoadIntExtend m x k t = j k t := fun k t ht ↦ by
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · rw [twoRoadIntExtend_zero, hj.1 k]
        · rcases eq_or_lt_of_le ht with hT_eq | hlt
          · rw [hT_eq, twoRoadIntExtend_top (by omega), hj.2.1 k]
          · have hin : t ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.2 ⟨hpos, by omega⟩
            rw [twoRoadIntExtend_interior m x k hin]
      have hxC : x ∈ C := by
        refine ⟨twoRoadIntExtend_zero m x, twoRoadIntExtend_top (by omega) m x,
          fun k t ht ↦ ?_⟩
        have htT := (Finset.mem_Icc.1 ht).2
        rw [diffBack_apply, h_eq k t htT, h_eq k (t - 1) (by omega), ← diffBack_apply]
        exact hj.2.2 k t ht
      have hFeq : twoRoadFunctional (twoRoadQuadPot ε γ) T j = F x := by
        refine Finset.sum_congr rfl fun t ht ↦ congrArg (twoRoadQuadPot ε γ) ?_
        have htT := (Finset.mem_Icc.1 ht).2
        ext e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
          simp only [twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero, twoRoadEdgeVec_AA_one,
            twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, diffBack_apply,
            h_eq 0 t htT, h_eq 1 t htT, h_eq 0 (t - 1) (by omega), h_eq 1 (t - 1) (by omega)]
      exact ⟨hxC, h_eq, hFeq⟩
    refine ⟨twoRoadIntExtend m xStar, hxStar_mem, isMinOn_iff.2 fun j hj ↦ ?_,
      fun k t ht ↦ twoRoadIntExtend_of_gt m xStar k ht, fun j hj hj_min k t ht ↦ ?_⟩
    · obtain ⟨hxC, _, hFeq⟩ := hrest j hj
      rw [hFeq]; exact isMinOn_iff.1 hxStar_min _ hxC
    · obtain ⟨hxC, h_eq, hFeq⟩ := hrest j hj
      have hx_min : IsMinOn F C (fun p : IntIdx ↦ j p.1 p.2.1) := isMinOn_iff.2 fun y hy ↦ by
        rw [← hFeq]; exact isMinOn_iff.1 hj_min (twoRoadIntExtend m y) hy
      have hx_eq : (fun p : IntIdx ↦ j p.1 p.2.1) = xStar :=
        hF_sc.eq_of_isMinOn hx_min hxStar_min hxC hxStar_mem
      rw [← h_eq k t ht, hx_eq]

/-- Coordinate-wise optimality in `eq:eq_2roads2` (lines 2662–2663): if $(j_0^*, j_1^*)$ solves the
repaired `eq:eq_2roads2` KKT conditions (for arbitrary $\varepsilon, \gamma \in \mathbb{R}$, without
requiring $|\gamma| \le 1$), then fixing $j_1^*$ makes $j_0 \mapsto L^T(j_0, j_1^*)$ convex so
$j_0^*$ minimizes $j_0 \mapsto L^T(j_0, j_1^*)$ over all admissible $j_0$ (and symmetrically for
$j_1^*$ when fixing $j_0^*$). -/
theorem twoRoadQuad_coord_minimizer {T : ℕ} (hT : 1 ≤ T) (m : Fin 2 → ℝ) (ε γ : ℝ)
    {jStar : Fin 2 → ℕ → ℝ} (hj_adm : jStar ∈ twoRoadAdmissibleSeq T m)
    (α : Fin 2 → Fin T → ℝ)
    (heq : ∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
      -laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε =
        twoRoadGradAlpha α k t ht)
    (hcomp : ∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (jStar k) s.val) (α k s) = 0) :
    (∀ j₀ : ℕ → ℝ, j₀ 0 = m 0 → j₀ T = 0 →
      (∀ t ∈ Finset.Icc 1 T, diffBack j₀ t ≤ 0) →
      twoRoadFunctional (twoRoadQuadPot ε γ) T jStar ≤
        twoRoadFunctional (twoRoadQuadPot ε γ) T (Fin.cases j₀ (fun _ ↦ jStar 1))) ∧
    (∀ j₁ : ℕ → ℝ, j₁ 0 = m 1 → j₁ T = 0 →
      (∀ t ∈ Finset.Icc 1 T, diffBack j₁ t ≤ 0) →
      twoRoadFunctional (twoRoadQuadPot ε γ) T jStar ≤
        twoRoadFunctional (twoRoadQuadPot ε γ) T (Fin.cases (jStar 0) (fun _ ↦ j₁))) := by
  have hcoord : ∀ (k : Fin 2) (j_k : ℕ → ℝ), j_k 0 = m k → j_k T = 0 →
      (∀ t ∈ Finset.Icc 1 T, diffBack j_k t ≤ 0) →
      let j' : Fin 2 → ℕ → ℝ := fun r ↦ if r = k then j_k else jStar r
      twoRoadFunctional (twoRoadQuadPot ε γ) T jStar ≤
        twoRoadFunctional (twoRoadQuadPot ε γ) T j' := by
    intro k j_k hj0 hjT hdb j'
    let δ : ℕ → ℝ := fun s ↦ j_k s - jStar k s
    have hstep : ∀ t ∈ Finset.Icc 1 T,
        ((diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t + ε * δ t) ≤
        twoRoadQuadPot ε γ (twoRoadStateVec j' t) -
          twoRoadQuadPot ε γ (twoRoadStateVec jStar t) := fun t ht ↦ by
      have hsq : 0 ≤ (1 / 2 : ℝ) * (-diffBack δ t) ^ 2 := by positivity
      have hexp : twoRoadQuadPot ε γ (twoRoadStateVec j' t) -
            twoRoadQuadPot ε γ (twoRoadStateVec jStar t) -
            ((diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t + ε * δ t) =
          (1 / 2 : ℝ) * (-diffBack δ t) ^ 2 := by
        have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
        rcases hk01 with rfl | rfl
        · have h10 : (1 : Fin 2) - 0 = 1 := rfl
          have h01 : (1 : Fin 2) ≠ 0 := by decide
          rw [h10]
          simp only [twoRoadQuadPot_apply, twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero,
            twoRoadEdgeVec_AA_one, twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, j',
            ↓reduceIte, h01, diffBack_apply, δ]
          ring
        · have h11 : (1 : Fin 2) - 1 = 0 := rfl
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          rw [h11]
          simp only [twoRoadQuadPot_apply, twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero,
            twoRoadEdgeVec_AA_one, twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, j',
            ↓reduceIte, h01, diffBack_apply, δ]
          ring
      linarith
    have hsum_le := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, ← twoRoadFunctional_apply, ← twoRoadFunctional_apply] at hsum_le
    have hδ0 : δ 0 = 0 := by simp [δ, hj0, hj_adm.1 k]
    have hδT : δ T = 0 := by simp [δ, hjT, hj_adm.2.1 k]
    have hLHS :
        (∑ t ∈ Finset.Icc 1 T,
          ((diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t + ε * δ t)) =
        -∑ s : Fin T, α k s * diffFwd δ s.val := by
      have hsimp : (∑ t ∈ Finset.Icc 1 T,
          ((diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t + ε * δ t)) =
          ∑ t ∈ Finset.Icc 1 (T - 1),
            (-laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε) * δ t := by
        have hid1 : ∑ t ∈ Finset.Icc 1 T,
            (diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t =
            ∑ t ∈ Finset.Icc 1 (T - 1),
              (-laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t)) * δ t := by
          have hg1 := sum_diffBack_mul_diffBack_eq (jStar k) δ hT
          have hg2 := sum_diffBack_mul_diffBack_eq (jStar (1 - k)) δ hT
          rw [hδ0, hδT, mul_zero, mul_zero, sub_zero, zero_sub] at hg1 hg2
          calc (∑ t ∈ Finset.Icc 1 T,
                (diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t)
              = (∑ t ∈ Finset.Icc 1 T, diffBack (jStar k) t * diffBack δ t) +
                γ * ∑ t ∈ Finset.Icc 1 T, diffBack (jStar (1 - k)) t * diffBack δ t := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun t _ ↦ by ring
            _ = _ := by
                  rw [hg1, hg2, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
                    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun t _ ↦ by ring
        have hid2 : ∑ t ∈ Finset.Icc 1 T, ε * δ t = ∑ t ∈ Finset.Icc 1 (T - 1), ε * δ t := by
          conv_lhs => rw [← Nat.sub_add_cancel hT, Finset.sum_Icc_succ_top (by omega)]
          rw [Nat.sub_add_cancel hT, hδT, mul_zero, add_zero]
        calc (∑ t ∈ Finset.Icc 1 T,
              ((diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t + ε * δ t))
            = (∑ t ∈ Finset.Icc 1 T,
                (diffBack (jStar k) t + γ * diffBack (jStar (1 - k)) t) * diffBack δ t) +
              ∑ t ∈ Finset.Icc 1 T, ε * δ t := Finset.sum_add_distrib
          _ = _ := by
            rw [hid1, hid2, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsimp]
      have hpair : ∑ t ∈ Finset.Icc 1 (T - 1),
          (-laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε) * δ t =
          ∑ t ∈ (Finset.Icc 1 (T - 1)).attach, twoRoadGradAlpha α k t.1 t.2 * δ t.1 := by
        calc (∑ t ∈ Finset.Icc 1 (T - 1),
              (-laplacian1D (jStar k) t + γ * (-laplacian1D (jStar (1 - k)) t) + ε) * δ t)
            = ∑ t ∈ (Finset.Icc 1 (T - 1)).attach,
                (-laplacian1D (jStar k) t.1 + γ * (-laplacian1D (jStar (1 - k)) t.1) + ε) *
                  δ t.1 :=
              (Finset.sum_attach (Finset.Icc 1 (T - 1)) _).symm
          _ = _ := Finset.sum_congr rfl fun t _ ↦ by rw [heq k t.1 t.2]
      rw [hpair]
      have hibp := twoRoad_lagrangian_ibp hT α (fun _ ↦ δ) k
      simp only [hδ0, hδT, mul_zero, sub_zero, add_zero] at hibp
      linarith [hibp]
    have hnn : 0 ≤ -∑ s : Fin T, α k s * diffFwd δ s.val := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_nonneg fun s _ ↦ ?_
      have hc := hcomp k s; have hα_nn : 0 ≤ α k s := hc ▸ min_le_right _ _
      have hj'_df : 0 ≤ -diffFwd j_k s.val := by
        have h := hdb (s.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        rw [diffBack_succ] at h; linarith
      have hprod_zero : α k s * (-diffFwd (jStar k) s.val) = 0 := by
        rcases min_cases (-diffFwd (jStar k) s.val) (α k s) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hc
        · rw [hc, mul_zero]
        · rw [hc, zero_mul]
      rw [show -(α k s * diffFwd δ s.val) =
          α k s * (-diffFwd j_k s.val) - α k s * (-diffFwd (jStar k) s.val) by
        simp [δ, diffFwd_apply]; ring, hprod_zero, sub_zero]
      exact mul_nonneg hα_nn hj'_df
    linarith [hsum_le, hLHS, hnn]
  refine ⟨fun j₀ hj0 hjT hdb ↦ ?_, fun j₁ hj1 hjT hdb ↦ ?_⟩
  · have h := hcoord 0 j₀ hj0 hjT hdb
    convert h using 2; ext k t; fin_cases k <;> rfl
  · have h := hcoord 1 j₁ hj1 hjT hdb
    convert h using 2; ext k t; fin_cases k <;> rfl

/-- Efficient Wardrop equilibrium characterization for solutions of the repaired `eq:eq_2roads2`
KKT system (Section 5.2, lines 2658–2661): for $T \ge 1$, $m_1 \in [0, 1]$, $\varepsilon \ge 0$,
and $\gamma \ge 0$, any admissible sequence $j \in \text{twoRoadAdmissibleSeq}\;T\;
(\text{twoRoadMass}\;m_1)$ solving `eq:eq_2roads2` yields an efficient Wardrop equilibrium `q` on
both `depositDigraph twoRoadDigraph T` and `timeDigraph twoRoadDigraph T` whose edge flow equals
`twoRoadFlowOfSeq T j`. -/
theorem twoRoadQuad_wardrop_equilibrium {T : ℕ} (hT : 1 ≤ T) {m₁ : ℝ}
    (hm : m₁ ∈ Set.Icc (0 : ℝ) 1) {ε γ : ℝ} (hε : 0 ≤ ε) (hγ₀ : 0 ≤ γ)
    {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T (twoRoadMass m₁))
    (α : Fin 2 → Fin T → ℝ)
    (heq : ∀ k : Fin 2, ∀ (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)),
      -laplacian1D (j k) t + γ * (-laplacian1D (j (1 - k)) t) + ε =
        twoRoadGradAlpha α k t ht)
    (hcomp : ∀ k : Fin 2, ∀ s : Fin T, min (-diffFwd (j k) s.val) (α k s) = 0) :
    let Γ : Set ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ) :=
      PiCouplings (twoRoadMu m₁) (twoRoadNu m₁)
    let g' : (Edge (timeDigraph twoRoadDigraph T) → ℝ) →
        (Edge (timeDigraph twoRoadDigraph T) → ℝ) :=
      gradWithin (timeSumPotential T fun x _ ↦ twoRoadQuadPot ε γ x)
    (∃ q ∈ WardropEquilibria (depositDigraph twoRoadDigraph T) (depositExtendedPlanSet T Γ)
        (depositCostExt T g'), edgeFlow q = twoRoadFlowOfSeq T j) ∧
    (∃ q' ∈ WardropEquilibria (timeDigraph twoRoadDigraph T) (extendedPlanSet T Γ) g',
      edgeFlow (profileToDeposit T q') = twoRoadFlowOfSeq T j) := by
  classical
  dsimp only
  let Γ : Set ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ) :=
    PiCouplings (twoRoadMu m₁) (twoRoadNu m₁)
  let H : (Edge twoRoadDigraph → ℝ) → ℕ → ℝ := fun x _ ↦ twoRoadQuadPot ε γ x
  let H' := timeSumPotential T H
  let g' := gradWithin H'
  let iStar := twoRoadFlowOfSeq T j
  let ξ := depositCostExt T g' iStar
  have hi_orth : iStar ∈ orthant (Edge (depositDigraph twoRoadDigraph T)) :=
    (twoRoadFlowOfSeq_mem_orthant_of_admissible hj_adm).2
  have hi_res : depositEdgeRestrict T iStar ∈ orthant (Edge (timeDigraph twoRoadDigraph T)) :=
    fun e' ↦ hi_orth e'.toDeposit
  have hH_c1 : ∀ t : Fin T, ContDiffOn ℝ 1 (fun x ↦ H x (t.val + 1))
      (orthant (Edge twoRoadDigraph)) := fun _ ↦ twoRoadQuadPot_contDiffOn ε γ
  have hg'_nn : ∀ i ∈ orthant (Edge (timeDigraph twoRoadDigraph T)), ∀ e, 0 ≤ g' i e := by
    intro i hi e; rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨⟨e₀, t⟩, rfl⟩
    rw [timeEdgeEquiv_symm_apply]; dsimp only [g', H']
    rw [gradWithin_timeSumPotential_timeEdge T hH_c1 hi e₀ t,
      twoRoadQuadPot_gradWithin ε γ (timeSlice_mem_orthant hi t) e₀]
    split_ifs
    · exact hε
    · exact add_nonneg (timeSlice_mem_orthant hi t _)
        (mul_nonneg hγ₀ (timeSlice_mem_orthant hi t _))
    · exact add_nonneg (timeSlice_mem_orthant hi t _)
        (mul_nonneg hγ₀ (timeSlice_mem_orthant hi t _))
  have hξ_nn : ∀ e, 0 ≤ ξ e := fun e ↦ depositCostExt_nonneg hg'_nn hi_orth e
  have hξ_AA : ∀ (k : Fin 2) (s : Fin T), ξ (timeEdge (twoRoadAA k) s).toDeposit = ε :=
    fun k s ↦ by
      dsimp only [ξ, g', H']
      rw [depositCostExt_toDeposit, gradWithin_timeSumPotential_timeEdge T hH_c1 hi_res,
        show timeSlice (depositEdgeRestrict T iStar) s = depositTimeSlice iStar s from rfl,
        depositTimeSlice_twoRoadFlowOfSeq, twoRoadQuadPot_gradWithin ε γ
          (twoRoadStateVec_mem_orthant_of_admissible hj_adm (Finset.mem_Icc.2 ⟨by omega, s.isLt⟩))]
      fin_cases k <;> simp
  have hξ_AB : ∀ (k : Fin 2) (s : Fin T), ξ (timeEdge (twoRoadAB k) s).toDeposit =
      -diffFwd (j k) s.val + γ * (-diffFwd (j (1 - k)) s.val) := fun k s ↦ by
    dsimp only [ξ, g', H']
    rw [depositCostExt_toDeposit, gradWithin_timeSumPotential_timeEdge T hH_c1 hi_res,
      show timeSlice (depositEdgeRestrict T iStar) s = depositTimeSlice iStar s from rfl,
      depositTimeSlice_twoRoadFlowOfSeq, twoRoadQuadPot_gradWithin ε γ
        (twoRoadStateVec_mem_orthant_of_admissible hj_adm (Finset.mem_Icc.2 ⟨by omega, s.isLt⟩))]
    have hna (a b : Fin 2) : twoRoadAB a ≠ twoRoadAA b := (twoRoadAA_ne_twoRoadAB b a).symm
    have hb01 : twoRoadAB 0 ≠ twoRoadAB 1 := twoRoadAB_injective.ne (by decide)
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
    rcases hk with rfl | rfl
    · have h10 : (1 : Fin 2) - 0 = 1 := rfl
      rw [h10]; simp [hna, twoRoadStateVec_apply]
    · have h11 : (1 : Fin 2) - 1 = 0 := rfl
      rw [h11]; simp [hna, hb01.symm, twoRoadStateVec_apply]
  have hconst_k : ∀ (k : Fin 2) (s : Fin T),
      (s.val : ℝ) * ε + ξ (timeEdge (twoRoadAB k) s).toDeposit - α k s =
        ξ (timeEdge (twoRoadAB k) ⟨0, hT⟩).toDeposit - α k ⟨0, hT⟩ := by
    intro k ⟨s, hs⟩
    induction s with
    | zero => simp
    | succ r ih =>
      have hr : r < T := by omega
      have hmem : r + 1 ∈ Finset.Icc 1 (T - 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have heq_r := heq k (r + 1) hmem
      have hdiff_ξ : ξ (timeEdge (twoRoadAB k) ⟨r + 1, hs⟩).toDeposit -
          ξ (timeEdge (twoRoadAB k) ⟨r, hr⟩).toDeposit =
          -laplacian1D (j k) (r + 1) + γ * (-laplacian1D (j (1 - k)) (r + 1)) := by
        rw [hξ_AB k ⟨r + 1, hs⟩, hξ_AB k ⟨r, hr⟩]
        simp only [diffFwd_apply, laplacian1D_apply, Nat.add_sub_cancel]
        ring
      have hga : twoRoadGradAlpha α k (r + 1) hmem = α k ⟨r + 1, hs⟩ - α k ⟨r, hr⟩ := by
        simp [twoRoadGradAlpha_apply]
      have hih := ih hr
      push_cast at hih ⊢
      linarith
  let C : Fin 2 → ℝ := fun k ↦ ξ (timeEdge (twoRoadAB k) ⟨0, hT⟩).toDeposit - α k ⟨0, hT⟩
  let u : (Fin 2 × Fin 2) × (Fin (T + 1) ⊕ Unit) → ℝ := fun ⟨⟨k, a⟩, z⟩ ↦
    if a = 0 then (match z with | Sum.inl t => (t.val : ℝ) * ε | Sum.inr () => 0) else C k
  have hmin_u : ∀ e : Edge (depositDigraph twoRoadDigraph T),
      min (iStar e) (ξ e - gradNode u e) = 0 := by
    intro e
    rcases (depositEdgeEquiv twoRoadDigraph T).symm.surjective e with ⟨e' | ⟨⟨k, a⟩, s⟩, rfl⟩
    · rcases (timeEdgeEquiv twoRoadDigraph T).symm.surjective e' with ⟨⟨e₀, s⟩, rfl⟩
      rw [depositEdgeEquiv_symm_inl, timeEdgeEquiv_symm_apply]
      dsimp only
      rcases twoRoad_edge_cases e₀ with rfl | rfl | rfl | rfl
      · have hgn : gradNode u (timeEdge (twoRoadAA 0) s).toDeposit = ε := by
          simp [u, gradNode_def]; ring
        rw [hξ_AA 0 s, hgn, sub_self, min_eq_right (hi_orth _)]
      · have hgn : gradNode u (timeEdge (twoRoadAA 1) s).toDeposit = ε := by
          simp [u, gradNode_def]; ring
        rw [hξ_AA 1 s, hgn, sub_self, min_eq_right (hi_orth _)]
      · have hi0 : iStar (timeEdge (twoRoadAB 0) s).toDeposit = -diffFwd (j 0) s.val := by
          simp [iStar]
        have hgn : gradNode u (timeEdge (twoRoadAB 0) s).toDeposit = C 0 - (s.val : ℝ) * ε := by
          simp [u, gradNode_def]
        rw [hi0, hgn, show ξ (timeEdge (twoRoadAB 0) s).toDeposit -
          (C 0 - (s.val : ℝ) * ε) = α 0 s by linarith [hconst_k 0 s]]
        exact hcomp 0 s
      · have hi1 : iStar (timeEdge (twoRoadAB 1) s).toDeposit = -diffFwd (j 1) s.val := by
          simp [iStar]
        have hgn : gradNode u (timeEdge (twoRoadAB 1) s).toDeposit = C 1 - (s.val : ℝ) * ε := by
          simp [u, gradNode_def]
        rw [hi1, hgn, show ξ (timeEdge (twoRoadAB 1) s).toDeposit -
          (C 1 - (s.val : ℝ) * ε) = α 1 s by linarith [hconst_k 1 s]]
        exact hcomp 1 s
    · rw [depositEdgeEquiv_symm_inr]
      dsimp only
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      rcases ha with rfl | rfl
      · have hi0 : iStar (depositEdge twoRoadDigraph T (k, 0) s) = 0 :=
          twoRoadFlowOfSeq_deposit_A T j k s
        have hξ0 : ξ (depositEdge twoRoadDigraph T (k, 0) s) = 0 := by simp [ξ]
        have hgn : gradNode u (depositEdge twoRoadDigraph T (k, 0) s) =
            -(((s.val : ℝ) + 1) * ε) := by
          simp [u, gradNode_def]
        rw [hi0, hξ0, hgn, zero_sub, neg_neg]
        exact min_eq_left (mul_nonneg (by positivity) hε)
      · have hξ0 : ξ (depositEdge twoRoadDigraph T (k, 1) s) = 0 := by simp [ξ]
        have hgn : gradNode u (depositEdge twoRoadDigraph T (k, 1) s) = 0 := by
          simp [u, gradNode_def]
        rw [hξ0, hgn, sub_zero]
        exact min_eq_right (hi_orth _)
  have hi_div : divFlow iStar =
      depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁) := by
    rw [divFlow_twoRoad_iff hT m₁ hi_orth]
    have hseq : ∀ k : Fin 2, ∀ t ≤ T, twoRoadSeqOfFlow T m₁ iStar k t = j k t := fun k t ht ↦ by
      cases t with
      | zero => exact (hj_adm.1 k).symm
      | succ s =>
        rw [twoRoadSeqOfFlow_succ T m₁ iStar k (by omega)]
        exact twoRoadFlowOfSeq_AA T j k ⟨s, by omega⟩
    refine ⟨fun k ↦ (hseq k T le_rfl).trans (hj_adm.2.1 k), fun k t ↦ ?_, fun k t ↦ ?_,
      fun k t ↦ twoRoadFlowOfSeq_deposit_A T j k t⟩ <;>
      simp [iStar, diffBack_apply, hseq k (t.val + 1) t.isLt, hseq k t.val (by omega)]
  have hS_sub : ({(twoRoadMu m₁, twoRoadNu m₁)} :
      Set ((Fin 2 × Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ))) ⊆
      ProbDistSet (Fin 2 × Fin 2) ×ˢ ProbDistSet (Fin 2 × Fin 2) := fun _ hp ↦
    (Set.mem_singleton_iff.mp hp) ▸
      ⟨twoRoadMu_mem_probDistSet hm, twoRoadNu_mem_probDistSet hm⟩
  have hdep_piDiv : depositExtendedPlanSet T Γ =
      PiDiv {depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)} := by
    have hΓ_eq : Γ = ⋃ p ∈ ({(twoRoadMu m₁, twoRoadNu m₁)} :
        Set ((Fin 2 × Fin 2 → ℝ) × (Fin 2 × Fin 2 → ℝ))), PiCouplings p.1 p.2 := by simp [Γ]
    rw [hΓ_eq, (depositExtendedPlanSet_eq_piDiv T hS_sub).2]; congr 1; ext f; simp
  have hpos_part : (depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁))⁺ =
      depositInitInc T (twoRoadMu m₁) := by
    ext ⟨z, a⟩; rw [Pi.posPart_apply, Pi.sub_apply]; rcases a with t | ⟨⟩
    · rw [depositInitInc_inl, depositEndInc_inl, sub_zero, posPart_eq_self]
      split_ifs
      · exact ProbDistSet.nonneg (twoRoadMu_mem_probDistSet hm) z
      · exact le_rfl
    · rw [depositInitInc_inr, depositEndInc_inr, zero_sub,
        posPart_eq_zero.mpr (neg_nonpos.mpr (ProbDistSet.nonneg (twoRoadNu_mem_probDistSet hm) z))]
  have hneg_part : (depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁))⁻ =
      depositEndInc T (twoRoadNu m₁) := by
    ext ⟨z, a⟩; rw [Pi.negPart_apply, Pi.sub_apply]; rcases a with t | ⟨⟩
    · rw [depositInitInc_inl, depositEndInc_inl, sub_zero, negPart_eq_zero]
      split_ifs
      · exact ProbDistSet.nonneg (twoRoadMu_mem_probDistSet hm) z
      · exact le_rfl
    · rw [depositInitInc_inr, depositEndInc_inr, zero_sub,
        negPart_eq_neg.mpr (neg_nonpos.mpr (ProbDistSet.nonneg (twoRoadNu_mem_probDistSet hm) z)),
        neg_neg]
  have hpos_mem : (divFlow iStar)⁺ ∈
      ProbDistSet ((Fin 2 × Fin 2) × (Fin (T + 1) ⊕ Unit)) := by
    rw [hi_div, hpos_part]; exact depositInitInc_mem_probDistSet (twoRoadMu_mem_probDistSet hm)
  have hneg_mem : (divFlow iStar)⁻ ∈
      ProbDistSet ((Fin 2 × Fin 2) × (Fin (T + 1) ⊕ Unit)) := by
    rw [hi_div, hneg_part]; exact depositEndInc_mem_probDistSet (twoRoadNu_mem_probDistSet hm)
  obtain ⟨q, hq_feas, hq_simp, hq_fin, hq_le⟩ :=
    smirnov_decomposition hi_orth hpos_mem hneg_mem
  have hq_pi : q ∈ FeasibleProfiles (depositDigraph twoRoadDigraph T)
      (PiDiv {depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁)}) := by
    rw [mem_feasibleProfiles_piDiv_iff hq_feas.1 hq_fin, Set.mem_singleton_iff]
    rw [divFlow_edgeFlow hq_feas.1 hq_fin, hq_feas.2.2.1, hq_feas.2.2.2, posPart_sub_negPart,
      hi_div]
  have hq_ext : q ∈ FeasibleProfiles (depositDigraph twoRoadDigraph T)
      (depositExtendedPlanSet T Γ) := by
    rw [hdep_piDiv]; exact hq_pi
  have hq_flow : edgeFlow q = iStar := by
    have hdiv_eq : divFlow (edgeFlow q) =
        depositInitInc T (twoRoadMu m₁) - depositEndInc T (twoRoadNu m₁) := by
      simpa using (mem_feasibleProfiles_piDiv_iff hq_feas.1 hq_fin).mp hq_pi
    have hq_orth : edgeFlow q ∈ orthant (Edge (depositDigraph twoRoadDigraph T)) :=
      fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq_feas.1) e
    have hj_props := (divFlow_twoRoad_iff hT m₁ hq_orth).mp hdiv_eq
    have hj_eq_seq : twoRoadSeqOfFlow T m₁ (edgeFlow q) = twoRoadSeqOfFlow T m₁ iStar := by
      funext k t
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [twoRoadSeqOfFlow_zero, twoRoadSeqOfFlow_zero]
      · rcases le_or_gt t T with htT | htT
        · have hle_aa : edgeFlow q (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit ≤
              iStar (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit := hq_le _
          have hsum_t : ∑ s ∈ Finset.Icc 1 t,
              (-diffBack (twoRoadSeqOfFlow T m₁ (edgeFlow q) k) s) ≤
              ∑ s ∈ Finset.Icc 1 t,
              (-diffBack (twoRoadSeqOfFlow T m₁ iStar k) s) := Finset.sum_le_sum fun s hs ↦ by
            obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
            have hle_ab := hq_le (timeEdge (twoRoadAB k) ⟨s - 1, by omega⟩).toDeposit
            rw [hj_props.2.1 k ⟨s - 1, by omega⟩,
              ((divFlow_twoRoad_iff hT m₁ hi_orth).mp hi_div).2.1 k ⟨s - 1, by omega⟩,
              Fin.val_mk, Nat.sub_add_cancel hs1] at hle_ab
            exact hle_ab
          rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, sum_diffBack_eq, sum_diffBack_eq,
            twoRoadSeqOfFlow_zero, twoRoadSeqOfFlow_zero] at hsum_t
          have hq_t : twoRoadSeqOfFlow T m₁ (edgeFlow q) k t =
              edgeFlow q (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit := by
            have hs := twoRoadSeqOfFlow_succ T m₁ (edgeFlow q) k (show t - 1 < T by omega)
            rwa [Nat.sub_add_cancel ht_pos] at hs
          have hi_t : twoRoadSeqOfFlow T m₁ iStar k t =
              iStar (timeEdge (twoRoadAA k) ⟨t - 1, by omega⟩).toDeposit := by
            have hs := twoRoadSeqOfFlow_succ T m₁ iStar k (show t - 1 < T by omega)
            rwa [Nat.sub_add_cancel ht_pos] at hs
          linarith
        · rw [twoRoadSeqOfFlow_of_gt m₁ _ k htT, twoRoadSeqOfFlow_of_gt m₁ _ k htT]
    have hq_rec := (eq_twoRoadFlowOfSeq_of_divFlow hT m₁ hq_orth hdiv_eq).2
    have hi_rec := (eq_twoRoadFlowOfSeq_of_divFlow hT m₁ hi_orth hi_div).2
    rw [hq_rec, hi_rec, hj_eq_seq]
  have hq_wardrop : IsWardropEquilibrium (depositCostExt T g') q := by
    rw [isWardropEquilibrium_iff, hq_flow]
    refine ⟨hq_feas.1, hq_fin, fun w hw ↦ (isGeodesic_of_constitutive hξ_nn hmin_u ?_).1⟩
    intro e he
    exact (mul_pos (Nat.cast_pos.2 ((Walk.edgeCount_pos_iff_memEdge e w).2 he)) hw).trans_le <|
      ((hq_fin e).le_tsum w fun w' _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (ProbDistSet.nonneg hq_feas.1 w')).trans (by rw [← edgeFlow_def, hq_flow])
  have hcoupling_eq : ∀ γ' ∈ Γ, (∀ p, 0 < γ' p → p.1.1 = p.2.1) →
      γ' = twoRoadCoupling m₁ := by
    intro γ' hγ' hsame
    have hγ'_p := (mem_piCouplings_iff.1 hγ').1
    have hγ'_s := (mem_piCouplings_iff.1 hγ').2.1
    have hγ'_d := (mem_piCouplings_iff.1 hγ').2.2
    ext ⟨⟨k₁, s₁⟩, ⟨k₂, s₂⟩⟩
    have h0_src : ∀ k : Fin 2, ∀ v, γ' ((k, 1), v) = 0 := fun k v ↦
      le_antisymm ((Finset.single_le_sum (fun w _ ↦ ProbDistSet.nonneg hγ'_p ((k, 1), w))
        (Finset.mem_univ v)).trans_eq (by rw [← margSrc_def, hγ'_s]; simp))
        (ProbDistSet.nonneg hγ'_p _)
    have h0_dst : ∀ k : Fin 2, ∀ u, γ' (u, (k, 0)) = 0 := fun k u ↦
      le_antisymm ((Finset.single_le_sum (fun w _ ↦ ProbDistSet.nonneg hγ'_p (w, (k, 0)))
        (Finset.mem_univ u)).trans_eq (by rw [← margDst_def, hγ'_d]; simp))
        (ProbDistSet.nonneg hγ'_p _)
    have hs1 : s₁ = 0 ∨ s₁ = 1 := by fin_cases s₁ <;> [left; right] <;> rfl
    have hs2 : s₂ = 0 ∨ s₂ = 1 := by fin_cases s₂ <;> [left; right] <;> rfl
    rcases hs1 with rfl | rfl
    · rcases hs2 with rfl | rfl
      · rw [h0_dst]; simp
      · by_cases hk : k₁ = k₂
        · subst hk
          have hsum : ∑ v : Fin 2 × Fin 2, γ' ((k₁, 0), v) = γ' ((k₁, 0), (k₁, 1)) := by
            refine Finset.sum_eq_single (k₁, 1) (fun ⟨k, s⟩ _ hne ↦ ?_)
              (fun h ↦ absurd (Finset.mem_univ _) h)
            have hs : s = 0 ∨ s = 1 := by fin_cases s <;> [left; right] <;> rfl
            rcases hs with rfl | rfl
            · exact h0_dst k (k₁, 0)
            · have hk_ne : k ≠ k₁ := fun hk' ↦ hne (hk' ▸ rfl)
              by_contra hne0
              have hpos : 0 < γ' ((k₁, 0), (k, 1)) :=
                lt_of_le_of_ne (ProbDistSet.nonneg hγ'_p _) (Ne.symm hne0)
              exact hk_ne (hsame _ hpos).symm
          have hm1 : margSrc γ' (k₁, 0) = twoRoadMass m₁ k₁ := by rw [hγ'_s]; simp
          rw [margSrc_def, hsum] at hm1
          simp [hm1]
        · have h0 : γ' ((k₁, 0), (k₂, 1)) = 0 := by
            by_contra hne0
            exact hk (hsame _ (lt_of_le_of_ne (ProbDistSet.nonneg hγ'_p _) (Ne.symm hne0)))
          simp [h0, hk]
    · rw [h0_src]; simp
  obtain ⟨γ_q, hγ_q, htp_q⟩ := (mem_depositExtendedPlanSet_iff T Γ).1 hq_ext.2 |>.2
  have htp_q_eq : transportPlan q = depositPlanInc T (twoRoadCoupling m₁) := by
    rw [htp_q, hcoupling_eq γ_q hγ_q fun p hp ↦ ?_]
    have htp_pos : 0 < transportPlan q ((p.1, Sum.inl 0), (p.2, Sum.inr ())) := by
      rw [htp_q, depositPlanInc_zero_inr]; exact hp
    by_contra hp_ne
    have : IsEmpty {w : Walk (depositDigraph twoRoadDigraph T) //
        w.src = (p.1, Sum.inl 0) ∧ w.dst = (p.2, Sum.inr ())} := ⟨fun ⟨w, hws, hwd⟩ ↦ by
      have hr := depositDigraph_twoRoad_walk_road_eq w; rw [hws, hwd] at hr; exact hp_ne hr⟩
    rw [transportPlan_def, tsum_empty] at htp_pos
    exact lt_irrefl 0 htp_pos
  have hq_eff : IsEfficientProfile (toENNReal (depositCostExt T g' (edgeFlow q)))
      (depositExtendedPlanSet T Γ) q := by
    refine ⟨hq_ext, fun γ'' hγ'' ↦ ?_⟩
    obtain ⟨γ', hγ', rfl⟩ := ((mem_depositExtendedPlanSet_iff T Γ).1 hγ'').2
    by_cases hsame : ∀ p, 0 < γ' p → p.1.1 = p.2.1
    · rw [htp_q_eq, hcoupling_eq γ' hγ' hsame]
    · push Not at hsame
      obtain ⟨p₀, hp₀, hp₀_ne⟩ := hsame
      have htop_edist : edistWeight (toENNReal (depositCostExt T g' (edgeFlow q)))
          (p₀.1, Sum.inl 0) (p₀.2, Sum.inr ()) = ⊤ := by
        by_contra hne
        obtain ⟨w, hws, hwd⟩ :=
          (edistWeight_ne_top_iff_nonempty_walk (toENNReal_ne_top _) _ _).1 hne
        have hr := depositDigraph_twoRoad_walk_road_eq w
        rw [hws, hwd] at hr; exact hp₀_ne hr
      have hterm_top : edistWeight (toENNReal (depositCostExt T g' (edgeFlow q)))
          (p₀.1, Sum.inl 0) (p₀.2, Sum.inr ()) *
          ENNReal.ofReal (depositPlanInc T γ' ((p₀.1, Sum.inl 0), (p₀.2, Sum.inr ()))) = ⊤ := by
        rw [htop_edist, depositPlanInc_zero_inr, ENNReal.top_mul (ENNReal.ofReal_pos.2 hp₀).ne']
      have hsum_top : (∑ p, edistWeight (toENNReal (depositCostExt T g' (edgeFlow q))) p.1 p.2 *
          ENNReal.ofReal (depositPlanInc T γ' p)) = ⊤ :=
        top_unique <| hterm_top ▸ Finset.single_le_sum (f := fun p ↦
          edistWeight (toENNReal (depositCostExt T g' (edgeFlow q))) p.1 p.2 *
            ENNReal.ofReal (depositPlanInc T γ' p))
          (fun _ _ ↦ zero_le) (Finset.mem_univ ((p₀.1, Sum.inl 0), (p₀.2, Sum.inr ())))
      rw [hsum_top]; exact le_top
  have hq_we : q ∈ WardropEquilibria (depositDigraph twoRoadDigraph T) (depositExtendedPlanSet T Γ)
      (depositCostExt T g') := ⟨hq_ext, hq_wardrop, hq_eff⟩
  have hq_supp_dep : ∀ w : Walk (depositDigraph twoRoadDigraph T), 0 < q w →
      w.IsSimple ∧ 1 ≤ w.length ∧ ∃ (x y : Fin 2 × Fin 2),
        w.src = (x, Sum.inl 0) ∧ w.dst = (y, Sum.inr ()) := by
    intro w hw
    have hw_s := hq_simp w hw
    have htp : 0 < transportPlan q (w.src, w.dst) := by
      rw [transportPlan_def]
      exact lt_of_lt_of_le hw ((ProbDistSet.summable hq_feas.1 |>.comp_injective
        Subtype.coe_injective).le_tsum ⟨w, rfl, rfl⟩ fun _ _ ↦ ProbDistSet.nonneg hq_feas.1 _)
    have hsrc : ∃ x, w.src = (x, Sum.inl 0) := by
      by_contra hn
      have hm0 : margSrc (transportPlan q) w.src = 0 := by
        have hpos_m : (divFlow iStar)⁺ = depositInitInc T (twoRoadMu m₁) := by
          rw [hi_div, hpos_part]
        have heq0 := congrFun hq_feas.2.2.1 w.src
        rw [hpos_m] at heq0
        rcases hws : w.src with ⟨x, t | ⟨⟩⟩ <;> rw [hws] at heq0
        · have ht0 : t ≠ 0 := fun h ↦ hn ⟨x, hws.trans (by rw [h])⟩
          rw [depositInitInc_inl, ite_eq_right ht0] at heq0; exact heq0
        · rw [depositInitInc_inr] at heq0; exact heq0
      have hle := Finset.single_le_sum (fun v _ ↦ transportPlan_nonneg
        (ProbDistSet.nonneg hq_feas.1) (w.src, v)) (Finset.mem_univ w.dst)
      rw [← margSrc_def, hm0] at hle; linarith
    have hdst : ∃ y, w.dst = (y, Sum.inr ()) := by
      by_contra hn
      have hm0 : margDst (transportPlan q) w.dst = 0 := by
        have hneg_m : (divFlow iStar)⁻ = depositEndInc T (twoRoadNu m₁) := by
          rw [hi_div, hneg_part]
        have heq0 := congrFun hq_feas.2.2.2 w.dst
        rw [hneg_m] at heq0
        rcases hwd : w.dst with ⟨y, t | ⟨⟩⟩ <;> rw [hwd] at heq0
        · rw [depositEndInc_inl] at heq0; exact heq0
        · exact False.elim (hn ⟨y, hwd⟩)
      have hle := Finset.single_le_sum (fun u _ ↦ transportPlan_nonneg
        (ProbDistSet.nonneg hq_feas.1) (u, w.dst)) (Finset.mem_univ w.src)
      rw [← margDst_def, hm0] at hle; linarith
    obtain ⟨x, hx⟩ := hsrc; obtain ⟨y, hy⟩ := hdst
    have hlen : 1 ≤ w.length := by
      by_contra h0
      have hw0 : w.length = 0 := by omega
      have heq_sd : w.src = w.dst :=
        (Walk.dst_nil w.src).symm.trans (congrArg Walk.dst (Walk.eq_nil_of_length_zero hw0)).symm
      rw [hx, hy] at heq_sd; cases heq_sd
    exact ⟨hw_s, hlen, x, y, hx, hy⟩
  obtain ⟨q', ⟨hq'_prob, hq'_eq⟩, _⟩ := existsUnique_profileToDeposit_eq (G := twoRoadDigraph)
    (T := T) hq_feas.1 fun w hw ↦ by
      have ⟨_, hlen, x, y, hx, hy⟩ := hq_supp_dep w hw
      exact ⟨hy ▸ rfl, hlen⟩
  have hq'_we : q' ∈ WardropEquilibria (timeDigraph twoRoadDigraph T) (extendedPlanSet T Γ) g' := by
    rw [mem_wardropEquilibria_timeExtended_iff T Γ g' hq'_prob, hq'_eq]; exact hq_we
  exact ⟨⟨q, hq_we, hq_flow⟩, ⟨q', hq'_we, by rw [hq'_eq, hq_flow]⟩⟩

/-- Coordinate descent update of Algorithm `alg:2roads` (`main.tex` line 2764): replaces the
time-$t$ pair $(j_0(t), j_1(t))$ by `p : ℝ × ℝ` while keeping all other time indices fixed. -/
def twoRoadCoordUpdate (j : Fin 2 → ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) (k : Fin 2) (s : ℕ) : ℝ :=
  if s = t then (if k = 0 then p.1 else p.2) else j k s

lemma twoRoadCoordUpdate_def (j : Fin 2 → ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) :
    twoRoadCoordUpdate j t p =
      fun k s ↦ if s = t then (if k = 0 then p.1 else p.2) else j k s := rfl

@[simp, grind =] lemma twoRoadCoordUpdate_self_zero (j : Fin 2 → ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) :
    twoRoadCoordUpdate j t p 0 t = p.1 := by simp [twoRoadCoordUpdate]

@[simp, grind =] lemma twoRoadCoordUpdate_self_one (j : Fin 2 → ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) :
    twoRoadCoordUpdate j t p 1 t = p.2 := by simp [twoRoadCoordUpdate]

@[simp] lemma twoRoadCoordUpdate_of_ne (j : Fin 2 → ℕ → ℝ) {t s : ℕ} (h : s ≠ t)
    (p : ℝ × ℝ) (k : Fin 2) : twoRoadCoordUpdate j t p k s = j k s := by
  simp [twoRoadCoordUpdate, h]

/-- Exact local-energy telescoping identity for `twoRoadCoordUpdate`: changing `(j₀(t), j₁(t))` to
`p` at an interior time `t ∈ {1, ..., T - 1}` changes `twoRoadFunctional (twoRoadQuadPot ε γ) T` by
exactly the increment of `twoRoadLocalEnergy` at `(j₀(t-1), j₀(t+1), j₁(t-1), j₁(t+1))`. -/
theorem twoRoadFunctional_coordUpdate_sub {T : ℕ} (ε γ : ℝ) (j : Fin 2 → ℕ → ℝ)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) (p : ℝ × ℝ) :
    twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadCoordUpdate j t p) -
        twoRoadFunctional (twoRoadQuadPot ε γ) T j =
      twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1)) (j 1 (t + 1)) p -
        twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1)) (j 1 (t + 1))
          (j 0 t, j 1 t) := by
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.1 ht
  have htT : t ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨ht1, by omega⟩
  have htpT : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hne : t ≠ t + 1 := by omega
  let g (s : ℕ) : ℝ :=
    twoRoadQuadPot ε γ (twoRoadStateVec (twoRoadCoordUpdate j t p) s) -
      twoRoadQuadPot ε γ (twoRoadStateVec j s)
  have hzero : ∀ s ∈ Finset.Icc 1 T, s ∉ ({t, t + 1} : Finset ℕ) → g s = 0 := fun s hs hnot ↦ by
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.1 hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hsm : s - 1 ≠ t := fun heq ↦ hnot.2 (by omega)
    have hst_eq : twoRoadStateVec (twoRoadCoordUpdate j t p) s = twoRoadStateVec j s := by
      ext e; rcases twoRoad_edge_cases e with rfl | rfl | rfl | rfl <;>
        simp only [twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero, twoRoadEdgeVec_AA_one,
          twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, diffBack_apply,
          twoRoadCoordUpdate_of_ne j hnot.1, twoRoadCoordUpdate_of_ne j hsm]
    simp only [g, hst_eq, sub_self]
  have hsub_eq : twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadCoordUpdate j t p) -
      twoRoadFunctional (twoRoadQuadPot ε γ) T j = g t + g (t + 1) := by
    simp only [twoRoadFunctional_apply, ← Finset.sum_sub_distrib]
    change ∑ s ∈ Finset.Icc 1 T, g s = g t + g (t + 1)
    rw [← Finset.sum_subset (s₁ := ({t, t + 1} : Finset ℕ)) (fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption) hzero, Finset.sum_pair hne]
  have hdiff_id : g t + g (t + 1) =
      twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1)) (j 1 (t + 1)) p -
        twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1)) (j 1 (t + 1))
          (j 0 t, j 1 t) := by
    dsimp only [g]
    simp only [twoRoadLocalEnergy_apply, twoRoadLocalK_apply, twoRoadLocalI_apply,
      twoRoadQuadPot_apply, twoRoadStateVec_apply, twoRoadEdgeVec_AA_zero, twoRoadEdgeVec_AA_one,
      twoRoadEdgeVec_AB_zero, twoRoadEdgeVec_AB_one, diffBack_apply, Nat.add_sub_cancel,
      twoRoadCoordUpdate_self_zero, twoRoadCoordUpdate_self_one,
      twoRoadCoordUpdate_of_ne j (show t - 1 ≠ t by omega),
      twoRoadCoordUpdate_of_ne j (show t + 1 ≠ t by omega)]
    ring
  exact hsub_eq.trans hdiff_id

/-- Admissibility preservation and descent of the `alg:2roads` coordinate update (`main.tex` lines
2762–2765): whenever `p` minimizes `twoRoadLocalEnergy` on the neighbor box
`[j₀(t+1), j₀(t-1)] × [j₁(t+1), j₁(t-1)]`, `twoRoadCoordUpdate j t p` stays admissible and
non-increases `twoRoadFunctional (twoRoadQuadPot ε γ) T`. -/
theorem twoRoadCoordUpdate_preserves_monotone_and_decreases {T : ℕ} {m : Fin 2 → ℝ} (ε γ : ℝ)
    {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T m)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1)) {p : ℝ × ℝ}
    (hp_box : p ∈ twoRoadBox (j 0 (t + 1)) (j 0 (t - 1)) (j 1 (t + 1)) (j 1 (t - 1)))
    (hp_min : IsMinOn (twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1))
      (j 1 (t + 1))) (twoRoadBox (j 0 (t + 1)) (j 0 (t - 1)) (j 1 (t + 1)) (j 1 (t - 1))) p) :
    twoRoadCoordUpdate j t p ∈ twoRoadAdmissibleSeq T m ∧
      twoRoadFunctional (twoRoadQuadPot ε γ) T (twoRoadCoordUpdate j t p) ≤
        twoRoadFunctional (twoRoadQuadPot ε γ) T j := by
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.1 ht
  rw [mem_twoRoadBox] at hp_box
  have hcur_box : (j 0 t, j 1 t) ∈
      twoRoadBox (j 0 (t + 1)) (j 0 (t - 1)) (j 1 (t + 1)) (j 1 (t - 1)) := by
    rw [mem_twoRoadBox]
    have h0a := hj_adm.2.2 0 t (Finset.mem_Icc.2 ⟨ht1, by omega⟩)
    have h0b := hj_adm.2.2 0 (t + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h1a := hj_adm.2.2 1 t (Finset.mem_Icc.2 ⟨ht1, by omega⟩)
    have h1b := hj_adm.2.2 1 (t + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [diffBack_apply] at h0a h1a
    rw [diffBack_apply, Nat.add_sub_cancel] at h0b h1b
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k s hs ↦ ?_⟩, ?_⟩
  · rw [twoRoadCoordUpdate_of_ne j (by omega), hj_adm.1 k]
  · rw [twoRoadCoordUpdate_of_ne j (by omega), hj_adm.2.1 k]
  · obtain ⟨hs1, _⟩ := Finset.mem_Icc.1 hs
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> [left; right] <;> rfl
    rw [diffBack_apply]
    rcases eq_or_ne s t with hst | hst
    · rw [hst, twoRoadCoordUpdate_of_ne j (show t - 1 ≠ t by omega)]
      rcases hk01 with rfl | rfl
      · rw [twoRoadCoordUpdate_self_zero]; linarith [hp_box.1.2]
      · rw [twoRoadCoordUpdate_self_one]; linarith [hp_box.2.2]
    · rcases eq_or_ne s (t + 1) with hstp | hstp
      · rw [hstp, twoRoadCoordUpdate_of_ne j (show t + 1 ≠ t by omega), Nat.add_sub_cancel]
        rcases hk01 with rfl | rfl
        · rw [twoRoadCoordUpdate_self_zero]; linarith [hp_box.1.1]
        · rw [twoRoadCoordUpdate_self_one]; linarith [hp_box.2.1]
      · rw [twoRoadCoordUpdate_of_ne j hst, twoRoadCoordUpdate_of_ne j (show s - 1 ≠ t by omega)]
        have hdb := hj_adm.2.2 k s hs
        rwa [diffBack_apply] at hdb
  · have hsub := twoRoadFunctional_coordUpdate_sub ε γ j ht p
    have hle := isMinOn_iff.1 hp_min (j 0 t, j 1 t) hcur_box
    linarith

/-- Boundary complementarity at a single `alg:2roads` update step when $\gamma > 1$,
$\varepsilon > 0$, and $j_0(t - 1) - j_0(t + 1) < j_1(t - 1) - j_1(t + 1)$ (`main.tex` line 2781):
the updated minimizer lies on the bottom or right face of `twoRoadBox`, forcing
$D^+ j_1^{\text{new}}(t) = 0$ or $D^- j_0^{\text{new}}(t) = 0$ (hence
$\max(D^+ j_1^{\text{new}}(t), D^- j_0^{\text{new}}(t)) = 0$). -/
theorem twoRoadCoordUpdate_boundary_complementarity {T : ℕ} {m : Fin 2 → ℝ} {ε γ : ℝ}
    {j : Fin 2 → ℕ → ℝ} (hj_adm : j ∈ twoRoadAdmissibleSeq T m)
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T - 1))
    (hlen : j 0 (t - 1) - j 0 (t + 1) < j 1 (t - 1) - j 1 (t + 1))
    (hγ : 1 < γ) (hε : 0 < ε) {p : ℝ × ℝ}
    (hp_box : p ∈ twoRoadBox (j 0 (t + 1)) (j 0 (t - 1)) (j 1 (t + 1)) (j 1 (t - 1)))
    (hp_min : IsMinOn (twoRoadLocalEnergy ε γ (j 0 (t - 1)) (j 0 (t + 1)) (j 1 (t - 1))
      (j 1 (t + 1))) (twoRoadBox (j 0 (t + 1)) (j 0 (t - 1)) (j 1 (t + 1)) (j 1 (t - 1))) p) :
    let j' := twoRoadCoordUpdate j t p
    (diffFwd (j' 1) t = 0 ∨ diffBack (j' 0) t = 0) ∧
      max (diffFwd (j' 1) t) (diffBack (j' 0) t) = 0 := by
  obtain ⟨ht1, htT1⟩ := Finset.mem_Icc.1 ht
  have hj₀_le : j 0 (t + 1) ≤ j 0 (t - 1) := by
    have h0a := hj_adm.2.2 0 t (Finset.mem_Icc.2 ⟨ht1, by omega⟩)
    have h0b := hj_adm.2.2 0 (t + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [diffBack_apply] at h0a; rw [diffBack_apply, Nat.add_sub_cancel] at h0b; linarith
  have hbot_right := isMinOn_twoRoadLocalEnergy_mem_bottom_or_right hj₀_le hlen hγ hε hp_box hp_min
  have j'_adm := (twoRoadCoordUpdate_preserves_monotone_and_decreases ε γ hj_adm ht hp_box
    hp_min).1
  have h_df1 : diffFwd (twoRoadCoordUpdate j t p 1) t ≤ 0 := by
    have h := j'_adm.2.2 1 (t + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rwa [diffBack_succ] at h
  have h_db0 : diffBack (twoRoadCoordUpdate j t p 0) t ≤ 0 :=
    j'_adm.2.2 0 t (Finset.mem_Icc.2 ⟨ht1, by omega⟩)
  have hor : diffFwd (twoRoadCoordUpdate j t p 1) t = 0 ∨
      diffBack (twoRoadCoordUpdate j t p 0) t = 0 := by
    rcases hbot_right with h2 | h1
    · left; rw [diffFwd_apply, twoRoadCoordUpdate_self_one,
        twoRoadCoordUpdate_of_ne j (by omega), h2, sub_self]
    · right; rw [diffBack_apply, twoRoadCoordUpdate_self_zero,
        twoRoadCoordUpdate_of_ne j (by omega), h1, sub_self]
  refine ⟨hor, ?_⟩
  rcases hor with h0 | h0
  · rw [h0, max_eq_left h_db0]
  · rw [h0, max_eq_right h_df1]

end Papers.arxiv_2503_21039
