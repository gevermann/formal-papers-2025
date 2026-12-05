module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.DecisionTree.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.Defs
public import Papers.arxiv_2509_02730.MasterContradiction
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Cell-Probe Lower Bounds and the Multiphase Corollary

This module formalizes the main static cell-probe lower bounds (`thm:main`, `thm:informal_main`,
`eq:trade-off_ours`), the general interactive 3-party NOF Multiphase lower bound
(`rem:multiphase`), and the dynamic Multiphase Problem lower bound (`cor:multiphase`) from
*Lower Bounds for Linear Operators* (`arXiv:2509.02730`, `new_introduction.tex:89-125`,
`main_proof.tex:5-7, 59-82, 354-401`).

## Main definitions

* `staticDSCompressedProcess`: Protocol 3 compression of a family of static cell-probe data
  structures into a `CompressedProcess` over `FixedPath s t`.
* `nofCompressedProcess`: general `t`-round 3-party NOF compression (`rem:multiphase`).
* `probeTreeToDecisionTree`, `decisionTreeUsedCells`, `dynamicMultiphaseCompressedProcess`:
  read-only compilation and active-cell projection of a dynamic 1-bit `DynamicMultiphaseDS`
  into a `CompressedProcess` whose message sizes depend only on `m`, `n * t_u`, and `t_q`
  (independent of total cell count `cells`).

## Main results

* `main_theorem_density`, `main_theorem_sharp` (`reptheorem thm:main`, `main_proof.tex:356-358`):
  for `t, s ≥ 100`, `m ≥ s · 2^{3t}`, `40 t log₂ s ≤ log₂ |S|`, strictly more than half of all
  operators in `S^m` (and in particular some `M ∈ S^m`) admit no `(s, t)` static cell-probe data
  structure.
* `main_theorem` (`thm:informal_main` / `thm:main`, `new_introduction.tex:96-98`): corollary under
  the paper's informal constants `m ≥ s · 2^{5t}` and `10^4 t log₂ s ≤ log₂ |S|`.
* `main_tradeoff_full_space` (`eq:trade-off_ours`): explicit `t > min((log₂(m/s))/3, n/(40 log₂ s))`
  trade-off for `S = 𝔽₂ⁿ`.
* `multiphase_nof_lower_bound` (`rem:multiphase`): lower bound for general `t`-round NOF
  protocols.
* `dynamicMultiphase_lower_bound`, `corollary_multiphase` (`cor:multiphase`,
  `new_introduction.tex:122-124`): for `m = 2^{⌊√n⌋}` and total update time
  `n · t_u ≤ C · m^{0.99}`, any dynamic Multiphase data structure requires query time
  `t_q ≥ Ω(√n)` regardless of total space `cells`.
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Protocol 3: Compressing Static Cell-Probe Data Structures -/

/-- Protocol 3 (`main_proof.tex:59-77`): compress a family of `(s, t)` static cell-probe data
structures indexed by `M ∈ G` into a `CompressedProcess` with Merlin message `Fin s → Bool` and
Alice message `FixedPath s t` (choosing the maximum-likelihood root-to-leaf path). -/
public noncomputable def staticDSCompressedProcess {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
    (hs : 0 < s) (ds : G → StaticCellProbeDS n m s t) :
    CompressedProcess n m S G (Fin s → Bool) (FixedPath s t) where
  merlin M x := (ds M).preprocess x
  alice M i :=
    let T := FullDecisionTree.ofDecisionTree hs t ((ds M).query i) ((ds M).depth_le i)
    let bits := (FullDecisionTree.exists_max_likelihood_path T (ds M).preprocess).choose
    T.pathOfBits bits
  bobFlag _ p u _ := FullDecisionTree.pathAgrees p u
  bobDetOut _ p _ _ := p.2

/-- Protocol 3 achieves accuracy at least `(1 + 2^{-t}) / 2` for every `M : G` and `i : Fin m`
whenever each `ds M` computes `M` (`main_proof.tex:255-276`). -/
public theorem staticDSCompressedProcess_acc {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
    (hs : 0 < s) (ds : G → StaticCellProbeDS n m s t)
    (hcomp : ∀ M : G, (ds M).ComputesLinear (fun i ↦ (M.1 i).1))
    (M : G) (i : Fin m) :
    (1 + (2 : ℝ) ^ (-(t : ℝ))) / 2 ≤
      ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
        {xr | (staticDSCompressedProcess hs ds).output M xr.1 i xr.2 =
          decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal := by
  let P := staticDSCompressedProcess hs ds
  let T := FullDecisionTree.ofDecisionTree hs t ((ds M).query i) ((ds M).depth_le i)
  let hbits := (FullDecisionTree.exists_max_likelihood_path T (ds M).preprocess).choose_spec
  refine lemma_advantage P M i ?_ hbits
  intro x hflag
  have heval : T.eval ((ds M).preprocess x) = (P.alice M i).2 :=
    FullDecisionTree.eval_eq_snd_of_pathAgrees T _ ((ds M).preprocess x) hflag
  have h1 : T.eval ((ds M).preprocess x) = ((ds M).query i).eval ((ds M).preprocess x) :=
    FullDecisionTree.eval_ofDecisionTree hs t ((ds M).query i) ((ds M).depth_le i)
      ((ds M).preprocess x)
  have h2 := hcomp M i x
  rw [StaticCellProbeDS.eval_eq_query_eval] at h2
  exact heval.symm.trans (h1.trans h2)

/-! ### Main Static Cell-Probe Lower Bounds (`thm:main`, `thm:informal_main`) -/

/-- Density form of **Theorem (`thm:main`, `main_proof.tex:356-358`)**:
for `t, s ≥ 100`, `m ≥ s · 2^{3t}`, `40 t log₂ s ≤ log₂ |S|`, and ANY family `G ⊆ S^m` containing
at least half of all `m`-tuples from `S` (`|S|^m / 2 ≤ |G|`), there exists `M ∈ G` admitting no
`(s, t)` static cell-probe data structure. -/
public theorem main_theorem_density {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty)
    {G : Finset (Fin m → S)} (hG_half : (S.card ^ m : ℝ) / 2 ≤ G.card)
    (ht : 100 ≤ t) (hs : 100 ≤ s)
    (hm : s * 2 ^ (3 * t) ≤ m)
    (hlogS : 40 * (t : ℝ) * Real.logb 2 s ≤ Real.logb 2 S.card) :
    ∃ M ∈ G, ¬ ∃ ds : StaticCellProbeDS n m s t, ds.ComputesLinear (fun i ↦ (M i).1) := by
  classical
  have hs_pos : 0 < s := by omega
  have hG : G.Nonempty := by
    rw [← Finset.card_pos]
    have hSpos : (0 : ℝ) < S.card ^ m := pow_pos (by exact_mod_cast hS.card_pos) m
    have hGpos : (0 : ℝ) < G.card := by linarith
    exact_mod_cast hGpos
  by_contra hall
  push Not at hall
  let ds : G → StaticCellProbeDS n m s t := fun M ↦ (hall M.1 M.2).choose
  have hcomp : ∀ M : G, (ds M).ComputesLinear (fun i ↦ (M.1 i).1) :=
    fun M ↦ (hall M.1 M.2).choose_spec
  let P := staticDSCompressedProcess hs_pos ds
  -- Parameters: `ℓ = m / 100`, `gamma = t + 2`, `beta = 3.5 * t * log₂ s`, `p_acc = (1 +
  -- 2^{-t})/2`.
  set ℓ : ℕ := m / 100
  have h2t_ge : 2 ^ 14 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2_3t : 100 ≤ 2 ^ (3 * t) := by
    have : 2 ^ 14 ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm_ge_100 : 100 ≤ m := le_trans (by nlinarith) hm
  have hℓ_pos : 0 < ℓ := Nat.div_pos hm_ge_100 (by norm_num)
  have hℓ_lt : ℓ < m := Nat.div_lt_self (by omega) (by norm_num)
  have h100ℓ : 100 * ℓ ≤ m := Nat.mul_div_le m 100
  have hlog_s_ge : (6 : ℝ) ≤ Real.logb 2 s := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hs_pos)]
    norm_num
    exact_mod_cast (by omega : 64 ≤ s)
  have ht_r : (100 : ℝ) ≤ t := by exact_mod_cast ht
  set beta : ℝ := (7 / 2 : ℝ) * (t : ℝ) * Real.logb 2 s
  have hbeta : 2 < beta := by dsimp only [beta]; nlinarith
  have hacc : ∀ (M : G) (i : Fin m),
      (1 + (2 : ℝ) ^ (-(t : ℝ))) / 2 ≤
        ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
          {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal :=
    staticDSCompressedProcess_acc hs_pos ds hcomp
  have hadv : (2 : ℝ) ^ (-((t : ℝ) + 2) + 2) ≤ 2 * ((1 + (2 : ℝ) ^ (-(t : ℝ))) / 2) - 1 := by
    ring_nf; exact le_rfl
  -- Verify `hS_avg`.
  have hS_avg : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
      (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card (FixedPath s t)) ≤
      (3 / 8 : ℝ) * beta := by
    have hG_pos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
    have hratio_le : (S.card ^ m : ℝ) / G.card ≤ 2 := by
      rw [div_le_iff₀ hG_pos]; linarith
    have hratio_pos : (0 : ℝ) < (S.card ^ m : ℝ) / G.card :=
      div_pos (pow_pos (by exact_mod_cast hS.card_pos) m) hG_pos
    have hlog_ratio_le : Real.logb 2 ((S.card ^ m : ℝ) / G.card) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hratio_pos]
      simpa using hratio_le
    have hden_ge1 : (1 : ℝ) ≤ (m - ℓ : ℝ) := by
      have : ℓ + 1 ≤ m := hℓ_lt
      have : (ℓ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hterm1 : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hfrac_le : (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 1 / 99 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have : 100 * (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h100ℓ
      linarith
    have hcard_msg : Real.logb 2 (Fintype.card (FixedPath s t)) =
        (t : ℝ) * Real.logb 2 s + (t : ℝ) + 1 := by
      rw [FullDecisionTree.card_fixedPath]
      have hs_r : (0 : ℝ) < s := by exact_mod_cast hs_pos
      push_cast
      rw [Real.logb_mul (pow_ne_zero t (by positivity)) (by norm_num),
        Real.logb_pow, Real.logb_mul (by norm_num) hs_r.ne',
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [hcard_msg]
    have hmsg_nn : 0 ≤ (t : ℝ) * Real.logb 2 s + (t : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show 1 + (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 100 / 99 by linarith)
      hmsg_nn
    have hts_ge : (600 : ℝ) ≤ (t : ℝ) * Real.logb 2 s := by nlinarith
    have ht_le : (t : ℝ) ≤ (1 / 6 : ℝ) * ((t : ℝ) * Real.logb 2 s) := by nlinarith
    dsimp only [beta]
    nlinarith
  -- Verify `hmin`.
  have hmin : (n : ℝ) + 2 * ((t : ℝ) + 2) ≤ (n : ℝ) + Real.logb 2 S.card - 10 * beta := by
    have ht_le : (t : ℝ) ≤ (1 / 6 : ℝ) * ((t : ℝ) * Real.logb 2 s) := by nlinarith
    have h4_le : (4 : ℝ) ≤ (t : ℝ) := by linarith
    dsimp only [beta]
    nlinarith
  -- Verify `hcorr`: `6 * s / ℓ ≤ 2 ^ (-2 * (t + 2))`.
  have hcorr : 6 * Real.logb 2 (Fintype.card (Fin s → Bool)) / (ℓ : ℝ) ≤
      (2 : ℝ) ^ (-2 * ((t : ℝ) + 2)) := by
    have hlogU : Real.logb 2 (Fintype.card (Fin s → Bool)) = (s : ℝ) := by
      simp [Real.logb_pow]
    rw [hlogU]
    have hℓ_pos_r : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
    have hpow_eq : (2 : ℝ) ^ (-2 * ((t : ℝ) + 2)) = ((2 : ℝ) ^ (2 * t + 4 : ℕ))⁻¹ := by
      rw [show (-2 * ((t : ℝ) + 2) : ℝ) = -((2 * t + 4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow_eq, div_le_iff₀ hℓ_pos_r, mul_comm ((2 : ℝ) ^ (2 * t + 4 : ℕ))⁻¹, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    have hnat : 6 * s * 2 ^ (2 * t + 4) ≤ ℓ := by
      -- `100 * (6 * s * 2^(2t+4) + 1) ≤ s * 2^(3t) ≤ m` because `9600 + 100 ≤ 16384 = 2^14 ≤ 2^t`.
      have hmul_le : 100 * (6 * s * 2 ^ (2 * t + 4)) + 100 ≤ s * 2 ^ (3 * t) := by
        have h1 : 2 ^ (2 * t + 4) = 16 * 2 ^ (2 * t) := by
          rw [pow_add]; norm_num; ring
        have h2 : 2 ^ (3 * t) = 2 ^ t * 2 ^ (2 * t) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, h2]
        have hpos2 : 1 ≤ s * 2 ^ (2 * t) :=
          Nat.mul_pos hs_pos (Nat.two_pow_pos (2 * t))
        calc 100 * (6 * s * (16 * 2 ^ (2 * t))) + 100
            = 9600 * (s * 2 ^ (2 * t)) + 100 := by ring
          _ ≤ 9600 * (s * 2 ^ (2 * t)) + 100 * (s * 2 ^ (2 * t)) := by nlinarith
          _ = 9700 * (s * 2 ^ (2 * t)) := by ring
          _ ≤ 2 ^ 14 * (s * 2 ^ (2 * t)) := by nlinarith
          _ ≤ 2 ^ t * (s * 2 ^ (2 * t)) := Nat.mul_le_mul_right _ h2t_ge
          _ = s * (2 ^ t * 2 ^ (2 * t)) := by ring
      have hdiv := Nat.div_le_div_right (c := 100) (hmul_le.trans hm)
      have hleft : (100 * (6 * s * 2 ^ (2 * t + 4)) + 100) / 100 =
          6 * s * 2 ^ (2 * t + 4) + 1 := by omega
      omega
    have hnat_r : (6 * s * 2 ^ (2 * t + 4) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hnat
    linarith
  exact compressedProcess_impossible hℓ_pos hℓ_lt hS hG P hbeta hacc hadv hS_avg hmin hcorr

/-- **Theorem (`reptheorem thm:main`, `main_proof.tex:356-358`)**:
For `t, s ≥ 100`, `m ≥ s · 2^{3t}`, and `40 t log₂ s ≤ log₂ |S|`, there exists an `m`-row linear
operator `M : Fin m → S` admitting no `(s, t)` static cell-probe data structure. -/
public theorem main_theorem_sharp {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty)
    (ht : 100 ≤ t) (hs : 100 ≤ s)
    (hm : s * 2 ^ (3 * t) ≤ m)
    (hlogS : 40 * (t : ℝ) * Real.logb 2 s ≤ Real.logb 2 S.card) :
    ∃ M : Fin m → S, ¬ ∃ ds : StaticCellProbeDS n m s t, ds.ComputesLinear (fun i ↦ (M i).1) := by
  have hG_half : (S.card ^ m : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin m → S)).card : ℝ) := by
    have hcard : (Finset.univ : Finset (Fin m → S)).card = S.card ^ m := by
      simp [Fintype.card_pi, Fintype.card_coe]
    rw [hcard]
    push_cast
    have hnn : (0 : ℝ) ≤ (S.card ^ m : ℝ) := by positivity
    linarith
  obtain ⟨M, _, hM⟩ := main_theorem_density hS hG_half ht hs hm hlogS
  exact ⟨M, hM⟩

/-- **Theorem (`thm:informal_main` / `thm:main`, `new_introduction.tex:96-98`,
`main_proof.tex:5-7`)**:
For `t, s ≥ 100`, `m ≥ s · 2^{5t}`, and `10^4 t log₂ s ≤ log₂ |S|`, there exists an `m`-row linear
operator `M : Fin m → S` admitting no `(s, t)` static cell-probe data structure. -/
public theorem main_theorem {n m s t : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty)
    (ht : 100 ≤ t) (hs : 100 ≤ s)
    (hm : s * 2 ^ (5 * t) ≤ m)
    (hlogS : 10000 * (t : ℝ) * Real.logb 2 s ≤ Real.logb 2 S.card) :
    ∃ M : Fin m → S, ¬ ∃ ds : StaticCellProbeDS n m s t, ds.ComputesLinear (fun i ↦ (M i).1) := by
  have hm3 : s * 2 ^ (3 * t) ≤ m :=
    le_trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by norm_num) (by omega))) hm
  have hlog_nn : 0 ≤ Real.logb 2 s :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
  have hlogS' : 40 * (t : ℝ) * Real.logb 2 s ≤ Real.logb 2 S.card := by nlinarith
  exact main_theorem_sharp hS ht hs hm3 hlogS'

/-- **Query-Time Trade-Off (`eq:trade-off_ours`, `new_introduction.tex:89-93`)**:
For the full space `S = 𝔽₂ⁿ`, `s ≥ 100`, `m ≥ s · 2^{300}`, and `n ≥ 4000 log₂ s`, any universal
`(s, t)` static cell-probe data structure bound for all `m`-row linear operators over `𝔽₂ⁿ` must
satisfy `t > min (log₂(m / s) / 3, n / (40 log₂ s))`. -/
public theorem main_tradeoff_full_space {n m s t : ℕ}
    (hs : 100 ≤ s) (hm0 : s * 2 ^ 300 ≤ m)
    (hn0 : 4000 * Real.logb 2 s ≤ (n : ℝ))
    (hall : ∀ M : Fin m → Fin n → ZMod 2, ∃ ds : StaticCellProbeDS n m s t, ds.ComputesLinear M) :
    min (Real.logb 2 ((m : ℝ) / s) / 3) ((n : ℝ) / (40 * Real.logb 2 s)) < (t : ℝ) := by
  by_contra hle
  push Not at hle
  set t' : ℕ := max 100 t
  have ht'_ge : 100 ≤ t' := le_max_left 100 t
  have ht_le_t' : t ≤ t' := le_max_right 100 t
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hlog_s_pos : 0 < Real.logb 2 s :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
  have hm_t' : s * 2 ^ (3 * t') ≤ m := by
    by_cases h100 : t ≤ 100
    · have : t' = 100 := max_eq_left h100
      rw [this, show 3 * 100 = 300 by norm_num]
      exact hm0
    · have : t' = t := max_eq_right (by omega)
      rw [this]
      have h1 : (t : ℝ) ≤ Real.logb 2 ((m : ℝ) / s) / 3 := hle.trans (min_le_left _ _)
      have h2 : (3 * t : ℝ) ≤ Real.logb 2 ((m : ℝ) / s) := by linarith
      have hs_pos_nat : 0 < s := by omega
      have h2300_pos : 0 < (2 : ℕ) ^ 300 := pow_pos (by decide : 0 < (2 : ℕ)) 300
      have hmul_pos : 0 < s * (2 : ℕ) ^ 300 := Nat.mul_pos hs_pos_nat h2300_pos
      have hm_pos_nat : 0 < m := Nat.lt_of_lt_of_le hmul_pos hm0
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
      have h3 := (Real.le_logb_iff_rpow_le (by norm_num) (div_pos hm_pos hs_pos)).mp h2
      rw [le_div_iff₀ hs_pos] at h3
      have hpow : (2 : ℝ) ^ (3 * t : ℝ) = ((2 ^ (3 * t) : ℕ) : ℝ) := by
        rw [show (3 * t : ℝ) = ((3 * t : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        push_cast; rfl
      rw [hpow] at h3
      have h4 : ((s * 2 ^ (3 * t) : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast at h3 ⊢
        linarith
      exact_mod_cast h4
  have hlogS_t' : 40 * (t' : ℝ) * Real.logb 2 s ≤
      Real.logb 2 ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by
    have hcard : Real.logb 2 ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = (n : ℝ) := by
      simp [ZMod.card, Real.logb_pow]
    rw [hcard]
    by_cases h100 : t ≤ 100
    · have : t' = 100 := max_eq_left h100
      rw [this]; push_cast; linarith
    · have : t' = t := max_eq_right (by omega)
      rw [this]
      have h1 : (t : ℝ) ≤ (n : ℝ) / (40 * Real.logb 2 s) := hle.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  obtain ⟨M, hM⟩ := main_theorem_sharp (S := Finset.univ) Finset.univ_nonempty
    ht'_ge hs hm_t' hlogS_t'
  obtain ⟨ds, hds⟩ := hall (fun i ↦ (M i).1)
  refine hM ⟨⟨ds.preprocess, ds.query, fun i ↦ (ds.depth_le i).trans ht_le_t'⟩, hds⟩

/-! ### General Interactive 3-Party NOF Multiphase Lower Bound (`rem:multiphase`) -/

/-- Existence of a maximum-likelihood `t`-bit Bob reply sequence in a `MultiphaseNOFProcess`. -/
private theorem nof_exists_max_likelihood_bits {n m : ℕ} {U_ty A_msg : Type}
    (Q : MultiphaseNOFProcess n m U_ty A_msg) (M : Fin m → Fin n → ZMod 2) (i : Fin m) (t : ℕ) :
    ∃ bits : Fin t → Bool, (2 : ℝ) ^ (-(t : ℝ)) ≤
      ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
        {x | Q.bobConsistent x i (Q.merlin M x) (Q.alicePath M i t bits) = true}).toReal := by
  classical
  have hsum :
      ∑ bits : Fin t → Bool,
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | Q.bobConsistent x i (Q.merlin M x) (Q.alicePath M i t bits) = true}).toReal = 1 := by
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := by
      exact_mod_cast Fintype.card_pos
    simp_rw [toOuterMeasure_uniformOfFintype_toReal, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hcard_pos.ne']
    have hpart :
        ∑ bits : Fin t → Bool,
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
            Q.bobConsistent x i (Q.merlin M x) (Q.alicePath M i t bits) = true).card =
        Fintype.card (Fin n → ZMod 2) := by
      have hcongr (bits : Fin t → Bool) :
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
            Q.bobConsistent x i (Q.merlin M x) (Q.alicePath M i t bits) = true) =
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ (Q.runTranscript M x i t).2 = bits) := by
        ext x; simp [MultiphaseNOFProcess.bobConsistent_alicePath_iff]
      simp_rw [hcongr]
      rw [← Finset.card_univ (α := Fin n → ZMod 2)]
      exact (Finset.card_eq_sum_card_fiberwise
        (f := fun x ↦ (Q.runTranscript M x i t).2)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    exact_mod_cast hpart
  by_contra hall
  push Not at hall
  have hlt :
      ∑ bits : Fin t → Bool,
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | Q.bobConsistent x i (Q.merlin M x) (Q.alicePath M i t bits) = true}).toReal <
      ∑ _bits : Fin t → Bool, (2 : ℝ) ^ (-(t : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun bits _ ↦ hall bits
  have hrhs : ∑ _bits : Fin t → Bool, (2 : ℝ) ^ (-(t : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  linarith

/-- General 3-party NOF compression (`rem:multiphase`, `main_proof.tex:80-82`):
compress a `t`-round `MultiphaseNOFProcess` into a `CompressedProcess` by having Alice choose a
maximum-likelihood `t`-bit Bob reply sequence `bits : Fin t → Bool` and send the resulting
transcript `alicePath`. -/
public noncomputable def nofCompressedProcess {n m : ℕ} {S : Finset (Fin n → ZMod 2)}
    {G : Finset (Fin m → S)} {U_ty A_msg : Type}
    (Q : MultiphaseNOFProcess n m U_ty A_msg) (t : ℕ) :
    CompressedProcess n m S G U_ty ((Fin t → A_msg × Bool) × Bool) where
  merlin M x := Q.merlin (fun i ↦ (M.1 i).1) x
  alice M i :=
    Q.alicePath (fun k ↦ (M.1 k).1) i t
      (nof_exists_max_likelihood_bits Q (fun k ↦ (M.1 k).1) i t).choose
  bobFlag i p u x := Q.bobConsistent x i u p
  bobDetOut _ p _ _ := p.2

/-- **Remark (`rem:multiphase`, `main_proof.tex:80-82`)**:
General impossibility theorem for any `t`-round 3-party NOF Multiphase communication protocol
computing inner products on a family `G ⊆ S^m` of density at least `1/2`. -/
public theorem multiphase_nof_lower_bound {n m t : ℕ}
    {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty)
    {G : Finset (Fin m → S)} (hG_half : (S.card ^ m : ℝ) / 2 ≤ G.card)
    {U_ty A_msg : Type} [Fintype U_ty] [Fintype A_msg]
    (Q : MultiphaseNOFProcess n m U_ty A_msg)
    (hcomp : Q.ComputesOn t {M | ∃ M' ∈ G, M = fun i ↦ (M' i).1})
    (hm : 100 ≤ m)
    {beta : ℝ} (hbeta : 2 < beta)
    (hS_avg : 1 / (m - (m / 100 : ℕ) : ℝ) +
        (1 + ((m / 100 : ℕ) : ℝ) / (m - (m / 100 : ℕ) : ℝ)) *
          ((t : ℝ) * (Real.logb 2 (Fintype.card A_msg) + 1) + 1) ≤ (3 / 8 : ℝ) * beta)
    (hmin : 2 * ((t : ℝ) + 2) + 10 * beta ≤ Real.logb 2 S.card)
    (hcorr : 6 * Real.logb 2 (Fintype.card U_ty) / ((m / 100 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (-2 * ((t : ℝ) + 2))) :
    False := by
  classical
  have hG : G.Nonempty := by
    rw [← Finset.card_pos]
    have hSpos : (0 : ℝ) < S.card ^ m := pow_pos (by exact_mod_cast hS.card_pos) m
    have hGpos : (0 : ℝ) < G.card := by linarith
    exact_mod_cast hGpos
  set ℓ : ℕ := m / 100
  have hℓ_pos : 0 < ℓ := Nat.div_pos hm (by norm_num)
  have hℓ_lt : ℓ < m := Nat.div_lt_self (by omega) (by norm_num)
  let P := nofCompressedProcess (S := S) (G := G) Q t
  have hacc : ∀ (M : G) (i : Fin m),
      (1 + (2 : ℝ) ^ (-(t : ℝ))) / 2 ≤
        ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
          {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal := by
    intro M i
    refine lemma_advantage P M i ?_ ?_
    · intro x hflag
      have htr := (MultiphaseNOFProcess.bobConsistent_alicePath_iff Q
        (fun k ↦ (M.1 k).1) x i t _).mp hflag
      have hc := hcomp (fun k ↦ (M.1 k).1) ⟨M.1, M.2, rfl⟩ i x
      rw [MultiphaseNOFProcess.eval_eq_aliceOut, htr] at hc
      simpa [P, nofCompressedProcess, MultiphaseNOFProcess.alicePath_snd] using hc
    · -- Maximum-likelihood probability bound built into `nofCompressedProcess`.
      dsimp only [P, nofCompressedProcess]
      exact (nof_exists_max_likelihood_bits Q (fun k ↦ (M.1 k).1) i t).choose_spec
  have hadv : (2 : ℝ) ^ (-((t : ℝ) + 2) + 2) ≤ 2 * ((1 + (2 : ℝ) ^ (-(t : ℝ))) / 2) - 1 := by
    ring_nf; exact le_rfl
  have hS_avg' : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
      (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) *
        Real.logb 2 (Fintype.card ((Fin t → A_msg × Bool) × Bool)) ≤ (3 / 8 : ℝ) * beta := by
    have hG_pos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
    have hratio_le : (S.card ^ m : ℝ) / G.card ≤ 2 := by rw [div_le_iff₀ hG_pos]; linarith
    have hratio_pos : (0 : ℝ) < (S.card ^ m : ℝ) / G.card :=
      div_pos (pow_pos (by exact_mod_cast hS.card_pos) m) hG_pos
    have hlog_ratio_le : Real.logb 2 ((S.card ^ m : ℝ) / G.card) ≤ 1 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hratio_pos]; simpa using hratio_le
    have hden_pos : (0 : ℝ) < (m - ℓ : ℝ) := by
      have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
      linarith
    have ht1 : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) ≤ 1 / (m - ℓ : ℝ) :=
      div_le_div_of_nonneg_right hlog_ratio_le hden_pos.le
    have hA_card : Real.logb 2 (Fintype.card ((Fin t → A_msg × Bool) × Bool)) ≤
        (t : ℝ) * (Real.logb 2 (Fintype.card A_msg) + 1) + 1 := by
      have hcard_eq : Fintype.card ((Fin t → A_msg × Bool) × Bool) =
          (Fintype.card A_msg * 2) ^ t * 2 := by
        simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
      rw [hcard_eq]
      by_cases hA0 : Fintype.card A_msg = 0
      · by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [hA0, zero_mul, zero_pow ht0, zero_mul, Nat.cast_zero, Real.logb_zero]
          have : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
          linarith
      · have hA_pos : (0 : ℝ) < Fintype.card A_msg := by exact_mod_cast Nat.pos_of_ne_zero hA0
        push_cast
        rw [Real.logb_mul (pow_ne_zero t (by positivity)) (by norm_num),
          Real.logb_pow, Real.logb_mul hA_pos.ne' (by norm_num),
          Real.logb_self_eq_one (by norm_num)]
    have hcoeff_nn : 0 ≤ 1 + (ℓ : ℝ) / (m - ℓ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hA_card hcoeff_nn
    linarith
  exact compressedProcess_impossible hℓ_pos hℓ_lt hS hG P hbeta hacc hadv hS_avg'
    (by linarith) hcorr

/-! ### Dynamic Multiphase Problem (`cor:multiphase`, `new_introduction.tex:122-124`) -/

/-- Apply a finite overlay of in-query writes to a 1-bit cell-probe memory. -/
public def applyOverlay {cells : ℕ} (m : Cslib.CellProbe.Mem cells 1)
    (ov : Fin cells → Option (Fin 2)) : Cslib.CellProbe.Mem cells 1 :=
  fun c ↦ match ov c with
    | some v => v
    | none => m c

/-- Convert a 1-bit `Cslib.CellProbe.Mem cells 1` to a Boolean array `Fin cells → Bool`. -/
public def memToBool {cells : ℕ} (m : Cslib.CellProbe.Mem cells 1) : Fin cells → Bool :=
  fun c ↦ decide ((m c).1 = 1)

/-- Compile any stateful 1-bit `Cslib.CellProbe.ProbeTree cells 1 Bool` into a pure read-only
`Cslib.DecisionTree (Fin cells) Bool` by tracking in-query writes in a local overlay. -/
public def probeTreeToDecisionTree {cells : ℕ} :
    Cslib.CellProbe.ProbeTree cells 1 Bool → (Fin cells → Option (Fin 2)) →
      Cslib.DecisionTree (Fin cells) Bool
  | .pure b, _ => .leaf b
  | .liftBind (.read c) k, ov =>
      match ov c with
      | some v => probeTreeToDecisionTree (k v) ov
      | none =>
          .node c
            (probeTreeToDecisionTree (k ⟨0, by decide⟩) ov)
            (probeTreeToDecisionTree (k ⟨1, by decide⟩) ov)
  | .liftBind (.write c v) k, ov =>
      probeTreeToDecisionTree (k PUnit.unit) (Function.update ov c (some v))

/-- Compiling a `ProbeTree` to a read-only `DecisionTree` preserves evaluation on every memory. -/
public theorem eval_probeTreeToDecisionTree {cells : ℕ}
    (t : Cslib.CellProbe.ProbeTree cells 1 Bool)
    (ov : Fin cells → Option (Fin 2)) (m : Cslib.CellProbe.Mem cells 1) :
    (probeTreeToDecisionTree t ov).eval (memToBool m) = (t.run (applyOverlay m ov)).1 := by
  induction t generalizing ov with
  | pure b => rfl
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [probeTreeToDecisionTree, Cslib.CellProbe.ProbeTree.run]
      cases hov : ov c with
      | some v =>
        simp only [applyOverlay, hov]
        exact ih v ov
      | none =>
        simp only [applyOverlay, hov, Cslib.DecisionTree.eval_node, memToBool]
        rcases Fin.exists_fin_two.mp ⟨m c, rfl⟩ with h0 | h1
        · rw [h0]
          exact ih ⟨0, by decide⟩ ov
        · rw [h1]
          exact ih ⟨1, by decide⟩ ov
    | write c v =>
      have hupd : Function.update (applyOverlay m ov) c v =
          applyOverlay m (Function.update ov c (some v)) := by
        funext j
        by_cases hj : j = c
        · subst hj; simp [applyOverlay]
        · simp [applyOverlay, Function.update_of_ne hj]
      simp only [probeTreeToDecisionTree, Cslib.CellProbe.ProbeTree.run, hupd]
      exact ih PUnit.unit (Function.update ov c (some v))

/-- Compiling a `ProbeTree` to a read-only `DecisionTree` does not increase depth. -/
public theorem depth_probeTreeToDecisionTree_le {cells : ℕ}
    (t : Cslib.CellProbe.ProbeTree cells 1 Bool) (ov : Fin cells → Option (Fin 2)) :
    (probeTreeToDecisionTree t ov).depth ≤ t.depth := by
  induction t generalizing ov with
  | pure b => exact le_rfl
  | liftBind q cont ih =>
    cases q with
    | read c =>
      simp only [probeTreeToDecisionTree, Cslib.CellProbe.ProbeTree.depth]
      cases ov c with
      | some v =>
        exact (ih v ov).trans ((Finset.le_sup (f :=
          fun v ↦ Cslib.CellProbe.ProbeTree.depth (cont v))
          (Finset.mem_univ v)).trans (Nat.le_succ _))
      | none =>
        simp only [Cslib.DecisionTree.depth_node, Nat.add_le_add_iff_right, max_le_iff]
        exact ⟨(ih ⟨0, by decide⟩ ov).trans
            (Finset.le_sup (f := fun v ↦ Cslib.CellProbe.ProbeTree.depth (cont v))
              (Finset.mem_univ _)),
          (ih ⟨1, by decide⟩ ov).trans
            (Finset.le_sup (f := fun v ↦ Cslib.CellProbe.ProbeTree.depth (cont v))
              (Finset.mem_univ _))⟩
    | write c v =>
      simp only [probeTreeToDecisionTree, Cslib.CellProbe.ProbeTree.depth]
      exact (ih PUnit.unit _).trans (Nat.le_succ _)

/-- Set of cell indices queried anywhere in a `Cslib.DecisionTree`. -/
public def decisionTreeUsedCells {ι β : Type*} [DecidableEq ι] :
    Cslib.DecisionTree ι β → Finset ι
  | .leaf _ => ∅
  | .node i l r => insert i (decisionTreeUsedCells l ∪ decisionTreeUsedCells r)

/-- A decision tree of depth `d` queries at most `2^d - 1` distinct cells. -/
public theorem card_decisionTreeUsedCells_le {ι β : Type*} [DecidableEq ι]
    (T : Cslib.DecisionTree ι β) :
    (decisionTreeUsedCells T).card ≤ 2 ^ T.depth - 1 := by
  induction T with
  | leaf _ => simp [decisionTreeUsedCells]
  | node i l r ihl ihr =>
    simp only [decisionTreeUsedCells, Cslib.DecisionTree.depth_node]
    have h1 := Finset.card_insert_le i (decisionTreeUsedCells l ∪ decisionTreeUsedCells r)
    have h2 := Finset.card_union_le (decisionTreeUsedCells l) (decisionTreeUsedCells r)
    have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hpos : 1 ≤ 2 ^ max l.depth r.depth := Nat.one_le_two_pow
    have hposl : 1 ≤ 2 ^ l.depth := Nat.one_le_two_pow
    have hposr : 1 ≤ 2 ^ r.depth := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Reindex a `DecisionTree ι β` along a map `f : ι → κ` on coordinates. -/
private def reindexDecisionTree {ι κ β : Type*} (f : ι → κ) :
    Cslib.DecisionTree ι β → Cslib.DecisionTree κ β
  | .leaf b => .leaf b
  | .node i l r => .node (f i) (reindexDecisionTree f l) (reindexDecisionTree f r)

private theorem depth_reindexDecisionTree {ι κ β : Type*} (f : ι → κ)
    (T : Cslib.DecisionTree ι β) :
    (reindexDecisionTree f T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node i l r ihl ihr => simp [reindexDecisionTree, ihl, ihr]

private theorem eval_reindexDecisionTree {ι κ β : Type*} (f : ι → κ)
    (T : Cslib.DecisionTree ι β) (u : κ → Bool) :
    (reindexDecisionTree f T).eval u = T.eval (u ∘ f) := by
  induction T with
  | leaf _ => rfl
  | node i l r ihl ihr => simp [reindexDecisionTree, ihl, ihr]

private theorem eval_eq_of_eq_on_usedCells {ι β : Type*} [DecidableEq ι]
    (T : Cslib.DecisionTree ι β) {u₁ u₂ : ι → Bool}
    (h : ∀ i ∈ decisionTreeUsedCells T, u₁ i = u₂ i) :
    T.eval u₁ = T.eval u₂ := by
  induction T with
  | leaf _ => rfl
  | node i l r ihl ihr =>
    simp only [Cslib.DecisionTree.eval_node]
    have hi : u₁ i = u₂ i := h i (Finset.mem_insert_self i _)
    rw [hi]
    cases u₂ i
    · exact ihl fun j hj ↦
        h j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    · exact ihr fun j hj ↦
        h j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))

/-- Look up the value written to active cell `c` in Merlin's update transcript `u`. -/
private def lookupUpdate {s_act u_max : ℕ}
    (u : Fin u_max → Option (Fin s_act × Bool)) (c : Fin s_act) : Option Bool :=
  (List.finRange u_max).findSome? fun k ↦
    match u k with
    | some (c', b) => if c' = c then some b else none
    | none => none

/-- General non-asymptotic lower bound for any dynamic 1-bit `DynamicMultiphaseDS` (with
ARBITRARY total space `cells`!): compiling all `m` queries to read-only decision trees on the
active cell set `Active` (`|Active| ≤ m · 2^{t_q}`) yields a `CompressedProcess` contradicting
`compressedProcess_impossible` whenever the update and query times are too small. -/
public theorem dynamicMultiphase_lower_bound {n m cells t_u t_q : ℕ}
    (ds : DynamicMultiphaseDS n m cells t_u t_q)
    (hm : 100 ≤ m)
    {beta : ℝ} (hbeta : 2 < beta)
    (hS_avg :
      (1 + ((m / 100 : ℕ) : ℝ) / (m - (m / 100 : ℕ) : ℝ)) *
        ((t_q : ℝ) * (Real.logb 2 (max 1 (m * 2 ^ t_q)) + 2) + 1) ≤ (3 / 8 : ℝ) * beta)
    (hmin : 2 * ((t_q : ℝ) + 2) + 10 * beta ≤ (n : ℝ))
    (hcorr :
      6 * ((n * t_u : ℕ) : ℝ) * Real.logb 2 (2 * (max 1 (m * 2 ^ t_q)) + 1) /
        ((m / 100 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-2 * ((t_q : ℝ) + 2))) :
    False := by
  classical
  -- Step 1: Compile every `ds.query i` to a read-only decision tree on `Fin cells`.
  let Q : Fin m → Cslib.DecisionTree (Fin cells) Bool :=
    fun i ↦ probeTreeToDecisionTree (ds.query i) (fun _ ↦ none)
  have hQ_depth (i : Fin m) : (Q i).depth ≤ t_q :=
    (depth_probeTreeToDecisionTree_le (ds.query i) _).trans (ds.query_depth_le i)
  have hQ_eval (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
      (Q i).eval (memToBool ((ds.update x).nextMem (ds.preprocess M))) =
        decide (M i ⬝ᵥ x = 1) := by
    have h1 := eval_probeTreeToDecisionTree (ds.query i) (fun _ ↦ none)
      ((ds.update x).nextMem (ds.preprocess M))
    have hov : applyOverlay ((ds.update x).nextMem (ds.preprocess M)) (fun _ ↦ none) =
        (ds.update x).nextMem (ds.preprocess M) := by funext c; rfl
    rw [hov] at h1
    exact h1.trans (ds.correct M x i)
  -- Step 2: Project onto the active cell set `Active = ⋃ i, usedCells (Q i)` (`|Active| ≤
  -- m·2^{t_q}`).
  let Active : Finset (Fin cells) := Finset.univ.biUnion fun i : Fin m ↦ decisionTreeUsedCells (Q i)
  have hActive_card : Active.card ≤ m * 2 ^ t_q := by
    calc Active.card
        ≤ ∑ i : Fin m, (decisionTreeUsedCells (Q i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 2 ^ t_q := Finset.sum_le_sum fun i _ ↦
            (card_decisionTreeUsedCells_le (Q i)).trans
              ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (hQ_depth i)))
      _ = m * 2 ^ t_q := by simp
  set s_act : ℕ := max 1 Active.card
  have hs_act_pos : 0 < s_act := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hs_act_le : s_act ≤ max 1 (m * 2 ^ t_q) := max_le_max_left 1 hActive_card
  let eAct : Active ≃ Fin Active.card := Fintype.equivFinOfCardEq (Fintype.card_coe Active)
  let toAct : Fin cells → Fin s_act := fun c ↦
    if hc : c ∈ Active then ⟨(eAct ⟨c, hc⟩).1, lt_of_lt_of_le (eAct ⟨c, hc⟩).2 (le_max_right 1 _)⟩
    else ⟨0, hs_act_pos⟩
  let ofAct : Fin s_act → Option (Fin cells) := fun a ↦
    if ha : a.1 < Active.card then some (eAct.symm ⟨a.1, ha⟩).1 else none
  have hofAct_toAct (c : Fin cells) (hc : c ∈ Active) : ofAct (toAct c) = some c := by
    have hlt : (eAct ⟨c, hc⟩).1 < Active.card := (eAct ⟨c, hc⟩).2
    simp only [toAct, ofAct, dite_eq_left hc, dite_eq_left hlt, Fin.eta, Equiv.symm_apply_apply]
  let Q_act : Fin m → Cslib.DecisionTree (Fin s_act) Bool :=
    fun i ↦ reindexDecisionTree toAct (Q i)
  have hQ_act_depth (i : Fin m) : (Q_act i).depth ≤ t_q := by
    rw [depth_reindexDecisionTree]; exact hQ_depth i
  let restrictBool : Cslib.CellProbe.Mem cells 1 → (Fin s_act → Bool) := fun mem a ↦
    match ofAct a with
    | some c => memToBool mem c
    | none => false
  have hQ_act_eval (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
      (Q_act i).eval (restrictBool ((ds.update x).nextMem (ds.preprocess M))) =
        decide (M i ⬝ᵥ x = 1) := by
    rw [eval_reindexDecisionTree]
    refine (eval_eq_of_eq_on_usedCells (Q i) fun c hc ↦ ?_).trans (hQ_eval M x i)
    have hcA : c ∈ Active := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
    simp only [Function.comp_apply, restrictBool, hofAct_toAct c hcA]
  -- Step 3: Build `CompressedProcess` on `S = univ`, `G = univ`!
  -- Merlin sends the `≤ n * t_u` modified active cells `(a, new_bit)`.
  -- Alice sends `(path_steps : Fin t_q → Fin s_act × Bool × Bool, leaf_out : Bool)` where the
  -- third component `allowUnmod := decide (branch = mem_pre a)` allows Bob to check consistency!
  let S : Finset (Fin n → ZMod 2) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  have : Nonempty S := hS.to_subtype
  let G : Finset (Fin m → S) := Finset.univ
  have hG : G.Nonempty := Finset.univ_nonempty
  let U_ty := Fin (n * t_u) → Option (Fin s_act × Bool)
  let Msg := (Fin t_q → Fin s_act × Bool × Bool) × Bool
  let merlinFn : G → (Fin n → ZMod 2) → U_ty := fun M x ↦
    let Mraw : Fin m → Fin n → ZMod 2 := fun i ↦ (M.1 i).1
    let pre := ds.preprocess Mraw
    let post := (ds.update x).nextMem pre
    let probed : Finset (Fin cells) := (ds.update x).probedCells pre
    let eP : Fin probed.card ≃ probed := (Fintype.equivFinOfCardEq (Fintype.card_coe probed)).symm
    fun k ↦
      if hk : k.1 < probed.card then
        let c := (eP ⟨k.1, hk⟩).1
        if hc : c ∈ Active then
          some (toAct c, memToBool post c)
        else none
      else none
  -- Key lookup invariant for Merlin's message!
  have hlookup (M : G) (x : Fin n → ZMod 2) (a : Fin s_act) :
      let Mraw : Fin m → Fin n → ZMod 2 := fun i ↦ (M.1 i).1
      let pre := ds.preprocess Mraw
      let post := (ds.update x).nextMem pre
      (match lookupUpdate (merlinFn M x) a with
        | some b => b
        | none => restrictBool pre a) = restrictBool post a := by
    dsimp only
    set Mraw : Fin m → Fin n → ZMod 2 := fun i ↦ (M.1 i).1
    set pre := ds.preprocess Mraw
    set post := (ds.update x).nextMem pre
    set probed := (ds.update x).probedCells pre
    have hprobed_le : probed.card ≤ n * t_u :=
      (Cslib.CellProbe.ProbeTree.card_probedCells_le_probes _ _).trans
        (ds.update_probes_le Mraw x)
    cases hlu : lookupUpdate (merlinFn M x) a with
    | some b =>
      -- Some entry `k` yielded `some (a, b)` where `c ∈ Active` and `toAct c = a` and `b = post c`.
      have hfind := List.exists_of_findSome?_eq_some hlu
      obtain ⟨k, _, hk_eq⟩ := hfind
      dsimp only [merlinFn] at hk_eq
      split_ifs at hk_eq with hk hc
      dsimp only at hk_eq
      split_ifs at hk_eq with hact
      simp only [Option.some.injEq] at hk_eq
      subst hk_eq
      rw [← hact]
      simp only [restrictBool, hofAct_toAct _ hc]
      rfl
    | none =>
      -- No entry `k` matched `a`: either `ofAct a = none` or `c = ofAct a` was not probed!
      cases ha : ofAct a with
      | none => simp [restrictBool, ha]
      | some c =>
        simp only [restrictBool, ha]
        have hcA : c ∈ Active := by
          dsimp only [ofAct] at ha
          split_ifs at ha with hlt
          simp only [Option.some.injEq] at ha
          rw [← ha]
          exact (eAct.symm ⟨a.1, hlt⟩).2
        have htoAct_c : toAct c = a := by
          dsimp only [ofAct] at ha
          split_ifs at ha with hlt
          simp only [Option.some.injEq] at ha
          ext
          simp only [toAct, dite_eq_left hcA]
          have hsub : (⟨c, hcA⟩ : Active) = eAct.symm ⟨a.1, hlt⟩ := Subtype.ext ha.symm
          rw [hsub, Equiv.apply_symm_apply]
        have hc_not_probed : c ∉ probed := by
          intro hcp
          let eP : Fin probed.card ≃ probed :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe probed)).symm
          let idx : Fin probed.card := eP.symm ⟨c, hcp⟩
          let k : Fin (n * t_u) := ⟨idx.1, lt_of_lt_of_le idx.2 hprobed_le⟩
          have hnone := List.findSome?_eq_none_iff.mp hlu k (List.mem_finRange k)
          have hval : merlinFn M x k = some (a, memToBool post c) := by
            dsimp only [merlinFn]
            rw [dite_eq_left idx.2]
            change (if hc : (eP ⟨idx.1, idx.2⟩).1 ∈ Active then
              some (toAct (eP ⟨idx.1, idx.2⟩).1, memToBool post (eP ⟨idx.1, idx.2⟩).1)
              else none) = some (a, memToBool post c)
            have heP : (eP ⟨idx.1, idx.2⟩).1 = c := by
              change (eP (eP.symm ⟨c, hcp⟩)).1 = c
              rw [Equiv.apply_symm_apply]
            simp only [heP, dite_eq_left hcA, htoAct_c]
          rw [hval] at hnone
          simp at hnone
        have hsame := Cslib.CellProbe.ProbeTree.nextMem_eq_of_notMem_probedCells
          (ds.update x) pre hc_not_probed
        dsimp only [memToBool, post, Cslib.CellProbe.ProbeTree.nextMem]
        rw [hsame]
  -- Build Alice's max-likelihood path in `FullDecisionTree.ofDecisionTree hs_act_pos t_q (Q_act
  -- i)`.
  let aliceT : Fin m → FullDecisionTree s_act t_q :=
    fun i ↦ FullDecisionTree.ofDecisionTree hs_act_pos t_q (Q_act i) (hQ_act_depth i)
  let aliceUPost : G → (Fin n → ZMod 2) → (Fin s_act → Bool) :=
    fun M x ↦ restrictBool ((ds.update x).nextMem (ds.preprocess (fun k ↦ (M.1 k).1)))
  let aliceBits : G → Fin m → (Fin t_q → Bool) :=
    fun M i ↦ (FullDecisionTree.exists_max_likelihood_path (aliceT i) (aliceUPost M)).choose
  let P : CompressedProcess n m S G U_ty Msg :=
    { merlin := merlinFn
      alice := fun M i ↦
        let preBool := restrictBool (ds.preprocess (fun k ↦ (M.1 k).1))
        let fp := (aliceT i).pathOfBits (aliceBits M i)
        (fun k ↦ ((fp.1 k).1, (fp.1 k).2, decide ((fp.1 k).2 = preBool (fp.1 k).1)), fp.2)
      bobFlag := fun _ p u _ ↦
        decide (∀ k : Fin t_q,
          match lookupUpdate u (p.1 k).1 with
          | some b => b = (p.1 k).2.1
          | none => (p.1 k).2.2 = true)
      bobDetOut := fun _ p _ _ ↦ p.2 }
  -- Verify `bobFlag` matches `pathAgrees` on `restrictBool post`!
  have hacc : ∀ (M : G) (i : Fin m),
      (1 + (2 : ℝ) ^ (-(t_q : ℝ))) / 2 ≤
        ((uniformOfFintype ((Fin n → ZMod 2) × Bool)).toOuterMeasure
          {xr | P.output M xr.1 i xr.2 = decide ((M.1 i).1 ⬝ᵥ xr.1 = 1)}).toReal := by
    intro M i
    have hbits :=
      (FullDecisionTree.exists_max_likelihood_path (aliceT i) (aliceUPost M)).choose_spec
    have hflag_iff (x : Fin n → ZMod 2) :
        P.bobFlag i (P.alice M i) (P.merlin M x) x = true ↔
          FullDecisionTree.pathAgrees ((aliceT i).pathOfBits (aliceBits M i))
            (aliceUPost M x) = true := by
      rw [FullDecisionTree.pathAgrees_eq_true_iff]
      simp only [P, decide_eq_true_eq]
      refine forall_congr' fun k ↦ ?_
      have hlu := hlookup M x (((aliceT i).pathOfBits (aliceBits M i)).1 k).1
      cases hval : lookupUpdate (merlinFn M x) (((aliceT i).pathOfBits (aliceBits M i)).1 k).1 with
      | some b =>
        simp only [hval] at hlu ⊢
        change (b = (((aliceT i).pathOfBits (aliceBits M i)).1 k).2) ↔
          aliceUPost M x (((aliceT i).pathOfBits (aliceBits M i)).1 k).1 = _
        dsimp only [aliceUPost]
        rw [← hlu]
      | none =>
        simp only [hval] at hlu ⊢
        change ((((aliceT i).pathOfBits (aliceBits M i)).1 k).2 =
          restrictBool (ds.preprocess (fun k ↦ (M.1 k).1))
            (((aliceT i).pathOfBits (aliceBits M i)).1 k).1) ↔
          aliceUPost M x (((aliceT i).pathOfBits (aliceBits M i)).1 k).1 =
            (((aliceT i).pathOfBits (aliceBits M i)).1 k).2
        dsimp only [aliceUPost]
        rw [← hlu, eq_comm]
    refine lemma_advantage P M i ?_ ?_
    · intro x hflag
      have hpa := (hflag_iff x).mp hflag
      have he1 := FullDecisionTree.eval_eq_snd_of_pathAgrees (aliceT i) (aliceBits M i)
        (aliceUPost M x) hpa
      have he2 := FullDecisionTree.eval_ofDecisionTree hs_act_pos t_q (Q_act i)
        (hQ_act_depth i) (aliceUPost M x)
      have he3 := hQ_act_eval (fun k ↦ (M.1 k).1) x i
      exact he1.symm.trans (he2.trans he3)
    · convert hbits using 3
      ext x; exact hflag_iff x
  -- Step 4: Invoke `compressedProcess_impossible`!
  set ℓ : ℕ := m / 100
  have hℓ_pos : 0 < ℓ := Nat.div_pos hm (by norm_num)
  have hℓ_lt : ℓ < m := Nat.div_lt_self (by omega) (by norm_num)
  have hadv : (2 : ℝ) ^ (-((t_q : ℝ) + 2) + 2) ≤ 2 * ((1 + (2 : ℝ) ^ (-(t_q : ℝ))) / 2) - 1 := by
    ring_nf; exact le_rfl
  have hS_avg' : Real.logb 2 ((S.card ^ m : ℝ) / G.card) / (m - ℓ : ℝ) +
      (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) * Real.logb 2 (Fintype.card Msg) ≤ (3 / 8 : ℝ) * beta := by
    have hGcard : (G.card : ℝ) = (S.card ^ m : ℝ) := by
      have : G.card = S.card ^ m := by simp [G, Fintype.card_pi, Fintype.card_coe]
      exact_mod_cast this
    have hrat : Real.logb 2 ((S.card ^ m : ℝ) / G.card) = 0 := by
      rw [hGcard, div_self (pow_ne_zero m (by exact_mod_cast hS.card_pos.ne')), Real.logb_one]
    rw [hrat, zero_div, zero_add]
    have hMsg_le : Real.logb 2 (Fintype.card Msg) ≤
        (t_q : ℝ) * (Real.logb 2 (max 1 (m * 2 ^ t_q)) + 2) + 1 := by
      have hcard_msg : Fintype.card Msg = (s_act * 4) ^ t_q * 2 := by
        simp [Msg, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
      rw [hcard_msg]
      have hs_r : (0 : ℝ) < s_act := by exact_mod_cast hs_act_pos
      push_cast
      rw [Real.logb_mul (pow_ne_zero t_q (by positivity)) (by norm_num),
        Real.logb_pow, Real.logb_mul hs_r.ne' (by norm_num),
        Real.logb_self_eq_one (by norm_num)]
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      rw [hlog4]
      have hmono : Real.logb 2 s_act ≤ Real.logb 2 (max 1 (m * 2 ^ t_q) : ℕ) :=
        Real.logb_le_logb_of_le (by norm_num) hs_r (by exact_mod_cast hs_act_le)
      have hpush : ((max 1 (m * 2 ^ t_q) : ℕ) : ℝ) = max 1 ((m : ℝ) * (2 : ℝ) ^ t_q) := by
        push_cast; rfl
      rw [hpush] at hmono
      nlinarith
    have hcoeff_nn : 0 ≤ 1 + (ℓ : ℝ) / (m - ℓ : ℝ) := by
      have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
      positivity
    exact (mul_le_mul_of_nonneg_left hMsg_le hcoeff_nn).trans hS_avg
  have hmin' : (n : ℝ) + 2 * ((t_q : ℝ) + 2) ≤ (n : ℝ) + Real.logb 2 S.card - 10 * beta := by
    have hScard : Real.logb 2 (S.card : ℝ) = (n : ℝ) := by
      simp [S, ZMod.card, Real.logb_pow]
    rw [hScard]; linarith
  have hcorr' : 6 * Real.logb 2 (Fintype.card U_ty) / (ℓ : ℝ) ≤
      (2 : ℝ) ^ (-2 * ((t_q : ℝ) + 2)) := by
    have hU_card : Fintype.card U_ty = (2 * s_act + 1) ^ (n * t_u) := by
      simp only [U_ty, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
      congr 1; ring
    have hU_le : Real.logb 2 (Fintype.card U_ty) ≤
        ((n * t_u : ℕ) : ℝ) * Real.logb 2 (2 * (max 1 (m * 2 ^ t_q)) + 1) := by
      rw [hU_card, Nat.cast_pow, Real.logb_pow]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hpos : (0 : ℝ) < (2 * s_act + 1 : ℕ) := by positivity
      have hle : ((2 * s_act + 1 : ℕ) : ℝ) ≤ 2 * ((max 1 (m * 2 ^ t_q) : ℕ) : ℝ) + 1 := by
        have hnat : 2 * s_act + 1 ≤ 2 * max 1 (m * 2 ^ t_q) + 1 := by omega
        have hcast : ((2 * s_act + 1 : ℕ) : ℝ) ≤ ((2 * max 1 (m * 2 ^ t_q) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcast
      exact Real.logb_le_logb_of_le (by norm_num) hpos hle
    have hℓ_pos_r : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU_le (by norm_num : (0 : ℝ) ≤ 6)) hℓ_pos_r.le
    rw [← mul_assoc] at hdiv
    exact hdiv.trans hcorr
  exact compressedProcess_impossible hℓ_pos hℓ_lt hS hG P hbeta hacc hadv hS_avg' hmin' hcorr'

/-- Helper for `corollary_multiphase` keeping `m = 2 ^ Nat.sqrt n` opaque so `isDefEq` never
unfolds large powers of `2`. -/
private theorem corollary_multiphase_aux (C : ℝ) (hC : 0 < C) (K : ℕ)
    (hK_ge_C : C ≤ K) (hK_pos : 1 ≤ K)
    (n m cells t_u t_q : ℕ) (hn : (2000 * K + 20000) ^ 2 ≤ n)
    (hm_eq : m = 2 ^ Nat.sqrt n)
    (hupd : (n * t_u : ℝ) ≤ C * (m : ℝ) ^ (99 / 100 : ℝ))
    (ds : DynamicMultiphaseDS n m cells t_u t_q) :
    Real.sqrt n / 500 ≤ (t_q : ℝ) := by
  set r : ℕ := Nat.sqrt n
  have hr_ge : 2000 * K + 20000 ≤ r := by
    have hsq : 2000 * K + 20000 = Nat.sqrt ((2000 * K + 20000) ^ 2) := by
      rw [pow_two]; exact (Nat.sqrt_eq _).symm
    rw [hsq]
    exact Nat.sqrt_le_sqrt hn
  have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg n), pow_two]
    exact_mod_cast Nat.sqrt_le n
  have hsqrt_lt : Real.sqrt n < (r : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity), pow_two]
    have hnat : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    have hcast : (n : ℝ) < (((r + 1) * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  by_contra htq_lt
  push Not at htq_lt
  have htq_bound : (t_q : ℝ) ≤ (r : ℝ) / 499 := by
    have hr_r : (20000 : ℝ) ≤ r := by exact_mod_cast (by omega : 20000 ≤ r)
    linarith
  have htq_nat : 499 * t_q ≤ r := by
    have : (499 * t_q : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hm_ge : 100 ≤ m := by
    rw [hm_eq]
    have h1 : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) h1
  set ℓ : ℕ := m / 100
  have hℓ_pos : 0 < ℓ := Nat.div_pos hm_ge (by norm_num)
  have h100ℓ : 100 * ℓ ≤ m := Nat.mul_div_le m 100
  have hℓ_lt : ℓ < m := Nat.div_lt_self (by omega) (by norm_num)
  have hm_pos : 1 ≤ m * 2 ^ t_q := by
    rw [hm_eq]
    exact Nat.mul_pos (Nat.two_pow_pos r) (Nat.two_pow_pos t_q)
  have hmax_eq : max 1 (m * 2 ^ t_q) = 2 ^ (r + t_q) := by
    rw [max_eq_right hm_pos, hm_eq, ← pow_add]
  have hmax_real : max (1 : ℝ) ((m : ℝ) * (2 : ℝ) ^ t_q) = (2 : ℝ) ^ (r + t_q) := by
    have h1 : ((max 1 (m * 2 ^ t_q) : ℕ) : ℝ) = max (1 : ℝ) ((m : ℝ) * (2 : ℝ) ^ t_q) := by
      push_cast; rfl
    rw [← h1, hmax_eq]; push_cast; rfl
  have hmax_nat_cast : ((max 1 (m * 2 ^ t_q) : ℕ) : ℝ) = (2 : ℝ) ^ (r + t_q) := by
    rw [hmax_eq]; push_cast; rfl
  set beta : ℝ := 3 * ((t_q : ℝ) * ((r : ℝ) + (t_q : ℝ) + 2) + 1)
  have hbeta : 2 < beta := by
    have : 0 ≤ (t_q : ℝ) * ((r : ℝ) + (t_q : ℝ) + 2) := by positivity
    dsimp only [beta]; linarith
  have hS_avg :
      (1 + (ℓ : ℝ) / (m - ℓ : ℝ)) *
        ((t_q : ℝ) * (Real.logb 2 (max 1 ((m : ℝ) * (2 : ℝ) ^ t_q)) + 2) + 1) ≤
      (3 / 8 : ℝ) * beta := by
    rw [hmax_real, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hden_pos : (0 : ℝ) < (m - ℓ : ℝ) := by
      have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast hℓ_lt
      linarith
    have hfrac : (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 1 / 99 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have : 100 * (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h100ℓ
      linarith
    have hnn : 0 ≤ (t_q : ℝ) * (((r + t_q : ℕ) : ℝ) + 2) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show 1 + (ℓ : ℝ) / (m - ℓ : ℝ) ≤ 9 / 8 by linarith)
      hnn
    push_cast at hmul ⊢
    dsimp only [beta]
    linarith
  have hmin : 2 * ((t_q : ℝ) + 2) + 10 * beta ≤ (n : ℝ) := by
    have hr2_le_n : (r : ℝ) ^ 2 ≤ (n : ℝ) := by
      rw [pow_two]; exact_mod_cast Nat.sqrt_le n
    have hr_r : (20000 : ℝ) ≤ r := by exact_mod_cast (by omega : 20000 ≤ r)
    have htq_nn : (0 : ℝ) ≤ t_q := Nat.cast_nonneg t_q
    have hstep : (t_q : ℝ) * ((r : ℝ) + (t_q : ℝ) + 2) ≤ (r : ℝ) ^ 2 / 40 := by
      nlinarith only [htq_bound, hr_r, htq_nn]
    dsimp only [beta]
    nlinarith only [hstep, hr2_le_n, hr_r, htq_bound, htq_nn]
  have hcorr :
      6 * ((n * t_u : ℕ) : ℝ) * Real.logb 2 (2 * ((max 1 (m * 2 ^ t_q) : ℕ) : ℝ) + 1) /
        (ℓ : ℝ) ≤ (2 : ℝ) ^ (-2 * ((t_q : ℝ) + 2)) := by
    rw [hmax_nat_cast]
    have hlog_ub : Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1) ≤ (r : ℝ) + (t_q : ℝ) + 2 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
      have h1 : (2 : ℝ) ^ ((r : ℝ) + (t_q : ℝ) + 2) = 4 * (2 : ℝ) ^ (r + t_q) := by
        rw [show (r : ℝ) + (t_q : ℝ) + 2 = ((r + t_q + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_add]
        norm_num; ring
      rw [h1]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + t_q) := one_le_pow₀ (by norm_num)
      linarith
    have hℓ_lb : (m : ℝ) / 200 ≤ (ℓ : ℝ) := by
      have h200 : 200 ≤ m := by
        rw [hm_eq]
        have : 2 ^ 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact le_trans (by norm_num) this
      have : m ≤ 200 * ℓ := by omega
      have : (m : ℝ) ≤ 200 * (ℓ : ℝ) := by exact_mod_cast this
      linarith
    have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hcast_ntu : ((n * t_u : ℕ) : ℝ) = (n : ℝ) * (t_u : ℝ) := by push_cast; rfl
    rw [hcast_ntu]
    have hnum_le : 6 * ((n : ℝ) * (t_u : ℝ)) * Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1) ≤
        6 * (C * (m : ℝ) ^ (99 / 100 : ℝ)) * ((r : ℝ) + (t_q : ℝ) + 2) := by
      have harg_ge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (r + t_q) + 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (r + t_q) := one_le_pow₀ (by norm_num)
        linarith
      have hlog_nn : 0 ≤ Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1) :=
        Real.logb_nonneg (by norm_num) harg_ge1
      calc 6 * ((n : ℝ) * (t_u : ℝ)) * Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1)
          ≤ 6 * (C * (m : ℝ) ^ (99 / 100 : ℝ)) * Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupd (by norm_num)) hlog_nn
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have hdiv_le :
        6 * ((n : ℝ) * (t_u : ℝ)) * Real.logb 2 (2 * (2 : ℝ) ^ (r + t_q) + 1) / (ℓ : ℝ) ≤
        1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) * (m : ℝ) ^ (-(1 / 100 : ℝ)) := by
      calc _ ≤ 6 * (C * (m : ℝ) ^ (99 / 100 : ℝ)) * ((r : ℝ) + (t_q : ℝ) + 2) /
              ((m : ℝ) / 200) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hℓ_lb
        _ = 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) *
              ((m : ℝ) ^ (99 / 100 : ℝ) / (m : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) * (m : ℝ) ^ (-(1 / 100 : ℝ)) := by
            rw [← Real.rpow_sub hm_pos_r]; norm_num
    refine hdiv_le.trans ?_
    have hm_rpow : (m : ℝ) ^ (-(1 / 100 : ℝ)) = (2 : ℝ) ^ (-(r : ℝ) / 100) := by
      have hm_cast : (m : ℝ) = (2 : ℝ) ^ (r : ℝ) := by
        rw [hm_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [hm_cast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hm_rpow, show (2 : ℝ) ^ (-2 * ((t_q : ℝ) + 2)) =
        (2 : ℝ) ^ ((r : ℝ) / 100 - 2 * ((t_q : ℝ) + 2)) * (2 : ℝ) ^ (-(r : ℝ) / 100) by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set e : ℕ := r / 200
    have he_le : (e : ℝ) ≤ (r : ℝ) / 100 - 2 * ((t_q : ℝ) + 2) := by
      have he1 : (e : ℝ) ≤ (r : ℝ) / 200 := by
        have : 200 * e ≤ r := Nat.mul_div_le r 200
        have : (200 * e : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
        linarith
      have hr_r : (20000 : ℝ) ≤ r := by exact_mod_cast (by omega : 20000 ≤ r)
      linarith
    have he_ge : 10 * K + 100 ≤ e := by omega
    have h2_pow_sq : ∀ k : ℕ, 40 ≤ k → 2 ^ 20 * k ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith only [hk]
        calc 2 ^ 20 * (k + 1) ^ 2
            ≤ 2 ^ 20 * (2 * k ^ 2) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (2 ^ 20 * k ^ 2) := by ring
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hpoly_le : 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) ≤ (2 ^ e : ℝ) := by
      have hr_le_e : (r : ℝ) ≤ 200 * ((e : ℝ) + 1) := by
        have : r < 200 * (e + 1) := by omega
        have : (r : ℝ) < ((200 * (e + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith only [this]
      have hK_le_e : (K : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : K ≤ e)
      have he_r : (100 : ℝ) ≤ e := by exact_mod_cast (by omega : 100 ≤ e)
      have h1 : 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) ≤ (2 ^ 20 : ℝ) * (e : ℝ) ^ 2 := by
        have hrtq : (r : ℝ) + (t_q : ℝ) + 2 ≤ 2 * (r : ℝ) := by
          have hr_r : (20000 : ℝ) ≤ r := by exact_mod_cast (by omega : 20000 ≤ r)
          linarith only [htq_bound, hr_r]
        have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hstep1 : 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2) ≤ 1200 * (K : ℝ) * (2 * (r : ℝ)) := by
          nlinarith only [hC, hK_ge_C, hrtq, hr_nn]
        have hstep2 : 1200 * (K : ℝ) * (2 * (r : ℝ)) ≤ (2 ^ 20 : ℝ) * (e : ℝ) ^ 2 := by
          nlinarith only [hr_le_e, hK_le_e, he_r, hK_nn]
        linarith only [hstep1, hstep2]
      have h2 : ((2 ^ 20 * e ^ 2 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
        exact_mod_cast h2_pow_sq e (by omega)
      push_cast at h2
      linarith only [h1, h2]
    calc 1200 * C * ((r : ℝ) + (t_q : ℝ) + 2)
        ≤ (2 : ℝ) ^ (e : ℝ) := by rw [Real.rpow_natCast]; exact hpoly_le
      _ ≤ (2 : ℝ) ^ ((r : ℝ) / 100 - 2 * ((t_q : ℝ) + 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
  exact dynamicMultiphase_lower_bound ds hm_ge hbeta hS_avg hmin hcorr

/-- **Corollary (`cor:multiphase`, `new_introduction.tex:122-124`)**:
For the dynamic Multiphase Problem with `m = 2^{⌊√n⌋}` queries, for any constant `C > 0` there
exists an explicit threshold `n₀` such that for all `n ≥ n₀` and ANY `DynamicMultiphaseDS` (with
arbitrary cell count `cells`) whose total update time satisfies `n · t_u ≤ C · m^{0.99}`, the
worst-case query time must satisfy `t_q ≥ √n / 500`. -/
public theorem corollary_multiphase (C : ℝ) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ (n cells t_u t_q : ℕ), n₀ ≤ n →
      let m : ℕ := 2 ^ Nat.sqrt n
      (n * t_u : ℝ) ≤ C * (m : ℝ) ^ (99 / 100 : ℝ) →
      Nonempty (DynamicMultiphaseDS n m cells t_u t_q) →
      Real.sqrt n / 500 ≤ (t_q : ℝ) := by
  let K : ℕ := Nat.ceil C + 1
  refine ⟨(2000 * K + 20000) ^ 2, fun n cells t_u t_q hn hupd ⟨ds⟩ ↦ ?_⟩
  exact corollary_multiphase_aux C hC K
    (le_trans (Nat.le_ceil C) (by exact_mod_cast Nat.le_succ _))
    (Nat.succ_le_succ (Nat.zero_le _))
    n (2 ^ Nat.sqrt n) cells t_u t_q hn rfl hupd ds

end Papers.arxiv_2509_02730
