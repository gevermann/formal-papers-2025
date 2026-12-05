module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.PlusTwoCommon
public import Papers.arxiv_2511_04775.PlusTwoMainBase
public import Papers.arxiv_2511_04775.RectMatMul
public import Papers.arxiv_2511_04775.SparseAPSP
import Papers.arxiv_2511_04775.CoppersmithWinogradBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Improved Randomized $+2$-Approximate APSP (Theorem 1.1)

Formalizes **Theorem 1.1** (`thm:mainplus2`, `main.tex:185-190, 647-700`) of
Jin–Kirkpatrick–Stawarz–Williams (`arXiv:2511.04775`): randomized $+2$-approximate APSP in general
5-term rectangular time, square-MM time $O(n^{2 + (\omega - 1)/(\omega + 3) + \varepsilon})$ (with
remarks that $2 + (\omega - 1)/(\omega + 3) < \omega \iff \omega > \sqrt{5}$ and
$\lim_{\omega \to 2} (2 + (\omega - 1)/(\omega + 3)) = 2.2$), and unconditional $O(n^{2.22548})$
worst-case time with high probability `≥ 1 - 1 / (n + 1)^c` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2511_04775.mainPlusTwoProg`: randomized $+2$-APSP program combining
  `corSparseProg` and `plusTwoMainDegProg` across dyadic scales (Theorem 1.1).

## Main results

* `Papers.arxiv_2511_04775.thm_mainplus2_general`, `thm_mainplus2_square_omega`, `thm_mainplus2`:
  Theorem 1.1 (`thm:mainplus2`).
* `Papers.arxiv_2511_04775.square_omega_lt_omega_iff_gt_sqrt_five`, `tendsto_square_omega_two`:
  comparison of $2 + (\omega - 1)/(\omega + 3)$ with $\omega$ and limit at $\omega = 2$
  (`main.tex:692`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### Theorem 1.1 (`thm:mainplus2`): Improved randomized $+2$-APSP -/

section MainPlusTwo

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]
  | [], _, .nil, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons hab _, 0, _, _ => hab
  | _ :: _, _ :: _, .cons _ hrest, i + 1, h₁, h₂ =>
      forall₂_getElem hrest i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

/-- Randomized $+2$-APSP algorithm parameterized by `(b, δ, z, c_fail)`:
independently samples a deterministic program for each dyadic scale `D = 2^(j+1)`
(`j < Nat.log 2 n`) — using `corSparseProg n 1 (2 * D)` when `D ≤ ⌈n^b⌉` and `plusTwoMainDegProg`
when `D > ⌈n^b⌉` — and combines all scale outputs via `minTables`. -/
noncomputable def mainPlusTwoProg (b δ z : ℝ) (c_fail n : ℕ) :
    RandGraphProg n (Fin n → Fin n → ℕ∞) :=
  if n = 0 then
    PMF.pure (pure fun _ _ => ⊤)
  else
    let scalePMFs : List (RandGraphProg n (Fin n → Fin n → ℕ∞)) :=
      (List.range (Nat.log 2 n)).map fun j =>
        let D := 2 ^ (j + 1)
        if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
        else
          let d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
          let q := max 1 ⌊(n : ℝ) ^ z⌋₊
          plusTwoMainDegProg n D d q (c_fail + 1)
    (seqPMF scalePMFs).map fun scaleProgs => do
      let d0 ← corSparseProg n 1 2
      let ds ← runGraphProgList scaleProgs
      GraphProg.charge (n * n * (Nat.log 2 n + 1) + 1)
      pure (minTables d0 ds)

/-- **Theorem 1.1 (general 5-term rectangular exponent form)** (`thm:mainplus2`,
`main.tex:694-696`):
for any `0 < δ < b ≤ 1`, `0 ≤ z`, `b + z ≤ 1`, strict upper bounds
`rectOmega ℂ 1 (1 - b) 1 < τ₁` and `rectOmega ℂ δ (1 - z - b) δ < τ₂`, any `ε > 0`, and any
failure exponent `c_fail : ℕ`, `mainPlusTwoProg b δ z c_fail` computes a $+2$-approximation to
APSP with probability `≥ 1 - 1 / (n + 1)^c_fail` and worst-case cost on every sample path bounded
by $C \cdot n^{\max(2 + b/2,\; 2 + \delta,\; 3 - 2\delta - b,\; z + \tau_1,\;
2 - 2\delta + \tau_2) + \varepsilon}$. -/
theorem thm_mainplus2_general {b δ z τ₁ τ₂ ε : ℝ} (hδ0 : 0 < δ) (hδb : δ < b) (hb1 : b ≤ 1)
    (hz0 : 0 ≤ z) (hbz : b + z ≤ 1)
    (hτ₁ : rectOmega ℂ 1 (1 - b) 1 < τ₁)
    (hτ₂ : rectOmega ℂ δ (1 - z - b) δ < τ₂)
    (hε : 0 < ε) (c_fail : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
      (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail ≤
        (pmfProb (mainPlusTwoProg b δ z c_fail n)
          fun prog => IsAdditiveApprox G 2 (prog.eval (graphOracle G))).toReal) ∧
      (∀ prog ∈ (mainPlusTwoProg b δ z c_fail n).support,
        ((prog.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          C * (n : ℝ) ^ (max (2 + b / 2) (max (2 + δ)
            (max (3 - 2 * δ - b) (max (z + τ₁) (2 - 2 * δ + τ₂)))) + ε)) := by
  set α := max (2 + b / 2) (max (2 + δ) (max (3 - 2 * δ - b) (max (z + τ₁) (2 - 2 * δ + τ₂))))
  have hα_b : 2 + b / 2 ≤ α := le_max_left _ _
  have hα_δ : 2 + δ ≤ α := (le_max_left _ _).trans (le_max_right _ _)
  have hα_3 : 3 - 2 * δ - b ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hα_1 : z + τ₁ ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hα_2 : 2 - 2 * δ + τ₂ ≤ α :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hα_ge2 : 2 ≤ α := (show (2 : ℝ) ≤ 2 + b / 2 by linarith).trans hα_b
  set τ₁' := (rectOmega ℂ 1 (1 - b) 1 + τ₁) / 2
  set τ₂' := (rectOmega ℂ δ (1 - z - b) δ + τ₂) / 2
  obtain ⟨c₁, hc₁, hMM₁⟩ := exists_rectMatMulSize_le_of_rectOmega_lt (K := ℂ)
    (by norm_num : (0 : ℝ) ≤ 1) (by linarith) (by norm_num : (0 : ℝ) ≤ 1)
    (show rectOmega ℂ 1 (1 - b) 1 < τ₁' by dsimp only [τ₁']; linarith)
  obtain ⟨c₂, hc₂, hMM₂⟩ := exists_rectMatMulSize_le_of_rectOmega_lt (K := ℂ)
    hδ0.le (by linarith) hδ0.le
    (show rectOmega ℂ δ (1 - z - b) δ < τ₂' by dsimp only [τ₂']; linarith)
  obtain ⟨cLog, hcLog, hLog⟩ := exists_polylog_le_rpow 9 hε
  set K_M : ℝ := 8000000 * ((c_fail + 1 + 1 : ℕ) : ℝ) * (mainPrimeConst : ℝ) ^ 2
  set C_scale : ℝ := 160 + K_M * (1 + 8 + 15 * c₁ + 150 * c₂)
  set C0 : ℝ := 200 + C_scale
  refine ⟨C0 * cLog, by positivity, fun n G _ hn => ?_⟩
  have hn0_ne : n ≠ 0 := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set lg : ℝ := ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ)
  have hlg1 : 1 ≤ lg := by
    dsimp only [lg]; exact_mod_cast Nat.succ_pos (Nat.log 2 (n + 2))
  set scalePMFs : List (RandGraphProg n (Fin n → Fin n → ℕ∞)) :=
    (List.range (Nat.log 2 n)).map fun j =>
      let D := 2 ^ (j + 1)
      if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
      else
        let d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
        let q := max 1 ⌊(n : ℝ) ^ z⌋₊
        plusTwoMainDegProg n D d q (c_fail + 1)
  set scaleEvents : List (GraphProg n (Fin n → Fin n → ℕ∞) → Prop) :=
    (List.range (Nat.log 2 n)).map fun j => fun p =>
      IsBoundedDegApprox G (2 ^ (j + 1)) 2 (p.eval (graphOracle G))
  have hscale_fail : ∀ j < Nat.log 2 n,
      let D := 2 ^ (j + 1)
      let Pj : RandGraphProg n (Fin n → Fin n → ℕ∞) :=
        if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
        else plusTwoMainDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))
          (max 1 ⌊(n : ℝ) ^ z⌋₊) (c_fail + 1)
      pmfProb Pj (fun p => ¬ IsBoundedDegApprox G D 2 (p.eval (graphOracle G))) ≤
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1)) := by
    intro j hj
    set D := 2 ^ (j + 1)
    have hD2 : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hDn : D ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only
    split_ifs with hDle
    · have hok : IsBoundedDegApprox G D 2 ((corSparseProg n 1 (2 * D)).eval (graphOracle G)) := by
        intro u v
        have hcs := (cor_sparse (k := 1) G hn (by omega : 1 ≤ 2 * D)).1 u v
        have hsub : distMaxDegLe G (2 * D) u v ≤ distDegRange G D u v :=
          le_iInf fun p => le_iInf fun hp => distMaxDegLe_le_of_walk p hp.2
        exact ⟨hcs.1, hcs.2.trans (add_le_add hsub le_rfl)⟩
      rw [pmfProb_pure_compl
        (E := fun p : GraphProg n (Fin n → Fin n → ℕ∞) =>
          IsBoundedDegApprox G D 2 (p.eval (graphOracle G))) _ hok]
      exact zero_le
    · set d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
      set q := max 1 ⌊(n : ℝ) ^ z⌋₊
      have hd1 : 1 ≤ d := le_min (le_max_left _ _) (by omega)
      have hdD : d < D := lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hq1 : 1 ≤ q := le_max_left _ _
      have hnn := (lem_newnew (c_fail := c_fail + 1) G hn hd1 hdD hDn hq1).1
      exact pmfProb_compl_le_of_toReal_ge _ hnn
  have hscale_cost : ∀ j < Nat.log 2 n,
      let D := 2 ^ (j + 1)
      let Pj : RandGraphProg n (Fin n → Fin n → ℕ∞) :=
        if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
        else plusTwoMainDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))
          (max 1 ⌊(n : ℝ) ^ z⌋₊) (c_fail + 1)
      ∀ p ∈ Pj.support,
        ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤ C_scale * lg ^ 8 * (n : ℝ) ^ α := by
    intro j hj
    set D := 2 ^ (j + 1)
    have hD2 : 2 ≤ D := by
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hDn : D ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    dsimp only
    split_ifs with hDle
    · intro p hp
      rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      have hcs := (cor_sparse (k := 1) G hn (by omega : 1 ≤ 2 * D)).2
      have hDR : (D : ℝ) ≤ 2 * (n : ℝ) ^ b := by
        have h1 : (D : ℝ) ≤ (⌈(n : ℝ) ^ b⌉₊ : ℝ) := by exact_mod_cast hDle
        have h2 : (⌈(n : ℝ) ^ b⌉₊ : ℝ) < (n : ℝ) ^ b + 1 := Nat.ceil_lt_add_one (by positivity)
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ b := Real.one_le_rpow hn1 (by linarith)
        linarith
      have h2D_pow : ((2 * D : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ (b / 2) := by
        have h4 : ((2 * D : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ b := by push_cast; linarith
        have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
          ← Real.rpow_mul hn0.le] at hpow
        have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hexp : b * (1 / 2 : ℝ) = b / 2 := by ring
        have hhalf : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
        rw [hsqrt4, hexp] at hpow; rw [hhalf]; exact hpow
      have hprod : (n : ℝ) ^ 2 * (n : ℝ) ^ (b / 2) ≤ (n : ℝ) ^ α := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hα_b)
      have h80 : 40 * ((1 + 1 : ℕ) : ℝ) = 80 := by norm_num
      have hlg_eq : (Nat.log 2 (n + 2) + 1 : ℝ) = lg := by push_cast [lg]; rfl
      rw [h80, hlg_eq] at hcs
      have hlg28 : lg ^ 2 ≤ lg ^ 8 := pow_le_pow_right₀ hlg1 (by norm_num)
      have hC : (160 : ℝ) ≤ C_scale := by
        dsimp only [C_scale]
        have : 0 ≤ K_M * (1 + 8 + 15 * c₁ + 150 * c₂) := by positivity
        linarith
      calc (((corSparseProg n 1 (2 * D)).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
          ≤ 80 * lg ^ 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ (b / 2)) :=
            hcs.trans (mul_le_mul_of_nonneg_left h2D_pow (by positivity))
        _ = 160 * lg ^ 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (b / 2)) := by ring
        _ ≤ C_scale * lg ^ 8 * (n : ℝ) ^ α := by gcongr
    · intro p hp
      have hDgt : ⌈(n : ℝ) ^ b⌉₊ < D := Nat.lt_of_not_le hDle
      have hnδ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ0.le
      have hfl_ge1 : 1 ≤ ⌊(n : ℝ) ^ δ⌋₊ := Nat.le_floor (by simpa using hnδ_ge1)
      have hfl_lt_D : ⌊(n : ℝ) ^ δ⌋₊ ≤ D - 1 := by
        have h1 : (⌊(n : ℝ) ^ δ⌋₊ : ℝ) ≤ (n : ℝ) ^ δ := Nat.floor_le (by positivity)
        have h2 : (n : ℝ) ^ δ ≤ (n : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hn1 hδb.le
        have h3 : (n : ℝ) ^ b ≤ (⌈(n : ℝ) ^ b⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : ⌊(n : ℝ) ^ δ⌋₊ ≤ ⌈(n : ℝ) ^ b⌉₊ := by exact_mod_cast h1.trans (h2.trans h3)
        omega
      set d := min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1)
      have hd_eq : d = ⌊(n : ℝ) ^ δ⌋₊ := by
        dsimp only [d]; rw [max_eq_right hfl_ge1, min_eq_left hfl_lt_D]
      have hd1 : 1 ≤ d := by rw [hd_eq]; exact hfl_ge1
      have hdD : d < D := by omega
      have hnz_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ z := Real.one_le_rpow hn1 hz0
      have hflz_ge1 : 1 ≤ ⌊(n : ℝ) ^ z⌋₊ := Nat.le_floor (by simpa using hnz_ge1)
      set q := max 1 ⌊(n : ℝ) ^ z⌋₊
      have hq_eq : q = ⌊(n : ℝ) ^ z⌋₊ := max_eq_right hflz_ge1
      have hq1 : 1 ≤ q := le_max_left _ _
      have hq_leR : (q : ℝ) ≤ (n : ℝ) ^ z := by rw [hq_eq]; exact Nat.floor_le (by positivity)
      have hq_geR : (n : ℝ) ^ z / 2 ≤ (q : ℝ) := by
        have hlt : (n : ℝ) ^ z < (q : ℝ) + 1 := by rw [hq_eq]; exact Nat.lt_floor_add_one _
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith
      have hq_le_n : q ≤ n := by
        have h1 : (n : ℝ) ^ z ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        rw [Real.rpow_one] at h1
        exact_mod_cast hq_leR.trans h1
      have hd_leR : (d : ℝ) ≤ (n : ℝ) ^ δ := by rw [hd_eq]; exact Nat.floor_le (by positivity)
      have hd_geR : (n : ℝ) ^ δ / 2 ≤ (d : ℝ) := by
        have hlt : (n : ℝ) ^ δ < (d : ℝ) + 1 := by rw [hd_eq]; exact Nat.lt_floor_add_one _
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      have hD_geR : (n : ℝ) ^ b ≤ (D : ℝ) :=
        (Nat.le_ceil ((n : ℝ) ^ b)).trans (by exact_mod_cast hDgt.le)
      set s0 := (n + D - 1) / D
      set cap0 := max 1 ((s0 + q - 1) / q)
      have hs0_leR : (s0 : ℝ) ≤ 2 * (n : ℝ) ^ (1 - b) := by
        have hdiv : (n : ℝ) / D ≤ (n : ℝ) ^ (1 - b) := by
          rw [Real.rpow_sub hn0, Real.rpow_one]
          exact div_le_div_of_nonneg_left hn0.le (by positivity) hD_geR
        have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
        have hmul : s0 * D ≤ n + D :=
          (Nat.div_mul_le_self (n + D - 1) D).trans (Nat.sub_le _ _)
        have hR : (s0 : ℝ) * D ≤ n + D := by exact_mod_cast hmul
        have hdiv2 : (s0 : ℝ) ≤ ((n : ℝ) + D) / D := (le_div_iff₀ hD0).mpr hR
        have heq : ((n : ℝ) + D) / D = (n : ℝ) / D + 1 := by field_simp
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - b) := Real.one_le_rpow hn1 (by linarith)
        linarith
      have hs0_le_ceil : s0 ≤ 2 * ⌈(n : ℝ) ^ (1 - b)⌉₊ := by
        have h1 : (s0 : ℝ) ≤ 2 * (⌈(n : ℝ) ^ (1 - b)⌉₊ : ℝ) :=
          hs0_leR.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
        exact_mod_cast h1
      have hcap0_le_ceil : cap0 ≤ 5 * ⌈(n : ℝ) ^ (1 - z - b)⌉₊ := by
        have hdiv : (s0 : ℝ) / q ≤ 4 * (n : ℝ) ^ (1 - z - b) := by
          have h1 : (s0 : ℝ) / q ≤ (2 * (n : ℝ) ^ (1 - b)) / ((n : ℝ) ^ z / 2) :=
            div_le_div₀ (by positivity) hs0_leR (by positivity) hq_geR
          have h2 : (2 * (n : ℝ) ^ (1 - b)) / ((n : ℝ) ^ z / 2) =
              4 * ((n : ℝ) ^ (1 - b) / (n : ℝ) ^ z) := by ring
          have h3 : (n : ℝ) ^ (1 - b) / (n : ℝ) ^ z = (n : ℝ) ^ (1 - z - b) := by
            rw [← Real.rpow_sub hn0]; congr 1; ring
          linarith
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
        have hmul : ((s0 + q - 1) / q) * q ≤ s0 + q :=
          (Nat.div_mul_le_self (s0 + q - 1) q).trans (Nat.sub_le _ _)
        have hR : (((s0 + q - 1) / q : ℕ) : ℝ) ≤ (s0 : ℝ) / q + 1 := by
          have h1 : (((s0 + q - 1) / q : ℕ) : ℝ) * q ≤ (s0 : ℝ) + q := by exact_mod_cast hmul
          have h2 : (((s0 + q - 1) / q : ℕ) : ℝ) ≤ ((s0 : ℝ) + q) / q := (le_div_iff₀ hq0).mpr h1
          have h3 : ((s0 : ℝ) + q) / q = (s0 : ℝ) / q + 1 := by field_simp
          linarith
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 - z - b) := Real.one_le_rpow hn1 (by linarith)
        have hle5 : (((s0 + q - 1) / q : ℕ) : ℝ) ≤ 5 * (⌈(n : ℝ) ^ (1 - z - b)⌉₊ : ℝ) := by
          have := Nat.le_ceil ((n : ℝ) ^ (1 - z - b)); linarith
        have hnat5 : (s0 + q - 1) / q ≤ 5 * ⌈(n : ℝ) ^ (1 - z - b)⌉₊ := by exact_mod_cast hle5
        have hceil1 : 1 ≤ ⌈(n : ℝ) ^ (1 - z - b)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        exact max_le (by omega) hnat5
      have hnd_le : ((n / d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ) := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d :=
          (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
        have h1 : (n : ℝ) / d ≤ (n : ℝ) / ((n : ℝ) ^ δ / 2) :=
          div_le_div_of_nonneg_left hn0.le (by positivity) hd_geR
        have h2 : (n : ℝ) / ((n : ℝ) ^ δ / 2) = 2 * (n : ℝ) ^ (1 - δ) := by
          rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
        linarith
      have hcost_nat := (lem_newnew (c_fail := c_fail + 1) G hn hd1 hdD hDn hq1).2 p hp
      have hlgQ_le : ((Nat.log 2 (q + 2) + 1 : ℕ) : ℝ) ≤ lg := by
        dsimp only [lg]
        exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega : q + 2 ≤ n + 2)) 1
      have hcostR : ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
          K_M * lg ^ 8 * ((n : ℝ) * n * d + ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * s0 +
            (q : ℝ) * (rectMatMulSize ℂ n s0 n : ℝ) +
            ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * (rectMatMulSize ℂ d cap0 d : ℝ)) := by
        have hcast : ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
            K_M * lg ^ 6 * ((Nat.log 2 (q + 2) + 1 : ℕ) : ℝ) ^ 2 *
              ((n : ℝ) * n * d + ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * s0 +
                (q : ℝ) * (rectMatMulSize ℂ n s0 n : ℝ) +
                ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * (rectMatMulSize ℂ d cap0 d : ℝ)) := by
          dsimp only [K_M, lg]; exact_mod_cast hcost_nat
        have hq2 : ((Nat.log 2 (q + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ lg ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlgQ_le 2
        have h8 : K_M * lg ^ 6 * lg ^ 2 = K_M * lg ^ 8 := by ring
        calc ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
            ≤ K_M * lg ^ 6 * lg ^ 2 * _ :=
              hcast.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq2 (by positivity)) (by positivity))
          _ = _ := by rw [h8]
      -- Bound each of the 4 terms inside by a constant multiple of `n ^ α`:
      have ht1 : (n : ℝ) * n * d ≤ (n : ℝ) ^ α := by
        have heq : (n : ℝ) * n = (n : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        calc (n : ℝ) * n * d ≤ (n : ℝ) * n * (n : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_left hd_leR (by positivity)
          _ = (n : ℝ) ^ (2 + δ) := by rw [heq, ← Real.rpow_add hn0]
          _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn1 hα_δ
      have ht2 : ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * s0 ≤ 8 * (n : ℝ) ^ α := by
        have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - b) ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        calc ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * s0
            ≤ (2 * (n : ℝ) ^ (1 - δ)) * (2 * (n : ℝ) ^ (1 - δ)) * (2 * (n : ℝ) ^ (1 - b)) := by
              gcongr
          _ = 8 * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - b)) := by ring
          _ ≤ 8 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow (by norm_num)
      have ht3 : (q : ℝ) * (rectMatMulSize ℂ n s0 n : ℝ) ≤ 15 * c₁ * (n : ℝ) ^ α := by
        have hn_eq : n = ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ := by simp [Real.rpow_one]
        have hceil_1b : 1 ≤ ⌈(n : ℝ) ^ (1 - b)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have h1 : rectMatMulSize ℂ n s0 n ≤
            rectMatMulSize ℂ (1 * ⌈(n : ℝ) ^ (1 : ℝ)⌉₊) (2 * ⌈(n : ℝ) ^ (1 - b)⌉₊)
              (1 * ⌈(n : ℝ) ^ (1 : ℝ)⌉₊) + 1 := by
          rw [one_mul, ← hn_eq]
          exact rectMatMulSize_mono le_rfl hs0_le_ceil le_rfl
        have htile := rectMatMulSize_tiling_mul (p₁ := 1) (p₂ := 2) (p₃ := 1)
          le_rfl (by norm_num) le_rfl (hn_eq ▸ hn) hceil_1b (hn_eq ▸ hn)
        have hR1 : 1 ≤ rectMatMulSize ℂ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ ⌈(n : ℝ) ^ (1 - b)⌉₊
            ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) (hn_eq ▸ hn) hceil_1b (hn_eq ▸ hn)
          have := Nat.mul_pos (hn_eq ▸ hn) hceil_1b; omega
        have hnat : rectMatMulSize ℂ n s0 n ≤
            15 * rectMatMulSize ℂ ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ ⌈(n : ℝ) ^ (1 - b)⌉₊
              ⌈(n : ℝ) ^ (1 : ℝ)⌉₊ := by
          have hc := h1.trans (Nat.add_le_add_right htile 1)
          have h14 : 7 * 1 * 2 * 1 = 14 := by norm_num
          rw [h14] at hc; omega
        have hMM_le : (rectMatMulSize ℂ n s0 n : ℝ) ≤ 15 * c₁ * (n : ℝ) ^ τ₁ := by
          have hR : (rectMatMulSize ℂ n s0 n : ℝ) ≤ 15 * (c₁ * (n : ℝ) ^ τ₁') :=
            (by exact_mod_cast hnat : (rectMatMulSize ℂ n s0 n : ℝ) ≤ _).trans
              (mul_le_mul_of_nonneg_left (hMM₁ n hn) (by norm_num))
          have hτ : (n : ℝ) ^ τ₁' ≤ (n : ℝ) ^ τ₁ :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [τ₁']; linarith)
          calc (rectMatMulSize ℂ n s0 n : ℝ)
              ≤ 15 * (c₁ * (n : ℝ) ^ τ₁) :=
                hR.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hτ hc₁.le) (by norm_num))
            _ = 15 * c₁ * (n : ℝ) ^ τ₁ := by ring
        have hpow : (n : ℝ) ^ z * (n : ℝ) ^ τ₁ ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1 hα_1
        calc (q : ℝ) * (rectMatMulSize ℂ n s0 n : ℝ)
            ≤ (n : ℝ) ^ z * (15 * c₁ * (n : ℝ) ^ τ₁) := by gcongr
          _ = 15 * c₁ * ((n : ℝ) ^ z * (n : ℝ) ^ τ₁) := by ring
          _ ≤ 15 * c₁ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)
      have ht4 : ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * (rectMatMulSize ℂ d cap0 d : ℝ) ≤
          150 * c₂ * (n : ℝ) ^ α := by
        have hd_ceil : d ≤ ⌈(n : ℝ) ^ δ⌉₊ := by exact_mod_cast hd_leR.trans (Nat.le_ceil _)
        have hceil_δ : 1 ≤ ⌈(n : ℝ) ^ δ⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have hceil_m : 1 ≤ ⌈(n : ℝ) ^ (1 - z - b)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have h1 : rectMatMulSize ℂ d cap0 d ≤
            rectMatMulSize ℂ (1 * ⌈(n : ℝ) ^ δ⌉₊) (5 * ⌈(n : ℝ) ^ (1 - z - b)⌉₊)
              (1 * ⌈(n : ℝ) ^ δ⌉₊) + 1 := by
          rw [one_mul]
          exact rectMatMulSize_mono hd_ceil hcap0_le_ceil hd_ceil
        have htile := rectMatMulSize_tiling_mul (p₁ := 1) (p₂ := 5) (p₃ := 1)
          le_rfl (by norm_num) le_rfl hceil_δ hceil_m hceil_δ
        have hR1 : 1 ≤ rectMatMulSize ℂ ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ (1 - z - b)⌉₊
            ⌈(n : ℝ) ^ δ⌉₊ := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) hceil_δ hceil_m hceil_δ
          have := Nat.mul_pos hceil_δ hceil_m; omega
        have hnat : rectMatMulSize ℂ d cap0 d ≤
            36 * rectMatMulSize ℂ ⌈(n : ℝ) ^ δ⌉₊ ⌈(n : ℝ) ^ (1 - z - b)⌉₊ ⌈(n : ℝ) ^ δ⌉₊ := by
          have hc := h1.trans (Nat.add_le_add_right htile 1)
          have h35 : 7 * 1 * 5 * 1 = 35 := by norm_num
          rw [h35] at hc; omega
        have hMM_le : (rectMatMulSize ℂ d cap0 d : ℝ) ≤ 36 * c₂ * (n : ℝ) ^ τ₂ := by
          have hR : (rectMatMulSize ℂ d cap0 d : ℝ) ≤ 36 * (c₂ * (n : ℝ) ^ τ₂') :=
            (by exact_mod_cast hnat : (rectMatMulSize ℂ d cap0 d : ℝ) ≤ _).trans
              (mul_le_mul_of_nonneg_left (hMM₂ n hn) (by norm_num))
          have hτ : (n : ℝ) ^ τ₂' ≤ (n : ℝ) ^ τ₂ :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [τ₂']; linarith)
          calc (rectMatMulSize ℂ d cap0 d : ℝ)
              ≤ 36 * (c₂ * (n : ℝ) ^ τ₂) :=
                hR.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hτ hc₂.le) (by norm_num))
            _ = 36 * c₂ * (n : ℝ) ^ τ₂ := by ring
        have hpow : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ τ₂ ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        calc ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * (rectMatMulSize ℂ d cap0 d : ℝ)
            ≤ (2 * (n : ℝ) ^ (1 - δ)) * (2 * (n : ℝ) ^ (1 - δ)) * (36 * c₂ * (n : ℝ) ^ τ₂) := by
              gcongr
          _ = 144 * c₂ * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ τ₂) := by ring
          _ ≤ 144 * c₂ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 150 * c₂ * (n : ℝ) ^ α := by
              nlinarith only [hc₂, show (0 : ℝ) ≤ (n : ℝ) ^ α by positivity]
      have hsum4 : (n : ℝ) * n * d + ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * s0 +
            (q : ℝ) * (rectMatMulSize ℂ n s0 n : ℝ) +
            ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) * (rectMatMulSize ℂ d cap0 d : ℝ) ≤
          (1 + 8 + 15 * c₁ + 150 * c₂) * (n : ℝ) ^ α := by linarith
      calc ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
          ≤ K_M * lg ^ 8 * ((1 + 8 + 15 * c₁ + 150 * c₂) * (n : ℝ) ^ α) :=
            hcostR.trans (mul_le_mul_of_nonneg_left hsum4 (by positivity))
        _ = (K_M * (1 + 8 + 15 * c₁ + 150 * c₂)) * lg ^ 8 * (n : ℝ) ^ α := by ring
        _ ≤ C_scale * lg ^ 8 * (n : ℝ) ^ α := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            dsimp only [C_scale]; linarith
  -- Now prove both conclusions of `thm_mainplus2_general`:
  constructor
  · -- Part 1: High probability via union bound `pmfFail_seqPMF_le`
    dsimp only [mainPlusTwoProg]
    rw [ite_eq_right hn0_ne, pmfProb_map]
    have hcor0 := (cor_sparse (k := 1) G hn (by norm_num : 1 ≤ 2)).1
    have hgood_imp : ∀ scaleProgs : List (GraphProg n (Fin n → Fin n → ℕ∞)),
        List.Forall₂ (fun x E => E x) scaleProgs scaleEvents →
        IsAdditiveApprox G 2 ((do
          let d0 ← corSparseProg n 1 2
          let ds ← runGraphProgList scaleProgs
          GraphProg.charge (n * n * (Nat.log 2 n + 1) + 1)
          pure (minTables d0 ds)).eval (graphOracle G)) := by
      intro scaleProgs hall u v
      simp only [FreeM.eval_bind, FreeM.eval_pure, eval_runGraphProgList]
      have hlen : scaleProgs.length = Nat.log 2 n := by
        have := hall.length_eq; simpa [scaleEvents] using this
      have hget : ∀ j (hj : j < Nat.log 2 n),
          IsBoundedDegApprox G (2 ^ (j + 1)) 2
            ((scaleProgs[j]'(by omega)).eval (graphOracle G)) := by
        intro j hj
        have h := forall₂_getElem hall j (by omega) (by simp [scaleEvents, hj])
        simpa [scaleEvents] using h
      constructor
      · refine le_minTables _ _ u v (hcor0 u v).1 ?_
        intro d hd
        obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_mem
        exact (hget j (by omega) u v).1
      · rcases edist_eq_distMaxDegLe_or_distDegRange G u v with hlow | ⟨j, hj, hhi⟩
        · exact (minTables_le_init _ _ u v).trans
            ((hcor0 u v).2.trans (add_le_add hlow le_rfl))
        · have hmem : (scaleProgs[j]'(by omega)).eval (graphOracle G) ∈
              scaleProgs.map fun p => p.eval (graphOracle G) :=
            List.mem_map.mpr ⟨scaleProgs[j]'(by omega), List.getElem_mem (by omega), rfl⟩
          exact (minTables_le_of_mem _ _ hmem u v).trans
            ((hget j hj u v).2.trans (add_le_add hhi le_rfl))
    refine pmfProb_toReal_ge_of_compl_le _ (by positivity) ?_
    have hmono : pmfProb (seqPMF scalePMFs) (fun scaleProgs =>
        ¬ IsAdditiveApprox G 2 ((do
          let d0 ← corSparseProg n 1 2
          let ds ← runGraphProgList scaleProgs
          GraphProg.charge (n * n * (Nat.log 2 n + 1) + 1)
          pure (minTables d0 ds)).eval (graphOracle G))) ≤
        pmfProb (seqPMF scalePMFs) (fun xs => ¬ List.Forall₂ (fun x E => E x) xs scaleEvents) :=
      pmfProb_mono _ fun xs hnot hall => hnot (hgood_imp xs hall)
    have hlen_eq : scalePMFs.length = scaleEvents.length := by simp [scalePMFs, scaleEvents]
    have hunion := pmfFail_seqPMF_le scalePMFs scaleEvents hlen_eq
    have hzip_le :
        (List.zipWith (fun p E => pmfProb p (fun x => ¬ E x)) scalePMFs scaleEvents).sum ≤
        (Nat.log 2 n : ENNReal) * ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1)) := by
      have hzip_eq : List.zipWith (fun p E => pmfProb p (fun x => ¬ E x)) scalePMFs scaleEvents =
          (List.range (Nat.log 2 n)).map fun j =>
            let D := 2 ^ (j + 1)
            let Pj : RandGraphProg n (Fin n → Fin n → ℕ∞) :=
              if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
              else plusTwoMainDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))
                (max 1 ⌊(n : ℝ) ^ z⌋₊) (c_fail + 1)
            pmfProb Pj (fun p => ¬ IsBoundedDegApprox G D 2 (p.eval (graphOracle G))) := by
        apply List.ext_getElem (by simp [scalePMFs, scaleEvents])
        intro i hi1 _
        simp [scalePMFs, scaleEvents]
      rw [hzip_eq]
      have hle_list : ∀ (l : List ℕ), (∀ j ∈ l, j < Nat.log 2 n) →
          (l.map fun j =>
            let D := 2 ^ (j + 1)
            let Pj : RandGraphProg n (Fin n → Fin n → ℕ∞) :=
              if D ≤ ⌈(n : ℝ) ^ b⌉₊ then PMF.pure (corSparseProg n 1 (2 * D))
              else plusTwoMainDegProg n D (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (D - 1))
                (max 1 ⌊(n : ℝ) ^ z⌋₊) (c_fail + 1)
            pmfProb Pj (fun p => ¬ IsBoundedDegApprox G D 2 (p.eval (graphOracle G)))).sum ≤
            (l.length : ENNReal) * ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul]
          rw [add_comm ((js.length : ENNReal) * _)]
          have hsf := hscale_fail j (hl j List.mem_cons_self)
          have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
          push_cast at hsf hih
          exact add_le_add hsf hih
      have h1 := hle_list (List.range (Nat.log 2 n)) fun j hj => List.mem_range.mp hj
      rwa [List.length_range] at h1
    have hlog_div :
        (Nat.log 2 n : ENNReal) * ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1)) ≤
        ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ) ^ c_fail) := by
      have hlog_le : (Nat.log 2 n : ℝ) ≤ (n + 1 : ℕ) := by
        have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
        exact_mod_cast (by omega : Nat.log 2 n ≤ n + 1)
      have hnat_of : (Nat.log 2 n : ENNReal) = ENNReal.ofReal (Nat.log 2 n : ℝ) := by
        rw [ENNReal.ofReal_natCast]
      rw [hnat_of, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc (Nat.log 2 n : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1))
          ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ (c_fail + 1)) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
        _ = 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail := by
            rw [pow_succ]; field_simp
    exact hmono.trans (hunion.trans (hzip_le.trans hlog_div))
  · -- Part 2: Worst-case cost on every `prog ∈ (mainPlusTwoProg ...).support`
    intro prog hprog
    dsimp only [mainPlusTwoProg] at hprog
    rw [ite_eq_right hn0_ne, PMF.mem_support_map_iff] at hprog
    obtain ⟨scaleProgs, hsupp, rfl⟩ := hprog
    have hforall := (mem_support_seqPMF scalePMFs scaleProgs).mp hsupp
    have hlen : scaleProgs.length = Nat.log 2 n := by
      have := hforall.length_eq; simpa [scalePMFs] using this
    simp only [FreeM.cost_bind, FreeM.cost_pure, cost_runGraphProgList, cost_graphCharge, add_zero]
    have hsum_scales : (((scaleProgs.map fun p => p.cost (graphOracle G) (graphWeight G)).sum :
        ℕ) : ℝ) ≤ C_scale * lg ^ 9 * (n : ℝ) ^ α := by
      have hper : ∀ i (hi : i < scaleProgs.length),
          (((scaleProgs[i]).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
            C_scale * lg ^ 8 * (n : ℝ) ^ α := by
        intro i hi
        have hrel := forall₂_getElem hforall i hi (by simp [scalePMFs, ← hlen, hi])
        have hj : i < Nat.log 2 n := by omega
        have hmem : scaleProgs[i] ∈ (if 2 ^ (i + 1) ≤ ⌈(n : ℝ) ^ b⌉₊ then
              PMF.pure (corSparseProg n 1 (2 * 2 ^ (i + 1)))
            else plusTwoMainDegProg n (2 ^ (i + 1)) (min (max 1 ⌊(n : ℝ) ^ δ⌋₊) (2 ^ (i + 1) - 1))
              (max 1 ⌊(n : ℝ) ^ z⌋₊) (c_fail + 1)).support := by
          simpa [scalePMFs, hj] using hrel
        exact hscale_cost i hj _ hmem
      have hsum_bound : ∀ (l : List (GraphProg n (Fin n → Fin n → ℕ∞))),
          (∀ i (hi : i < l.length), (((l[i]).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
            C_scale * lg ^ 8 * (n : ℝ) ^ α) →
          (((l.map fun p => p.cost (graphOracle G) (graphWeight G)).sum : ℕ) : ℝ) ≤
            (l.length : ℝ) * (C_scale * lg ^ 8 * (n : ℝ) ^ α) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h0 := hl 0 (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          have hrest := ih fun i hi => hl (i + 1) (Nat.succ_lt_succ hi)
          linarith
      have h1 := hsum_bound scaleProgs hper
      rw [hlen] at h1
      have hlog_le : (Nat.log 2 n : ℝ) ≤ lg := by
        dsimp only [lg]
        exact_mod_cast (Nat.log_mono_right (by omega : n ≤ n + 2)).trans (Nat.le_succ _)
      calc _ ≤ (Nat.log 2 n : ℝ) * (C_scale * lg ^ 8 * (n : ℝ) ^ α) := h1
        _ ≤ lg * (C_scale * lg ^ 8 * (n : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
        _ = C_scale * lg ^ 9 * (n : ℝ) ^ α := by ring
    have hn2_le_α : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ α := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hα_ge2)
    have hcor0 : (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
        160 * lg ^ 9 * (n : ℝ) ^ α := by
      have hcs := (cor_sparse (k := 1) G hn (by norm_num : 1 ≤ 2)).2
      have h2pow : ((2 : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ 2 := by
        have : ((2 : ℕ) : ℝ) ^ (1 / ((1 + 1 : ℕ) : ℝ)) ≤ ((2 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      have h80 : 40 * ((1 + 1 : ℕ) : ℝ) = 80 := by norm_num
      have hlg_eq : (Nat.log 2 (n + 2) + 1 : ℝ) = lg := by push_cast [lg]; rfl
      rw [h80, hlg_eq] at hcs
      have hlg29 : lg ^ 2 ≤ lg ^ 9 := pow_le_pow_right₀ hlg1 (by norm_num)
      calc (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ)
          ≤ 80 * lg ^ 2 * (n : ℝ) ^ 2 * 2 :=
            hcs.trans (mul_le_mul_of_nonneg_left h2pow (by positivity))
        _ = 160 * lg ^ 2 * (n : ℝ) ^ 2 := by ring
        _ ≤ 160 * lg ^ 9 * (n : ℝ) ^ α := by gcongr
    have hover : ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) ≤ 40 * lg ^ 9 * (n : ℝ) ^ α := by
      have hlog_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ lg := by
        dsimp only [lg]
        exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega : n ≤ n + 2)) 1
      have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
      have hlg19 : lg ≤ lg ^ 9 := by simpa using pow_le_pow_right₀ hlg1 (by norm_num : 1 ≤ 9)
      have hlg9_1 : (1 : ℝ) ≤ lg ^ 9 := one_le_pow₀ hlg1
      push_cast
      have hmul : (n : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ 2 * lg := by
        have h' : (Nat.log 2 n : ℝ) + 1 ≤ lg := by push_cast at hlog_le; exact hlog_le
        calc (n : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1)
            = (n : ℝ) ^ 2 * ((Nat.log 2 n : ℝ) + 1) := by ring
          _ ≤ (n : ℝ) ^ 2 * lg := mul_le_mul_of_nonneg_left h' (by positivity)
      have hstep1 : (n : ℝ) ^ 2 * lg ≤ lg ^ 9 * (n : ℝ) ^ α := by
        calc (n : ℝ) ^ 2 * lg ≤ (n : ℝ) ^ α * lg ^ 9 := by gcongr
          _ = lg ^ 9 * (n : ℝ) ^ α := mul_comm _ _
      have hstep2 : (1 : ℝ) ≤ lg ^ 9 * (n : ℝ) ^ α := by
        have : (1 : ℝ) ≤ (n : ℝ) ^ α := h1n.trans hn2_le_α
        nlinarith only [hlg9_1, this]
      linarith
    have htot : 160 * lg ^ 9 * (n : ℝ) ^ α + C_scale * lg ^ 9 * (n : ℝ) ^ α +
        40 * lg ^ 9 * (n : ℝ) ^ α = C0 * lg ^ 9 * (n : ℝ) ^ α := by
      dsimp only [C0]; ring
    have habsorb : C0 * lg ^ 9 * (n : ℝ) ^ α ≤ C0 * cLog * (n : ℝ) ^ (α + ε) := by
      have hL := hLog n hn
      calc C0 * lg ^ 9 * (n : ℝ) ^ α
          ≤ C0 * (cLog * (n : ℝ) ^ ε) * (n : ℝ) ^ α := by gcongr
        _ = C0 * cLog * ((n : ℝ) ^ α * (n : ℝ) ^ ε) := by ring
        _ = C0 * cLog * (n : ℝ) ^ (α + ε) := by rw [← Real.rpow_add hn0]
    have hsplit : (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) +
        ((scaleProgs.map fun p => p.cost (graphOracle G) (graphWeight G)).sum +
          (n * n * (Nat.log 2 n + 1) + 1)) : ℕ) : ℝ) =
        (((corSparseProg n 1 2).cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) +
        (((scaleProgs.map fun p => p.cost (graphOracle G) (graphWeight G)).sum : ℕ) : ℝ) +
        ((n * n * (Nat.log 2 n + 1) + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hsplit]
    linarith

private theorem rectOmega_diag_le_square {ω' γ : ℝ}
    (hω' : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ < ω') (hγ : 0 ≤ γ) :
    rectOmega ℂ γ γ γ ≤ ω' * γ := by
  have hω2 : 2 ≤ Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ := by
    have h1 := left_add_le_rectOmega (K := ℂ) (γ₁ := 1) (γ₂ := 1) (γ₃ := 1)
      (by norm_num) (by norm_num) (by norm_num)
    rw [rectOmega_one_one_one] at h1; linarith
  have hω'0 : 0 ≤ ω' := by linarith
  obtain ⟨c, hc, hC⟩ := exists_rectMatMulSize_le_square_omega (F := ℂ) hω'
  refine rectOmega_le_of_admissible fun ε' hε' => ?_
  refine ⟨c * 2 ^ ω', by positivity, fun n hn => ?_⟩
  have h1 := hC ⌈(n : ℝ) ^ γ⌉₊ ⌈(n : ℝ) ^ γ⌉₊ ⌈(n : ℝ) ^ γ⌉₊
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')
  simp only [min_self] at h1
  have hceil_pos : (0 : ℝ) < (⌈(n : ℝ) ^ γ⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) ^ γ)
  have hdiv1 : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) /
      (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ^ 3 = 1 := by field_simp
  rw [hdiv1, mul_one] at h1
  have hceil_le : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ γ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ γ)
    have hge : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn) hγ
    linarith
  have hpow : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ^ ω' ≤ 2 ^ ω' * (n : ℝ) ^ (ω' * γ) := by
    calc (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ^ ω'
        ≤ (2 * (n : ℝ) ^ γ) ^ ω' := Real.rpow_le_rpow hceil_pos.le hceil_le hω'0
      _ = 2 ^ ω' * ((n : ℝ) ^ γ) ^ ω' := Real.mul_rpow (by norm_num) (by positivity)
      _ = 2 ^ ω' * (n : ℝ) ^ (ω' * γ) := by
          rw [← Real.rpow_mul (by positivity), mul_comm γ ω']
  have hpow2 : (n : ℝ) ^ (ω' * γ) ≤ (n : ℝ) ^ (ω' * γ + ε') :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  calc (rectMatMulSize ℂ ⌈(n : ℝ) ^ γ⌉₊ ⌈(n : ℝ) ^ γ⌉₊ ⌈(n : ℝ) ^ γ⌉₊ : ℝ)
      ≤ c * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) ^ ω' := h1
    _ ≤ c * (2 ^ ω' * (n : ℝ) ^ (ω' * γ)) := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ c * (2 ^ ω' * (n : ℝ) ^ (ω' * γ + ε')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by positivity)) hc.le
    _ = c * 2 ^ ω' * (n : ℝ) ^ (ω' * γ + ε') := by ring

/-- **Theorem 1.1 (square matrix multiplication form)** (`thm:mainplus2`, `main.tex:654-691`):
using any admissible square matrix multiplication exponent `ω ∈ (ω(ℂ), 3]`, randomized
$+2$-approximate APSP runs in worst-case time
$O(n^{2 + \frac{\omega - 1}{\omega + 3} + \varepsilon})$
with high probability `≥ 1 - 1 / (n + 1)^c_fail`. -/
theorem thm_mainplus2_square_omega {ω ε : ℝ}
    (hω : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ < ω) (hω3 : ω ≤ 3)
    (hε : 0 < ε) (c_fail : ℕ) :
    ∃ (prog : ∀ n : ℕ, RandGraphProg n (Fin n → Fin n → ℕ∞)) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
        (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail ≤
          (pmfProb (prog n) fun p => IsAdditiveApprox G 2 (p.eval (graphOracle G))).toReal) ∧
        (∀ p ∈ (prog n).support,
          ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
            C * (n : ℝ) ^ (2 + (ω - 1) / (ω + 3) + ε)) := by
  have hω2 : 2 ≤ Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ := by
    have h1 := left_add_le_rectOmega (K := ℂ) (γ₁ := 1) (γ₂ := 1) (γ₃ := 1)
      (by norm_num) (by norm_num) (by norm_num)
    rw [rectOmega_one_one_one] at h1; linarith
  have hω_gt2 : 2 < ω := lt_of_le_of_lt hω2 hω
  set ω' := (Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ + ω) / 2
  have hω'_gt : Cslib.Circuits.Arithmetic.MatrixMultiplication.omega ℂ < ω' := by
    dsimp only [ω']; linarith
  have hω'_lt : ω' < ω := by dsimp only [ω']; linarith
  have hωp3 : 0 < ω + 3 := by linarith
  set b : ℝ := (2 * ω - 2) / (ω + 3)
  set δ : ℝ := (ω - 1) / (ω + 3)
  set z : ℝ := (3 - ω) ^ 2 / (ω + 3)
  have hδ0 : 0 < δ := by dsimp only [δ]; exact div_pos (by linarith) hωp3
  have hδb : δ < b := by
    dsimp only [δ, b]; rw [div_lt_div_iff_of_pos_right hωp3]; linarith
  have hb1 : b ≤ 1 := by
    dsimp only [b]; rw [div_le_one hωp3]; linarith
  have hz0 : 0 ≤ z := by dsimp only [z]; positivity
  have h1mb : 1 - b = (5 - ω) / (ω + 3) := by dsimp only [b]; field_simp; ring
  have h1mb_pos : 0 < 1 - b := by rw [h1mb]; exact div_pos (by linarith) hωp3
  have hbz : b + z ≤ 1 := by
    dsimp only [b, z]
    rw [← add_div, div_le_one hωp3]
    nlinarith only [hω_gt2, hω3]
  have hδ_le_mid : δ ≤ 1 - z - b := by
    have heq : 1 - z - b - δ = (3 - ω) * (ω - 1) / (ω + 3) := by
      dsimp only [b, δ, z]; field_simp; ring
    have hnn : 0 ≤ 1 - z - b - δ := by
      rw [heq]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hωp3.le
    linarith
  have hrect1 : rectOmega ℂ 1 (1 - b) 1 < 2 * b + ω * (1 - b) := by
    have htile := rectOmega_add_le_tiling (K := ℂ) (a₁ := 1 - b) (a₂ := 1 - b) (a₃ := 1 - b)
      (δ₁ := b) (δ₂ := 0) (δ₃ := b) h1mb_pos.le h1mb_pos.le h1mb_pos.le
      (by linarith) le_rfl (by linarith)
    have hdiag := rectOmega_diag_le_square hω'_gt h1mb_pos.le
    have heq1 : 1 - b + b = 1 := by ring
    have heq2 : 1 - b + 0 = 1 - b := by ring
    rw [heq1, heq2] at htile
    have hlt : ω' * (1 - b) < ω * (1 - b) := mul_lt_mul_of_pos_right hω'_lt h1mb_pos
    linarith
  have hrect2 : rectOmega ℂ δ (1 - z - b) δ < (1 - z - b - δ) + ω * δ := by
    have htile := rectOmega_add_le_tiling (K := ℂ) (a₁ := δ) (a₂ := δ) (a₃ := δ)
      (δ₁ := 0) (δ₂ := 1 - z - b - δ) (δ₃ := 0) hδ0.le hδ0.le hδ0.le
      le_rfl (by linarith) le_rfl
    have hdiag := rectOmega_diag_le_square hω'_gt hδ0.le
    have heq1 : δ + 0 = δ := by ring
    have heq2 : δ + (1 - z - b - δ) = 1 - z - b := by ring
    rw [heq1, heq2] at htile
    have hlt : ω' * δ < ω * δ := mul_lt_mul_of_pos_right hω'_lt hδ0
    linarith
  obtain ⟨C, hC, hspec⟩ := thm_mainplus2_general hδ0 hδb hb1 hz0 hbz hrect1 hrect2 hε c_fail
  have hmax_eq : max (2 + b / 2) (max (2 + δ) (max (3 - 2 * δ - b)
      (max (z + (2 * b + ω * (1 - b))) (2 - 2 * δ + ((1 - z - b - δ) + ω * δ))))) =
      2 + (ω - 1) / (ω + 3) := by
    have h1 : 2 + b / 2 = 2 + (ω - 1) / (ω + 3) := by dsimp only [b]; field_simp
    have h2 : 2 + δ = 2 + (ω - 1) / (ω + 3) := rfl
    have h3 : 3 - 2 * δ - b ≤ 2 + (ω - 1) / (ω + 3) := by
      have hdiff : (2 + (ω - 1) / (ω + 3)) - (3 - 2 * δ - b) = (4 * ω - 8) / (ω + 3) := by
        dsimp only [δ, b]; field_simp; ring
      have hnn : 0 ≤ (4 * ω - 8) / (ω + 3) := div_nonneg (by linarith) hωp3.le
      linarith
    have h4 : z + (2 * b + ω * (1 - b)) = 2 + (ω - 1) / (ω + 3) := by
      dsimp only [z, b]; field_simp; ring
    have h5 : 2 - 2 * δ + ((1 - z - b - δ) + ω * δ) = 2 + (ω - 1) / (ω + 3) := by
      dsimp only [z, b, δ]; field_simp; ring
    rw [h1, h2, h4, h5, max_self, max_eq_right h3, max_self, max_self]
  refine ⟨mainPlusTwoProg b δ z c_fail, C, hC, fun n G _ hn => ?_⟩
  rw [← hmax_eq]
  exact hspec n G hn

/-- Comparison remark (`main.tex:692`): the square-MM $+2$-APSP exponent
$2 + \frac{\omega - 1}{\omega + 3}$ is strictly smaller than $\omega$ iff $\omega > \sqrt{5}$. -/
theorem square_omega_lt_omega_iff_gt_sqrt_five {ω : ℝ} (hω : 0 < ω) :
    2 + (ω - 1) / (ω + 3) < ω ↔ Real.sqrt 5 < ω := by
  have hωp3 : 0 < ω + 3 := by linarith
  have hiff1 : 2 + (ω - 1) / (ω + 3) < ω ↔ 5 < ω ^ 2 := by
    rw [show 2 + (ω - 1) / (ω + 3) = (3 * ω + 5) / (ω + 3) by field_simp; ring,
      div_lt_iff₀ hωp3]
    constructor <;> intro h <;> nlinarith only [h]
  rw [hiff1, Real.sqrt_lt' hω]

/-- Limit remark (`main.tex:692`): as $\omega \to 2$, the square-MM $+2$-APSP exponent
$2 + \frac{\omega - 1}{\omega + 3}$ tends to $2.2 = 11/5$. -/
theorem tendsto_square_omega_two :
    Filter.Tendsto (fun ω : ℝ => 2 + (ω - 1) / (ω + 3)) (nhds 2) (nhds (11 / 5 : ℝ)) := by
  have hval : (2 : ℝ) + (2 - 1) / (2 + 3) = 11 / 5 := by norm_num
  rw [← hval]
  have hcont : ContinuousAt (fun ω : ℝ => 2 + (ω - 1) / (ω + 3)) 2 := by
    fun_prop (disch := norm_num)
  exact hcont.tendsto

/-- **Theorem 1.1** (`thm:mainplus2`, `main.tex:185-190`):
unconditional randomized $+2$-approximate APSP in worst-case $O(n^{2.22548})$ time with high
probability `≥ 1 - 1 / (n + 1)^c_fail` (under standard Lean axioms, via our verified
Coppersmith–Winograd bounds `rectOmega_mainplus2_left_lt` and `rectOmega_mainplus2_right_lt`). -/
theorem thm_mainplus2 (c_fail : ℕ) :
    ∃ (prog : ∀ n : ℕ, RandGraphProg n (Fin n → Fin n → ℕ∞)) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
        (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail ≤
          (pmfProb (prog n) fun p => IsAdditiveApprox G 2 (p.eval (graphOracle G))).toReal) ∧
        (∀ p ∈ (prog n).support,
          ((p.cost (graphOracle G) (graphWeight G) : ℕ) : ℝ) ≤
            C * (n : ℝ) ^ (222548 / 100000 : ℝ)) := by
  have hrect1 : rectOmega ℂ 1 (1 - 4508 / 10000) 1 < (20729 / 10000 : ℝ) := by
    convert rectOmega_mainplus2_left_lt using 1
    norm_num
  have hrect2 : rectOmega ℂ (2254 / 10000) (1 - 1525 / 10000 - 4508 / 10000) (2254 / 10000) <
      (6762 / 10000 : ℝ) := by
    convert rectOmega_mainplus2_right_lt using 1
    norm_num
  obtain ⟨C, hC, hspec⟩ := thm_mainplus2_general (b := 4508 / 10000) (δ := 2254 / 10000)
    (z := 1525 / 10000) (τ₁ := 20729 / 10000) (τ₂ := 6762 / 10000) (ε := 8 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrect1 hrect2 (by norm_num) c_fail
  refine ⟨mainPlusTwoProg (4508 / 10000) (2254 / 10000) (1525 / 10000) c_fail, C, hC,
    fun n G _ hn => ?_⟩
  have h := hspec n G hn
  have hexp : max (2 + (4508 / 10000 : ℝ) / 2)
      (max (2 + 2254 / 10000) (max (3 - 2 * (2254 / 10000) - 4508 / 10000)
        (max (1525 / 10000 + 20729 / 10000) (2 - 2 * (2254 / 10000) + 6762 / 10000)))) +
      8 / 100000 = (222548 / 100000 : ℝ) := by norm_num
  rw [hexp] at h
  exact h

end MainPlusTwo

end Papers.arxiv_2511_04775
