module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Taylan Alpay, "Logically
   Contractive Mappings: Fixed Points and Event-Indexed Rates", arXiv:2508.07059,
   https://arxiv.org/abs/2508.07059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Logically Contractive Mappings: Definitions, Fixed-Point Theorem, and Rates

This module formalizes Section 2 of Faruk Alpay and Taylan Alpay, *Logically Contractive Mappings:
Fixed Points and Event-Indexed Rates* (`arXiv:2508.07059`). It introduces the global Lipschitz
constant $\mathrm{Lip}(S)$, the predicate `IsLogicallyContractive` (together with its
witness-parameterized form `IsLogicallyContractiveWith`), Banach-type fixed-point existence and
uniqueness, global convergence of iterates, eventwise decay bounds, iteration-count rates under
bounded event gaps, the canonical periodic schedule, explicit per-iterate rates, and the
equivalent characterization via a single strictly contractive iterate.

## Main declarations

- `eLipConst`, `lipConst`: extended and real-valued global Lipschitz constants of a map between
  pseudometric spaces.
- `IsLogicallyContractiveWith`, `IsLogicallyContractive`: witness-indexed and existential
  definitions of a logically contractive self-map.
- `IsLogicallyContractiveWith.fixedPoint`, `IsLogicallyContractiveWith.fixedPoint_isFixedPt`,
  `IsLogicallyContractiveWith.fixedPoint_unique`, `IsLogicallyContractiveWith.tendsto_iterate`,
  `IsLogicallyContractiveWith.dist_iterate_event_le`,
  `IsLogicallyContractive.existsUnique_fixedPt_and_tendsto`: unique fixed point, global
  convergence of iterates, and eventwise geometric decay.
- `IsLogicallyContractiveWith.dist_iterate_le_of_bdd_gap`: explicit iteration-count rate under
  uniformly bounded gaps between events.
- `IsLogicallyContractiveWith.lipConst_iterate_mul_first_le`,
  `IsLogicallyContractiveWith.canonicalSchedule`: submultiplicativity along multiples of the
  first event time and canonical constant-gap schedule.
- `IsLogicallyContractiveWith.dist_iterate_le_explicit`: explicit per-iterate rate in terms of
  $\mathrm{Lip}(T^{n_1})$ and $\lambda$.
- `isLogicallyContractive_iff_exists_contracting_iterate`: characterization of logically
  contractive maps as nonexpansive maps possessing at least one strictly contractive iterate.

## Source correspondence

- Notation (`faruk_alpay.tex`, Section 1): `eLipConst`, `lipConst`
- Definition (`\label{def:logical-contractiveness}`, `faruk_alpay.tex`):
  `IsLogicallyContractiveWith`, `IsLogicallyContractive`, `isLogicallyContractive_def`,
  `isLogicallyContractive_iff`
- Theorem (`\label{thm:fixedpoint}`, `faruk_alpay.tex`):
  `IsLogicallyContractiveWith.fixedPoint`, `IsLogicallyContractiveWith.fixedPoint_isFixedPt`,
  `IsLogicallyContractiveWith.fixedPoint_unique`, `IsLogicallyContractiveWith.tendsto_iterate`,
  `IsLogicallyContractiveWith.dist_iterate_event_le`,
  `IsLogicallyContractive.existsUnique_fixedPt_and_tendsto`
- Remark (Role of completeness, `faruk_alpay.tex`, Section 2):
  `IsLogicallyContractiveWith.isFixedPt_of_isFixedPt_first_event`,
  `IsLogicallyContractiveWith.eq_of_isFixedPt`
- Corollary (`\label{cor:rate}`, `faruk_alpay.tex`):
  `IsLogicallyContractiveWith.dist_iterate_le_of_bdd_gap`
- Lemma (`\label{lem:bounded-gaps}`, `faruk_alpay.tex`):
  `IsLogicallyContractiveWith.lipConst_iterate_mul_first_le`,
  `IsLogicallyContractiveWith.canonicalSchedule`
- Corollary (`\label{cor:rate-nogap}`, `faruk_alpay.tex`):
  `IsLogicallyContractiveWith.dist_iterate_le_explicit`
- Remark (`\label{rem:equiv}`, `faruk_alpay.tex`):
  `isLogicallyContractive_iff_exists_contracting_iterate`
-/

public section

namespace Papers.arxiv_2508_07059

open Filter Function Set NNReal ENNReal
open scoped Topology

section LipschitzConstant

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Extended global Lipschitz constant $\sup_{x, y} \mathrm{edist}(Sx, Sy) / \mathrm{edist}(x, y)$
in $\mathbb{R}_{\ge 0}\cup\{\infty\}$. -/
@[expose] noncomputable def eLipConst (S : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X), edist (S x) (S y) / edist x y

/-- Definitional unfolding of `eLipConst`. -/
lemma eLipConst_def (S : X → Y) :
    eLipConst S = ⨆ (x : X) (y : X), edist (S x) (S y) / edist x y :=
  rfl

/-- Real-valued global Lipschitz constant $\mathrm{Lip}(S)$ of a map $S : X \to Y$. -/
@[expose] noncomputable def lipConst (S : X → Y) : ℝ :=
  (eLipConst S).toReal

/-- Definitional unfolding of `lipConst`. -/
lemma lipConst_def (S : X → Y) : lipConst S = (eLipConst S).toReal :=
  rfl

/-- Nonnegativity of `lipConst S`. -/
lemma lipConst_nonneg (S : X → Y) : 0 ≤ lipConst S :=
  ENNReal.toReal_nonneg

/-- `LipschitzWith K S` implies `eLipConst S ≤ K`. -/
lemma eLipConst_le_of_lipschitzWith {K : ℝ≥0} {S : X → Y} (hS : LipschitzWith K S) :
    eLipConst S ≤ K := by
  refine iSup₂_le fun x y ↦ ?_
  by_cases hxy : edist x y = 0
  · have hSxy : edist (S x) (S y) = 0 :=
      le_antisymm ((hS x y).trans (by simp [hxy])) zero_le
    simp [hxy, hSxy]
  · exact ENNReal.div_le_of_le_mul' ((hS x y).trans_eq (mul_comm _ _))

/-- `eLipConst S ≤ K` implies `LipschitzWith K S`. -/
lemma lipschitzWith_of_eLipConst_le {K : ℝ≥0} {S : X → Y} (hS : eLipConst S ≤ K) :
    LipschitzWith K S := by
  intro x y
  have hle : edist (S x) (S y) / edist x y ≤ K :=
    (le_iSup₂ (f := fun a b ↦ edist (S a) (S b) / edist a b) x y).trans hS
  by_cases hxy : edist x y = 0
  · by_cases hSxy : edist (S x) (S y) = 0
    · simp [hSxy]
    · rw [hxy, ENNReal.div_zero hSxy] at hle
      exact absurd (top_le_iff.mp hle) ENNReal.coe_ne_top
  · exact (ENNReal.div_le_iff hxy (edist_ne_top x y)).mp hle

/-- Equivalence between `eLipConst S ≤ K` and `LipschitzWith K S`. -/
lemma eLipConst_le_iff_lipschitzWith {K : ℝ≥0} {S : X → Y} :
    eLipConst S ≤ K ↔ LipschitzWith K S :=
  ⟨lipschitzWith_of_eLipConst_le, eLipConst_le_of_lipschitzWith⟩

/-- `LipschitzWith K S` implies `lipConst S ≤ K`. -/
lemma lipConst_le_of_lipschitzWith {K : ℝ≥0} {S : X → Y} (hS : LipschitzWith K S) :
    lipConst S ≤ K :=
  ENNReal.toReal_le_of_le_ofReal K.coe_nonneg (by simpa using eLipConst_le_of_lipschitzWith hS)

/-- A `K`-Lipschitz map is Lipschitz with constant `⟨lipConst S, lipConst_nonneg S⟩`. -/
lemma lipschitzWith_lipConst_of_lipschitzWith {K : ℝ≥0} {S : X → Y} (hS : LipschitzWith K S) :
    LipschitzWith ⟨lipConst S, lipConst_nonneg S⟩ S := by
  intro x y
  by_cases hxy : edist x y = 0
  · have hSxy : edist (S x) (S y) = 0 :=
      le_antisymm ((hS x y).trans (by simp [hxy])) zero_le
    simp [hSxy]
  · have hdiv : edist (S x) (S y) / edist x y ≤ eLipConst S :=
      le_iSup₂ (f := fun a b ↦ edist (S a) (S b) / edist a b) x y
    have hfin : eLipConst S ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (eLipConst_le_of_lipschitzWith hS)
    have hcoe : ENNReal.ofReal (lipConst S) = eLipConst S :=
      ENNReal.ofReal_toReal hfin
    rw [← hcoe] at hdiv
    exact (ENNReal.div_le_iff hxy (edist_ne_top x y)).mp
      (hdiv.trans_eq (ENNReal.ofReal_eq_coe_nnreal (lipConst_nonneg S)))

/-- Submultiplicativity of `lipConst` under composition of Lipschitz maps. -/
lemma lipConst_comp_le {Kf Kg : ℝ≥0} {f : Y → Z} {g : X → Y}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    lipConst (f ∘ g) ≤ lipConst f * lipConst g := by
  have hcomp : LipschitzWith (⟨lipConst f, lipConst_nonneg f⟩ * ⟨lipConst g, lipConst_nonneg g⟩)
      (f ∘ g) :=
    (lipschitzWith_lipConst_of_lipschitzWith hf).comp (lipschitzWith_lipConst_of_lipschitzWith hg)
  exact (lipConst_le_of_lipschitzWith hcomp).trans_eq (NNReal.coe_mul _ _)

/-- Submultiplicativity of `lipConst` under iteration of a Lipschitz self-map. -/
lemma lipConst_iterate_le {K : ℝ≥0} {S : X → X} (hS : LipschitzWith K S) (m : ℕ) :
    lipConst (S^[m]) ≤ (lipConst S) ^ m := by
  have hpow : LipschitzWith (⟨lipConst S, lipConst_nonneg S⟩ ^ m) (S^[m]) :=
    (lipschitzWith_lipConst_of_lipschitzWith hS).iterate m
  exact (lipConst_le_of_lipschitzWith hpow).trans_eq (NNReal.coe_pow _ m)

end LipschitzConstant

section LogicallyContractive

variable {X : Type*} [PseudoMetricSpace X]

/-- Witness-indexed logical contractiveness:
$T : X \to X$ is nonexpansive ($\mathrm{Lip}(T) \le 1$) and there exist $\lambda \in (0, 1)$
and a strictly increasing sequence $1 \le n_1 < n_2 < \cdots$ of positive iterate counts
(indexed from $0$ as $n_0 < n_1 < \cdots$ with $1 \le n_0$) such that
$\mathrm{Lip}(T^{n_k}) \le \lambda^{k+1}$ for all $k \in \mathbb{N}$. -/
@[expose] def IsLogicallyContractiveWith (T : X → X) (lam : ℝ) (n : ℕ → ℕ) : Prop :=
  0 < lam ∧ lam < 1 ∧ StrictMono n ∧ 1 ≤ n 0 ∧ LipschitzWith 1 T ∧
    ∀ k : ℕ, ∃ hlam : 0 ≤ lam ^ (k + 1), LipschitzWith ⟨lam ^ (k + 1), hlam⟩ (T^[n k])

/-- A self-map $T : X \to X$ is *logically contractive*
if it is nonexpansive and contracts with rate $\lambda^{k+1}$ along some strictly increasing
sequence of positive iterate counts $n_0 < n_1 < \cdots$ for some $\lambda \in (0, 1)$. -/
@[expose] def IsLogicallyContractive (T : X → X) : Prop :=
  ∃ lam n, IsLogicallyContractiveWith T lam n

/-- Definitional unfolding of `IsLogicallyContractive`. -/
lemma isLogicallyContractive_def (T : X → X) :
    IsLogicallyContractive T = ∃ lam n, IsLogicallyContractiveWith T lam n :=
  rfl

/-- Unfolding equivalence for `IsLogicallyContractive`. -/
@[simp]
lemma isLogicallyContractive_iff {T : X → X} :
    IsLogicallyContractive T ↔ ∃ lam n, IsLogicallyContractiveWith T lam n :=
  Iff.rfl

namespace IsLogicallyContractiveWith

variable {T : X → X} {lam : ℝ} {n : ℕ → ℕ}

/-- Any witness `IsLogicallyContractiveWith T lam n` implies `IsLogicallyContractive T`. -/
lemma isLogicallyContractive (hT : IsLogicallyContractiveWith T lam n) :
    IsLogicallyContractive T :=
  ⟨lam, n, hT⟩

/-- Positivity of the contraction base $\lambda$. -/
lemma lam_pos (hT : IsLogicallyContractiveWith T lam n) : 0 < lam :=
  hT.1

/-- Strict upper bound $\lambda < 1$. -/
lemma lam_lt_one (hT : IsLogicallyContractiveWith T lam n) : lam < 1 :=
  hT.2.1

/-- Strict monotonicity of the event schedule. -/
lemma strictMono_events (hT : IsLogicallyContractiveWith T lam n) : StrictMono n :=
  hT.2.2.1

/-- Positivity of the first event time $n_0 \ge 1$. -/
lemma one_le_first_event (hT : IsLogicallyContractiveWith T lam n) : 1 ≤ n 0 :=
  hT.2.2.2.1

/-- Nonexpansiveness of $T$. -/
lemma nonexpansive (hT : IsLogicallyContractiveWith T lam n) : LipschitzWith 1 T :=
  hT.2.2.2.2.1

/-- Every iterate $T^{[m]}$ of a logically contractive map is nonexpansive. -/
lemma nonexpansive_iterate (hT : IsLogicallyContractiveWith T lam n) (m : ℕ) :
    LipschitzWith 1 (T^[m]) := by
  simpa using hT.nonexpansive.iterate m

/-- Eventwise Lipschitz bound $\mathrm{Lip}(T^{n_k}) \le \lambda^{k+1}$. -/
lemma lipschitzWith_event (hT : IsLogicallyContractiveWith T lam n) (k : ℕ) :
    LipschitzWith ⟨lam ^ (k + 1), pow_nonneg hT.lam_pos.le (k + 1)⟩ (T^[n k]) := by
  obtain ⟨_, hlip⟩ := hT.2.2.2.2.2 k
  exact hlip

/-- Real-valued eventwise Lipschitz bound `lipConst (T^[n k]) ≤ lam ^ (k + 1)`. -/
lemma lipConst_event_le (hT : IsLogicallyContractiveWith T lam n) (k : ℕ) :
    lipConst (T^[n k]) ≤ lam ^ (k + 1) :=
  lipConst_le_of_lipschitzWith (hT.lipschitzWith_event k)

end IsLogicallyContractiveWith

end LogicallyContractive

section MetricNoComplete

variable {Y : Type*} [MetricSpace Y] {T : Y → Y} {lam : ℝ} {n : ℕ → ℕ}

/-- The first event iterate $T^{[n_0]}$ is a Banach contraction with constant $\lambda$. -/
lemma IsLogicallyContractiveWith.contractingWith_first
    (hT : IsLogicallyContractiveWith T lam n) :
    ContractingWith ⟨lam, hT.lam_pos.le⟩ (T^[n 0]) := by
  refine ⟨NNReal.coe_lt_one.mp hT.lam_lt_one, ?_⟩
  simpa using hT.lipschitzWith_event 0

/-- Remark on the role of completeness (Section 2): without assuming completeness of $(Y, d)$,
any fixed point of the first strict contraction iterate $T^{[n_0]}$ is automatically a fixed
point of $T$. -/
lemma IsLogicallyContractiveWith.isFixedPt_of_isFixedPt_first_event
    (hT : IsLogicallyContractiveWith T lam n) {z : Y} (hz : IsFixedPt (T^[n 0]) z) :
    IsFixedPt T z :=
  hT.contractingWith_first.fixedPoint_unique'
    (by
      change T^[n 0] (T z) = T z
      rw [← iterate_succ_apply, iterate_succ_apply', hz.eq])
    hz

/-- Remark on the role of completeness (Section 2): without assuming completeness of $(Y, d)$,
$T$ has at most one fixed point. -/
lemma IsLogicallyContractiveWith.eq_of_isFixedPt
    (hT : IsLogicallyContractiveWith T lam n) {x y : Y}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) : x = y :=
  hT.contractingWith_first.fixedPoint_unique' (hx.iterate (n 0)) (hy.iterate (n 0))

end MetricNoComplete

section CompleteMetric

variable {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
variable {T : Y → Y} {lam : ℝ} {n : ℕ → ℕ}

namespace IsLogicallyContractiveWith

/-- The unique fixed point of a logically contractive map on a nonempty complete metric space,
obtained as the Banach fixed point of $T^{[n_0]}$. -/
noncomputable def fixedPoint (hT : IsLogicallyContractiveWith T lam n) : Y :=
  hT.contractingWith_first.fixedPoint (T^[n 0])

/-- Theorem 2.2(1): `hT.fixedPoint` is a fixed point of $T$. -/
theorem fixedPoint_isFixedPt (hT : IsLogicallyContractiveWith T lam n) :
    IsFixedPt T hT.fixedPoint :=
  hT.contractingWith_first.isFixedPt_fixedPoint_iterate

/-- Theorem 2.2(1): uniqueness of the fixed point of $T$. -/
theorem fixedPoint_unique (hT : IsLogicallyContractiveWith T lam n) {x : Y}
    (hx : IsFixedPt T x) : x = hT.fixedPoint :=
  hT.eq_of_isFixedPt hx hT.fixedPoint_isFixedPt

/-- Theorem 2.2(3): eventwise geometric decay
$d(T^{n_k} x, z) \le \lambda^{k+1} d(x, z)$ for all $x \in Y$ and $k \in \mathbb{N}$. -/
theorem dist_iterate_event_le (hT : IsLogicallyContractiveWith T lam n) (x : Y) (k : ℕ) :
    dist (T^[n k] x) hT.fixedPoint ≤ lam ^ (k + 1) * dist x hT.fixedPoint := by
  have hfix : T^[n k] hT.fixedPoint = hT.fixedPoint :=
    (hT.fixedPoint_isFixedPt.iterate (n k)).eq
  calc
    dist (T^[n k] x) hT.fixedPoint = dist (T^[n k] x) (T^[n k] hT.fixedPoint) := by rw [hfix]
    _ ≤ lam ^ (k + 1) * dist x hT.fixedPoint := (hT.lipschitzWith_event k).dist_le_mul x _

/-- Theorem 2.2(2): global convergence $T^m x \to z$ as $m \to \infty$
for every starting point $x \in Y$. -/
theorem tendsto_iterate (hT : IsLogicallyContractiveWith T lam n) (x : Y) :
    Tendsto (fun m ↦ T^[m] x) atTop (𝓝 hT.fixedPoint) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hxz : dist x hT.fixedPoint = 0
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hx : x = hT.fixedPoint := dist_eq_zero.mp hxz
    rw [hx, (hT.fixedPoint_isFixedPt.iterate m).eq, dist_self]
    exact hε
  · have htend : Tendsto (fun k ↦ lam ^ (k + 1) * dist x hT.fixedPoint) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ lam ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hT.lam_pos.le hT.lam_lt_one).comp
          (tendsto_add_atTop_nat 1)
      simpa using hpow.mul_const (dist x hT.fixedPoint)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨n K, fun m hm ↦ ?_⟩
    have hsplit : T^[m] x = T^[m - n K] (T^[n K] x) := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hm]
    have hfix : T^[m - n K] hT.fixedPoint = hT.fixedPoint :=
      (hT.fixedPoint_isFixedPt.iterate (m - n K)).eq
    have hnonexp : dist (T^[m] x) hT.fixedPoint ≤ dist (T^[n K] x) hT.fixedPoint := by
      have hstep := (hT.nonexpansive_iterate (m - n K)).dist_le_mul (T^[n K] x) hT.fixedPoint
      rw [NNReal.coe_one, one_mul, hfix, ← hsplit] at hstep
      exact hstep
    have hK0 : lam ^ (K + 1) * dist x hT.fixedPoint < ε := by
      have := hK K le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg hT.lam_pos.le _) dist_nonneg)] at this
      exact this
    exact (hnonexp.trans (hT.dist_iterate_event_le x K)).trans_lt hK0

/-- Corollary 2.4: if consecutive event gaps satisfy $n_{k+1} - n_k \le M$
for all $k$, then for every $x \in Y$ and every $m \ge n_0$,
$$d(T^m x, z) \le \lambda^{1 + \lfloor (m - n_0) / M \rfloor} d(x, z).$$ -/
theorem dist_iterate_le_of_bdd_gap (hT : IsLogicallyContractiveWith T lam n) {M : ℕ}
    (hgap : ∀ k : ℕ, n (k + 1) - n k ≤ M) (x : Y) {m : ℕ} (hm : n 0 ≤ m) :
    dist (T^[m] x) hT.fixedPoint ≤ lam ^ (1 + (m - n 0) / M) * dist x hT.fixedPoint := by
  have hMpos : 0 < M := by
    have h01 : 1 ≤ n 1 - n 0 := Nat.sub_pos_of_lt (hT.strictMono_events Nat.zero_lt_one)
    exact lt_of_lt_of_le Nat.zero_lt_one (h01.trans (hgap 0))
  set q : ℕ := (m - n 0) / M
  have hnq : n q ≤ n 0 + q * M := by
    induction q with
    | zero => simp
    | succ r ih =>
      have hstep : n (r + 1) ≤ n r + M := Nat.sub_le_iff_le_add'.mp (hgap r)
      calc
        n (r + 1) ≤ n r + M := hstep
        _ ≤ (n 0 + r * M) + M := Nat.add_le_add_right ih M
        _ = n 0 + (r + 1) * M := by ring
  have hqm : n 0 + q * M ≤ m := by
    have hmul : q * M ≤ m - n 0 := Nat.div_mul_le_self (m - n 0) M
    omega
  have hnm : n q ≤ m := hnq.trans hqm
  have hsplit : T^[m] x = T^[m - n q] (T^[n q] x) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hnm]
  have hfix : T^[m - n q] hT.fixedPoint = hT.fixedPoint :=
    (hT.fixedPoint_isFixedPt.iterate (m - n q)).eq
  have hnonexp : dist (T^[m] x) hT.fixedPoint ≤ dist (T^[n q] x) hT.fixedPoint := by
    have hstep := (hT.nonexpansive_iterate (m - n q)).dist_le_mul (T^[n q] x) hT.fixedPoint
    rw [NNReal.coe_one, one_mul, hfix, ← hsplit] at hstep
    exact hstep
  have hexp : q + 1 = 1 + (m - n 0) / M := Nat.add_comm q 1
  calc
    dist (T^[m] x) hT.fixedPoint ≤ dist (T^[n q] x) hT.fixedPoint := hnonexp
    _ ≤ lam ^ (q + 1) * dist x hT.fixedPoint := hT.dist_iterate_event_le x q
    _ = lam ^ (1 + (m - n 0) / M) * dist x hT.fixedPoint := by rw [hexp]

end IsLogicallyContractiveWith

/-- Theorem 2.2: every logically contractive self-map $T : Y \to Y$
on a nonempty complete metric space has a unique fixed point $z \in Y$, and $T^m x \to z$ for
every $x \in Y$. -/
theorem IsLogicallyContractive.existsUnique_fixedPt_and_tendsto {T : Y → Y}
    (hT : IsLogicallyContractive T) :
    ∃ z : Y, IsFixedPt T z ∧ (∀ y : Y, IsFixedPt T y → y = z) ∧
      ∀ x : Y, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 z) := by
  obtain ⟨lam, n, hw⟩ := hT
  exact ⟨hw.fixedPoint, hw.fixedPoint_isFixedPt, fun _ hy ↦ hw.fixedPoint_unique hy,
    hw.tendsto_iterate⟩

end CompleteMetric

section BoundedGapsAndEquiv

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {lam : ℝ} {n : ℕ → ℕ}

namespace IsLogicallyContractiveWith

/-- Lemma 2.5, Lipschitz inequality chain: for every $m \ge 1$,
$\mathrm{Lip}(T^{m n_0}) = \mathrm{Lip}((T^{n_0})^m) \le (\mathrm{Lip}(T^{n_0}))^m
\le \lambda^m$. -/
lemma lipConst_iterate_mul_first_le (hT : IsLogicallyContractiveWith T lam n) (m : ℕ) :
    lipConst (T^[m * n 0]) = lipConst ((T^[n 0])^[m]) ∧
      lipConst ((T^[n 0])^[m]) ≤ (lipConst (T^[n 0])) ^ m ∧
      (lipConst (T^[n 0])) ^ m ≤ lam ^ m := by
  refine ⟨by rw [Nat.mul_comm m (n 0), iterate_mul], ?_, ?_⟩
  · exact lipConst_iterate_le (hT.lipschitzWith_event 0) m
  · exact pow_le_pow_left₀ (lipConst_nonneg _) (by simpa using hT.lipConst_event_le 0) m

/-- Lemma 2.5, canonical schedule: $\tilde{n}_k := (k + 1) n_0$
certifies logical contractiveness with constant gap $\tilde{n}_{k+1} - \tilde{n}_k = n_0$. -/
lemma canonicalSchedule (hT : IsLogicallyContractiveWith T lam n) :
    IsLogicallyContractiveWith T lam (fun k ↦ (k + 1) * n 0) ∧
      ∀ k : ℕ, (k + 2) * n 0 - (k + 1) * n 0 = n 0 := by
  have hn0 : 0 < n 0 := Nat.lt_of_lt_of_le Nat.zero_lt_one hT.one_le_first_event
  refine ⟨⟨hT.lam_pos, hT.lam_lt_one, ?_, by simpa using hT.one_le_first_event,
    hT.nonexpansive, fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · intro a b hab
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1) hn0
  · refine ⟨pow_nonneg hT.lam_pos.le (k + 1), ?_⟩
    have hev0 : LipschitzWith ⟨lam, hT.lam_pos.le⟩ (T^[n 0]) := by
      simpa using hT.lipschitzWith_event 0
    have hpow := hev0.iterate (k + 1)
    intro x y
    dsimp only
    rw [Nat.mul_comm (k + 1) (n 0), iterate_mul]
    exact (hpow x y).trans_eq rfl
  · calc
      (k + 2) * n 0 - (k + 1) * n 0 = ((k + 1) * n 0 + n 0) - (k + 1) * n 0 := by ring_nf
      _ = n 0 := Nat.add_sub_cancel_left _ _

end IsLogicallyContractiveWith

/-- Corollary 2.6: explicit per-iterate rate for every $x \in Y$
and every $m \ge 0$:
$$d(T^m x, z) \le (\mathrm{Lip}(T^{n_0}))^{\lfloor m / n_0 \rfloor} d(x, z)
  \le \lambda^{\lfloor m / n_0 \rfloor} d(x, z).$$ -/
theorem IsLogicallyContractiveWith.dist_iterate_le_explicit
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {T : Y → Y} {lam : ℝ} {n : ℕ → ℕ} (hT : IsLogicallyContractiveWith T lam n)
    (x : Y) (m : ℕ) :
    dist (T^[m] x) hT.fixedPoint ≤ (lipConst (T^[n 0])) ^ (m / n 0) * dist x hT.fixedPoint ∧
      (lipConst (T^[n 0])) ^ (m / n 0) * dist x hT.fixedPoint ≤
        lam ^ (m / n 0) * dist x hT.fixedPoint := by
  set q : ℕ := m / n 0
  have hqm : n 0 * q ≤ m := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self m (n 0)
  have hsplit : T^[m] x = T^[m - n 0 * q] ((T^[n 0])^[q] x) := by
    rw [← iterate_mul, ← iterate_add_apply, Nat.sub_add_cancel hqm]
  have hfix : T^[m - n 0 * q] hT.fixedPoint = hT.fixedPoint :=
    (hT.fixedPoint_isFixedPt.iterate (m - n 0 * q)).eq
  have hfix_q : (T^[n 0])^[q] hT.fixedPoint = hT.fixedPoint :=
    ((hT.fixedPoint_isFixedPt.iterate (n 0)).iterate q).eq
  have hnonexp : dist (T^[m] x) hT.fixedPoint ≤ dist ((T^[n 0])^[q] x) hT.fixedPoint := by
    have hstep :=
      (hT.nonexpansive_iterate (m - n 0 * q)).dist_le_mul ((T^[n 0])^[q] x) hT.fixedPoint
    rw [NNReal.coe_one, one_mul, hfix, ← hsplit] at hstep
    exact hstep
  have hlip_q : LipschitzWith (⟨lipConst (T^[n 0]), lipConst_nonneg _⟩ ^ q) ((T^[n 0])^[q]) :=
    (lipschitzWith_lipConst_of_lipschitzWith (hT.lipschitzWith_event 0)).iterate q
  have h1 : dist (T^[m] x) hT.fixedPoint ≤
      (lipConst (T^[n 0])) ^ q * dist x hT.fixedPoint := by
    have hstep := hlip_q.dist_le_mul x hT.fixedPoint
    rw [hfix_q] at hstep
    exact hnonexp.trans (hstep.trans_eq rfl)
  have h2 : (lipConst (T^[n 0])) ^ q * dist x hT.fixedPoint ≤ lam ^ q * dist x hT.fixedPoint :=
    mul_le_mul_of_nonneg_right (hT.lipConst_iterate_mul_first_le q).2.2 dist_nonneg
  exact ⟨h1, h2⟩

/-- Remark 2.8: $T$ is logically contractive if and only if $T$ is
nonexpansive and there exists at least one positive iterate $T^{[N]}$ ($N \ge 1$) that is a
strict contraction. -/
theorem isLogicallyContractive_iff_exists_contracting_iterate
    {Y : Type*} [MetricSpace Y] (T : Y → Y) :
    IsLogicallyContractive T ↔
      LipschitzWith 1 T ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ μ : ℝ≥0, ContractingWith μ (T^[N]) := by
  constructor
  · rintro ⟨lam, n, hT⟩
    exact ⟨hT.nonexpansive, n 0, hT.one_le_first_event, ⟨lam, hT.lam_pos.le⟩,
      hT.contractingWith_first⟩
  · rintro ⟨hnonexp, N, hN, μ, hμ⟩
    by_cases hμ0 : μ = 0
    · subst hμ0
      refine ⟨1 / 2, fun k ↦ (k + 1) * N, by norm_num, by norm_num, ?_, by simpa using hN,
        hnonexp, fun k ↦ ⟨by positivity, ?_⟩⟩
      · intro a b hab
        exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
      · have hzero : LipschitzWith (0 : ℝ≥0) ((T^[N])^[k + 1]) := by
          simpa using hμ.2.iterate (k + 1)
        intro x y
        dsimp only
        rw [Nat.mul_comm (k + 1) N, iterate_mul]
        exact (hzero x y).trans (by simp)
    · have hμpos : (0 : ℝ) < μ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hμ0)
      have hμlt : (μ : ℝ) < 1 := NNReal.coe_lt_one.mpr hμ.1
      refine ⟨μ, fun k ↦ (k + 1) * N, hμpos, hμlt, ?_, by simpa using hN,
        hnonexp, fun k ↦ ⟨pow_nonneg hμpos.le (k + 1), ?_⟩⟩
      · intro a b hab
        exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hab 1)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
      · intro x y
        dsimp only
        rw [Nat.mul_comm (k + 1) N, iterate_mul]
        exact (hμ.2.iterate (k + 1) x y).trans_eq (by push_cast; rfl)

end BoundedGapsAndEquiv

end Papers.arxiv_2508_07059
