module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.TypicalBoundedDifferences
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_12196.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Section 2 Preliminaries (Part 2): Connector Claim and Warnke's Inequality

Formalization of Claim 2.2 and Lemma 2.3 of
Section 2 of Dudek–Frieze–Pegden (*Loose paths in random ordered hypergraphs*,
`arXiv:2504.12196`, rev. 2026-04-02), together with explicit counterexamples witnessing the
omitted hypotheses `0 ≤ t` and `∀ i, c i ≤ d i` in Lemma 2.3.

## Main declarations

- `Papers.arxiv_2504_12196.connectorSize`, `HasConnectorProp`: subset size `a` and the
  disjoint-tuple connector hyperedge event from Claim 2.2.
- `Papers.arxiv_2504_12196.hypergraphMeasure_real_not_hasConnectorProp_le`,
  `Papers.arxiv_2504_12196.claim_connector`: Claim 2.2 failure bound `≤ n⁻²⁰` and `O(n⁻²⁰)`.
- `Papers.arxiv_2504_12196.warnke_typical_bounded_differences_upper`,
  `Papers.arxiv_2504_12196.warnke_typical_bounded_differences_two_sided`: Warnke's typical
  bounded differences inequality (Lemma 2.3) with the repaired hypotheses `0 ≤ t` and
  `∀ i, c i ≤ d i`.
- `Papers.arxiv_2504_12196.warnke_counterexample_neg_t`,
  `Papers.arxiv_2504_12196.warnke_counterexample_d_lt_c`: counterexamples showing Lemma 2.3
  fails when `0 ≤ t` or `∀ i, c i ≤ d i` is omitted.

## Source correspondence

- `LongOrderedPaths_rev_4_1_2026.tex`, Section 2, Claim 2.2 (`\label{claim:connector}`,
  `L496–519`): `connectorSize`, `HasConnectorProp`,
  `hypergraphMeasure_real_not_hasConnectorProp_le`, `claim_connector`.
- `LongOrderedPaths_rev_4_1_2026.tex`, Section 2, Lemma 2.3 (`\label{warnke}`, `L521–530`):
  `warnke_typical_bounded_differences_upper`, `warnke_typical_bounded_differences_two_sided`,
  `warnke_counterexample_neg_t`, `warnke_counterexample_d_lt_c`.

## Formalization Notes

Lemma 2.3 (`\label{warnke}`, `LongOrderedPaths_rev_4_1_2026.tex`, `L521–530`) omits both `t ≥ 0`
and `c_i ≤ d_i`. See `README.md#formalization-notes` and `warnke_counterexample_neg_t`,
`warnke_counterexample_d_lt_c`.
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real
open scoped unitInterval

/-! ### Claim 2.2: Connector hyperedges -/

section Connector

/-- Subset size `a` from Claim 2.2 (`L498–504`):
`⌈(4 / p) * log n⌉₊` for `r = 2` and `⌈((4 * (r - 2)^(r - 2) / p) * log n)^(1 / (r - 1))⌉₊`
for `r ≥ 3`. -/
noncomputable def connectorSize (r : ℕ) (p : I) (n : ℕ) : ℕ :=
  if r = 2 then ⌈(4 / (p : ℝ)) * Real.log (n : ℝ)⌉₊
  else ⌈((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
    (1 / ((r : ℝ) - 1))⌉₊

/-- Definitional unfolding of `connectorSize`. -/
lemma connectorSize_def (r : ℕ) (p : I) (n : ℕ) :
    connectorSize r p n =
      if r = 2 then ⌈(4 / (p : ℝ)) * Real.log (n : ℝ)⌉₊
      else ⌈((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
        (1 / ((r : ℝ) - 1))⌉₊ := by rfl

/-- Evaluation of `connectorSize` at `r = 2`. -/
@[simp]
lemma connectorSize_two (p : I) (n : ℕ) :
    connectorSize 2 p n = ⌈(4 / (p : ℝ)) * Real.log (n : ℝ)⌉₊ := by
  simp [connectorSize_def]

/-- Evaluation of `connectorSize` for `r ≠ 2`. -/
lemma connectorSize_of_ne_two {r : ℕ} (hr : r ≠ 2) (p : I) (n : ℕ) :
    connectorSize r p n =
      ⌈((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
        (1 / ((r : ℝ) - 1))⌉₊ := by
  simp [connectorSize_def, hr]

/-- The connector property of Claim 2.2 for `H : TauCeti.UniformHypergraph r (Fin n)`:
for `r = 2`, every pair of disjoint `a`-subsets `A₁, A₂` admits an edge meeting each in `1`
vertex; for `r ≠ 2`, every triple of pairwise disjoint `a`-subsets `A₁, A₂, A₃` admits an edge
meeting `A₁, A₂` in `1` vertex each and `A₃` in `r - 2` vertices. -/
def HasConnectorProp (r a : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) : Prop :=
  if r = 2 then
    ∀ A₁ A₂ : Finset (Fin n), Disjoint A₁ A₂ → #A₁ = a → #A₂ = a →
      ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1
  else
    ∀ A₁ A₂ A₃ : Finset (Fin n), Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
      #A₁ = a → #A₂ = a → #A₃ = a →
        ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1 ∧ #(A₃ ∩ e) = r - 2

/-- Definitional unfolding of `HasConnectorProp`. -/
lemma hasConnectorProp_def (r a : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    HasConnectorProp r a H =
      if r = 2 then
        ∀ A₁ A₂ : Finset (Fin n), Disjoint A₁ A₂ → #A₁ = a → #A₂ = a →
          ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1
      else
        ∀ A₁ A₂ A₃ : Finset (Fin n), Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
          #A₁ = a → #A₂ = a → #A₃ = a →
            ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1 ∧ #(A₃ ∩ e) = r - 2 := by
  rfl

/-- Characterization of `HasConnectorProp 2 a H`. -/
@[simp]
lemma hasConnectorProp_two_iff (a : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph 2 (Fin n)) :
    HasConnectorProp 2 a H ↔
      ∀ A₁ A₂ : Finset (Fin n), Disjoint A₁ A₂ → #A₁ = a → #A₂ = a →
        ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1 := by
  rw [hasConnectorProp_def]; simp

/-- Characterization of `HasConnectorProp r a H` for `r ≠ 2`. -/
lemma hasConnectorProp_of_ne_two_iff {r : ℕ} (hr : r ≠ 2) (a : ℕ) {n : ℕ}
    (H : TauCeti.UniformHypergraph r (Fin n)) :
    HasConnectorProp r a H ↔
      ∀ A₁ A₂ A₃ : Finset (Fin n), Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
        #A₁ = a → #A₂ = a → #A₃ = a →
          ∃ e ∈ H.edges, #(A₁ ∩ e) = 1 ∧ #(A₂ ∩ e) = 1 ∧ #(A₃ ∩ e) = r - 2 := by
  rw [hasConnectorProp_def]; simp [hr]

/-- Growth of `connectorSize`: for `2 ≤ r` and eventually positive `p n`,
`connectorSize r (p n) n → ∞` as `n → ∞`. -/
theorem tendsto_connectorSize {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : ∀ᶠ n in atTop, 0 < (p n : ℝ)) :
    Tendsto (fun n ↦ connectorSize r (p n) n) atTop atTop := by
  suffices h : Tendsto (fun n : ℕ ↦ (connectorSize r (p n) n : ℝ)) atTop atTop from
    tendsto_natCast_atTop_iff.mp h
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hlb : ∀ᶠ n : ℕ in atTop, 4 * Real.log (n : ℝ) ≤ (connectorSize 2 (p n) n : ℝ) := by
      filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      calc 4 * Real.log (n : ℝ)
          ≤ (4 / (p n : ℝ)) * Real.log (n : ℝ) := by
            have : 4 ≤ 4 / (p n : ℝ) := by rw [le_div_iff₀ hpn]; nlinarith [(p n).2.2]
            exact mul_le_mul_of_nonneg_right this hlog_nn
        _ ≤ (connectorSize 2 (p n) n : ℝ) := by
            rw [connectorSize_two]; exact Nat.le_ceil _
    exact tendsto_atTop_mono' atTop hlb
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
      linarith
    have hr2_ge1 : (1 : ℝ) ≤ ((r : ℝ) - 2) ^ (r - 2) := by
      have : (1 : ℝ) ≤ (r : ℝ) - 2 := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        linarith
      exact one_le_pow₀ this
    have h_inner : Tendsto (fun n : ℕ ↦ (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)))
        atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hlb : ∀ᶠ n : ℕ in atTop,
        (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (connectorSize r (p n) n : ℝ) := by
      filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have h4_le : 4 ≤ 4 * ((r : ℝ) - 2) ^ (r - 2) / (p n : ℝ) := by
        rw [le_div_iff₀ hpn]
        calc 4 * (p n : ℝ) ≤ 4 * 1 := by linarith [(p n).2.2]
          _ ≤ 4 * ((r : ℝ) - 2) ^ (r - 2) := by linarith
      have hbase : 4 * Real.log (n : ℝ) ≤
          (4 * ((r : ℝ) - 2) ^ (r - 2) / (p n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right h4_le hlog_nn
      calc (4 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1))
          ≤ ((4 * ((r : ℝ) - 2) ^ (r - 2) / (p n : ℝ)) * Real.log (n : ℝ)) ^
              (1 / ((r : ℝ) - 1)) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ ≤ (connectorSize r (p n) n : ℝ) := by
            rw [connectorSize_of_ne_two (by omega)]; exact Nat.le_ceil _
    exact tendsto_atTop_mono' atTop hlb h_inner

/-- Real-valued upper bound on `connectorSize r p n` when `2 ≤ r`, `1 ≤ n`, and `0 < (p : ℝ)`. -/
theorem connectorSize_le_real {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) {p : I} (hp : 0 < (p : ℝ)) :
    (connectorSize r p n : ℝ) ≤
      (max 4 (4 * ((r : ℝ) - 2) ^ (r - 2))) ^ (1 / ((r : ℝ) - 1)) *
        (Real.log (n : ℝ) / (p : ℝ)) ^ (1 / ((r : ℝ) - 1)) + 1 := by
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hq : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [connectorSize_two, hq, Real.rpow_one, Real.rpow_one]
    have hK4 : (4 : ℝ) ≤ max 4 (4 * (((2 : ℕ) : ℝ) - 2) ^ (2 - 2)) := le_max_left _ _
    have harg : (4 / (p : ℝ)) * Real.log (n : ℝ) ≤
        max 4 (4 * (((2 : ℕ) : ℝ) - 2) ^ (2 - 2)) * (Real.log (n : ℝ) / (p : ℝ)) := by
      calc (4 / (p : ℝ)) * Real.log (n : ℝ)
          = 4 * (Real.log (n : ℝ) / (p : ℝ)) := by ring
        _ ≤ max 4 (4 * (((2 : ℕ) : ℝ) - 2) ^ (2 - 2)) * (Real.log (n : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hK4 (div_nonneg hlog_nn hp.le)
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (4 / (p : ℝ)) * Real.log (n : ℝ))
    linarith
  · let K : ℝ := max 4 (4 * ((r : ℝ) - 2) ^ (r - 2))
    have hK_nn : 0 ≤ K := le_trans (by norm_num) (le_max_left _ _)
    have hr2_nn : (0 : ℝ) ≤ (r : ℝ) - 2 := by
      have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
      linarith
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hKr : 4 * ((r : ℝ) - 2) ^ (r - 2) ≤ K := le_max_right _ _
    have harg : (4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ) ≤
        K * (Real.log (n : ℝ) / (p : ℝ)) := by
      calc (4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)
          = (4 * ((r : ℝ) - 2) ^ (r - 2)) * (Real.log (n : ℝ) / (p : ℝ)) := by ring
        _ ≤ K * (Real.log (n : ℝ) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hKr (div_nonneg hlog_nn hp.le)
    have hrpow : ((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
        (1 / ((r : ℝ) - 1)) ≤ K ^ (1 / ((r : ℝ) - 1)) *
          (Real.log (n : ℝ) / (p : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
      rw [← Real.mul_rpow hK_nn (div_nonneg hlog_nn hp.le)]
      exact Real.rpow_le_rpow (by positivity) harg (by positivity)
    rw [connectorSize_of_ne_two (by omega)]
    have hceil := Nat.ceil_lt_add_one (by
      positivity : 0 ≤ ((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
        (1 / ((r : ℝ) - 1)))
    linarith

private lemma pow_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ m.choose k * k ^ k := by
  have hprod : ∏ a ∈ range k, m * (k - a) ≤ ∏ a ∈ range k, (m - a) * k := by
    refine Finset.prod_le_prod fun a ha ↦ ?_
    have hak : a < k := mem_range.mp ha
    zify [hak.le, hak.le.trans hkm]
    nlinarith
  rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, prod_mul_distrib, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, prod_const, card_range] at hprod
  have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  nlinarith

private lemma div_pow_le_choose_real {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_pow, div_le_iff₀ (pow_pos hkpos k)]
  exact_mod_cast pow_le_choose_mul_pow hkm

private lemma hypergraphMeasure_real_forall_false_fin {r n : ℕ} (p : I)
    (S : Finset (EdgeIndex r (Fin n))) :
    (hypergraphMeasure r (Fin n) p).real
        (⋂ e ∈ S, (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}) =
      (1 - (p : ℝ)) ^ #S := by
  have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : EdgeIndex r (Fin n) ↦ p)).meas_biInter
    (S := S) (s := fun e ↦ (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}) fun e _ ↦
      MeasurableSet.preimage (measurableSet_singleton false) (comap_measurable _)
  rw [hypergraphMeasure_def, measureReal_def, bernoulliHomMeasure_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ e ∈ S, (bernoulliProdMeasure (fun _ : EdgeIndex r (Fin n) ↦ p)
      ((fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false})).toReal = 1 - (p : ℝ) := fun e _ ↦ by
    rw [← measureReal_def]
    exact bernoulliProdMeasure_real_eval_false (fun _ : EdgeIndex r (Fin n) ↦ p) e
  rw [prod_congr rfl hterm, prod_const]

private noncomputable def connEdges2 {n : ℕ} (A₁ A₂ : Finset (Fin n)) (hdisj : Disjoint A₁ A₂) :
    Finset (EdgeIndex 2 (Fin n)) :=
  (A₁ ×ˢ A₂).attach.map
    ⟨fun v ↦ ⟨{v.1.1, v.1.2}, by
      have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
      have hv2 : v.1.2 ∈ A₂ := (mem_product.mp v.2).2
      have hne : v.1.1 ≠ v.1.2 := fun h ↦ disjoint_left.mp hdisj hv1 (h ▸ hv2)
      exact card_pair hne⟩,
     fun v w heq ↦ by
      have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
      have hv2 : v.1.2 ∈ A₂ := (mem_product.mp v.2).2
      have hw1 : w.1.1 ∈ A₁ := (mem_product.mp w.2).1
      have hw2 : w.1.2 ∈ A₂ := (mem_product.mp w.2).2
      have hset : ({v.1.1, v.1.2} : Finset (Fin n)) = {w.1.1, w.1.2} :=
        congrArg Subtype.val heq
      have h1 : v.1.1 = w.1.1 := by
        have hm : v.1.1 ∈ ({w.1.1, w.1.2} : Finset (Fin n)) := hset ▸ mem_insert_self _ _
        rcases mem_insert.mp hm with h | h
        · exact h
        · rw [mem_singleton] at h
          exact absurd (h ▸ hw2) (disjoint_left.mp hdisj hv1)
      have h2 : v.1.2 = w.1.2 := by
        have hm : v.1.2 ∈ ({w.1.1, w.1.2} : Finset (Fin n)) :=
          hset ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hm with h | h
        · exact absurd (h ▸ hv2) (disjoint_left.mp hdisj hw1)
        · exact mem_singleton.mp h
      exact Subtype.ext (Prod.ext h1 h2)⟩

private lemma card_connEdges2 {n : ℕ} (A₁ A₂ : Finset (Fin n)) (hdisj : Disjoint A₁ A₂) :
    #(connEdges2 A₁ A₂ hdisj) = #A₁ * #A₂ := by
  simp [connEdges2]

private lemma mem_connEdges2_witness {n : ℕ} {A₁ A₂ : Finset (Fin n)} {hdisj : Disjoint A₁ A₂}
    {e : EdgeIndex 2 (Fin n)} (he : e ∈ connEdges2 A₁ A₂ hdisj) :
    #(A₁ ∩ e.1) = 1 ∧ #(A₂ ∩ e.1) = 1 := by
  rcases mem_map.mp he with ⟨v, _, rfl⟩
  have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
  have hv2 : v.1.2 ∈ A₂ := (mem_product.mp v.2).2
  have h1 : A₁ ∩ {v.1.1, v.1.2} = {v.1.1} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hv2) (disjoint_left.mp hdisj hxA),
      ?_⟩
    rintro rfl; exact ⟨hv1, Or.inl rfl⟩
  have h2 : A₂ ∩ {v.1.1, v.1.2} = {v.1.2} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hv1) (disjoint_right.mp hdisj hxA)) id,
      ?_⟩
    rintro rfl; exact ⟨hv2, Or.inr rfl⟩
  change #(A₁ ∩ {v.1.1, v.1.2}) = 1 ∧ #(A₂ ∩ {v.1.1, v.1.2}) = 1
  rw [h1, h2, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩

private noncomputable def connEdges3 {r n : ℕ} (hr : 2 ≤ r) (A₁ A₂ A₃ : Finset (Fin n))
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃) :
    Finset (EdgeIndex r (Fin n)) :=
  (A₁ ×ˢ (A₂ ×ˢ A₃.powersetCard (r - 2))).attach.map
    ⟨fun v ↦ ⟨insert v.1.1 (insert v.1.2.1 v.1.2.2), by
      have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
      have hv23 := mem_product.mp (mem_product.mp v.2).2
      have hv2 : v.1.2.1 ∈ A₂ := hv23.1
      have hv3 := mem_powersetCard.mp hv23.2
      have hne12 : v.1.1 ≠ v.1.2.1 := fun h ↦ disjoint_left.mp h12 hv1 (h ▸ hv2)
      have hn13 : v.1.1 ∉ v.1.2.2 := fun h ↦ disjoint_left.mp h13 hv1 (hv3.1 h)
      have hn23 : v.1.2.1 ∉ v.1.2.2 := fun h ↦ disjoint_left.mp h23 hv2 (hv3.1 h)
      have hn1 : v.1.1 ∉ insert v.1.2.1 v.1.2.2 := by
        rw [mem_insert, not_or]; exact ⟨hne12, hn13⟩
      rw [card_insert_of_notMem hn1, card_insert_of_notMem hn23, hv3.2]; omega⟩,
     fun v w heq ↦ by
      have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
      have hv23 := mem_product.mp (mem_product.mp v.2).2
      have hv2 : v.1.2.1 ∈ A₂ := hv23.1
      have hv3 := mem_powersetCard.mp hv23.2
      have hw1 : w.1.1 ∈ A₁ := (mem_product.mp w.2).1
      have hw23 := mem_product.mp (mem_product.mp w.2).2
      have hw2 : w.1.2.1 ∈ A₂ := hw23.1
      have hw3 := mem_powersetCard.mp hw23.2
      have hset : insert v.1.1 (insert v.1.2.1 v.1.2.2) =
          insert w.1.1 (insert w.1.2.1 w.1.2.2) := congrArg Subtype.val heq
      have h1 : v.1.1 = w.1.1 := by
        have hm : v.1.1 ∈ insert w.1.1 (insert w.1.2.1 w.1.2.2) := hset ▸ mem_insert_self _ _
        rcases mem_insert.mp hm with h | h
        · exact h
        · rcases mem_insert.mp h with h' | h'
          · exact absurd (h' ▸ hw2) (disjoint_left.mp h12 hv1)
          · exact absurd (hw3.1 h') (disjoint_left.mp h13 hv1)
      have h2 : v.1.2.1 = w.1.2.1 := by
        have hm : v.1.2.1 ∈ insert w.1.1 (insert w.1.2.1 w.1.2.2) :=
          hset ▸ mem_insert_of_mem (mem_insert_self _ _)
        rcases mem_insert.mp hm with h | h
        · exact absurd (h ▸ hv2) (disjoint_left.mp h12 hw1)
        · rcases mem_insert.mp h with h' | h'
          · exact h'
          · exact absurd (hw3.1 h') (disjoint_left.mp h23 hv2)
      have h3 : v.1.2.2 = w.1.2.2 := by
        have hinter : ∀ (u1 : Fin n) (u2 : Fin n) (U3 : Finset (Fin n)),
            u1 ∈ A₁ → u2 ∈ A₂ → U3 ⊆ A₃ →
              A₃ ∩ insert u1 (insert u2 U3) = U3 := fun u1 u2 U3 hu1 hu2 hU3 ↦ by
          ext x; simp only [mem_inter, mem_insert]
          refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hu1) (disjoint_right.mp h13 hxA))
            fun hx' ↦ hx'.elim (fun h ↦ absurd (h ▸ hu2) (disjoint_right.mp h23 hxA)) id,
            fun hxU ↦ ⟨hU3 hxU, Or.inr (Or.inr hxU)⟩⟩
        rw [← hinter v.1.1 v.1.2.1 v.1.2.2 hv1 hv2 hv3.1, hset,
          hinter w.1.1 w.1.2.1 w.1.2.2 hw1 hw2 hw3.1]
      exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))⟩

private lemma card_connEdges3 {r n : ℕ} (hr : 2 ≤ r) (A₁ A₂ A₃ : Finset (Fin n))
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃) :
    #(connEdges3 hr A₁ A₂ A₃ h12 h13 h23) = #A₁ * (#A₂ * (#A₃).choose (r - 2)) := by
  simp [connEdges3]

private lemma mem_connEdges3_witness {r n : ℕ} {hr : 2 ≤ r} {A₁ A₂ A₃ : Finset (Fin n)}
    {h12 : Disjoint A₁ A₂} {h13 : Disjoint A₁ A₃} {h23 : Disjoint A₂ A₃}
    {e : EdgeIndex r (Fin n)} (he : e ∈ connEdges3 hr A₁ A₂ A₃ h12 h13 h23) :
    #(A₁ ∩ e.1) = 1 ∧ #(A₂ ∩ e.1) = 1 ∧ #(A₃ ∩ e.1) = r - 2 := by
  rcases mem_map.mp he with ⟨v, _, rfl⟩
  have hv1 : v.1.1 ∈ A₁ := (mem_product.mp v.2).1
  have hv23 := mem_product.mp (mem_product.mp v.2).2
  have hv2 : v.1.2.1 ∈ A₂ := hv23.1
  have hv3 := mem_powersetCard.mp hv23.2
  have h1 : A₁ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2) = {v.1.1} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim id fun hx' ↦ hx'.elim
      (fun h ↦ absurd (h ▸ hv2) (disjoint_left.mp h12 hxA))
      (fun h ↦ absurd (hv3.1 h) (disjoint_left.mp h13 hxA)),
      ?_⟩
    rintro rfl; exact ⟨hv1, Or.inl rfl⟩
  have h2 : A₂ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2) = {v.1.2.1} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim
      (fun h ↦ absurd (h ▸ hv1) (disjoint_right.mp h12 hxA))
      fun hx' ↦ hx'.elim id (fun h ↦ absurd (hv3.1 h) (disjoint_left.mp h23 hxA)),
      ?_⟩
    rintro rfl; exact ⟨hv2, Or.inr (Or.inl rfl)⟩
  have h3 : A₃ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2) = v.1.2.2 := by
    ext x; simp only [mem_inter, mem_insert]
    refine ⟨fun ⟨hxA, hx⟩ ↦ hx.elim
      (fun h ↦ absurd (h ▸ hv1) (disjoint_right.mp h13 hxA))
      fun hx' ↦ hx'.elim (fun h ↦ absurd (h ▸ hv2) (disjoint_right.mp h23 hxA)) id,
      fun hxU ↦ ⟨hv3.1 hxU, Or.inr (Or.inr hxU)⟩⟩
  change #(A₁ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2)) = 1 ∧
      #(A₂ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2)) = 1 ∧
      #(A₃ ∩ insert v.1.1 (insert v.1.2.1 v.1.2.2)) = r - 2
  rw [h1, h2, h3, card_singleton, card_singleton, hv3.2]; exact ⟨rfl, rfl, rfl⟩

/-- Explicit finite-`n` version of Claim 2.2: whenever `2 ≤ r`, `1 ≤ n`, `0 < p`, and
`max 20 (r - 2) ≤ connectorSize r p n`, the connector event fails with probability at most
`n⁻²⁰`. -/
theorem hypergraphMeasure_real_not_hasConnectorProp_le {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {p : I} (hp : 0 < (p : ℝ)) (ha : max 20 (r - 2) ≤ connectorSize r p n) :
    (hypergraphMeasure r (Fin n) p).real
        {ω | ¬ HasConnectorProp r (connectorSize r p n) (fromEdgeConfig ω)} ≤
      (n : ℝ) ^ (-20 : ℤ) := by
  set a := connectorSize r p n
  have ha20 : 20 ≤ a := (le_max_left 20 (r - 2)).trans ha
  have har2 : r - 2 ≤ a := (le_max_right 20 (r - 2)).trans ha
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  by_cases hn1 : n = 1
  · subst hn1
    have hpow_empty : (univ : Finset (Fin 1)).powersetCard a = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro A hA
      have h1 := (card_le_univ A).trans_eq (Fintype.card_fin 1)
      have h2 := (mem_powersetCard.mp hA).2
      omega
    have hnone : {ω : EdgeConfig r (Fin 1) | ¬ HasConnectorProp r a (fromEdgeConfig ω)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω; apply hω
      by_cases hr2 : r = 2
      · subst hr2; rw [hasConnectorProp_two_iff]
        intro A₁ _ _ h1 _
        exact absurd (mem_powersetCard.mpr ⟨subset_univ _, h1⟩) (hpow_empty ▸ notMem_empty _)
      · rw [hasConnectorProp_of_ne_two_iff hr2]
        intro A₁ _ _ _ _ _ h1 _ _
        exact absurd (mem_powersetCard.mpr ⟨subset_univ _, h1⟩) (hpow_empty ▸ notMem_empty _)
    rw [hnone, measureReal_empty]; positivity
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have h1p_exp : ∀ M : ℕ, (1 - (p : ℝ)) ^ M ≤ Real.exp (-((p : ℝ) * (M : ℝ))) := fun M ↦ by
      calc (1 - (p : ℝ)) ^ M ≤ (Real.exp (-(p : ℝ))) ^ M :=
            pow_le_pow_left₀ h1p_nn (Real.one_sub_le_exp_neg _) M
        _ = Real.exp (-((p : ℝ) * (M : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
    rcases eq_or_lt_of_le hr with rfl | hr3
    · let badPairs :=
        ((univ : Finset (Fin n)).powersetCard a ×ˢ (univ : Finset (Fin n)).powersetCard a).filter
          (fun q ↦ Disjoint q.1 q.2)
      let failEvent : Finset (Fin n) × Finset (Fin n) → Set (EdgeConfig 2 (Fin n)) := fun q ↦
        if h : Disjoint q.1 q.2 then
          ⋂ e ∈ connEdges2 q.1 q.2 h, (fun ω : EdgeConfig 2 (Fin n) ↦ ω e) ⁻¹' {false}
        else ∅
      have hsub : {ω : EdgeConfig 2 (Fin n) | ¬ HasConnectorProp 2 a (fromEdgeConfig ω)} ⊆
          ⋃ q ∈ badPairs, failEvent q := by
        intro ω hω
        rw [Set.mem_ofPred_eq, hasConnectorProp_two_iff] at hω
        push Not at hω
        rcases hω with ⟨A₁, A₂, hdisj, h1, h2, hno⟩
        refine Set.mem_iUnion₂.mpr ⟨(A₁, A₂), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, h1⟩, mem_powersetCard.mpr ⟨subset_univ _, h2⟩⟩,
          hdisj⟩, ?_⟩
        simp only [failEvent, hdisj, ↓reduceDIte, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        intro e he
        by_contra htrue
        have hbt : ω e = true := Bool.eq_true_of_not_eq_false htrue
        rcases mem_connEdges2_witness he with ⟨hc1, hc2⟩
        exact hno e.1 ((mem_edges_fromEdgeConfig_of_card e.2).mpr hbt) hc1 hc2
      have hterm : ∀ q ∈ badPairs,
          (hypergraphMeasure 2 (Fin n) p).real (failEvent q) = (1 - (p : ℝ)) ^ (a * a) :=
        fun q hq ↦ by
        have hdisj : Disjoint q.1 q.2 := (mem_filter.mp hq).2
        have hc1 : #q.1 = a := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hq).1).1).2
        have hc2 : #q.2 = a := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hq).1).2).2
        simp only [failEvent, hdisj, ↓reduceDIte]
        rw [hypergraphMeasure_real_forall_false_fin, card_connEdges2, hc1, hc2]
      have hcard_bad : (#badPairs : ℝ) ≤ (n : ℝ) ^ (2 * a) := by
        have h1 : #badPairs ≤ n.choose a * n.choose a := by
          calc #badPairs ≤ #((univ : Finset (Fin n)).powersetCard a ×ˢ
                (univ : Finset (Fin n)).powersetCard a) := card_filter_le _ _
            _ = n.choose a * n.choose a := by simp [card_product, card_powersetCard, card_univ]
        have h2 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow n a
        calc (#badPairs : ℝ) ≤ (n.choose a : ℝ) * (n.choose a : ℝ) := by exact_mod_cast h1
          _ ≤ (n : ℝ) ^ a * (n : ℝ) ^ a := mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) ^ (2 * a) := by rw [← pow_add, two_mul]
      have hpa_ge : 4 * Real.log (n : ℝ) ≤ (p : ℝ) * (a : ℝ) := by
        have hceil : (4 / (p : ℝ)) * Real.log (n : ℝ) ≤ (a : ℝ) := by
          dsimp only [a]; rw [connectorSize_two]; exact Nat.le_ceil _
        calc 4 * Real.log (n : ℝ) = (p : ℝ) * ((4 / (p : ℝ)) * Real.log (n : ℝ)) := by
              field_simp [hp.ne']
          _ ≤ (p : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left hceil hp.le
      have hexp_le : (n : ℝ) ^ (2 * a) * Real.exp (-((p : ℝ) * ((a * a : ℕ) : ℝ))) ≤
          (n : ℝ) ^ (-20 : ℤ) := by
        have hna : (n : ℝ) ^ (2 * a) = Real.exp ((2 * (a : ℝ)) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
        have h20 : (n : ℝ) ^ (-20 : ℤ) = Real.exp (-20 * Real.log (n : ℝ)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
        rw [hna, h20, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hpa2 : 4 * (a : ℝ) * Real.log (n : ℝ) ≤ (p : ℝ) * ((a * a : ℕ) : ℝ) := by
          push_cast
          calc 4 * (a : ℝ) * Real.log (n : ℝ) = (a : ℝ) * (4 * Real.log (n : ℝ)) := by ring
            _ ≤ (a : ℝ) * ((p : ℝ) * (a : ℝ)) := mul_le_mul_of_nonneg_left hpa_ge ha_pos.le
            _ = (p : ℝ) * ((a : ℝ) * (a : ℝ)) := by ring
        have h20a : (20 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha20
        nlinarith [mul_pos ha_pos hlog_pos]
      calc (hypergraphMeasure 2 (Fin n) p).real
            {ω | ¬ HasConnectorProp 2 a (fromEdgeConfig ω)}
          ≤ (hypergraphMeasure 2 (Fin n) p).real (⋃ q ∈ badPairs, failEvent q) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ q ∈ badPairs, (hypergraphMeasure 2 (Fin n) p).real (failEvent q) :=
            measureReal_biUnion_finset_le badPairs failEvent
        _ = (#badPairs : ℝ) * (1 - (p : ℝ)) ^ (a * a) := by
            rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (2 * a) * Real.exp (-((p : ℝ) * ((a * a : ℕ) : ℝ))) :=
            mul_le_mul hcard_bad (h1p_exp (a * a)) (pow_nonneg h1p_nn _) (by positivity)
        _ ≤ (n : ℝ) ^ (-20 : ℤ) := hexp_le
    · let T := (univ : Finset (Fin n)).powersetCard a
      let badTriples := (T ×ˢ (T ×ˢ T)).filter
        (fun q ↦ Disjoint q.1 q.2.1 ∧ Disjoint q.1 q.2.2 ∧ Disjoint q.2.1 q.2.2)
      let failEvent : Finset (Fin n) × (Finset (Fin n) × Finset (Fin n)) →
          Set (EdgeConfig r (Fin n)) := fun q ↦
        if h : Disjoint q.1 q.2.1 ∧ Disjoint q.1 q.2.2 ∧ Disjoint q.2.1 q.2.2 then
          ⋂ e ∈ connEdges3 (by omega : 2 ≤ r) q.1 q.2.1 q.2.2 h.1 h.2.1 h.2.2,
            (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}
        else ∅
      have hsub : {ω : EdgeConfig r (Fin n) | ¬ HasConnectorProp r a (fromEdgeConfig ω)} ⊆
          ⋃ q ∈ badTriples, failEvent q := by
        intro ω hω
        rw [Set.mem_ofPred_eq, hasConnectorProp_of_ne_two_iff (by omega)] at hω
        push Not at hω
        rcases hω with ⟨A₁, A₂, A₃, h12, h13, h23, h1, h2, h3, hno⟩
        refine Set.mem_iUnion₂.mpr ⟨(A₁, (A₂, A₃)), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, h1⟩, mem_product.mpr
            ⟨mem_powersetCard.mpr ⟨subset_univ _, h2⟩,
             mem_powersetCard.mpr ⟨subset_univ _, h3⟩⟩⟩, h12, h13, h23⟩, ?_⟩
        simp only [failEvent, h12, h13, h23, and_self, ↓reduceDIte, Set.mem_iInter,
          Set.mem_preimage, Set.mem_singleton_iff]
        intro e he
        by_contra htrue
        have hbt : ω e = true := Bool.eq_true_of_not_eq_false htrue
        rcases mem_connEdges3_witness he with ⟨hc1, hc2, hc3⟩
        exact hno e.1 ((mem_edges_fromEdgeConfig_of_card e.2).mpr hbt) hc1 hc2 hc3
      have hterm : ∀ q ∈ badTriples,
          (hypergraphMeasure r (Fin n) p).real (failEvent q) =
            (1 - (p : ℝ)) ^ (a * (a * a.choose (r - 2))) := fun q hq ↦ by
        rcases mem_filter.mp hq with ⟨hqP, hdisj⟩
        have hc1 : #q.1 = a := (mem_powersetCard.mp (mem_product.mp hqP).1).2
        have hq23 := mem_product.mp (mem_product.mp hqP).2
        have hc2 : #q.2.1 = a := (mem_powersetCard.mp hq23.1).2
        have hc3 : #q.2.2 = a := (mem_powersetCard.mp hq23.2).2
        simp only [failEvent]; rw [dite_eq_left hdisj]
        rw [hypergraphMeasure_real_forall_false_fin, card_connEdges3, hc1, hc2, hc3]
      have hcard_bad : (#badTriples : ℝ) ≤ (n : ℝ) ^ (3 * a) := by
        have h1 : #badTriples ≤ n.choose a * (n.choose a * n.choose a) := by
          calc #badTriples ≤ #(T ×ˢ (T ×ˢ T)) := card_filter_le _ _
            _ = n.choose a * (n.choose a * n.choose a) := by
                simp [T, card_product, card_powersetCard, card_univ]
        have h2 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow n a
        calc (#badTriples : ℝ) ≤ (n.choose a : ℝ) * ((n.choose a : ℝ) * (n.choose a : ℝ)) := by
              exact_mod_cast h1
          _ ≤ (n : ℝ) ^ a * ((n : ℝ) ^ a * (n : ℝ) ^ a) :=
              mul_le_mul h2 (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = (n : ℝ) ^ (3 * a) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        linarith
      have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hch_lb : ((a : ℝ) / ((r : ℝ) - 2)) ^ (r - 2) ≤ (a.choose (r - 2) : ℝ) := by
        have := div_pow_le_choose_real (m := a) (k := r - 2) (by omega) har2
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      have ha_r1 : (4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ) ≤
          (a : ℝ) ^ (r - 1) := by
        have hceil : ((4 * ((r : ℝ) - 2) ^ (r - 2) / (p : ℝ)) * Real.log (n : ℝ)) ^
            (1 / ((r : ℝ) - 1)) ≤ (a : ℝ) := by
          dsimp only [a]; rw [connectorSize_of_ne_two (by omega)]; exact Nat.le_ceil _
        have hpow := Real.rpow_le_rpow (by positivity) hceil hr1_pos.le
        have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one,
          hr1_cast, Real.rpow_natCast] at hpow
        exact hpow
      have hpa_ge : 4 * (a : ℝ) * Real.log (n : ℝ) ≤
          (p : ℝ) * ((a * (a * a.choose (r - 2)) : ℕ) : ℝ) := by
        have h4 : 4 * Real.log (n : ℝ) ≤
            (p : ℝ) * (a : ℝ) ^ (r - 1) / ((r : ℝ) - 2) ^ (r - 2) := by
          rw [le_div_iff₀ (pow_pos hr2_pos _)]
          rw [div_mul_eq_mul_div, div_le_iff₀ hp] at ha_r1
          linarith
        have hmul : 4 * (a : ℝ) * Real.log (n : ℝ) ≤
            (p : ℝ) * (a : ℝ) ^ r / ((r : ℝ) - 2) ^ (r - 2) := by
          have hrpow : (a : ℝ) ^ r = (a : ℝ) * (a : ℝ) ^ (r - 1) := by
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          calc 4 * (a : ℝ) * Real.log (n : ℝ) = (a : ℝ) * (4 * Real.log (n : ℝ)) := by ring
            _ ≤ (a : ℝ) * ((p : ℝ) * (a : ℝ) ^ (r - 1) / ((r : ℝ) - 2) ^ (r - 2)) :=
                mul_le_mul_of_nonneg_left h4 ha_pos.le
            _ = (p : ℝ) * (a : ℝ) ^ r / ((r : ℝ) - 2) ^ (r - 2) := by rw [hrpow]; ring
        have hr_split : (a : ℝ) ^ r = (a : ℝ) * ((a : ℝ) * (a : ℝ) ^ (r - 2)) := by
          have : r = 1 + (1 + (r - 2)) := by omega
          conv_lhs => rw [this, pow_add, pow_add, pow_one]
        push_cast
        calc 4 * (a : ℝ) * Real.log (n : ℝ)
            ≤ (p : ℝ) * (a : ℝ) ^ r / ((r : ℝ) - 2) ^ (r - 2) := hmul
          _ = (p : ℝ) * ((a : ℝ) * ((a : ℝ) * ((a : ℝ) / ((r : ℝ) - 2)) ^ (r - 2))) := by
              rw [hr_split, div_pow]; ring
          _ ≤ (p : ℝ) * ((a : ℝ) * ((a : ℝ) * (a.choose (r - 2) : ℝ))) := by gcongr
      have hexp_le : (n : ℝ) ^ (3 * a) *
          Real.exp (-((p : ℝ) * ((a * (a * a.choose (r - 2)) : ℕ) : ℝ))) ≤
          (n : ℝ) ^ (-20 : ℤ) := by
        have hna : (n : ℝ) ^ (3 * a) = Real.exp ((3 * (a : ℝ)) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
        have h20 : (n : ℝ) ^ (-20 : ℤ) = Real.exp (-20 * Real.log (n : ℝ)) := by
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn_pos]; congr 1; push_cast; ring
        rw [hna, h20, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h20a : (20 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha20
        nlinarith [mul_pos ha_pos hlog_pos]
      calc (hypergraphMeasure r (Fin n) p).real
            {ω | ¬ HasConnectorProp r a (fromEdgeConfig ω)}
          ≤ (hypergraphMeasure r (Fin n) p).real (⋃ q ∈ badTriples, failEvent q) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ q ∈ badTriples, (hypergraphMeasure r (Fin n) p).real (failEvent q) :=
            measureReal_biUnion_finset_le badTriples failEvent
        _ = (#badTriples : ℝ) * (1 - (p : ℝ)) ^ (a * (a * a.choose (r - 2))) := by
            rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (3 * a) *
              Real.exp (-((p : ℝ) * ((a * (a * a.choose (r - 2)) : ℕ) : ℝ))) :=
            mul_le_mul hcard_bad (h1p_exp _) (pow_nonneg h1p_nn _) (by positivity)
        _ ≤ (n : ℝ) ^ (-20 : ℤ) := hexp_le

/-- **Claim 2.2** (`\label{claim:connector}`, `L496–519`):
for `2 ≤ r` and `(log n) / n^(r - 1) =O[atTop] p`, eventually `max 20 (r - 2) ≤ connectorSize`
and the connector property fails with probability `O(n⁻²⁰)` (hence holds a.a.s.). -/
theorem claim_connector {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (r - 1)) =O[atTop] (fun n ↦ (p n : ℝ))) :
    (∀ᶠ n in atTop, max 20 (r - 2) ≤ connectorSize r (p n) n) ∧
      (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ HasConnectorProp r (connectorSize r (p n) n) (fromEdgeConfig ω)}) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-20 : ℤ)) ∧
      HoldsAAS (r := r) p (fun n H ↦ HasConnectorProp r (connectorSize r (p n) n) H) := by
  have hp_pos : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    rcases hp.bound with ⟨C, hC⟩
    filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1] at hn
    have hC_pos : 0 < C := by
      have hlhs : 0 < Real.log (n : ℝ) / (n : ℝ) ^ (r - 1) := by positivity
      by_contra hle; push Not at hle
      nlinarith [(p n).2.1]
    have h1 : 0 < C * (p n : ℝ) := lt_of_lt_of_le (by positivity) hn
    exact (mul_pos_iff_of_pos_left hC_pos).mp h1
  have hge : ∀ᶠ n in atTop, max 20 (r - 2) ≤ connectorSize r (p n) n :=
    (tendsto_connectorSize hr hp_pos).eventually_ge_atTop (max 20 (r - 2))
  have hO : (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (p n)).real
      {ω | ¬ HasConnectorProp r (connectorSize r (p n) n) (fromEdgeConfig ω)}) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-20 : ℤ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hp_pos, hge] with n hn1 hpn hgean
    rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
    exact hypergraphMeasure_real_not_hasConnectorProp_le hr hn1 hpn hgean
  have hlim_zero : Tendsto
      (fun n : ℕ ↦ (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ HasConnectorProp r (connectorSize r (p n) n) (fromEdgeConfig ω)})
      atTop (nhds 0) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-20 : ℤ)) atTop (nhds 0) := by
      have : (fun n : ℕ ↦ (n : ℝ) ^ (-20 : ℤ)) = fun n : ℕ ↦ ((n : ℝ) ^ (20 : ℕ))⁻¹ := by
        ext n; simp [zpow_neg]
      rw [this]
      exact (tendsto_pow_atTop (by norm_num : 20 ≠ 0)).comp
        tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
    exact Asymptotics.IsBigO.trans_tendsto hO ht0
  exact ⟨hge, hO, holdsAAS_of_compl_tendsto_zero hlim_zero⟩

end Connector

/-! ### Lemma 2.3: Warnke's inequality and sharpness counterexamples -/

section Warnke

/-- **Lemma 2.3 (upper tail, repaired)** (`\label{warnke}`, `L521–530`):
Warnke's typical bounded differences inequality with the required hypotheses `∀ i, c i ≤ d i`
and `0 ≤ t`. -/
theorem warnke_typical_bounded_differences_upper {n : ℕ} {Λ : Fin n → Type*}
    [∀ i, MeasurableSpace (Λ i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ∀ i, Ω → Λ i} (hindep : iIndepFun W P) (hW_meas : ∀ i, Measurable (W i))
    {f : (∀ i, Λ i) → ℝ} (hf : Measurable f) {Γ : Set (∀ i, Λ i)} (hΓ : MeasurableSet Γ)
    {c d : Fin n → ℝ} (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (fun i ↦ W i ω') ∂P + t ≤ f (fun i ↦ W i ω)} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        P.real {ω | (fun i ↦ W i ω) ∉ Γ} * ∑ i, (γ i)⁻¹ :=
  hindep.measureReal_ge_add_le_of_typical_bounded_differences hW_meas hf hΓ hbd hcd hγ ht

/-- **Lemma 2.3 (two-sided tail, repaired)** (`\label{warnke}`, `L521–530`):
two-sided Warnke concentration inequality used in Section 3 (`L580–581`). -/
theorem warnke_typical_bounded_differences_two_sided {n : ℕ} {Λ : Fin n → Type*}
    [∀ i, MeasurableSpace (Λ i)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ∀ i, Ω → Λ i} (hindep : iIndepFun W P) (hW_meas : ∀ i, Measurable (W i))
    {f : (∀ i, Λ i) → ℝ} (hf : Measurable f) {Γ : Set (∀ i, Λ i)} (hΓ : MeasurableSet Γ)
    {c d : Fin n → ℝ} (hbd : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ i, c i ≤ d i)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun i ↦ W i ω) - ∫ ω', f (fun i ↦ W i ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        2 * P.real {ω | (fun i ↦ W i ω) ∉ Γ} * ∑ i, (γ i)⁻¹ :=
  hindep.measureReal_abs_sub_integral_ge_le_of_typical_bounded_differences
    hW_meas hf hΓ hbd hcd hγ ht

/-- **Sharpness counterexample (`t < 0`)** for Lemma 2.3 (`\label{warnke}`, `L526`):
omitting `0 ≤ t` makes Equation false even for independent fair coin flips
on `n = 1` coordinate. -/
theorem warnke_counterexample_neg_t :
    ∃ (μ : Fin 1 → Measure Bool) (f : (Fin 1 → Bool) → ℝ) (Γ : Set (Fin 1 → Bool))
      (c d γ : Fin 1 → ℝ) (t : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ Measurable f ∧ MeasurableSet Γ ∧
      HasTypicalBoundedDifferences f Γ c d ∧ (∀ i, c i ≤ d i) ∧ (∀ i, 0 < γ i) ∧ t < 0 ∧
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ <
        (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} :=
  exists_counterexample_typical_bounded_differences_neg_shift

/-- **Sharpness counterexample (`d i < c i`)** for Lemma 2.3 (`\label{warnke}`, `L524`):
omitting `∀ i, c i ≤ d i` makes Equation false even with `0 ≤ d i`, `0 < t`,
and strictly positive denominator. -/
theorem warnke_counterexample_d_lt_c :
    ∃ (μ : Fin 1 → Measure Bool) (f : (Fin 1 → Bool) → ℝ) (Γ : Set (Fin 1 → Bool))
      (c d γ : Fin 1 → ℝ) (t : ℝ),
      (∀ i, IsProbabilityMeasure (μ i)) ∧ Measurable f ∧ MeasurableSet Γ ∧
      HasTypicalBoundedDifferences f Γ c d ∧ (∀ i, 0 ≤ d i) ∧ (∃ i, d i < c i) ∧
      (∀ i, 0 < γ i) ∧ 0 < t ∧
      0 < 2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2 ∧
      Real.exp (-t ^ 2 / (2 * ∑ i, (c i + γ i * (d i - c i)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ i, (γ i)⁻¹ <
        (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} :=
  exists_counterexample_typical_bounded_differences_bad_lt_good

end Warnke

end Papers.arxiv_2504_12196
