module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.CollisionEvents
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.PhaseBounds
public import Papers.arxiv_2510_15473.ProcessCoupling
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 6: From Linear Number of Tokens to Constant Discrepancy (`38 -> 4 -> 3`)

Formalizes Section 6 of `arXiv:2510.15473v1`:
1. `measurableSet_standardRun_pred`: measurability of finite-horizon `standardRun` events.
2. Lemma 16 (`Camera-Ready-arXiv-long.tex:2043-2053`, `discrepancy38_standard`,
   `discrepancy38_hs`): reduces discrepancy to at most `38` in `twoPhaseRound τg τl n` rounds when
   excess tokens above the average load are at most `16 * n`.
3. Lemma 17 (`Camera-Ready-arXiv-long.tex:2092-2097`, `disc54to4_standard`, `disc54to4_hs`):
   reduces discrepancy from at most `38` to at most `4` in `twoPhaseRound τg τl n` rounds.
4. Lemma 18 (`Camera-Ready-arXiv-long.tex:2136-2142`, `reductionToThree_standard`,
   `reductionToThree_hs`, and `exists_reductionToThree_standard`, `exists_reductionToThree_hs`):
   reduces discrepancy from at most `4` to at most `3` in
   `2 * τg + ⌊5 / (δ * log log n) * log n⌋ * τl` rounds with probability at least
   `1 - 2 * exp(-(log n)^(1 - 2 * δ))`.

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section MeasurabilityAndInvariants

private lemma finite_subgraph_const {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurableSingletonClass_pi_const {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun g ↦ (show ({g} : Set (ι → α)) = Set.pi Set.univ fun i ↦ {g i} by
    ext x; simp [funext_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

/-- Every predicate on `standardRun` at fixed round `t` is measurable. -/
theorem measurableSet_standardRun_pred {V Ω : Type*} [Finite V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hmM : ∀ t, Measurable (M t)) (hM : ∀ t ω, (M t ω).IsMatching)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs_meas : ∀ t e, Measurable (sCoins t e))
    (x₀ : V → ℕ) (t : ℕ) (B : (V → ℕ) → Prop) :
    MeasurableSet {ω | B (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
      (fun s e ↦ sCoins s e ω) x₀ t)} := by
  classical
  have := finite_subgraph_const G
  have := Fintype.ofFinite V
  let α := (Fin (t + 1) → Subgraph G) × (Fin (t + 1) → Sym2 V → Bool)
  have hfin : Finite α := inferInstance
  have := measurableSingletonClass_pi_const (ι := Fin (t + 1)) (α := Subgraph G)
  have := measurableSingletonClass_pi_const (ι := Sym2 V) (α := Bool)
  have := measurableSingletonClass_pi_const (ι := Fin (t + 1)) (α := Sym2 V → Bool)
  let past : Ω → α := fun ω ↦
    (fun s : Fin (t + 1) ↦ M s.1 ω, fun (s : Fin (t + 1)) e ↦ sCoins s.1 e ω)
  have hpast : Measurable past :=
    (measurable_pi_iff.2 fun s : Fin (t + 1) ↦ hmM s.1).prodMk
      (measurable_pi_iff.2 fun s : Fin (t + 1) ↦ measurable_pi_iff.2 fun e ↦ hs_meas s.1 e)
  let mPast (a : α) (s : ℕ) : Subgraph G :=
    if hs : s ≤ t then
      let H := a.1 ⟨s, Nat.lt_succ_of_le hs⟩
      if H.IsMatching then H else ⊥
    else ⊥
  let hmPast (a : α) : ∀ s, (mPast a s).IsMatching := fun s ↦ by
    dsimp only [mPast]
    split_ifs with h1 h2
    · exact h2
    · intro _ hv; simp at hv
    · intro _ hv; simp at hv
  let cPast (a : α) (s : ℕ) (e : Sym2 V) : Bool :=
    if hs : s ≤ t then a.2 ⟨s, Nat.lt_succ_of_le hs⟩ e else false
  let Aset : Set α := {a : α | B (standardRun (mPast a) (hmPast a) (cPast a) x₀ t)}
  have heq : {ω | B (standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
      (fun s e ↦ sCoins s e ω) x₀ t)} = past ⁻¹' Aset := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Aset]
    refine iff_of_eq (congrArg B (standardRun_congr_pos x₀ (fun s _ hs2 ↦ ?_)
      (fun s _ hs2 ↦ ?_)).symm)
    · simp only [mPast, past, hs2, ↓reduceDIte, hM s ω, ↓reduceIte]
    · ext e; simp only [cPast, past, hs2, ↓reduceDIte]
  rw [heq]
  exact ((Set.toFinite Aset).measurableSet).preimage hpast

private lemma natDiscr_sub_const_eq {V : Type*} [Fintype V] [Nonempty V]
    {x : V → ℕ} {m₀ : ℕ} (hx : ∀ v : V, m₀ ≤ x v) :
    natDiscr (fun v ↦ x v - m₀) = natDiscr x := by
  rw [natDiscr_def, natDiscr_def]
  have hfun : (fun v : V ↦ ((x v - m₀ : ℕ) : ℝ)) = fun v : V ↦ (x v : ℝ) + (-(m₀ : ℝ)) := by
    ext v
    rw [Nat.cast_sub (hx v), sub_eq_add_neg]
  rw [hfun, discr_add_const]

private lemma avgLoad_sub_const_eq {V : Type*} [Fintype V] [Nonempty V]
    {x : V → ℕ} {m₀ : ℕ} (hx : ∀ v : V, m₀ ≤ x v) :
    avgLoad (fun v ↦ x v - m₀) = avgLoad x - (m₀ : ℝ) := by
  have h : x = fun v ↦ (x v - m₀) + m₀ := funext fun v ↦ (Nat.sub_add_cancel (hx v)).symm
  conv_rhs => rw [h, avgLoad_add_const]
  ring

private lemma natDiscr_standardRun_sub_const_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → Bool) {x₀ : V → ℕ} {m₀ : ℕ} (hx₀ : ∀ v : V, m₀ ≤ x₀ v) (t : ℕ) :
    natDiscr (standardRun M hM coins (fun u ↦ x₀ u - m₀) t) =
      natDiscr (standardRun M hM coins x₀ t) := by
  rw [natDiscr_def, natDiscr_def]
  have hrun : standardRun M hM coins x₀ t =
      fun v ↦ standardRun M hM coins (fun u ↦ x₀ u - m₀) t v + m₀ := by
    ext v
    rw [← standardRun_add_const M hM coins (fun u ↦ x₀ u - m₀) m₀ t v]
    congr 2
    ext u
    exact (Nat.sub_add_cancel (hx₀ u)).symm
  have hfun : (fun v ↦ (standardRun M hM coins x₀ t v : ℝ)) =
      fun v ↦ (standardRun M hM coins (fun u ↦ x₀ u - m₀) t v : ℝ) + (m₀ : ℝ) := by
    ext v
    rw [hrun, Nat.cast_add]
  rw [hfun, discr_add_const]

private lemma sum_standardStep_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Subgraph G) (hM : M.IsMatching) (coin : Sym2 V → Bool) (x : V → ℕ) :
    ∑ u : V, standardStep M hM coin x u = ∑ u : V, x u := by
  classical
  let partner : V → V := fun u ↦
    if hu : u ∈ M.support then (matching_partner_exists_unique hM hu).choose else u
  have hpartner_adj : ∀ {u}, u ∈ M.support → M.Adj u (partner u) := fun hu ↦ by
    simp only [partner, hu, ↓reduceDIte]
    exact (matching_partner_exists_unique hM hu).choose_spec.1
  have hpartner_eq_of : ∀ {u y : V}, (hu : u ∈ M.support) → M.Adj u y → y = partner u :=
    fun {u y} hu huy ↦
      ((matching_partner_exists_unique hM hu).choose_spec.2 y huy).trans
        (show partner u = _ by simp [partner, hu]).symm
  have hpartner_invol : ∀ u, partner (partner u) = u := fun u ↦ by
    by_cases hu : u ∈ M.support
    · exact (hpartner_eq_of ((Subgraph.mem_support M).mpr ⟨u, (hpartner_adj hu).symm⟩)
        (hpartner_adj hu).symm).symm
    · simp [partner, hu]
  have hpair_bij : ∀ f : V → ℕ, ∑ u : V, f (partner u) = ∑ u : V, f u := fun f ↦
    Fintype.sum_bijective partner
      ⟨fun _ _ h ↦ by simpa [hpartner_invol] using congrArg partner h,
       fun b ↦ ⟨partner b, hpartner_invol b⟩⟩ _ _ (fun _ ↦ rfl)
  have hpt : ∀ u : V, standardStep M hM coin x u + standardStep M hM coin x (partner u) =
      x u + x (partner u) := fun u ↦ by
    by_cases hu : u ∈ M.support
    · have huv : M.Adj u (partner u) := hpartner_adj hu
      rw [standardStep_of_adj hM coin x huv, standardStep_of_adj hM coin x huv.symm,
        Sym2.eq_swap]
      rcases lt_trichotomy (x (partner u)) (x u) with hlt | heq | hgt
      · simp only [hlt.le, not_le.mpr hlt, ↓reduceIte]
        cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [heq, le_rfl, ↓reduceIte]
        cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [not_le.mpr hgt, hgt.le, ↓reduceIte]
        cases coin s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hp : partner u = u := by simp [partner, hu]
      rw [hp, standardStep_of_not_mem hM coin x hu]
  have hsum2 : 2 * ∑ u : V, standardStep M hM coin x u = 2 * ∑ u : V, x u := by
    calc 2 * ∑ u : V, standardStep M hM coin x u
        = ∑ u : V, standardStep M hM coin x u +
            ∑ u : V, standardStep M hM coin x (partner u) := by
          rw [hpair_bij (standardStep M hM coin x)]; ring
      _ = ∑ u : V, (standardStep M hM coin x u + standardStep M hM coin x (partner u)) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ u : V, (x u + x (partner u)) := Finset.sum_congr rfl fun u _ ↦ hpt u
      _ = ∑ u : V, x u + ∑ u : V, x (partner u) := Finset.sum_add_distrib
      _ = 2 * ∑ u : V, x u := by rw [hpair_bij x]; ring
  omega

private lemma sum_standardRun_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    (x₀ : V → ℕ) (t : ℕ) :
    ∑ u : V, standardRun M hM coins x₀ t u = ∑ u : V, x₀ u := by
  induction t with
  | zero => simp [standardRun_zero]
  | succ t ih => rw [standardRun_succ, sum_standardStep_eq, ih]

private lemma excess_sub_antitone {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → Bool)
    (x₀ : V → ℕ) (L : ℕ) :
    Antitone (fun t ↦ ∑ u : V, (standardRun M hM coins x₀ t u - L)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  classical
  let x := standardRun M hM coins x₀ t
  let m := M (t + 1)
  have hm := hM (t + 1)
  let c := coins (t + 1)
  let partner : V → V := fun u ↦
    if hu : u ∈ m.support then (matching_partner_exists_unique hm hu).choose else u
  have hpartner_adj : ∀ {u}, u ∈ m.support → m.Adj u (partner u) := fun hu ↦ by
    simp only [partner, hu, ↓reduceDIte]
    exact (matching_partner_exists_unique hm hu).choose_spec.1
  have hpartner_eq_of : ∀ {u y : V}, (hu : u ∈ m.support) → m.Adj u y → y = partner u :=
    fun {u y} hu huy ↦
      ((matching_partner_exists_unique hm hu).choose_spec.2 y huy).trans
        (show partner u = _ by simp [partner, hu]).symm
  have hpartner_invol : ∀ u, partner (partner u) = u := fun u ↦ by
    by_cases hu : u ∈ m.support
    · exact (hpartner_eq_of ((Subgraph.mem_support m).mpr ⟨u, (hpartner_adj hu).symm⟩)
        (hpartner_adj hu).symm).symm
    · simp [partner, hu]
  have hpair_bij : ∀ f : V → ℕ, ∑ u : V, f (partner u) = ∑ u : V, f u := fun f ↦
    Fintype.sum_bijective partner
      ⟨fun _ _ h ↦ by simpa [hpartner_invol] using congrArg partner h,
       fun b ↦ ⟨partner b, hpartner_invol b⟩⟩ _ _ (fun _ ↦ rfl)
  have hpt : ∀ u : V, (standardStep m hm c x u - L) + (standardStep m hm c x (partner u) - L) ≤
      (x u - L) + (x (partner u) - L) := fun u ↦ by
    by_cases hu : u ∈ m.support
    · have huv : m.Adj u (partner u) := hpartner_adj hu
      rw [standardStep_of_adj hm c x huv, standardStep_of_adj hm c x huv.symm, Sym2.eq_swap]
      rcases lt_trichotomy (x (partner u)) (x u) with hlt | heq | hgt
      · simp only [hlt.le, not_le.mpr hlt, ↓reduceIte]
        cases c s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [heq, le_rfl, ↓reduceIte]
        cases c s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [not_le.mpr hgt, hgt.le, ↓reduceIte]
        cases c s(partner u, u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hp : partner u = u := by simp [partner, hu]
      rw [hp, standardStep_of_not_mem hm c x hu]
  have h2 : 2 * ∑ u : V, (standardStep m hm c x u - L) ≤ 2 * ∑ u : V, (x u - L) := by
    calc 2 * ∑ u : V, (standardStep m hm c x u - L)
        = ∑ u : V, (standardStep m hm c x u - L) +
            ∑ u : V, (standardStep m hm c x (partner u) - L) := by
          rw [hpair_bij (fun u ↦ standardStep m hm c x u - L)]; ring
      _ = ∑ u : V, ((standardStep m hm c x u - L) +
            (standardStep m hm c x (partner u) - L)) := by
          rw [Finset.sum_add_distrib]
      _ ≤ ∑ u : V, ((x u - L) + (x (partner u) - L)) :=
          Finset.sum_le_sum fun u _ ↦ hpt u
      _ = ∑ u : V, (x u - L) + ∑ u : V, (x (partner u) - L) := Finset.sum_add_distrib
      _ = 2 * ∑ u : V, (x u - L) := by
          rw [hpair_bij (fun u ↦ x u - L)]; ring
  rw [standardRun_succ]
  exact Nat.le_of_mul_le_mul_left h2 (by decide)

private lemma cast_sub_eq_max_sub (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hlt : a ≤ b := Nat.le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hlt))]

private lemma exp_phase_union_bound {n c₁ c₂ : ℝ} (hn_pos : 0 < n)
    (hn : 10 ^ 14 ≤ Real.log n) (hc₁ : c₁ ≤ 1) (hdiff : 1 / 10000 ≤ c₁ - c₂) :
    let q := Real.log n / Real.log (Real.log n)
    2 * (Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) + 2 / n ^ 2) ≤ Real.exp (-c₂ * q) := by
  intro q
  have hx_pos : 0 < Real.log n := by linarith [hn]
  have hll28 := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hq_le_x : q ≤ Real.log n := div_le_self hx_pos.le (by linarith)
  have hsq := real_log_sq_le_of_le hn
  have hll_le_q : Real.log (Real.log n) ≤ (2 / 10 ^ 6 : ℝ) * q := by
    calc Real.log (Real.log n)
        = Real.log (Real.log n) ^ 2 / Real.log (Real.log n) := by
          field_simp [hll_pos.ne']
      _ ≤ ((2 / 10 ^ 6 : ℝ) * Real.log n) / Real.log (Real.log n) :=
          div_le_div_of_nonneg_right hsq hll_pos.le
      _ = (2 / 10 ^ 6 : ℝ) * q := by dsimp only [q]; ring
  have hq_ge : (14 * 10 ^ 6 : ℝ) ≤ q := by linarith
  have h2_le_exp_q : (2 : ℝ) ≤ Real.exp q :=
    (by linarith : (2 : ℝ) ≤ q + 1).trans (Real.add_one_le_exp q)
  have hinv_n2 : 2 / n ^ 2 ≤ Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) := by
    have hneq : n = Real.exp (Real.log n) := (Real.exp_log hn_pos).symm
    have h1 : 2 / n ^ 2 = 2 * Real.exp (-2 * Real.log n) := by
      conv_lhs => rw [hneq]
      rw [← Real.exp_nat_mul, show -2 * Real.log n = -((2 : ℕ) * Real.log n) by norm_num,
        Real.exp_neg, div_eq_mul_inv]
    have h2 : 2 * Real.exp (-2 * Real.log n) ≤ 2 * Real.exp (-2 * q) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    have h3 : 2 * Real.exp (-2 * q) ≤ Real.exp (-q) := by
      have hmul : 2 * Real.exp (-q) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2_le_exp_q
      calc 2 * Real.exp (-2 * q) = (2 * Real.exp (-q)) * Real.exp (-q) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 * Real.exp (-q) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = Real.exp (-q) := one_mul _
    have h4 : Real.exp (-q) ≤ Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc1q : c₁ * q ≤ 1 * q := mul_le_mul_of_nonneg_right hc₁ (by linarith)
      linarith
    exact h1.trans_le (h2.trans (h3.trans h4))
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    calc (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hcomb : 2 * (Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) + 2 / n ^ 2) ≤
      Real.exp (2 + (-c₁ * q + 8 * Real.log (Real.log n))) := by
    calc 2 * (Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) + 2 / n ^ 2)
        ≤ 4 * Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) := by linarith
      _ ≤ Real.exp 2 * Real.exp (-c₁ * q + 8 * Real.log (Real.log n)) :=
          mul_le_mul_of_nonneg_right h4_le_exp2 (Real.exp_pos _).le
      _ = Real.exp (2 + (-c₁ * q + 8 * Real.log (Real.log n))) := (Real.exp_add _ _).symm
  refine hcomb.trans (Real.exp_le_exp.mpr ?_)
  have h2_q : (2 : ℝ) ≤ (1 / 10 ^ 6 : ℝ) * q := by linarith
  have hdiff_q : (1 / 10000 : ℝ) * q ≤ (c₁ - c₂) * q :=
    mul_le_mul_of_nonneg_right hdiff (by linarith)
  linarith

end MeasurabilityAndInvariants

section Discrepancy38And4

private lemma discrepancy38_upper_tail {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ)
    (hexcess : ∑ w : V, max ((x₀ w : ℝ) - avgLoad x₀) 0 ≤ 16 * (Fintype.card V : ℝ))
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let a := Nat.ceil (avgLoad x₀)
    P.real {ω | ∀ w : V, standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (twoPhaseRound τg τl n) w ≤ a + 18} ≥
      1 - Real.exp (-(1 / 68 : ℝ) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 2 / n ^ 2 := by
  intro n a
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hx_pos : 0 < Real.log n := by linarith [hn]
  let xTilde : V → ℕ := fun w ↦ x₀ w - a
  have havg_xTilde : avgLoad xTilde ≤ (17 : ℕ) - (1 / 2 : ℝ) := by
    have hsum_le : ∑ w : V, (xTilde w : ℝ) ≤ 16 * n := by
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hexcess
      rw [show xTilde w = x₀ w - a from rfl, cast_sub_eq_max_sub]
      have ha_ge : avgLoad x₀ ≤ (a : ℝ) := Nat.le_ceil _
      exact max_le_max (sub_le_sub_left ha_ge _) le_rfl
    rw [avgLoad_def]
    calc (∑ w : V, (xTilde w : ℝ)) / n ≤ (16 * n) / n :=
          div_le_div_of_nonneg_right hsum_le hn_pos.le
      _ = 16 := by field_simp [hn_pos.ne']
      _ ≤ ((17 : ℕ) : ℝ) - (1 / 2 : ℝ) := by norm_num
  have hL_le : ((17 : ℕ) : ℝ) ≤ Real.log n ^ 7 := by
    have h10 : (10 : ℝ) ≤ Real.log n := by linarith [hn]
    exact (by norm_num : ((17 : ℕ) : ℝ) ≤ 10 ^ 7).trans (pow_le_pow_left₀ (by norm_num) h10 7)
  have hε_ge : 4 / Real.log n ^ 4 ≤ (1 / 2 : ℝ) := by
    have h10 : (10 : ℝ) ≤ Real.log n := by linarith [hn]
    have hp : (8 : ℝ) ≤ Real.log n ^ 4 :=
      (by norm_num : (8 : ℝ) ≤ 10 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h10 4)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hnt := ntokensTo25Height_standard hM hs xTilde 17 (by decide) hL_le hε_ge havg_xTilde hn
  have hcoef : -((1 / 2 : ℝ) / (2 * ((17 : ℕ) : ℝ))) = -(1 / 68 : ℝ) := by norm_num
  rw [hcoef] at hnt
  refine hnt.trans (measureReal_mono (fun ω hω w ↦ ?_) (measure_ne_top P _))
  have hsub := standardRun_sub_posPart_le (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
    (fun s e ↦ sCoins s e ω) x₀ a (twoPhaseRound τg τl n) w
  have h1 := hω w
  dsimp only [xTilde] at h1
  dsimp only [n] at hsub ⊢
  omega

/-- Lemma 16 (`Camera-Ready-arXiv-long.tex:2043-2053`, `standardRun`): if excess tokens above
`avgLoad x₀` are at most `16 * n`, then after `twoPhaseRound τg τl n` rounds `natDiscr ≤ 38`
holds with probability at least `1 - exp(-(1/80) * log n / log log n)`. -/
theorem discrepancy38_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ)
    (hexcess : ∑ w : V, max ((x₀ w : ℝ) - avgLoad x₀) 0 ≤ 16 * (Fintype.card V : ℝ))
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (twoPhaseRound τg τl n)) ≤ 38} ≥
      1 - Real.exp (-(1 / 80 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  intro n
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hsr := (isFairStandardCoinProcess_iff M sCoins P).mp hs
  have h3 := three_le_card_of_le_log hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  let tStar := twoPhaseRound τg τl n
  let a := Nat.ceil (avgLoad x₀)
  let K₀ := univ.sup' univ_nonempty x₀
  let z₀ : V → ℕ := fun w ↦ K₀ - x₀ w
  let b := Nat.ceil (avgLoad z₀)
  have hx₀_le : ∀ w : V, x₀ w ≤ K₀ := fun w ↦ le_sup' x₀ (mem_univ w)
  have hexcess_z : ∑ w : V, max ((z₀ w : ℝ) - avgLoad z₀) 0 ≤ 16 * n := by
    rwa [excessTokens_const_sub_eq hx₀_le]
  let Eup : Set Ω := {ω | ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
    (fun s e ↦ sCoins s e ω) x₀ tStar w ≤ a + 18}
  let Elow : Set Ω := {ω | ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
    (fun s e ↦ sCoins s e ω) z₀ tStar w ≤ b + 18}
  have hEup_meas : MeasurableSet Eup :=
    measurableSet_standardRun_pred hMr.2.2.2 hMr.2.2.1 hsr.1 x₀ tStar
      (fun y ↦ ∀ w : V, y w ≤ a + 18)
  have hElow_meas : MeasurableSet Elow :=
    measurableSet_standardRun_pred hMr.2.2.2 hMr.2.2.1 hsr.1 z₀ tStar
      (fun y ↦ ∀ w : V, y w ≤ b + 18)
  have hup := discrepancy38_upper_tail hM hs x₀ hexcess hn
  have hlow := discrepancy38_upper_tail hM hs z₀ hexcess_z hn
  have hEup_c : P.real Eupᶜ ≤ Real.exp (-(1 / 68 : ℝ) * (Real.log n / Real.log (Real.log n)) +
      8 * Real.log (Real.log n)) + 2 / n ^ 2 := by
    have hc := measureReal_compl hEup_meas (μ := P); rw [probReal_univ] at hc
    change 1 - _ - _ ≤ P.real Eup at hup; linarith
  have hElow_c : P.real Elowᶜ ≤ Real.exp (-(1 / 68 : ℝ) * (Real.log n / Real.log (Real.log n)) +
      8 * Real.log (Real.log n)) + 2 / n ^ 2 := by
    have hc := measureReal_compl hElow_meas (μ := P); rw [probReal_univ] at hc
    change 1 - _ - _ ≤ P.real Elow at hlow; linarith
  have hab_le : (a : ℝ) + (b : ℝ) ≤ (K₀ : ℝ) + 2 := by
    have ha_nn : 0 ≤ avgLoad x₀ := by rw [avgLoad_def]; positivity
    have hb_nn : 0 ≤ avgLoad z₀ := by rw [avgLoad_def]; positivity
    have ha_lt := Nat.ceil_lt_add_one ha_nn
    have hb_lt := Nat.ceil_lt_add_one hb_nn
    have hsum_avg := avgLoad_const_sub_eq hx₀_le
    change avgLoad z₀ = (K₀ : ℝ) - avgLoad x₀ at hsum_avg
    linarith
  have hsub : Eup ∩ Elow ⊆ {ω | natDiscr (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) x₀ tStar) ≤ 38} := by
    intro ω ⟨hωu, hωl⟩
    rw [Set.mem_ofPred_eq, natDiscr_def, discr_eq_sup'_sub_inf']
    obtain ⟨v₁, _, hv₁⟩ := exists_mem_eq_sup' univ_nonempty
      (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ tStar v : ℝ))
    obtain ⟨v₂, _, hv₂⟩ := exists_mem_eq_inf' univ_nonempty
      (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ tStar v : ℝ))
    rw [hv₁, hv₂]
    have h1 : (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ tStar v₁ : ℝ) ≤ (a : ℝ) + 18 := by
      exact_mod_cast hωu v₁
    have h2 : (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) z₀ tStar v₂ : ℝ) ≤ (b : ℝ) + 18 := by
      exact_mod_cast hωl v₂
    have hflip := standardRun_const_sub (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) hx₀_le tStar v₂
    have hle_K0 := standardRun_le_const (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) hx₀_le tStar v₂
    have h2' : (K₀ : ℝ) - (b : ℝ) - 18 ≤ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ tStar v₂ : ℝ) := by
      rw [show z₀ = fun v ↦ K₀ - x₀ v from rfl, hflip, Nat.cast_sub hle_K0] at h2
      linarith
    linarith
  have hbad_le : P.real (Eup ∩ Elow)ᶜ ≤
      Real.exp (-(1 / 80 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
    have huc : P.real (Eup ∩ Elow)ᶜ ≤ P.real Eupᶜ + P.real Elowᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    exact huc.trans ((add_le_add hEup_c hElow_c).trans_eq (two_mul _).symm |>.trans
      (exp_phase_union_bound hn_pos hn (by norm_num) (by norm_num)))
  have hinter_eq : P.real (Eup ∩ Elow)ᶜ = 1 - P.real (Eup ∩ Elow) := by
    have hc := measureReal_compl (hEup_meas.inter hElow_meas) (μ := P)
    rw [probReal_univ] at hc; exact hc
  exact (by linarith : 1 - Real.exp (-(1 / 80 : ℝ) * (Real.log n / Real.log (Real.log n))) ≤
    P.real (Eup ∩ Elow)).trans (measureReal_mono hsub (measure_ne_top P _))

/-- Lemma 16 (`Camera-Ready-arXiv-long.tex:2043-2053`) for `hsRun`. -/
theorem discrepancy38_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (hexcess : ∑ w : V, max ((cfg₀.load w : ℝ) - avgLoad cfg₀.load) 0 ≤
      16 * (Fintype.card V : ℝ))
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (twoPhaseRound τg τl n)).load ≤ 38} ≥
      1 - Real.exp (-(1 / 80 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  have hstd := discrepancy38_standard hM hs cfg₀.load hexcess hn
  refine hstd.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω
    (twoPhaseRound τg τl (Fintype.card V : ℝ))]

/-- Lemma 17 (`Camera-Ready-arXiv-long.tex:2092-2097`, `standardRun`): if `natDiscr x₀ ≤ 38`, then
after `twoPhaseRound τg τl n` rounds `natDiscr ≤ 4` holds with probability at least
`1 - exp(-(1/160) * log n / log log n)`. -/
theorem disc54to4_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (hx₀ : natDiscr x₀ ≤ 38)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (twoPhaseRound τg τl n)) ≤ 4} ≥
      1 - Real.exp (-(1 / 160 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  intro n
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hsr := (isFairStandardCoinProcess_iff M sCoins P).mp hs
  have h3 := three_le_card_of_le_log hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  let tStar := twoPhaseRound τg τl n
  let m₀ := univ.inf' univ_nonempty x₀
  let y₀ : V → ℕ := fun w ↦ x₀ w - m₀
  have hm₀_le : ∀ w : V, m₀ ≤ x₀ w := fun w ↦ inf'_le x₀ (mem_univ w)
  have hy₀_le : ∀ w : V, y₀ w ≤ 38 := fun w ↦ by
    have hdis := hx₀
    rw [natDiscr_def, discr_eq_sup'_sub_inf'] at hdis
    have h1 : (x₀ w : ℝ) ≤ univ.sup' univ_nonempty (fun v ↦ (x₀ v : ℝ)) :=
      le_sup' (fun v ↦ (x₀ v : ℝ)) (mem_univ w)
    have h2 : univ.inf' univ_nonempty (fun v ↦ (x₀ v : ℝ)) = (m₀ : ℝ) := by
      apply le_antisymm
      · obtain ⟨v, hv_mem, hv_eq⟩ := exists_mem_eq_inf' univ_nonempty x₀
        exact (inf'_le (fun u ↦ (x₀ u : ℝ)) hv_mem).trans_eq (by exact_mod_cast hv_eq.symm)
      · exact le_inf' _ _ fun v _ ↦ by exact_mod_cast inf'_le x₀ (mem_univ v)
    have hreal : (y₀ w : ℝ) ≤ 38 := by
      rw [show y₀ w = x₀ w - m₀ from rfl, Nat.cast_sub (hm₀_le w)]
      linarith
    exact_mod_cast hreal
  let z₀ : V → ℕ := fun w ↦ 38 - y₀ w
  let L := Nat.ceil (avgLoad y₀ + 1 / 2)
  let L' := Nat.ceil (avgLoad z₀ + 1 / 2)
  have havg_y_nn : 0 ≤ avgLoad y₀ := by rw [avgLoad_def]; positivity
  have havg_y_le : avgLoad y₀ ≤ 38 := by
    rw [avgLoad_def, div_le_iff₀ hn_pos]
    calc ∑ w : V, (y₀ w : ℝ) ≤ ∑ _ : V, (38 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ by exact_mod_cast hy₀_le w
      _ = 38 * n := by simp [n, mul_comm]
  have havg_z_eq : avgLoad z₀ = 38 - avgLoad y₀ := by exact_mod_cast avgLoad_const_sub_eq hy₀_le
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (by linarith)
  have hL_le39 : L ≤ 39 := Nat.ceil_le.mpr (by linarith)
  have hL'_pos : 1 ≤ L' := Nat.ceil_pos.mpr (by linarith)
  have hL'_le39 : L' ≤ 39 := Nat.ceil_le.mpr (by linarith)
  have h10 : (10 : ℝ) ≤ Real.log n := by linarith [hn]
  have hL_log : (L : ℝ) ≤ Real.log n ^ 7 :=
    (show (L : ℝ) ≤ 39 by exact_mod_cast hL_le39).trans <|
      (by norm_num : (39 : ℝ) ≤ 10 ^ 7).trans (pow_le_pow_left₀ (by norm_num) h10 7)
  have hL'_log : (L' : ℝ) ≤ Real.log n ^ 7 :=
    (show (L' : ℝ) ≤ 39 by exact_mod_cast hL'_le39).trans <|
      (by norm_num : (39 : ℝ) ≤ 10 ^ 7).trans (pow_le_pow_left₀ (by norm_num) h10 7)
  have hε_ge : 4 / Real.log n ^ 4 ≤ (1 / 2 : ℝ) := by
    have hp : (8 : ℝ) ≤ Real.log n ^ 4 :=
      (by norm_num : (8 : ℝ) ≤ 10 ^ 4).trans (pow_le_pow_left₀ (by norm_num) h10 4)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnt_y := ntokensTo25Height_standard hM hs y₀ L hL_pos hL_log hε_ge (by
    have hle : avgLoad y₀ + 1 / 2 ≤ (L : ℝ) := Nat.le_ceil _
    linarith) hn
  have hnt_z := ntokensTo25Height_standard hM hs z₀ L' hL'_pos hL'_log hε_ge (by
    have hle : avgLoad z₀ + 1 / 2 ≤ (L' : ℝ) := Nat.le_ceil _
    linarith) hn
  have hexp_mono : ∀ (K : ℕ), 1 ≤ K → K ≤ 39 →
      Real.exp (-((1 / 2 : ℝ) / (2 * (K : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) ≤
      Real.exp (-(1 / 156 : ℝ) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) := fun K hK1 hK ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hq_nn : 0 ≤ Real.log n / Real.log (Real.log n) :=
      div_nonneg (by linarith [hn]) (by linarith [real_twenty_eight_lt_log hn])
    have hc : (1 / 156 : ℝ) ≤ (1 / 2 : ℝ) / (2 * (K : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hKr : (K : ℝ) ≤ 39 := by exact_mod_cast hK
      linarith
    linarith [mul_le_mul_of_nonneg_right hc hq_nn]
  let Eup : Set Ω := {ω | ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
    (fun s e ↦ sCoins s e ω) y₀ tStar w ≤ L + 1}
  let Elow : Set Ω := {ω | ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
    (fun s e ↦ sCoins s e ω) z₀ tStar w ≤ L' + 1}
  have hEup_meas : MeasurableSet Eup :=
    measurableSet_standardRun_pred hMr.2.2.2 hMr.2.2.1 hsr.1 y₀ tStar (fun y ↦ ∀ w : V, y w ≤ L + 1)
  have hElow_meas : MeasurableSet Elow :=
    measurableSet_standardRun_pred hMr.2.2.2 hMr.2.2.1 hsr.1 z₀ tStar
      (fun y ↦ ∀ w : V, y w ≤ L' + 1)
  have hEup_c : P.real Eupᶜ ≤ Real.exp (-(1 / 156 : ℝ) * (Real.log n / Real.log (Real.log n)) +
      8 * Real.log (Real.log n)) + 2 / n ^ 2 := by
    have hc := measureReal_compl hEup_meas (μ := P); rw [probReal_univ] at hc
    have hex := hexp_mono L hL_pos hL_le39
    change 1 - _ - _ ≤ P.real Eup at hnt_y; linarith
  have hElow_c : P.real Elowᶜ ≤ Real.exp (-(1 / 156 : ℝ) * (Real.log n / Real.log (Real.log n)) +
      8 * Real.log (Real.log n)) + 2 / n ^ 2 := by
    have hc := measureReal_compl hElow_meas (μ := P); rw [probReal_univ] at hc
    have hex := hexp_mono L' hL'_pos hL'_le39
    change 1 - _ - _ ≤ P.real Elow at hnt_z; linarith
  have hLL'_le : L + L' ≤ 40 := by
    have h1 : (L : ℝ) < avgLoad y₀ + 1 / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have h2 : (L' : ℝ) < avgLoad z₀ + 1 / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsum : ((L + L' : ℕ) : ℝ) < 41 := by push_cast; linarith
    have hnat : L + L' < 41 := by exact_mod_cast hsum
    omega
  have hsub : Eup ∩ Elow ⊆ {ω | natDiscr (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) x₀ tStar) ≤ 4} := by
    intro ω ⟨hωu, hωl⟩
    rw [Set.mem_ofPred_eq, ← natDiscr_standardRun_sub_const_eq _ _ _ hm₀_le tStar,
      natDiscr_def, discr_eq_sup'_sub_inf']
    obtain ⟨v₁, _, hv₁⟩ := exists_mem_eq_sup' univ_nonempty
      (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) y₀ tStar v : ℝ))
    obtain ⟨v₂, _, hv₂⟩ := exists_mem_eq_inf' univ_nonempty
      (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) y₀ tStar v : ℝ))
    rw [hv₁, hv₂]
    have h1 : (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) y₀ tStar v₁ : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hωu v₁
    have h2 : (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) z₀ tStar v₂ : ℝ) ≤ (L' : ℝ) + 1 := by exact_mod_cast hωl v₂
    have hflip := standardRun_const_sub (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) hy₀_le tStar v₂
    have hle38 := standardRun_le_const (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) hy₀_le tStar v₂
    have h2' : (38 : ℝ) - ((L' : ℝ) + 1) ≤ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) y₀ tStar v₂ : ℝ) := by
      rw [show z₀ = fun v ↦ 38 - y₀ v from rfl, hflip, Nat.cast_sub hle38] at h2
      push_cast at h2
      linarith
    have hLL'r : (L : ℝ) + (L' : ℝ) ≤ 40 := by exact_mod_cast hLL'_le
    linarith
  have hbad_le : P.real (Eup ∩ Elow)ᶜ ≤
      Real.exp (-(1 / 160 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
    have huc : P.real (Eup ∩ Elow)ᶜ ≤ P.real Eupᶜ + P.real Elowᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    exact huc.trans ((add_le_add hEup_c hElow_c).trans_eq (two_mul _).symm |>.trans
      (exp_phase_union_bound hn_pos hn (by norm_num) (by norm_num)))
  have hinter_eq : P.real (Eup ∩ Elow)ᶜ = 1 - P.real (Eup ∩ Elow) := by
    have hc := measureReal_compl (hEup_meas.inter hElow_meas) (μ := P)
    rw [probReal_univ] at hc; exact hc
  exact (by linarith : 1 - Real.exp (-(1 / 160 : ℝ) * (Real.log n / Real.log (Real.log n))) ≤
    P.real (Eup ∩ Elow)).trans (measureReal_mono hsub (measure_ne_top P _))

/-- Lemma 17 (`Camera-Ready-arXiv-long.tex:2092-2097`) for `hsRun`. -/
theorem disc54to4_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (hdiscr : natDiscr cfg₀.load ≤ 38)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (twoPhaseRound τg τl n)).load ≤ 4} ≥
      1 - Real.exp (-(1 / 160 : ℝ) * (Real.log n / Real.log (Real.log n))) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  have hstd := disc54to4_standard hM hs cfg₀.load hdiscr hn
  refine hstd.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω
    (twoPhaseRound τg τl (Fintype.card V : ℝ))]

end Discrepancy38And4

section ReductionToThree

private lemma exists_le_sum_eq {α : Type*} (S : Finset α) (f : α → ℕ) (s : ℕ)
    (hs : s ≤ ∑ i ∈ S, f i) :
    ∃ d : α → ℕ, (∀ i ∈ S, d i ≤ f i) ∧ (∀ i ∉ S, d i = 0) ∧ ∑ i ∈ S, d i = s := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hs
    subst hs
    exact ⟨fun _ ↦ 0, fun _ h ↦ by simp at h, fun _ _ ↦ rfl, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at hs
    by_cases hsa : s ≤ f a
    · refine ⟨fun i ↦ if i = a then s else 0, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [hsa]
        · simp [ne_of_mem_of_not_mem hiS ha]
      · simp [show i ≠ a from fun h ↦ hi (h ▸ Finset.mem_insert_self a S)]
      · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun i hiS ↦ by simp [ne_of_mem_of_not_mem hiS ha], add_zero]
    · have hs' : s - f a ≤ ∑ i ∈ S, f i := by omega
      obtain ⟨d', hd'1, hd'2, hd'sum⟩ := ih (s - f a) hs'
      refine ⟨fun i ↦ if i = a then f a else d' i, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp
        · simp [ne_of_mem_of_not_mem hiS ha, hd'1 i hiS]
      · have hne : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a S)
        have hnotS : i ∉ S := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp [hne, hd'2 i hnotS]
      · rw [Finset.sum_insert ha]; simp only [↓reduceIte]
        have hcongr : ∑ i ∈ S, (if i = a then f a else d' i) = ∑ i ∈ S, d' i :=
          Finset.sum_congr rfl fun i hiS ↦ by simp [ne_of_mem_of_not_mem hiS ha]
        rw [hcongr, hd'sum]; omega

private lemma log_sq_eighty_le_rpow_one_sub {x δ : ℝ} (hx : 10 ^ 14 ≤ x)
    (hδ1 : δ < 1 / 2) :
    80 * Real.log x ^ 2 ≤ x ^ (1 - δ) := by
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  let u : ℝ := x ^ (1 / 16 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hu16 : u ^ (16 : ℕ) = x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hlog_u : Real.log x = 16 * Real.log u := by
    rw [← hu16, Real.log_pow]; push_cast; ring
  have hlog_le : Real.log x ≤ 16 * u := by
    have h1 := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith : u - 1 ≤ u)
    linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hy_sq : Real.log x ^ 2 ≤ 256 * x ^ (1 / 8 : ℝ) := by
    have hu2 : u ^ 2 = x ^ (1 / 8 : ℝ) := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      norm_num
    calc Real.log x ^ 2 ≤ (16 * u) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 256 * u ^ 2 := by ring
      _ = 256 * x ^ (1 / 8 : ℝ) := by rw [hu2]
  have hx38 : (10 ^ 5 : ℝ) ≤ x ^ (3 / 8 : ℝ) := by
    have hp : (10 ^ 5 : ℝ) ^ (8 : ℕ) ≤ (x ^ (3 / 8 : ℝ)) ^ (8 : ℕ) := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
        show (3 / 8 : ℝ) * (8 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact (by norm_num : (10 ^ 5 : ℝ) ^ (8 : ℕ) ≤ (10 ^ 14 : ℝ) ^ (3 : ℕ)).trans
        (pow_le_pow_left₀ (by positivity) hx 3)
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hx_pos.le _)
      (by decide : 8 ≠ 0)).mp hp
  have hx_half : 80 * Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have hx18_nn : 0 ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg hx_pos.le _
    have hprod : x ^ (3 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    calc 80 * Real.log x ^ 2 ≤ 80 * (256 * x ^ (1 / 8 : ℝ)) := by linarith
      _ ≤ 10 ^ 5 * x ^ (1 / 8 : ℝ) := by nlinarith
      _ ≤ x ^ (3 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right hx38 hx18_nn
      _ = x ^ (1 / 2 : ℝ) := hprod
  exact hx_half.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

private lemma reductionToThree_round_bound {x δ : ℝ} (hx : 10 ^ 14 ≤ x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hδ_ll : 20 ≤ δ * Real.log x) :
    let y := Real.log x
    let r₂ := 2 / x ^ δ + 2 / x ^ 4
    let ℓ₁ := Nat.ceil (x / y)
    let ℓ₂ := Nat.ceil (4 * x / (-Real.log r₂))
    ℓ₁ + ℓ₂ ≤ Nat.floor (5 / (δ * y) * x) := by
  intro y r₂ ℓ₁ ℓ₂
  have hx_pos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hy28 := real_twenty_eight_lt_log hx
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hz_le_x : x ^ δ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq
    (Real.rpow_one x)
  have hr2_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hlog_err : Real.log (2 + 2 * x ^ δ / x ^ 4) < 1 := by
    have hx3 : (8 : ℝ) ≤ x ^ 3 :=
      (by norm_num : (8 : ℝ) ≤ (10 ^ 14) ^ 3).trans (pow_le_pow_left₀ (by positivity) hx 3)
    have hfrac : 2 * x ^ δ / x ^ 4 ≤ 1 / 2 := by
      have h4_le : (4 : ℝ) ≤ x ^ 3 := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc 2 * x ^ δ ≤ 2 * x := by linarith
        _ ≤ (1 / 2 * x ^ 3) * x := by nlinarith
        _ = 1 / 2 * x ^ 4 := by ring
    have hlt_exp : 2 + 2 * x ^ δ / x ^ 4 < Real.exp 1 :=
      (by linarith : 2 + 2 * x ^ δ / x ^ 4 ≤ 5 / 2).trans_lt
        ((by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt_exp
  have hr2_eq : r₂ = (x ^ δ)⁻¹ * (2 + 2 * x ^ δ / x ^ 4) := by
    dsimp only [r₂]; field_simp [hz_pos.ne', hx_pos.ne']
  have hneg_log : δ * y - 1 ≤ -Real.log r₂ := by
    rw [hr2_eq, Real.log_mul (inv_ne_zero hz_pos.ne') (by positivity), Real.log_inv,
      Real.log_rpow hx_pos δ]
    change -( -(δ * y) + Real.log (2 + 2 * x ^ δ / x ^ 4)) ≥ _
    linarith
  have hneg_log_pos : 0 < -Real.log r₂ := by linarith
  have hδy_pos : 0 < δ * y := mul_pos hδ0 hy_pos
  have hdiv2 : 4 * x / (-Real.log r₂) ≤ (80 / 19 : ℝ) * (x / (δ * y)) := by
    have hden : (19 / 20 : ℝ) * (δ * y) ≤ δ * y - 1 := by linarith
    calc 4 * x / (-Real.log r₂)
        ≤ 4 * x / ((19 / 20 : ℝ) * (δ * y)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hden.trans hneg_log)
      _ = (80 / 19 : ℝ) * (x / (δ * y)) := by ring
  have hdiv1 : x / y ≤ (1 / 2 : ℝ) * (x / (δ * y)) := by
    have h1 : (2 : ℝ) * (δ * y) ≤ y := by nlinarith
    rw [show (1 / 2 : ℝ) * (x / (δ * y)) = x / (2 * (δ * y)) by ring,
      div_le_div_iff₀ hy_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 hx_pos.le
  have hceil1 : (ℓ₁ : ℝ) < x / y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil2 : (ℓ₂ : ℝ) < 4 * x / (-Real.log r₂) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmargin : (2 : ℝ) ≤ (11 / 38 : ℝ) * (x / (δ * y)) := by
    have hsq := real_log_sq_le_of_le hx
    change y ^ 2 ≤ 2 / 10 ^ 6 * x at hsq
    have hxy : (10 ^ 6 / 2 : ℝ) ≤ x / y := by
      rw [le_div_iff₀ hy_pos]
      have hy1 : 1 ≤ y := by linarith
      have hy_le_sq : y ≤ y ^ 2 := by nlinarith
      linarith
    have h2xy : 2 * (x / y) ≤ x / (δ * y) := by
      have h2dy : (2 : ℝ) * (δ * y) ≤ y := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ hy_pos hδy_pos]
      linarith [mul_le_mul_of_nonneg_left h2dy hx_pos.le]
    nlinarith
  refine Nat.le_floor ?_
  push_cast
  rw [show 5 / (δ * y) * x = 5 * (x / (δ * y)) by ring]
  linarith

private lemma reductionToThree_core {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (w₀ : V → ℕ) (hw₀_le : ∀ w : V, w₀ w ≤ 4) (hw₀_avg : avgLoad w₀ ≤ 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : 20 ≤ δ * Real.log (Real.log (Fintype.card V : ℝ)))
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ δ) :
    let n := (Fintype.card V : ℝ)
    let tStar := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
    P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) w₀ tStar) ≤ 3} ≥
      1 - 2 * Real.exp (-Real.log n ^ (1 - 2 * δ)) := by
  intro n tStar
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  let x := Real.log n
  let y := Real.log x
  have hx_pos : 0 < x := by linarith [hn]
  have hx1 : 1 ≤ x := by linarith [hn]
  have hy28 := real_twenty_eight_lt_log hn
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < x ^ δ := Real.rpow_pos_of_pos hx_pos δ
  have hz_le_x : x ^ δ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq
    (Real.rpow_one x)
  let ℓ₁ := Nat.ceil (x / y)
  let t₁ := τg + ℓ₁ * τl
  let ε₂ : ℝ := 1 - 2 / x ^ δ
  let r₂ : ℝ := 1 - ε₂ + 2 / x ^ 4
  let ℓ₂ := Nat.ceil (4 * x / (-Real.log r₂))
  let t₂ := τg + ℓ₂ * τl
  have hℓ_sum : ℓ₁ + ℓ₂ ≤ Nat.floor (5 / (δ * y) * x) := by
    have hr2 : r₂ = 2 / x ^ δ + 2 / x ^ 4 := by dsimp only [r₂, ε₂]; ring
    dsimp only [ℓ₁, ℓ₂]
    rw [hr2]
    exact reductionToThree_round_bound hn hδ0 hδ1 hδ_ll
  have ht_le : t₁ + t₂ ≤ tStar := by
    dsimp only [tStar]
    calc t₁ + t₂ = 2 * τg + (ℓ₁ + ℓ₂) * τl := by dsimp only [t₁, t₂]; ring
      _ ≤ 2 * τg + Nat.floor (5 / (δ * y) * x) * τl :=
          Nat.add_le_add_left (Nat.mul_le_mul_right τl hℓ_sum) _
  let dt := tStar - t₁
  have hdt_add : t₁ + dt = tStar := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) ht_le)
  have ht₂_le_dt : t₂ ≤ dt := by omega
  let A : (V → ℕ) → Prop := fun u ↦ (∀ w, u w ≤ 4) ∧ ∑ w : V, max ((u w : ℝ) - 2) 0 ≤ 2 * n / x ^ δ
  let B : (V → ℕ) → Prop := fun u ↦ ∀ w : V, u w ≤ 3
  have hn2_exp : 1 / n ^ 2 ≤ Real.exp (-x ^ (1 - 2 * δ)) := by
    have hneq : n = Real.exp x := (Real.exp_log hn_pos).symm
    have hx_le : x ^ (1 - 2 * δ) ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)
    calc 1 / n ^ 2 = Real.exp (-2 * x) := by
          conv_lhs => rw [hneq]
          rw [← Real.exp_nat_mul, show -2 * x = -((2 : ℕ) * x) by norm_num, Real.exp_neg, one_div]
      _ ≤ Real.exp (-x ^ (1 - 2 * δ)) := Real.exp_le_exp.mpr (by linarith)
  have hphase1 : P.real {ω | A (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ t₁)} ≥ 1 - Real.exp (-x ^ (1 - 2 * δ)) := by
    by_cases hsmall : ∑ w : V, max ((w₀ w : ℝ) - 2) 0 ≤ n / x ^ δ
    · have huniv : {ω | A (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) w₀ t₁)} = Set.univ := by
        refine Set.eq_univ_of_forall fun ω ↦ ⟨fun w ↦
          standardRun_le_const _ _ _ hw₀_le t₁ w, ?_⟩
        have hant := excess_sub_antitone (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) w₀ 2 (Nat.zero_le t₁)
        have hsum_anti : ∑ w : V, max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀ t₁ w : ℝ) - 2) 0 ≤
            ∑ w : V, max ((w₀ w : ℝ) - 2) 0 := by
          have hcast : ∀ f : V → ℕ, (∑ w : V, max ((f w : ℝ) - 2) 0) =
              ((∑ w : V, (f w - 2) : ℕ) : ℝ) := fun f ↦ by
            push_cast
            exact Finset.sum_congr rfl fun w _ ↦ (cast_sub_eq_max_sub (f w) 2).symm
          rw [hcast, hcast]
          conv_rhs => rw [← standardRun_zero (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀]
          exact_mod_cast hant
        exact hsum_anti.trans (hsmall.trans (by
          rw [div_le_div_iff_of_pos_right hz_pos]; linarith))
      rw [huniv, probReal_univ]
      linarith [Real.exp_pos (-x ^ (1 - 2 * δ))]
    · have hgt : n / x ^ δ < ∑ w : V, max ((w₀ w : ℝ) - 2) 0 := not_le.mp hsmall
      let s := Nat.ceil (n / x ^ δ)
      have hs_le : s ≤ ∑ w : V, (w₀ w - 2) := by
        refine Nat.ceil_le.mpr ?_
        have hcast : ((∑ w : V, (w₀ w - 2) : ℕ) : ℝ) = ∑ w : V, max ((w₀ w : ℝ) - 2) 0 := by
          push_cast
          exact Finset.sum_congr rfl fun w _ ↦ cast_sub_eq_max_sub (w₀ w) 2
        rw [hcast]
        exact hgt.le
      obtain ⟨d, hd_le, _, hd_sum⟩ := exists_le_sum_eq univ (fun w ↦ w₀ w - 2) s hs_le
      let p₀ : V → ℕ := fun w ↦ w₀ w - d w
      have hp₀_le : ∀ w : V, p₀ w ≤ w₀ w := fun w ↦ Nat.sub_le _ _
      have havg_p : avgLoad p₀ ≤ (2 : ℕ) - 1 / x ^ δ := by
        have hd_le_w : ∀ w : V, d w ≤ w₀ w := fun w ↦ (hd_le w (mem_univ w)).trans (Nat.sub_le _ _)
        have hsum_w : ∑ w : V, (w₀ w : ℝ) ≤ 2 * n := by
          rw [avgLoad_def, div_le_iff₀ hn_pos] at hw₀_avg; exact hw₀_avg
        have hsum_p : (∑ w : V, (p₀ w : ℝ)) = (∑ w : V, (w₀ w : ℝ)) - (s : ℝ) := by
          have hadd : ∑ w : V, p₀ w + s = ∑ w : V, w₀ w := by
            rw [← hd_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hd_le_w w)
          have hadd_r : (∑ w : V, (p₀ w : ℝ)) + (s : ℝ) = ∑ w : V, (w₀ w : ℝ) := by
            exact_mod_cast hadd
          linarith
        have hs_ge : n / x ^ δ ≤ (s : ℝ) := Nat.le_ceil _
        rw [avgLoad_def, div_le_iff₀ hn_pos]
        push_cast
        linarith [show ((2 : ℝ) - 1 / x ^ δ) * n = 2 * n - n / x ^ δ by ring]
      have hL_le : ((2 : ℕ) : ℝ) ≤ x ^ 7 := by
        have h10 : (10 : ℝ) ≤ x := by linarith [hn]
        exact (by norm_num : ((2 : ℕ) : ℝ) ≤ 10 ^ 7).trans (pow_le_pow_left₀ (by norm_num) h10 7)
      have hε_ge : 4 / x ^ 4 ≤ 1 / x ^ δ := by
        rw [div_le_div_iff₀ (by positivity) hz_pos]
        have hx3 : (4 : ℝ) ≤ x ^ 3 :=
          (by norm_num : (4 : ℝ) ≤ (10 ^ 14) ^ 3).trans (pow_le_pow_left₀ (by positivity) hn 3)
        calc 4 * x ^ δ ≤ 4 * x := by linarith
          _ ≤ x ^ 3 * x := by nlinarith
          _ = 1 * x ^ 4 := by ring
      have hp1 := rmLemmaPhaseOne_standard hM hs p₀ 2 (by decide) hL_le hε_ge havg_p hn
      dsimp only at hp1
      have hexp_le : Real.exp (-(1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y) + 8 * y) + 2 / n ^ 2 ≤
          Real.exp (-x ^ (1 - 2 * δ)) := by
        have h1d : x / (4 * x ^ δ * y) = x ^ (1 - 2 * δ) * (x ^ δ / (4 * y)) := by
          have hsplit : (1 : ℝ) - δ = (1 - 2 * δ) + δ := by ring
          calc x / (4 * x ^ δ * y) = (x ^ (1 : ℝ) / x ^ δ) / (4 * y) := by
                rw [Real.rpow_one]; ring
            _ = x ^ (1 - δ) / (4 * y) := by rw [← Real.rpow_sub hx_pos 1 δ]
            _ = (x ^ (1 - 2 * δ) * x ^ δ) / (4 * y) := by rw [hsplit, Real.rpow_add hx_pos]
            _ = x ^ (1 - 2 * δ) * (x ^ δ / (4 * y)) := by ring
        have h8y_half : 8 * y + 1 ≤ x ^ (1 - δ) / (8 * y) := by
          have h80 := log_sq_eighty_le_rpow_one_sub hn hδ1
          change 80 * y ^ 2 ≤ x ^ (1 - δ) at h80
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have hdom_half : 4 * x ^ (1 - 2 * δ) ≤ x ^ (1 - δ) / (8 * y) := by
          have hsplit : (1 : ℝ) - δ = (1 - 2 * δ) + δ := by ring
          rw [hsplit, Real.rpow_add hx_pos, le_div_iff₀ (by positivity)]
          have hpos_rpow : 0 ≤ x ^ (1 - 2 * δ) := Real.rpow_nonneg hx_pos.le _
          calc 4 * x ^ (1 - 2 * δ) * (8 * y) = x ^ (1 - 2 * δ) * (32 * y) := by ring
            _ ≤ x ^ (1 - 2 * δ) * x ^ δ := mul_le_mul_of_nonneg_left hδ_dom hpos_rpow
        have hexp_arg : -(1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y) + 8 * y ≤
            -x ^ (1 - 2 * δ) - 1 := by
          have hpow : x / x ^ δ = x ^ (1 - δ) := by
            conv_lhs => lhs; rw [← Real.rpow_one x]
            exact (Real.rpow_sub hx_pos 1 δ).symm
          have heq1 : (1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y) = x ^ (1 - δ) / (4 * y) := by
            calc (1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y)
                = (x / x ^ δ) / (4 * y) := by push_cast; ring
              _ = x ^ (1 - δ) / (4 * y) := by rw [hpow]
          have heq2 : x ^ (1 - δ) / (4 * y) = x ^ (1 - δ) / (8 * y) + x ^ (1 - δ) / (8 * y) := by
            ring
          rw [show -(1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y) =
            -((1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y)) by ring, heq1, heq2]
          have hpos1 : 1 ≤ x ^ (1 - 2 * δ) := Real.one_le_rpow hx1 (by linarith)
          linarith
        have he1 : Real.exp (-x ^ (1 - 2 * δ) - 1) ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - 2 * δ)) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 1) zero_lt_two]
          linarith [Real.exp_one_gt_d9]
        have ht1 : Real.exp (-(1 / x ^ δ / (2 * ((2 : ℕ) : ℝ))) * (x / y) + 8 * y) ≤
            (1 / 2 : ℝ) * Real.exp (-x ^ (1 - 2 * δ)) :=
          (Real.exp_le_exp.mpr hexp_arg).trans he1
        have ht2 : 2 / n ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - 2 * δ)) := by
          have hneq : n = Real.exp x := (Real.exp_log hn_pos).symm
          have h2div : 2 / n ^ 2 = 2 * Real.exp (-2 * x) := by
            conv_lhs => rw [hneq]
            rw [← Real.exp_nat_mul, show -2 * x = -((2 : ℕ) * x) by norm_num,
              Real.exp_neg, div_eq_mul_inv]
          have hx_ge_x2d : x ^ (1 - 2 * δ) ≤ x :=
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x)
          have h4_le_exp : (4 : ℝ) ≤ Real.exp x :=
            (by linarith [hn] : (4 : ℝ) ≤ x + 1).trans (Real.add_one_le_exp x)
          calc 2 / n ^ 2 = (2 * Real.exp (-x)) * Real.exp (-x) := by
                rw [h2div, mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
                linarith
            _ ≤ (1 / 2 : ℝ) * Real.exp (-x ^ (1 - 2 * δ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        linarith
      refine (by linarith : 1 - Real.exp (-x ^ (1 - 2 * δ)) ≤ P.real _).trans
        (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
      refine ⟨fun w ↦ standardRun_le_const _ _ _ hw₀_le t₁ w, ?_⟩
      have hdiff_sum : ∑ w : V, (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) w₀ t₁ w - standardRun (fun s ↦ M s ω)
          (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) p₀ t₁ w) = s := by
        have hmono : ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) p₀ t₁ w ≤ standardRun (fun s ↦ M s ω)
            (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) w₀ t₁ w := fun w ↦
          standardRun_mono _ _ _ hp₀_le t₁ w
        have hsum_w := sum_standardRun_eq (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) w₀ t₁
        have hsum_p := sum_standardRun_eq (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) p₀ t₁
        have hd_le_w : ∀ w : V, d w ≤ w₀ w := fun w ↦ (hd_le w (mem_univ w)).trans (Nat.sub_le _ _)
        have hw_eq_p_s : ∑ w : V, w₀ w = ∑ w : V, p₀ w + s := by
          rw [← hd_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ (Nat.sub_add_cancel (hd_le_w w)).symm
        have hadd : ∑ w : V, (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) w₀ t₁ w - standardRun (fun s ↦ M s ω)
              (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) p₀ t₁ w) +
            ∑ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) p₀ t₁ w =
            ∑ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) w₀ t₁ w := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hmono w)
        omega
      have hpt_diff : ∀ w : V,
          max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀ t₁ w : ℝ) - ((2 : ℕ) : ℝ)) 0 ≤
          max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) p₀ t₁ w : ℝ) - ((2 : ℕ) : ℝ)) 0 +
          ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀ t₁ w - standardRun (fun s ↦ M s ω)
            (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) p₀ t₁ w : ℕ) : ℝ) := fun w ↦ by
        have hmono : standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) p₀ t₁ w ≤ standardRun (fun s ↦ M s ω)
            (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) w₀ t₁ w :=
          standardRun_mono _ _ _ hp₀_le t₁ w
        rw [← cast_sub_eq_max_sub, ← cast_sub_eq_max_sub, ← Nat.cast_add]
        exact_mod_cast (by omega :
          standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀ t₁ w - 2 ≤
          (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) p₀ t₁ w - 2) +
          (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) w₀ t₁ w - standardRun (fun s ↦ M s ω)
            (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) p₀ t₁ w))
      have hsum_top : ∑ w : V, max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) w₀ t₁ w : ℝ) - 2) 0 ≤ n / x + (s : ℝ) := by
        calc ∑ w : V, max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
              (fun s e ↦ sCoins s e ω) w₀ t₁ w : ℝ) - 2) 0
            ≤ ∑ w : V, (max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
                (fun s e ↦ sCoins s e ω) p₀ t₁ w : ℝ) - ((2 : ℕ) : ℝ)) 0 +
                ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
                  (fun s e ↦ sCoins s e ω) w₀ t₁ w - standardRun (fun s ↦ M s ω)
                  (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) p₀ t₁ w : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              simpa only [Nat.cast_ofNat] using hpt_diff w
          _ = ∑ w : V, max ((standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
                (fun s e ↦ sCoins s e ω) p₀ t₁ w : ℝ) - ((2 : ℕ) : ℝ)) 0 + (s : ℝ) := by
              rw [Finset.sum_add_distrib]
              congr 1
              exact_mod_cast hdiff_sum
          _ ≤ n / x + (s : ℝ) := add_le_add hω le_rfl
      have hs_lt : (s : ℝ) < n / x ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn_poly := card_ge_poly14_of_le_log hn
      have hsmall_rem : n / x + 1 ≤ n / x ^ δ := by
        have h1 : x ^ δ ≤ x / 2 := by
          have hx12 : (2 : ℝ) ≤ x ^ (1 - δ) := by
            have h80 := log_sq_eighty_le_rpow_one_sub hn hδ1
            change 80 * y ^ 2 ≤ x ^ (1 - δ) at h80
            have hy_sq1 : 1 ≤ y ^ 2 := by nlinarith
            linarith
          calc x ^ δ = 1 * x ^ δ := (one_mul _).symm
            _ ≤ (x ^ (1 - δ) / 2) * x ^ δ := mul_le_mul_of_nonneg_right (by linarith) hz_pos.le
            _ = (x ^ (1 - δ) * x ^ δ) / 2 := by ring
            _ = x / 2 := by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        have hnx : n / x ≤ (1 / 2 : ℝ) * (n / x ^ δ) := by
          rw [mul_div_assoc', div_le_div_iff₀ hx_pos hz_pos]
          nlinarith
        have h1n : (1 : ℝ) ≤ (1 / 2 : ℝ) * (n / x ^ δ) := by
          have hx_le_n : 2 * x ≤ n := by
            have hp : x ≤ x ^ 14 := le_self_pow₀ hx1 (by decide)
            change (10 ^ 6 : ℝ) * x ^ 14 ≤ n at hn_poly
            linarith
          rw [mul_div_assoc', le_div_iff₀ hz_pos]
          linarith
        linarith
      exact hsum_top.trans (by linarith [show 2 * n / x ^ δ = n / x ^ δ + n / x ^ δ by ring])
  have hstep : ∀ u : V → ℕ, A u →
      ∀ {M' : ℕ → Ω → Subgraph G} {sCoins' : ℕ → Sym2 V → Ω → Bool}
        (hM' : IsGoodMatchingSeq M' τg τl P), IsFairStandardCoinProcess M' sCoins' P →
        1 - 1 / n ^ 2 ≤ P.real {ω | B (standardRun (fun s ↦ M' s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M' τg τl P).mp hM').2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) u dt)} := fun u ⟨_, hu_sum⟩ M' sCoins' hM' hs' ↦ by
    have hM'r := (isGoodMatchingSeq_iff M' τg τl P).mp hM'
    let uHat : V → ℕ := fun w ↦ u w - 2
    have huHat_avg : avgLoad uHat ≤ 1 - ε₂ := by
      rw [avgLoad_def, show (Fintype.card V : ℝ) = n from rfl,
        show 1 - ε₂ = 2 / x ^ δ by dsimp only [ε₂]; ring,
        div_le_iff₀ hn_pos]
      calc ∑ w : V, (uHat w : ℝ)
          = ∑ w : V, max ((u w : ℝ) - 2) 0 :=
            Finset.sum_congr rfl fun w _ ↦ cast_sub_eq_max_sub (u w) 2
        _ ≤ 2 * n / x ^ δ := hu_sum
        _ = 2 / x ^ δ * n := by ring
    have hε₂_gt : 1 / 2 < ε₂ := by
      dsimp only [ε₂]
      have hz4 : 4 < x ^ δ := by nlinarith
      have h2z : 2 / x ^ δ < 1 / 2 := by rw [div_lt_iff₀ hz_pos]; linarith
      linarith
    have hε₂_lt : ε₂ < 1 := by
      dsimp only [ε₂]; linarith [show 0 < 2 / x ^ δ by positivity]
    have hp2 := rmLemmaPhaseTwo_standard hM' hs' uHat hε₂_gt hε₂_lt huHat_avg hn
    dsimp only at hp2
    refine hp2.trans (measureReal_mono (fun ω hω w ↦ ?_) (measure_ne_top P _))
    have hsub := standardRun_sub_posPart_le (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
      (fun s e ↦ sCoins' s e ω) u 2 t₂
    have hle_t2 : ∀ v : V, standardRun (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
        (fun s e ↦ sCoins' s e ω) u t₂ v ≤ 3 := fun v ↦ by
      have h1 := hsub v
      have h2 : standardRun (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) uHat t₂ v ≤ 1 := hω v
      dsimp only [uHat] at h2
      omega
    obtain ⟨δt, hδt⟩ := Nat.exists_eq_add_of_le ht₂_le_dt
    rw [hδt, standardRun_add]
    exact standardRun_le_const _ _ _ hle_t2 δt w
  have hcomp := prob_standardRun_add_sub_ge_of_shift hM hs w₀ t₁ dt A B
    (sub_le_self 1 (by positivity)) hstep
  rw [hdt_add] at hcomp
  have hB_le : P.real {ω | B (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ tStar)} ≥ 1 - 2 * Real.exp (-x ^ (1 - 2 * δ)) := by
    linarith [hphase1, hcomp, hn2_exp]
  refine hB_le.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  rw [Set.mem_ofPred_eq, natDiscr_def, discr_eq_sup'_sub_inf']
  obtain ⟨v₁, _, hv₁⟩ := exists_mem_eq_sup' univ_nonempty
    (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ tStar v : ℝ))
  obtain ⟨v₂, _, hv₂⟩ := exists_mem_eq_inf' univ_nonempty
    (fun v ↦ (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ tStar v : ℝ))
  rw [hv₁, hv₂]
  have h1 : (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ tStar v₁ : ℝ) ≤ 3 := by exact_mod_cast hω v₁
  have h2 : (0 : ℝ) ≤ standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) w₀ tStar v₂ := Nat.cast_nonneg _
  linarith

/-- Lemma 18 (`Camera-Ready-arXiv-long.tex:2136-2142`, `standardRun`): if `natDiscr x₀ ≤ 4`,
`0 < δ < 1 / 2`, and `n` is large enough that `10^14 ≤ log n`, `20 ≤ δ * log log n`, and
`32 * log log n ≤ (log n)^δ`, then within `2 * τg + ⌊5 / (δ * log log n) * log n⌋ * τl` rounds
`natDiscr ≤ 3` holds with probability at least `1 - 2 * exp(-(log n)^(1 - 2 * δ))`. -/
theorem reductionToThree_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (hx₀ : natDiscr x₀ ≤ 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : 20 ≤ δ * Real.log (Real.log (Fintype.card V : ℝ)))
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ δ) :
    let n := (Fintype.card V : ℝ)
    let tStar := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
    P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ tStar) ≤ 3} ≥
      1 - 2 * Real.exp (-Real.log n ^ (1 - 2 * δ)) := by
  intro n tStar
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let m₀ := univ.inf' univ_nonempty x₀
  let y₀ : V → ℕ := fun w ↦ x₀ w - m₀
  have hm₀_le : ∀ w : V, m₀ ≤ x₀ w := fun w ↦ inf'_le x₀ (mem_univ w)
  have hy₀_le : ∀ w : V, y₀ w ≤ 4 := fun w ↦ by
    have hdis := hx₀
    rw [natDiscr_def, discr_eq_sup'_sub_inf'] at hdis
    have h1 : (x₀ w : ℝ) ≤ univ.sup' univ_nonempty (fun v ↦ (x₀ v : ℝ)) :=
      le_sup' (fun v ↦ (x₀ v : ℝ)) (mem_univ w)
    have h2 : univ.inf' univ_nonempty (fun v ↦ (x₀ v : ℝ)) = (m₀ : ℝ) := by
      apply le_antisymm
      · obtain ⟨v, hv_mem, hv_eq⟩ := exists_mem_eq_inf' univ_nonempty x₀
        exact (inf'_le (fun u ↦ (x₀ u : ℝ)) hv_mem).trans_eq (by exact_mod_cast hv_eq.symm)
      · exact le_inf' _ _ fun v _ ↦ by exact_mod_cast inf'_le x₀ (mem_univ v)
    have hreal : (y₀ w : ℝ) ≤ 4 := by
      rw [show y₀ w = x₀ w - m₀ from rfl, Nat.cast_sub (hm₀_le w)]
      linarith
    exact_mod_cast hreal
  by_cases havg : avgLoad y₀ ≤ 2
  · have hcore := reductionToThree_core hM hs y₀ hy₀_le havg hδ0 hδ1 hn hδ_ll hδ_dom
    dsimp only at hcore
    dsimp only [tStar, n]
    refine hcore.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq]
    dsimp only [y₀]
    rw [natDiscr_standardRun_sub_const_eq _ _ _ hm₀_le]
  · let z₀ : V → ℕ := fun w ↦ 4 - y₀ w
    have hz₀_le : ∀ w : V, z₀ w ≤ 4 := fun w ↦ Nat.sub_le _ _
    have hz₀_avg : avgLoad z₀ ≤ 2 := by
      have hflip := avgLoad_const_sub_eq hy₀_le
      change avgLoad z₀ = 4 - avgLoad y₀ at hflip
      linarith
    have hcore := reductionToThree_core hM hs z₀ hz₀_le hz₀_avg hδ0 hδ1 hn hδ_ll hδ_dom
    dsimp only at hcore
    dsimp only [tStar, n]
    refine hcore.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    simp only [Set.mem_ofPred_eq]
    have hflip_run : standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) z₀
        (2 * τg + Nat.floor (5 / (δ * Real.log (Real.log (Fintype.card V : ℝ))) *
          Real.log (Fintype.card V : ℝ)) * τl) =
        fun w ↦ 4 - standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) y₀
          (2 * τg + Nat.floor (5 / (δ * Real.log (Real.log (Fintype.card V : ℝ))) *
            Real.log (Fintype.card V : ℝ)) * τl) w :=
      funext fun w ↦ standardRun_const_sub _ _ _ hy₀_le _ w
    have hle4 : ∀ w : V, standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) y₀
        (2 * τg + Nat.floor (5 / (δ * Real.log (Real.log (Fintype.card V : ℝ))) *
          Real.log (Fintype.card V : ℝ)) * τl) w ≤ 4 := fun w ↦
      standardRun_le_const _ _ _ hy₀_le _ w
    rw [hflip_run, natDiscr_const_sub_eq hle4]
    dsimp only [y₀]
    rw [natDiscr_standardRun_sub_const_eq _ _ _ hm₀_le]

/-- Lemma 18 (`Camera-Ready-arXiv-long.tex:2136-2142`) for `hsRun`. -/
theorem reductionToThree_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (hdiscr : natDiscr cfg₀.load ≤ 4)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : 20 ≤ δ * Real.log (Real.log (Fintype.card V : ℝ)))
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ δ) :
    let n := (Fintype.card V : ℝ)
    let tStar := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
    P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ tStar).load ≤ 3} ≥
      1 - 2 * Real.exp (-Real.log n ^ (1 - 2 * δ)) := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  have hstd := reductionToThree_standard hM hs cfg₀.load hdiscr hδ0 hδ1 hn hδ_ll hδ_dom
  refine hstd.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω]

/-- Existential-threshold form of `reductionToThree_standard`: for every `0 < δ < 1 / 2`, there
exists `n₀ ≥ 16` such that Lemma 18 (`Camera-Ready-arXiv-long.tex:2136-2142`) holds for all graphs
with `|V| ≥ n₀`. -/
theorem exists_reductionToThree_standard {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
        {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
        {sCoins : ℕ → Sym2 V → Ω → Bool}, IsFairStandardCoinProcess M sCoins P →
        ∀ (x₀ : V → ℕ), natDiscr x₀ ≤ 4 →
        n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let tStar := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
        P.real {ω | natDiscr (standardRun (fun s ↦ M s ω)
            (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
            (fun s e ↦ sCoins s e ω) x₀ tStar) ≤ 3} ≥
          1 - 2 * Real.exp (-Real.log n ^ (1 - 2 * δ)) := by
  let B : ℝ := 20 / δ + 64 / δ ^ 2 + 33
  refine ⟨Nat.ceil (Real.exp (Real.exp B)) + 16, Nat.le_add_left _ _, ?_⟩
  intro V Ω _ _ _ G _ _ M τg τl P _ hM sCoins hs x₀ hx₀ hcard
  let n : ℝ := (Fintype.card V : ℝ)
  have hB_pos : 0 < B := by positivity
  have hn_ge : Real.exp (Real.exp B) ≤ n :=
    (Nat.le_ceil _).trans (by dsimp only [n]; exact_mod_cast le_trans (Nat.le_add_right _ 16) hcard)
  have hlog_ge : Real.exp B ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hn_ge)]
    exact hn_ge
  have hy_ge : B ≤ Real.log (Real.log n) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog_ge)]
    exact hlog_ge
  have hn14 : 10 ^ 14 ≤ Real.log n := by
    have h33_B : (33 : ℝ) ≤ B := by
      dsimp only [B]
      have : 0 ≤ 20 / δ + 64 / δ ^ 2 := by positivity
      linarith
    have h33 : (33 : ℝ) ≤ Real.log (Real.log n) := h33_B.trans hy_ge
    have hexp14 : (10 ^ 14 : ℝ) ≤ Real.exp 33 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 ^ 14 : ℝ) ≤ (2.7 : ℝ) ^ (33 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (33 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 33
        _ = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
    exact hexp14.trans ((Real.exp_le_exp.mpr h33).trans_eq (Real.exp_log
      (lt_of_lt_of_le (Real.exp_pos _) hlog_ge)))
  have hy_pos : 0 < Real.log (Real.log n) := by linarith [real_twenty_eight_lt_log hn14]
  have hδ_ll : 20 ≤ δ * Real.log (Real.log n) := by
    have h1 : 20 / δ ≤ Real.log (Real.log n) := (by positivity : (0 : ℝ) ≤ 64 / δ ^ 2 + 33) |>
      fun h ↦ by linarith [hy_ge]
    exact (div_le_iff₀ hδ0).mp h1 |>.trans_eq (mul_comm _ _)
  have hδ_dom : 32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
    have hx_pos : 0 < Real.log n := by linarith [hn14]
    rw [Real.rpow_def_of_pos hx_pos, mul_comm (Real.log (Real.log n)) δ]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ δ * Real.log (Real.log n) by positivity) 3
    have hterm : (δ * Real.log (Real.log n)) ^ 2 / (Nat.factorial 2 : ℝ) ≤
        Real.exp (δ * Real.log (Real.log n)) :=
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j)
        (Nat.cast_nonneg (Nat.factorial j))) (Finset.mem_range.mpr (by decide))).trans hsum
    have h64 : 64 / δ ^ 2 ≤ Real.log (Real.log n) := by
      have : 0 ≤ 20 / δ + 33 := by positivity
      linarith [hy_ge]
    have hmul : 64 ≤ δ ^ 2 * Real.log (Real.log n) :=
      (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h64 |>.trans_eq (mul_comm _ _)
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at hterm
    have h32 : 32 * Real.log (Real.log n) ≤ (δ * Real.log (Real.log n)) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hmul hy_pos.le]
    exact h32.trans hterm
  exact reductionToThree_standard hM hs x₀ hx₀ hδ0 hδ1 hn14 hδ_ll hδ_dom

/-- Existential-threshold form of `reductionToThree_hs`. -/
theorem exists_reductionToThree_hs {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
        {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
        {coins : ℕ → Sym2 V → ℕ → Ω → Bool}, IsFairCoinProcess M coins P →
        ∀ {cfg₀ : TokenConfig V T}, IsValidConfig cfg₀ → natDiscr cfg₀.load ≤ 4 →
        n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let tStar := 2 * τg + Nat.floor (5 / (δ * Real.log (Real.log n)) * Real.log n) * τl
        P.real {ω | natDiscr (hsRun (fun s ↦ M s ω)
            (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
            (fun s e h ↦ coins s e h ω) cfg₀ tStar).load ≤ 3} ≥
          1 - 2 * Real.exp (-Real.log n ^ (1 - 2 * δ)) := by
  obtain ⟨n₀, hn₀, hstd⟩ := exists_reductionToThree_standard hδ0 hδ1
  refine ⟨n₀, hn₀, ?_⟩
  intro V T Ω _ _ _ _ G _ _ M τg τl P _ hM coins hc cfg₀ hvalid hdiscr hcard
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  refine (hstd hM hs cfg₀.load hdiscr hcard).trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq, hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω]

end ReductionToThree

end Papers.arxiv_2510_15473
