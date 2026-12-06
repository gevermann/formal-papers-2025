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
public import Papers.arxiv_2510_15473.CrucialFirstStatement
public import Papers.arxiv_2510_15473.GoodEvents
public import Papers.arxiv_2510_15473.LinearTokens
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.ProcessCoupling
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section 5.2 (Part 2): Phase 1, Phase 2, and Maximum-Load Bound

Formalizes the remainder of Section 5.2 of `arXiv:2510.15473v1`:
1. `prob_standardRun_add_ge_of_shift`: reusable past/future restart composition helper for
   `standardRun` under `(τ_g, τ_l)`-good matching sequences and fair standard coin processes.
2. Lemma 14 (`Camera-Ready-arXiv-long.tex:1952-1961`, Phase 1): reduces the number of tokens at
   height `≥ L + 1` from at most `(L - ε) * n` to at most `n / log n` within
   `τg + ⌈log n / log log n⌉ * τl` rounds (`rmLemmaPhaseOne_hs`, `rmLemmaPhaseOne_standard`).
3. Lemma 15 (`Camera-Ready-arXiv-long.tex:1995-2002`, Phase 2): reduces the number of tokens at
   height `≥ 2` from at most `(1 - ε) * n` (`1/2 < ε < 1`) to `0` (`∀ w, load w ≤ 1`) within
   `τg + ⌈4 log n / (-log(1 - ε + 2 / log^4 n))⌉ * τl` rounds
   (`rmLemmaPhaseTwo_hs`, `rmLemmaPhaseTwo_standard`).
4. Proposition 2 (`Camera-Ready-arXiv-long.tex:1349-1360`): composes Phase 1 and Phase 2 to reduce
   the maximum load from at most `(L - ε) * n` tokens to at most `L + 1` within
   `twoPhaseRound τg τl n = 2 * τg + ⌊6 log n / log log n⌋ * τl` rounds
   (`ntokensTo25Height_hs`, `ntokensTo25Height_standard`).

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section RestartHelperAndAsymptotics

private lemma three_lt_log_log {x : ℝ} (hx : 10 ^ 14 ≤ x) :
    (3 : ℝ) < Real.log (Real.log x) := by
  have h28 := real_twenty_eight_lt_log hx
  have hexp3 : Real.exp 3 < 28 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 28 by norm_num]
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp3.trans h28)

private lemma quarter_lt_neg_log_three_fourths : (1 / 4 : ℝ) < -Real.log (3 / 4) := by
  have h1 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    by_contra h
    push Not at h
    have hpow : (4 / 3 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h 4
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num] at hpow
    have hlt := Real.exp_one_lt_d9
    norm_num at hpow
    linarith
  have hlog : Real.log (Real.exp (1 / 4 : ℝ)) < Real.log (4 / 3 : ℝ) :=
    Real.log_lt_log (Real.exp_pos _) h1
  rw [Real.log_exp, show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  exact hlog

private lemma prod_fst_measureReal {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure ν] (S : Set Ω) :
    (P.prod ν).real (Prod.fst ⁻¹' S) = P.real S := by
  rw [Measure.real_def, Measure.real_def,
    show Prod.fst ⁻¹' S = S ×ˢ Set.univ by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]

private lemma finite_subgraph_of_phase {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma measurableSingletonClass_pi_phase {ι α : Type*} [Finite ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun g ↦ (show ({g} : Set (ι → α)) = Set.pi Set.univ fun i ↦ {g i} by
    ext x; simp [funext_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

private noncomputable def futStdMatching {V : Type*} {G : SimpleGraph V}
    (m : ℕ → Subgraph G) (s : ℕ) : Subgraph G := by
  classical
  exact match s with | 0 => ⊥ | r + 1 => if (m r).IsMatching then m r else ⊥

private lemma futStdMatching_isMatching {V : Type*} {G : SimpleGraph V}
    (m : ℕ → Subgraph G) (s : ℕ) : (futStdMatching m s).IsMatching := by
  classical
  cases s with
  | zero => intro v hv; simp [futStdMatching] at hv
  | succ r =>
    dsimp only [futStdMatching]
    split_ifs with h
    · exact h
    · intro v hv; simp at hv

private def futStdCoins {V : Type*} (c : ℕ → Sym2 V → Bool) (s : ℕ) : Sym2 V → Bool :=
  match s with | 0 => fun _ ↦ false | r + 1 => c r

private lemma standardRun_futStd_eq {V Ω : Type*} {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ s ω, (M s ω).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) (t₁ dt : ℕ) (y : V → ℕ) (ω : Ω) :
    standardRun (futStdMatching fun s ↦ M (t₁ + s + 1) ω)
        (futStdMatching_isMatching fun s ↦ M (t₁ + s + 1) ω)
        (futStdCoins fun s e ↦ sCoins (t₁ + s + 1) e ω) y dt =
      standardRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hM (t₁ + s) ω)
        (fun s e ↦ sCoins (t₁ + s) e ω) y dt := by
  refine standardRun_congr_pos y (fun s hs1 _ ↦ ?_) (fun s hs1 _ ↦ ?_)
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
    rw [Nat.add_comm 1 r]; dsimp only [futStdMatching]
    rw [ite_eq_left (hM (t₁ + r + 1) ω), show t₁ + (r + 1) = t₁ + r + 1 by omega]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
    rw [Nat.add_comm 1 r]; ext e; dsimp only [futStdCoins]
    rw [show t₁ + (r + 1) = t₁ + r + 1 by omega]

private lemma measurableSet_standardRun_futStd {V : Type*} [Finite V] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (dt : ℕ) (y : V → ℕ) (B : (V → ℕ) → Prop) :
    MeasurableSet {b : (ℕ → Subgraph G) × (ℕ → Sym2 V → Bool) |
      B (standardRun (futStdMatching b.1) (futStdMatching_isMatching b.1)
        (futStdCoins b.2) y dt)} := by
  classical
  have := finite_subgraph_of_phase G
  let res : (ℕ → Subgraph G) × (ℕ → Sym2 V → Bool) →
      (Fin dt → Subgraph G) × (Fin dt → Sym2 V → Bool) :=
    fun b ↦ (fun i ↦ b.1 i.1, fun i ↦ b.2 i.1)
  have hres : Measurable res :=
    (measurable_pi_iff.2 fun i : Fin dt ↦ measurable_pi_apply i.1).comp measurable_fst |>.prodMk
      ((measurable_pi_iff.2 fun i : Fin dt ↦ measurable_pi_apply i.1).comp measurable_snd)
  have hfin_dom : Finite ((Fin dt → Subgraph G) × (Fin dt → Sym2 V → Bool)) := inferInstance
  have := measurableSingletonClass_pi_phase (ι := Fin dt) (α := Subgraph G)
  have := measurableSingletonClass_pi_phase (ι := Sym2 V) (α := Bool)
  have := measurableSingletonClass_pi_phase (ι := Fin dt) (α := Sym2 V → Bool)
  let extM (f : Fin dt → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : 1 ≤ s ∧ s ≤ dt then
      futStdMatching (fun r ↦ if hr : r < dt then f ⟨r, hr⟩ else ⊥) s
    else ⊥
  let extC (g : Fin dt → Sym2 V → Bool) (s : ℕ) : Sym2 V → Bool :=
    if hs : 1 ≤ s ∧ s ≤ dt then
      futStdCoins (fun r ↦ if hr : r < dt then g ⟨r, hr⟩ else fun _ ↦ false) s
    else fun _ ↦ false
  have heq : {b : (ℕ → Subgraph G) × (ℕ → Sym2 V → Bool) |
      B (standardRun (futStdMatching b.1) (futStdMatching_isMatching b.1)
        (futStdCoins b.2) y dt)} =
      res ⁻¹' {q : (Fin dt → Subgraph G) × (Fin dt → Sym2 V → Bool) |
        B (standardRun (extM q.1) (fun s ↦ by
            dsimp only [extM]; split_ifs
            · exact futStdMatching_isMatching _ _
            · intro _ hv; simp at hv)
          (extC q.2) y dt)} := by
    ext ⟨m, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine iff_of_eq (congrArg B (standardRun_congr_pos y (fun s hs1 hs2 ↦ ?_)
      (fun s hs1 hs2 ↦ ?_)))
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
      rw [Nat.add_comm 1 r]
      have hr : r < dt := by omega
      simp only [extM, show 1 ≤ r + 1 ∧ r + 1 ≤ dt by omega, true_and, ↓reduceDIte,
        futStdMatching, res, hr]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs1
      rw [Nat.add_comm 1 r]
      have hr : r < dt := by omega
      ext e
      simp only [extC, show 1 ≤ r + 1 ∧ r + 1 ≤ dt by omega, true_and, ↓reduceDIte,
        futStdCoins, res, hr]
  rw [heq]
  exact ((Set.toFinite _).measurableSet).preimage hres

private lemma past_measurable_std {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    (hmM : ∀ t, Measurable (M t)) {sCoins : ℕ → Sym2 V → Ω → Bool}
    (hs_meas : ∀ t e, Measurable (sCoins t e)) (t₁ : ℕ) :
    Measurable (fun ω ↦
      (fun s : Fin (t₁ + 1) ↦ M s.1 ω, fun (s : Fin (t₁ + 1)) e ↦ sCoins s.1 e ω)) :=
  (measurable_pi_iff.2 fun s : Fin (t₁ + 1) ↦ hmM s.1).prodMk
    (measurable_pi_iff.2 fun s : Fin (t₁ + 1) ↦ measurable_pi_iff.2 fun e ↦ hs_meas s.1 e)

private lemma future_measurable_std {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} (hmM : ∀ t, Measurable (M t))
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs_meas : ∀ t e, Measurable (sCoins t e)) (t₁ : ℕ) :
    Measurable (fun ω ↦
      (fun s : ℕ ↦ M (t₁ + s + 1) ω, fun (s : ℕ) e ↦ sCoins (t₁ + s + 1) e ω)) :=
  (measurable_pi_iff.2 fun s ↦ hmM (t₁ + s + 1)).prodMk
    (measurable_pi_iff.2 fun s ↦ measurable_pi_iff.2 fun e ↦ hs_meas (t₁ + s + 1) e)

/-- Reusable restart composition lemma for `standardRun`: if `A` holds at round `t₁` and any
initial load vector satisfying `A` leads to `B` after `dt` additional rounds with probability at
least `q` under shifted `(τg, τl)`-good matchings and fair standard coins, then
`q * P[A(X^(t₁))] ≤ P[A(X^(t₁)) ∧ B(X^(t₁ + dt))]`. -/
theorem prob_standardRun_add_inter_ge_of_shift {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (t₁ dt : ℕ) (A : (V → ℕ) → Prop) (B : (V → ℕ) → Prop) {q : ℝ}
    (hstep : ∀ y : V → ℕ, A y →
      ∀ {M' : ℕ → Ω → Subgraph G} {sCoins' : ℕ → Sym2 V → Ω → Bool}
        (hM' : IsGoodMatchingSeq M' τg τl P), IsFairStandardCoinProcess M' sCoins' P →
        q ≤ P.real {ω | B (standardRun (fun s ↦ M' s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M' τg τl P).mp hM').2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) y dt)}) :
    q * P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁)} ≤
      P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁) ∧
        B (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (t₁ + dt))} := by
  classical
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hsr := (isFairStandardCoinProcess_iff M sCoins P).mp hs
  have := finite_subgraph_of_phase G
  let α := (Fin (t₁ + 1) → Subgraph G) × (Fin (t₁ + 1) → Sym2 V → Bool)
  let β := (ℕ → Subgraph G) × (ℕ → Sym2 V → Bool)
  have := measurableSingletonClass_pi_phase (ι := Fin (t₁ + 1)) (α := Subgraph G)
  have := measurableSingletonClass_pi_phase (ι := Sym2 V) (α := Bool)
  have := measurableSingletonClass_pi_phase (ι := Fin (t₁ + 1)) (α := Sym2 V → Bool)
  let past : Ω → α := fun ω ↦
    (fun s : Fin (t₁ + 1) ↦ M s.1 ω, fun (s : Fin (t₁ + 1)) e ↦ sCoins s.1 e ω)
  let fut : Ω → β := fun ω ↦
    (fun s : ℕ ↦ M (t₁ + s + 1) ω, fun (s : ℕ) e ↦ sCoins (t₁ + s + 1) e ω)
  let mPast (a : α) (s : ℕ) : Subgraph G :=
    if hs : s ≤ t₁ then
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
    if hs : s ≤ t₁ then a.2 ⟨s, Nat.lt_succ_of_le hs⟩ e else false
  let runPast (a : α) : V → ℕ := standardRun (mPast a) (hmPast a) (cPast a) x₀ t₁
  have hrunPast (ω : Ω) :
      runPast (past ω) = standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁ := by
    refine standardRun_congr_pos x₀ (fun s _ hs2 ↦ ?_) (fun s _ hs2 ↦ ?_)
    · simp only [mPast, past, hs2, ↓reduceDIte, hMr.2.2.1 s ω, ↓reduceIte]
    · ext e; simp only [cPast, past, hs2, ↓reduceDIte]
  let Aset : Set α := {a : α | A (runPast a)}
  let Bset (a : α) : Set β := {b : β |
    B (standardRun (futStdMatching b.1) (futStdMatching_isMatching b.1)
      (futStdCoins b.2) (runPast a) dt)}
  have hA_meas : MeasurableSet Aset := (Set.toFinite Aset).measurableSet
  have hB_meas : MeasurableSet {p : α × β | p.2 ∈ Bset p.1} := by
    have : Countable α := Finite.to_countable
    rw [show {p : α × β | p.2 ∈ Bset p.1} = ⋃ a : α, ({a} : Set α) ×ˢ Bset a by
      ext ⟨a, b⟩; simp]
    exact MeasurableSet.iUnion fun a ↦
      (measurableSet_singleton a).prod (measurableSet_standardRun_futStd dt (runPast a) B)
  have hq : ∀ a ∈ Aset, q ≤ P.real (fut ⁻¹' Bset a) := fun a ha ↦ by
    have hst := hstep (runPast a) ha (hM.shift t₁) (hs.shift t₁)
    refine hst.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
    change B _ ↔ B _
    have heq := standardRun_futStd_eq M hMr.2.2.1 sCoins t₁ dt (runPast a) ω
    have hcon : standardRun (fun s ↦ M (t₁ + s) ω)
        (fun s ↦ ((isGoodMatchingSeq_iff _ τg τl P).mp (hM.shift t₁)).2.2.1 s ω)
        (fun s e ↦ sCoins (t₁ + s) e ω) (runPast a) dt =
        standardRun (fun s ↦ M (t₁ + s) ω) (fun s ↦ hMr.2.2.1 (t₁ + s) ω)
        (fun s e ↦ sCoins (t₁ + s) e ω) (runPast a) dt :=
      standardRun_congr_pos (runPast a) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hcon, ← heq]
  have hcomp := measureReal_inter_ge_of_indepFun
    (past_measurable_std hMr.2.2.2 hsr.1 t₁) (future_measurable_std hMr.2.2.2 hsr.1 t₁)
    (indepFun_past_future_standard_of_goodMatchingSeq hM hs t₁) hA_meas hB_meas hq
  have hpast_eq : past ⁻¹' Aset = {ω | A (standardRun (fun s ↦ M s ω)
      (fun s ↦ hMr.2.2.1 s ω) (fun s e ↦ sCoins s e ω) x₀ t₁)} := by
    ext ω; simp only [Set.mem_preimage, Aset, Set.mem_ofPred_eq, hrunPast ω]
  have hinter_eq : {ω | past ω ∈ Aset ∧ fut ω ∈ Bset (past ω)} =
      {ω | A (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ t₁) ∧
        B (standardRun (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
          (fun s e ↦ sCoins s e ω) x₀ (t₁ + dt))} := by
    ext ω
    change (A (runPast (past ω)) ∧ B _) ↔ (A _ ∧ B _)
    rw [hrunPast ω, standardRun_futStd_eq M hMr.2.2.1 sCoins t₁ dt,
      ← standardRun_add (fun s ↦ M s ω) (fun s ↦ hMr.2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁ dt]
  rw [hpast_eq, hinter_eq] at hcomp
  exact hcomp

/-- Marginal lower-bound variant of `prob_standardRun_add_inter_ge_of_shift`:
`q * P[A(X^(t₁))] ≤ P[B(X^(t₁ + dt))]`. -/
theorem prob_standardRun_add_ge_of_shift {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (t₁ dt : ℕ) (A : (V → ℕ) → Prop) (B : (V → ℕ) → Prop) {q : ℝ}
    (hstep : ∀ y : V → ℕ, A y →
      ∀ {M' : ℕ → Ω → Subgraph G} {sCoins' : ℕ → Sym2 V → Ω → Bool}
        (hM' : IsGoodMatchingSeq M' τg τl P), IsFairStandardCoinProcess M' sCoins' P →
        q ≤ P.real {ω | B (standardRun (fun s ↦ M' s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M' τg τl P).mp hM').2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) y dt)}) :
    q * P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁)} ≤
      P.real {ω | B (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (t₁ + dt))} :=
  (prob_standardRun_add_inter_ge_of_shift hM hs x₀ t₁ dt A B hstep).trans
    (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _))

/-- Union-bound style composition for `standardRun`: when `q ≤ 1`,
`P[A(X^(t₁))] - (1 - q) ≤ P[B(X^(t₁ + dt))]`. -/
theorem prob_standardRun_add_sub_ge_of_shift {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (t₁ dt : ℕ) (A : (V → ℕ) → Prop) (B : (V → ℕ) → Prop) {q : ℝ}
    (hq1 : q ≤ 1)
    (hstep : ∀ y : V → ℕ, A y →
      ∀ {M' : ℕ → Ω → Subgraph G} {sCoins' : ℕ → Sym2 V → Ω → Bool}
        (hM' : IsGoodMatchingSeq M' τg τl P), IsFairStandardCoinProcess M' sCoins' P →
        q ≤ P.real {ω | B (standardRun (fun s ↦ M' s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M' τg τl P).mp hM').2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) y dt)}) :
    P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁)} - (1 - q) ≤
      P.real {ω | B (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (t₁ + dt))} := by
  have h1 : (1 - q) * (1 - P.real {ω | A (standardRun (fun s ↦ M s ω)
      (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
      (fun s e ↦ sCoins s e ω) x₀ t₁)}) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr measureReal_le_one)
  have hmul := prob_standardRun_add_ge_of_shift hM hs x₀ t₁ dt A B hstep
  linarith

end RestartHelperAndAsymptotics

section PhaseOneAndPhaseTwo

private lemma ceil_log_div_log_log_bound {n : ℝ} (hn : 10 ^ 14 ≤ Real.log n) :
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    2 * ((ℓ₁ : ℝ) + 1) ≤ Real.log n := by
  intro ℓ₁
  have hll28 := real_twenty_eight_lt_log hn
  have hx_nn : 0 ≤ Real.log n := by linarith
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hceil : (ℓ₁ : ℝ) < Real.log n / Real.log (Real.log n) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hx_nn hll_pos.le)
  have hdiv : Real.log n / Real.log (Real.log n) ≤ Real.log n / 3 :=
    div_le_div_of_nonneg_left hx_nn (by norm_num) (by linarith)
  nlinarith

/-- Tight Phase 1 bound for `hsRun` with `- n⁻²` error term. -/
theorem rmLemmaPhaseOne_hs_tight {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    let t₁ := τg + ℓ₁ * τl
    P.real {ω | (heightAtLeastCount (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁) L : ℝ) ≤ n / Real.log n} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 1 / n ^ 2 := by
  intro n ℓ₁ t₁
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let hM' := hMr.2.2.1
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hx_pos : 0 < Real.log n := by linarith [hn]
  have hll28 := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hε0 : 0 ≤ ε := (div_nonneg (by norm_num) (pow_nonneg hx_pos.le 4)).trans hε_ge
  have havg_nn : 0 ≤ avgLoad cfg₀.load := by rw [avgLoad_def]; positivity
  have hεL : ε ≤ (L : ℝ) := by linarith
  have ht₁_eq : t₁ = milestone τg τl ℓ₁ := (milestone_def τg τl ℓ₁).symm
  let α : ℝ := 1 - ε / (L : ℝ) + 2 / ((L : ℝ) * Real.log n ^ 4)
  have hα_le : α ≤ Real.exp (-(ε / (2 * (L : ℝ)))) := by
    have h24 : 2 / ((L : ℝ) * Real.log n ^ 4) ≤ ε / (2 * (L : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hε_ge (inv_nonneg.mpr (mul_pos zero_lt_two hL_pos_r).le)
      calc 2 / ((L : ℝ) * Real.log n ^ 4)
          = (4 / Real.log n ^ 4) * (2 * (L : ℝ))⁻¹ := by ring
        _ ≤ ε * (2 * (L : ℝ))⁻¹ := hm
        _ = ε / (2 * (L : ℝ)) := by rw [div_eq_mul_inv]
    have h1 : α ≤ -(ε / (2 * (L : ℝ))) + 1 := by
      dsimp only [α]; linarith [show ε / (L : ℝ) = 2 * (ε / (2 * (L : ℝ))) by ring]
    exact h1.trans (Real.add_one_le_exp _)
  have hα_nn : 0 ≤ α := by
    have h1 : ε / (L : ℝ) ≤ 1 := (div_le_one hL_pos_r).mpr hεL
    have h2 : 0 ≤ 2 / ((L : ℝ) * Real.log n ^ 4) := by positivity
    dsimp only [α]; linarith
  have hinit_le : ∀ ω, yTilde M hM' coins cfg₀ P τg τl L ε 0 ω ≤ n * Real.log n ^ 7 := fun ω ↦ by
    have hyt := yTilde_le_initial M hM' coins cfg₀ P τg τl L ε 0 ω
    have hT : (Fintype.card T : ℝ) ≤ n * (L : ℝ) := by
      have hsum : (Fintype.card T : ℝ) = ∑ u : V, (cfg₀.load u : ℝ) := by
        exact_mod_cast (TokenConfig.sum_load cfg₀).symm
      rw [hsum]
      have ha : (∑ u : V, (cfg₀.load u : ℝ)) / n ≤ (L : ℝ) := by
        rw [show (∑ u : V, (cfg₀.load u : ℝ)) / n = avgLoad cfg₀.load from
          (avgLoad_def cfg₀.load).symm]
        linarith
      exact (div_le_iff₀ hn_pos).mp ha |>.trans_eq (mul_comm _ _)
    have hln := mul_le_mul_of_nonneg_left hL_le hn_pos.le
    exact (hyt.trans (Nat.cast_le.mpr (heightAtLeastCount_le_card _ _))).trans (hT.trans hln)
  have hint_0 : ∫ ω, yTilde M hM' coins cfg₀ P τg τl L ε 0 ω ∂P ≤ n * Real.log n ^ 7 := by
    refine (integral_mono (integrable_yTilde hM' hMr.2.2.2 hcr.1 cfg₀ hvalid _ _ _ _ 0)
      (integrable_const _) hinit_le).trans_eq ?_
    simp [measureReal_def]
  have hint_ℓ : ∫ ω, yTilde M hM' coins cfg₀ P τg τl L ε ℓ₁ ω ∂P ≤
      Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n))) *
        (n * Real.log n ^ 7) := by
    have hexp := expected_yTilde_le_pow hM hc hvalid L hL_pos hL_le hεL hn ℓ₁
    have hpow : α ^ ℓ₁ ≤
        Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n))) := by
      have h1 : α ^ ℓ₁ ≤ (Real.exp (-(ε / (2 * (L : ℝ))))) ^ ℓ₁ :=
        pow_le_pow_left₀ hα_nn hα_le ℓ₁
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hceil : Real.log n / Real.log (Real.log n) ≤ (ℓ₁ : ℝ) := Nat.le_ceil _
      have hε_neg : -(ε / (2 * (L : ℝ))) ≤ 0 := neg_nonpos.mpr (by positivity)
      calc (ℓ₁ : ℝ) * -(ε / (2 * (L : ℝ)))
          = -(ε / (2 * (L : ℝ))) * (ℓ₁ : ℝ) := mul_comm _ _
        _ ≤ -(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) :=
            mul_le_mul_of_nonpos_left hceil hε_neg
    refine hexp.trans (mul_le_mul hpow hint_0
      (integral_nonneg (yTilde_nonneg M hM' coins cfg₀ P τg τl L ε 0))
      (Real.exp_pos _).le)
  let thr : ℝ := n / Real.log n
  have hthr_pos : 0 < thr := div_pos hn_pos hx_pos
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (yTilde_nonneg M hM' coins cfg₀ P τg τl L ε ℓ₁))
    (integrable_yTilde hM' hMr.2.2.2 hcr.1 cfg₀ hvalid τg τl L ε ℓ₁) thr
  have hyt_prob : P.real {ω | thr ≤ yTilde M hM' coins cfg₀ P τg τl L ε ℓ₁ ω} ≤
      Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) := by
    have hdiv := (le_div_iff₀' hthr_pos).mpr (hmarkov.trans hint_ℓ)
    refine hdiv.trans_eq ?_
    have hlog8 : Real.log n ^ 8 = Real.exp (8 * Real.log (Real.log n)) := by
      rw [show (8 : ℝ) * Real.log (Real.log n) = ((8 : ℕ) : ℝ) * Real.log (Real.log n) by norm_num,
        Real.exp_nat_mul, Real.exp_log hx_pos]
    rw [Real.exp_add, ← hlog8]
    dsimp only [thr]
    field_simp [hn_pos.ne', hx_pos.ne']
  let badPref : Set Ω := ⋃ i ∈ Finset.Iic ℓ₁,
    (goodEventE M hM' coins cfg₀ P τg τl L ε i)ᶜ
  have hbadPref_meas : MeasurableSet badPref :=
    Finset.measurableSet_biUnion _ fun i _ ↦ ((processFiltration_le hMr.2.2.2 hcr.1
      (milestone τg τl i)) _ (measurableSet_processFiltration_goodEventE M hM' coins cfg₀ hvalid
        P τg τl L ε i)).compl
  have hbadPref_prob : P.real badPref ≤ 1 / n ^ 2 := by
    have hpoly := card_ge_poly14_of_le_log hn
    have hlog_le_n : Real.log n ≤ n := by
      have : Real.log n ≤ (10 ^ 6 : ℝ) * Real.log n ^ 14 := by
        have h1 : 1 ≤ Real.log n := by linarith [hn]
        have hp : Real.log n ≤ Real.log n ^ 14 := le_self_pow₀ h1 (by decide)
        nlinarith
      exact this.trans hpoly
    calc P.real badPref
        ≤ ∑ i ∈ Finset.Iic ℓ₁, P.real (goodEventE M hM' coins cfg₀ P τg τl L ε i)ᶜ :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.Iic ℓ₁, (2 / n ^ 3) :=
          Finset.sum_le_sum fun i _ ↦ prob_goodEventE_compl_le hM hc hvalid L i hε0 havg hn hL_le
      _ = ((ℓ₁ : ℝ) + 1) * (2 / n ^ 3) := by
          rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = (2 * ((ℓ₁ : ℝ) + 1)) / n ^ 3 := by ring
      _ ≤ Real.log n / n ^ 3 :=
          div_le_div_of_nonneg_right (ceil_log_div_log_log_bound hn) (by positivity)
      _ ≤ n / n ^ 3 := div_le_div_of_nonneg_right hlog_le_n (by positivity)
      _ = 1 / n ^ 2 := by field_simp [hn_pos.ne']
  let goodSet : Set Ω := {ω | (heightAtLeastCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
    (fun s e h ↦ coins s e h ω) cfg₀ t₁) L : ℝ) ≤ thr}
  have hgoodSet_meas : MeasurableSet goodSet :=
    (processFiltration_le hMr.2.2.2 hcr.1 t₁) _
      (measurableSet_processFiltration_hsRun_pred M hM' coins cfg₀ hvalid t₁
        fun cfg ↦ (heightAtLeastCount cfg L : ℝ) ≤ thr)
  have hsub : goodSetᶜ ⊆ {ω | thr ≤ yTilde M hM' coins cfg₀ P τg τl L ε ℓ₁ ω} ∪ badPref := by
    intro ω hω
    by_cases hmem : ω ∈ goodEventPrefix M hM' coins cfg₀ P τg τl L ε ℓ₁
    · left
      simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      simp only [Set.mem_ofPred_eq, yTilde_of_mem hmem]
      rw [← ht₁_eq]
      exact hω.le
    · right
      simp only [goodEventPrefix_def, Set.mem_iInter, Finset.mem_Iic, not_forall] at hmem
      obtain ⟨i, hi, hni⟩ := hmem
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Iic.mpr hi, hni⟩
  have hcompl_prob := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hcompl_eq : P.real goodSetᶜ = 1 - P.real goodSet := by
    have h := measureReal_compl hgoodSet_meas (μ := P); rw [probReal_univ] at h; exact h
  change P.real goodSet ≥ _
  linarith

/-- Phase 1 for `hsRun` with `- 2 n⁻²` error term. -/
theorem rmLemmaPhaseOne_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    let t₁ := τg + ℓ₁ * τl
    P.real {ω | (heightAtLeastCount (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₁) L : ℝ) ≤ n / Real.log n} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 2 / n ^ 2 := by
  have htight := rmLemmaPhaseOne_hs_tight hM hc hvalid L hL_pos hL_le hε_ge havg hn
  have hle : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 2 / (Fintype.card V : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right one_le_two (by positivity)
  linarith

/-- Phase 1 for the standard discrete process `standardRun`. -/
theorem rmLemmaPhaseOne_standard_tight {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (L : ℕ) (hL_pos : 1 ≤ L)
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad x₀ ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    let t₁ := τg + ℓ₁ * τl
    P.real {ω | ∑ w : V, max ((standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - (L : ℝ)) 0 ≤ n / Real.log n} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 1 / n ^ 2 := by
  intro n ℓ₁ t₁
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  obtain ⟨coins, hc, hload⟩ := exists_hsRun_load_eq_standardRun_prod M hMr.2.2.1 hMr.2.2.2
    sCoins hs x₀
  have hMprod := hM.prod_left (fairCoinPi V)
  have hvalid := isValidConfig_canonicalInitConfig x₀
  have havg' : avgLoad (canonicalInitConfig x₀).load ≤ (L : ℝ) - ε := by
    rwa [show (canonicalInitConfig x₀).load = x₀ from funext (canonicalInitConfig_load x₀)]
  have hhs := rmLemmaPhaseOne_hs_tight hMprod hc hvalid L hL_pos hL_le hε_ge havg' hn
  rw [← prod_fst_measureReal (ν := fairCoinPi V)]
  refine hhs.trans_eq (congrArg (P.prod (fairCoinPi V)).real (Set.ext fun p ↦ ?_))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hv := hsRun_preserves_isValidConfig (fun s ↦ M s p.1) (fun s ↦ hMr.2.2.1 s p.1)
    (fun s e h ↦ coins s e h p) hvalid t₁
  rw [heightAtLeastCount_cast_eq_sum_max hv L, hload p t₁]

/-- Phase 1 for `standardRun` with `- 2 n⁻²` error term. -/
theorem rmLemmaPhaseOne_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (L : ℕ) (hL_pos : 1 ≤ L)
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad x₀ ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    let t₁ := τg + ℓ₁ * τl
    P.real {ω | ∑ w : V, max ((standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁ w : ℝ) - (L : ℝ)) 0 ≤ n / Real.log n} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 2 / n ^ 2 := by
  have htight := rmLemmaPhaseOne_standard_tight hM hs x₀ L hL_pos hL_le hε_ge havg hn
  have hle : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 2 / (Fintype.card V : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right one_le_two (by positivity)
  linarith

/-- Phase 2 for `hsRun`: reduces all loads from `≤ (1 - ε) n` total
tokens (`1/2 < ε < 1`) to `≤ 1` within `τg + ⌈4 log n / (-log(1 - ε + 2 / log^4 n))⌉ * τl`
rounds with probability at least `1 - 1 / n^2`. -/
theorem rmLemmaPhaseTwo_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    {ε : ℝ} (hε_gt : 1 / 2 < ε) (hε_lt : ε < 1)
    (havg : avgLoad cfg₀.load ≤ 1 - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let r := 1 - ε + 2 / Real.log n ^ 4
    let ℓ₂ := Nat.ceil (4 * Real.log n / (-Real.log r))
    let t₂ := τg + ℓ₂ * τl
    P.real {ω | ∀ w : V, (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ t₂).load w ≤ 1} ≥
      1 - 1 / n ^ 2 := by
  intro n r ℓ₂ t₂
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hcr := (isFairCoinProcess_iff M coins P).mp hc
  let hM' := hMr.2.2.1
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hx_pos : 0 < Real.log n := by linarith [hn]
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have h24_lt : 2 / Real.log n ^ 4 < (1 / 4 : ℝ) := by
    have h10 : (10 : ℝ) ≤ Real.log n := by linarith [hn]
    have hp : (8 : ℝ) < Real.log n ^ 4 :=
      (by norm_num : (8 : ℝ) < 10 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) h10 4)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hr_lt : r < 3 / 4 := by dsimp only [r]; linarith
  have hr_log_lt : Real.log r < Real.log (3 / 4) := Real.log_lt_log hr_pos hr_lt
  have hneg_log_gt : (1 / 4 : ℝ) < -Real.log r := by
    linarith [quarter_lt_neg_log_three_fourths]
  have hneg_log_pos : 0 < -Real.log r := by linarith
  have hL_le : ((1 : ℕ) : ℝ) ≤ Real.log n ^ 7 := by
    push_cast
    exact one_le_pow₀ (by linarith [hn])
  have hε0 : 0 ≤ ε := by linarith
  have hε1 : ε ≤ ((1 : ℕ) : ℝ) := by push_cast; exact hε_lt.le
  have havg1 : avgLoad cfg₀.load ≤ ((1 : ℕ) : ℝ) - ε := by push_cast; exact havg
  have hinit_le : ∀ ω, yTilde M hM' coins cfg₀ P τg τl 1 ε 0 ω ≤ n := fun ω ↦ by
    have hyt := yTilde_le_initial M hM' coins cfg₀ P τg τl 1 ε 0 ω
    have hT : (Fintype.card T : ℝ) ≤ n := by
      have hsum : (Fintype.card T : ℝ) = ∑ u : V, (cfg₀.load u : ℝ) := by
        exact_mod_cast (TokenConfig.sum_load cfg₀).symm
      rw [hsum]
      have ha : (∑ u : V, (cfg₀.load u : ℝ)) / n ≤ 1 := by
        rw [show (∑ u : V, (cfg₀.load u : ℝ)) / n = avgLoad cfg₀.load from
          (avgLoad_def cfg₀.load).symm]
        linarith
      exact (div_le_iff₀ hn_pos).mp ha |>.trans_eq (one_mul n)
    exact (hyt.trans (Nat.cast_le.mpr (heightAtLeastCount_le_card _ _))).trans hT
  have hint_0 : ∫ ω, yTilde M hM' coins cfg₀ P τg τl 1 ε 0 ω ∂P ≤ n := by
    refine (integral_mono (integrable_yTilde hM' hMr.2.2.2 hcr.1 cfg₀ hvalid _ _ _ _ 0)
      (integrable_const _) hinit_le).trans_eq ?_
    simp [measureReal_def]; rfl
  have hint_ℓ : ∫ ω, yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω ∂P ≤ 1 / n ^ 3 := by
    have hexp := expected_yTilde_le_pow hM hc hvalid 1 le_rfl hL_le hε1 hn ℓ₂
    have hbase : 1 - ε / ((1 : ℕ) : ℝ) + 2 / (((1 : ℕ) : ℝ) * Real.log n ^ 4) = r := by
      push_cast; simp only [div_one, one_mul]; rfl
    rw [hbase] at hexp
    have hpow : r ^ ℓ₂ ≤ 1 / n ^ 4 := by
      have hlog_eq : r ^ ℓ₂ = Real.exp ((ℓ₂ : ℝ) * Real.log r) := by
        rw [← Real.exp_log hr_pos, ← Real.exp_nat_mul, Real.exp_log hr_pos]
      have hceil : 4 * Real.log n / (-Real.log r) ≤ (ℓ₂ : ℝ) := Nat.le_ceil _
      have hexp_le : (ℓ₂ : ℝ) * Real.log r ≤ -4 * Real.log n := by
        have h1 := mul_le_mul_of_nonpos_left hceil (show Real.log r ≤ 0 by linarith)
        have hne : Real.log r ≠ 0 := by linarith
        calc (ℓ₂ : ℝ) * Real.log r = Real.log r * (ℓ₂ : ℝ) := mul_comm _ _
          _ ≤ Real.log r * (4 * Real.log n / (-Real.log r)) := h1
          _ = -4 * Real.log n := by field_simp [hne]
      rw [hlog_eq]
      calc Real.exp ((ℓ₂ : ℝ) * Real.log r)
          ≤ Real.exp (-4 * Real.log n) := Real.exp_le_exp.mpr hexp_le
        _ = 1 / n ^ 4 := by
          rw [show -4 * Real.log n = -(((4 : ℕ) : ℝ) * Real.log n) by norm_num,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    calc ∫ ω, yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω ∂P
        ≤ r ^ ℓ₂ * ∫ ω, yTilde M hM' coins cfg₀ P τg τl 1 ε 0 ω ∂P := hexp
      _ ≤ (1 / n ^ 4) * n := mul_le_mul hpow hint_0
          (integral_nonneg (yTilde_nonneg M hM' coins cfg₀ P τg τl 1 ε 0)) (by positivity)
      _ = 1 / n ^ 3 := by field_simp [hn_pos.ne']
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (yTilde_nonneg M hM' coins cfg₀ P τg τl 1 ε ℓ₂))
    (integrable_yTilde hM' hMr.2.2.2 hcr.1 cfg₀ hvalid τg τl 1 ε ℓ₂) 1
  rw [one_mul] at hmarkov
  let badPref : Set Ω := ⋃ i ∈ Finset.Iic ℓ₂,
    (goodEventE M hM' coins cfg₀ P τg τl 1 ε i)ᶜ
  have hℓ₂_bound : 1 + 2 * ((ℓ₂ : ℝ) + 1) ≤ n := by
    have hceil : (ℓ₂ : ℝ) < 4 * Real.log n / (-Real.log r) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 4 * Real.log n / (-Real.log r) ≤ 16 * Real.log n := by
      rw [div_le_iff₀ hneg_log_pos]; nlinarith
    have hpoly := card_ge_poly14_of_le_log hn
    have hx1 : 1 ≤ Real.log n := by linarith [hn]
    have h32 : 32 * Real.log n + 5 ≤ (10 ^ 6 : ℝ) * Real.log n ^ 14 := by
      have hp : Real.log n ≤ Real.log n ^ 14 := le_self_pow₀ hx1 (by decide)
      nlinarith
    linarith
  have hbadPref_prob : P.real badPref ≤ 2 * ((ℓ₂ : ℝ) + 1) / n ^ 3 := by
    calc P.real badPref
        ≤ ∑ i ∈ Finset.Iic ℓ₂, P.real (goodEventE M hM' coins cfg₀ P τg τl 1 ε i)ᶜ :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.Iic ℓ₂, (2 / n ^ 3) :=
          Finset.sum_le_sum fun i _ ↦
            prob_goodEventE_compl_le hM hc hvalid 1 i hε0 havg1 hn hL_le
      _ = ((ℓ₂ : ℝ) + 1) * (2 / n ^ 3) := by
          rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = 2 * ((ℓ₂ : ℝ) + 1) / n ^ 3 := by ring
  let goodSet : Set Ω := {ω | ∀ w : V, (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
    (fun s e h ↦ coins s e h ω) cfg₀ t₂).load w ≤ 1}
  have hgoodSet_meas : MeasurableSet goodSet :=
    (processFiltration_le hMr.2.2.2 hcr.1 t₂) _
      (measurableSet_processFiltration_hsRun_pred M hM' coins cfg₀ hvalid t₂
        fun cfg ↦ ∀ w : V, cfg.load w ≤ 1)
  have hsub : goodSetᶜ ⊆ {ω | 1 ≤ yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω} ∪ badPref := by
    intro ω hω
    by_cases hmem : ω ∈ goodEventPrefix M hM' coins cfg₀ P τg τl 1 ε ℓ₂
    · left
      simp only [goodSet, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      have hv := hsRun_preserves_isValidConfig (fun s ↦ M s ω) (fun s ↦ hM' s ω)
        (fun s e h ↦ coins s e h ω) hvalid t₂
      have hne0 : heightAtLeastCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ t₂) 1 ≠ 0 :=
        fun h ↦ hω ((heightAtLeastCount_eq_zero_iff hv 1).mp h)
      have h1 : (1 : ℝ) ≤ (heightAtLeastCount (hsRun (fun s ↦ M s ω) (fun s ↦ hM' s ω)
          (fun s e h ↦ coins s e h ω) cfg₀ t₂) 1 : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne0
      change 1 ≤ yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω
      rw [yTilde_of_mem hmem, milestone_def τg τl ℓ₂]
      exact h1
    · right
      simp only [goodEventPrefix_def, Set.mem_iInter, Finset.mem_Iic, not_forall] at hmem
      obtain ⟨i, hi, hni⟩ := hmem
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Iic.mpr hi, hni⟩
  have hcompl_le : P.real goodSetᶜ ≤ 1 / n ^ 2 := by
    calc P.real goodSetᶜ
        ≤ P.real ({ω | 1 ≤ yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω} ∪ badPref) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real {ω | 1 ≤ yTilde M hM' coins cfg₀ P τg τl 1 ε ℓ₂ ω} + P.real badPref :=
          measureReal_union_le _ _
      _ ≤ 1 / n ^ 3 + 2 * ((ℓ₂ : ℝ) + 1) / n ^ 3 := add_le_add (hmarkov.trans hint_ℓ) hbadPref_prob
      _ = (1 + 2 * ((ℓ₂ : ℝ) + 1)) / n ^ 3 := by ring
      _ ≤ n / n ^ 3 := div_le_div_of_nonneg_right hℓ₂_bound (by positivity)
      _ = 1 / n ^ 2 := by field_simp [hn_pos.ne']
  have hcompl_eq : P.real goodSetᶜ = 1 - P.real goodSet := by
    have h := measureReal_compl hgoodSet_meas (μ := P); rw [probReal_univ] at h; exact h
  change P.real goodSet ≥ _
  linarith

/-- Phase 2 for the standard discrete process `standardRun`. -/
theorem rmLemmaPhaseTwo_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) {ε : ℝ} (hε_gt : 1 / 2 < ε) (hε_lt : ε < 1)
    (havg : avgLoad x₀ ≤ 1 - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let r := 1 - ε + 2 / Real.log n ^ 4
    let ℓ₂ := Nat.ceil (4 * Real.log n / (-Real.log r))
    let t₂ := τg + ℓ₂ * τl
    P.real {ω | ∀ w : V, standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₂ w ≤ 1} ≥
      1 - 1 / n ^ 2 := by
  intro n r ℓ₂ t₂
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  obtain ⟨coins, hc, hload⟩ := exists_hsRun_load_eq_standardRun_prod M hMr.2.2.1 hMr.2.2.2
    sCoins hs x₀
  have hMprod := hM.prod_left (fairCoinPi V)
  have hvalid := isValidConfig_canonicalInitConfig x₀
  have havg' : avgLoad (canonicalInitConfig x₀).load ≤ 1 - ε := by
    rwa [show (canonicalInitConfig x₀).load = x₀ from funext (canonicalInitConfig_load x₀)]
  have hhs := rmLemmaPhaseTwo_hs hMprod hc hvalid hε_gt hε_lt havg' hn
  rw [← prod_fst_measureReal (ν := fairCoinPi V)]
  refine hhs.trans_eq (congrArg (P.prod (fairCoinPi V)).real (Set.ext fun p ↦ ?_))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact forall_congr' fun w ↦ by rw [hload p t₂]

/-- Round horizon `2 * τg + ⌊6 * log n / log log n⌋ * τl` for `ntokensTo25Height`. -/
noncomputable def twoPhaseRound (τg τl : ℕ) (n : ℝ) : ℕ :=
  2 * τg + Nat.floor (6 * Real.log n / Real.log (Real.log n)) * τl

theorem twoPhaseRound_def (τg τl : ℕ) (n : ℝ) :
    twoPhaseRound τg τl n = 2 * τg + Nat.floor (6 * Real.log n / Real.log (Real.log n)) * τl :=
  by rfl

private lemma phase1_add_phase2_le_twoPhaseRound {n : ℝ} (hn : 10 ^ 14 ≤ Real.log n) :
    let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
    let r₂ := (Real.log n)⁻¹ + 2 / Real.log n ^ 4
    let ℓ₂ := Nat.ceil (4 * Real.log n / (-Real.log r₂))
    ℓ₁ + ℓ₂ ≤ Nat.floor (6 * Real.log n / Real.log (Real.log n)) := by
  intro ℓ₁ r₂ ℓ₂
  have hx_pos : 0 < Real.log n := by linarith [hn]
  have hll28 := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hr2_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hr2_eq : r₂ = (Real.log n)⁻¹ * (1 + 2 / Real.log n ^ 3) := by
    dsimp only [r₂]; field_simp [hx_pos.ne']
  have hlog_err : Real.log (1 + 2 / Real.log n ^ 3) ≤ 2 / Real.log n ^ 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have herr_lt : 2 / Real.log n ^ 3 ≤ (1 / 10 : ℝ) * Real.log (Real.log n) := by
    have h100 : (100 : ℝ) ≤ Real.log n := by linarith [hn]
    have h1 : (2 : ℝ) / Real.log n ^ 3 ≤ 1 / 10000 := by
      have hp : (20000 : ℝ) ≤ Real.log n ^ 3 :=
        (by norm_num : (20000 : ℝ) ≤ 100 ^ 3).trans (pow_le_pow_left₀ (by norm_num) h100 3)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hneg_log : (9 / 10 : ℝ) * Real.log (Real.log n) ≤ -Real.log r₂ := by
    rw [hr2_eq, Real.log_mul (inv_ne_zero hx_pos.ne') (by positivity), Real.log_inv]
    linarith
  have hneg_log_pos : 0 < -Real.log r₂ := by linarith
  let q := Real.log n / Real.log (Real.log n)
  have hceil1 : (ℓ₁ : ℝ) < q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil2 : (ℓ₂ : ℝ) < 4 * Real.log n / (-Real.log r₂) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiv2 : 4 * Real.log n / (-Real.log r₂) ≤ (40 / 9 : ℝ) * q := by
    calc 4 * Real.log n / (-Real.log r₂)
        ≤ 4 * Real.log n / ((9 / 10 : ℝ) * Real.log (Real.log n)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hneg_log
      _ = (40 / 9 : ℝ) * q := by dsimp [q]; ring
  have hsq := real_log_sq_le_of_le hn
  have hbig : (4 : ℝ) ≤ (5 / 9 : ℝ) * q := by
    have h1 : (10 ^ 6 / 2 : ℝ) * Real.log (Real.log n) ≤ q := by
      dsimp only [q]
      rw [le_div_iff₀ hll_pos]
      nlinarith [show Real.log (Real.log n) * Real.log (Real.log n) =
        Real.log (Real.log n) ^ 2 by ring]
    linarith
  refine Nat.le_floor ?_
  push_cast
  rw [mul_div_assoc]
  change (ℓ₁ : ℝ) + (ℓ₂ : ℝ) ≤ 6 * q
  linarith

/-- Proposition 2 (`Camera-Ready-arXiv-long.tex:1349-1360`) for `standardRun`: reduces max load from
at most `(L - ε) * n` tokens to at most `L + 1` within `twoPhaseRound τg τl n` rounds. -/
theorem ntokensTo25Height_standard {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {sCoins : ℕ → Sym2 V → Ω → Bool} (hs : IsFairStandardCoinProcess M sCoins P)
    (x₀ : V → ℕ) (L : ℕ) (hL_pos : 1 ≤ L)
    (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad x₀ ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | ∀ w : V, standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (twoPhaseRound τg τl n) w ≤ L + 1} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 2 / n ^ 2 := by
  intro n
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hx_pos : 0 < Real.log n := by linarith [hn]
  let ℓ₁ := Nat.ceil (Real.log n / Real.log (Real.log n))
  let t₁ := τg + ℓ₁ * τl
  let ε₂ : ℝ := 1 - (Real.log n)⁻¹
  let r₂ : ℝ := 1 - ε₂ + 2 / Real.log n ^ 4
  let ℓ₂ := Nat.ceil (4 * Real.log n / (-Real.log r₂))
  let t₂ := τg + ℓ₂ * τl
  have hℓ_sum : ℓ₁ + ℓ₂ ≤ Nat.floor (6 * Real.log n / Real.log (Real.log n)) := by
    have hr2 : r₂ = (Real.log n)⁻¹ + 2 / Real.log n ^ 4 := by
      dsimp only [r₂, ε₂]; ring
    dsimp only [ℓ₁, ℓ₂]
    rw [hr2]
    exact phase1_add_phase2_le_twoPhaseRound hn
  have ht_le : t₁ + t₂ ≤ twoPhaseRound τg τl n := by
    rw [twoPhaseRound_def]
    calc t₁ + t₂ = 2 * τg + (ℓ₁ + ℓ₂) * τl := by dsimp only [t₁, t₂]; ring
      _ ≤ 2 * τg + Nat.floor (6 * Real.log n / Real.log (Real.log n)) * τl :=
        Nat.add_le_add_left (Nat.mul_le_mul_right τl hℓ_sum) _
  let dt := twoPhaseRound τg τl n - t₁
  have hdt_add : t₁ + dt = twoPhaseRound τg τl n :=
    Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) ht_le)
  have ht₂_le_dt : t₂ ≤ dt := by omega
  let A : (V → ℕ) → Prop := fun y ↦ ∑ w : V, max ((y w : ℝ) - (L : ℝ)) 0 ≤ n / Real.log n
  let B : (V → ℕ) → Prop := fun y ↦ ∀ w : V, y w ≤ L + 1
  have hphase1 := rmLemmaPhaseOne_standard_tight hM hs x₀ L hL_pos hL_le hε_ge havg hn
  dsimp only at hphase1
  have hstep : ∀ y : V → ℕ, A y →
      ∀ {M' : ℕ → Ω → Subgraph G} {sCoins' : ℕ → Sym2 V → Ω → Bool}
        (hM' : IsGoodMatchingSeq M' τg τl P), IsFairStandardCoinProcess M' sCoins' P →
        1 - 1 / n ^ 2 ≤ P.real {ω | B (standardRun (fun s ↦ M' s ω)
          (fun s ↦ ((isGoodMatchingSeq_iff M' τg τl P).mp hM').2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) y dt)} := fun y hy M' sCoins' hM' hs' ↦ by
    have hM'r := (isGoodMatchingSeq_iff M' τg τl P).mp hM'
    let yHat : V → ℕ := fun w ↦ y w - L
    have hyHat_sum : ∑ w : V, (yHat w : ℝ) ≤ n / Real.log n := by
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hy
      by_cases hw : L ≤ y w
      · rw [show yHat w = y w - L from rfl, Nat.cast_sub hw,
          max_eq_left (sub_nonneg.mpr (by exact_mod_cast hw))]
      · have hlt : y w ≤ L := Nat.le_of_not_ge hw
        rw [show yHat w = y w - L from rfl, Nat.sub_eq_zero_of_le hlt, Nat.cast_zero,
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast hlt))]
    have hyHat_avg : avgLoad yHat ≤ 1 - ε₂ := by
      rw [avgLoad_def, show 1 - ε₂ = (Real.log n)⁻¹ from by dsimp only [ε₂]; ring]
      exact (div_le_iff₀ hn_pos).mpr (hyHat_sum.trans_eq (by rw [div_eq_inv_mul]))
    have hε₂_gt : 1 / 2 < ε₂ := by
      dsimp only [ε₂]
      have h2lt : (2 : ℝ) < Real.log n := by linarith [hn]
      have hinv : (Real.log n)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2lt
      linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    have hε₂_lt : ε₂ < 1 := by
      dsimp only [ε₂]
      linarith [inv_pos.mpr hx_pos]
    have hphase2 := rmLemmaPhaseTwo_standard hM' hs' yHat hε₂_gt hε₂_lt hyHat_avg hn
    refine hphase2.trans (measureReal_mono (fun ω hω w ↦ ?_) (measure_ne_top P _))
    have hsub := standardRun_sub_posPart_le (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
      (fun s e ↦ sCoins' s e ω) y L t₂
    have hle_t2 : ∀ v : V, standardRun (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
        (fun s e ↦ sCoins' s e ω) y t₂ v ≤ L + 1 := fun v ↦ by
      have h1 := hsub v
      have h2 : standardRun (fun s ↦ M' s ω) (fun s ↦ hM'r.2.2.1 s ω)
          (fun s e ↦ sCoins' s e ω) yHat t₂ v ≤ 1 := hω v
      dsimp only [yHat] at h2
      omega
    obtain ⟨δt, hδt⟩ := Nat.exists_eq_add_of_le ht₂_le_dt
    rw [hδt, standardRun_add]
    exact standardRun_le_const _ _ _ hle_t2 δt w
  have hcomp := prob_standardRun_add_sub_ge_of_shift hM hs x₀ t₁ dt A B
    (sub_le_self 1 (by positivity)) hstep
  rw [hdt_add] at hcomp
  have hphase1' : P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁)} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 1 / n ^ 2 := hphase1
  have hcomp' : P.real {ω | A (standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ t₁)} - (1 - (1 - 1 / n ^ 2)) ≤
      P.real {ω | ∀ w : V, standardRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e ↦ sCoins s e ω) x₀ (twoPhaseRound τg τl n) w ≤ L + 1} := hcomp
  linarith [hphase1', hcomp', show 1 / n ^ 2 + 1 / n ^ 2 = 2 / n ^ 2 by ring]

/-- Proposition 2 (`Camera-Ready-arXiv-long.tex:1349-1360`) for `hsRun`. -/
theorem ntokensTo25Height_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (L : ℕ) (hL_pos : 1 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (Fintype.card V : ℝ) ^ 7)
    {ε : ℝ} (hε_ge : 4 / Real.log (Fintype.card V : ℝ) ^ 4 ≤ ε)
    (havg : avgLoad cfg₀.load ≤ (L : ℝ) - ε)
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    P.real {ω | ∀ w : V, (hsRun (fun s ↦ M s ω)
        (fun s ↦ ((isGoodMatchingSeq_iff M τg τl P).mp hM).2.2.1 s ω)
        (fun s e h ↦ coins s e h ω) cfg₀ (twoPhaseRound τg τl n)).load w ≤ L + 1} ≥
      1 - Real.exp (-(ε / (2 * (L : ℝ))) * (Real.log n / Real.log (Real.log n)) +
        8 * Real.log (Real.log n)) - 2 / n ^ 2 := by
  have hMr := (isGoodMatchingSeq_iff M τg τl P).mp hM
  have hs := isFairStandardCoinProcess_coupled M hMr.2.2.1 hMr.2.2.2 coins cfg₀ hc
  have hstd := ntokensTo25Height_standard hM hs cfg₀.load L hL_pos hL_le hε_ge havg hn
  refine hstd.trans_eq (congrArg P.real (Set.ext fun ω ↦ ?_))
  simp only [Set.mem_ofPred_eq,
    hsRun_load_eq_standardRun_coupled M hMr.2.2.1 coins hvalid ω
      (twoPhaseRound τg τl (Fintype.card V : ℝ))]

end PhaseOneAndPhaseTwo

end Papers.arxiv_2510_15473

