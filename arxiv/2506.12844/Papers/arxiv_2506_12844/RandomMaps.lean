module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12844.Defs
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Random Regular-Indegree Maps and Exact Step-Count Laws

This module develops the exact combinatorial and probabilistic foundations for the uniform random
regular-indegree map space $\mathcal{F}_n^d$ and the parallel Pollard rho sample space
$\Omega = \prod_{i=1}^M (\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$ studied in
Finn Rudolph, *Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`),
Sections 1.2, 2, and 4.

## Main declarations

* `Papers.«arxiv-2506.12844».regularIndegreeFns_nonempty`,
  `Papers.«arxiv-2506.12844».nonempty_regularIndegreeMap`,
  `Papers.«arxiv-2506.12844».nonempty_machineState`,
  `Papers.«arxiv-2506.12844».nonempty_sampleSpace`,
  `Papers.«arxiv-2506.12844».probMeasure_isProbabilityMeasure`: nonemptiness of $\mathcal{F}_n^d$,
  $\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^d$, and $\Omega$, and probability-measure status of
  the uniform measure `probMeasure M n d`.
* `Papers.«arxiv-2506.12844».card_regularIndegreeMap_mul_pow_factorial`,
  `Papers.«arxiv-2506.12844».card_regularIndegreeMap`: exact cardinality
  $\lvert\mathcal{F}_n^d\rvert = \binom{n}{n/d} \cdot \frac{n!}{(d!)^{n/d}}$.
* `Papers.«arxiv-2506.12844».one_le_rhoLength`,
  `Papers.«arxiv-2506.12844».rhoLength_le_div_add_one`,
  `Papers.«arxiv-2506.12844».rhoLength_bounds_of_mem_regularIndegreeFns`: deterministic bounds
  $1 \le \rho(f, x) \le n / d + 1$ for $f \in \mathcal{F}_n^d$.
* `Papers.«arxiv-2506.12844».exactStepSurvival`, `Papers.«arxiv-2506.12844».exactStepProb`,
  `Papers.«arxiv-2506.12844».exactStepProb_eq_survival_sub`,
  `Papers.«arxiv-2506.12844».exactStepProb_nonneg`,
  `Papers.«arxiv-2506.12844».sum_exactStepProb_eq_one`,
  `Papers.«arxiv-2506.12844».tsum_exactStepProb_eq_one`,
  `Papers.«arxiv-2506.12844».probMeasure_eq_pi`,
  `Papers.«arxiv-2506.12844».probMeasure_stepCount_ge_eq`,
  `Papers.«arxiv-2506.12844».probMeasure_stepCount_eq`,
  `Papers.«arxiv-2506.12844».probMeasure_stepCount_eq_zero_of_gt`: exact survival and point-mass
  step-count laws on $\Omega$.
* `Papers.«arxiv-2506.12844».probMeasure_forall_stepCount_eq`,
  `Papers.«arxiv-2506.12844».integral_minRunningTime_eq_sum_range`,
  `Papers.«arxiv-2506.12844».summable_stepProb_prod_min`,
  `Papers.«arxiv-2506.12844».integral_minRunningTime_eq_tsum`: coordinate independence of step
  counts and exact expectation decomposition of `minRunningTime`.
* `Papers.«arxiv-2506.12844».probMeasure_stepCount_eq_of_indegree_one`,
  `Papers.«arxiv-2506.12844».integral_minRunningTime_of_indegree_one`,
  `Papers.«arxiv-2506.12844».probMeasure_stepCount_ne_brentPollardProb_four_two`,
  `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000`: exact
  boundary law for $d_i = 1$ and finite counterexamples to statement discrepancies in Sections 1.2,
  2, and 4.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 1.2 ($\mathcal{F}_n^d$, $\Omega$, uniform probability measure $P$, orbit length bounds):
    `regularIndegreeFns_nonempty`, `probMeasure_isProbabilityMeasure`, `card_regularIndegreeMap`,
    `rhoLength_bounds_of_mem_regularIndegreeFns`.
  * Section 2, `\label{eq:expectation-expr}`: `probMeasure_forall_stepCount_eq`,
    `integral_minRunningTime_eq_sum_range`, `integral_minRunningTime_eq_tsum`.
  * Section 2, `\label{eq:collision-probability}`: `exactStepProb`, `probMeasure_stepCount_eq`,
    `probMeasure_stepCount_ne_brentPollardProb_four_two`.
  * Section 4, `\label{eq:P-Q-diff-bound-triv}`:
    `abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000`.

## Formalization notes

* **Indegree $d_i = 1$ (Sections 1.2 and 2)**: under the standing assumption
  $d_i \in \mathbb{N}_{\ge 1}$ with $d_i \mid n$, taking $d_i = 1$ yields bijective maps on
  $\mathbb{Z}/n\mathbb{Z}$ with uniform step-count law $P(S_i = s) = 1 / n$ on $1 \le s \le n$ and
  $\lambda_0 (n + 1) / 2$ (`probMeasure_stepCount_eq_of_indegree_one`,
  `integral_minRunningTime_of_indegree_one`), whereas the asymptotic formula in Section 1.2 divides
  by $d_i - 1$ and requires $d_i \ge 2$.
* **Equation `(2.2)` (`\label{eq:collision-probability}`)**: the Brent–Pollard kernel
  $\frac{s}{q_i}\prod_{j=0}^{s-1}(1 - j / q_i)$ is an asymptotic approximation rather than an exact
  equality on $\Omega$; at $M = 1, n = 4, d_0 = 2, s = 2$, $P(S_0 = 2) = 5 / 12$ while the kernel
  gives $3 / 8$ (`probMeasure_stepCount_ne_brentPollardProb_four_two`). The exact law on $\Omega$ is
  given by `exactStepProb` (`probMeasure_stepCount_eq`).
* **Lemma `3(b)` (`\label{eq:P-Q-diff-bound-triv}`)**: the claimed bound
  $\lvert Q_{q_i}(s) - P(S_i = s)\rvert \le \frac{s}{q_i} e^{-(s - 1) s / (2 q_i)}$ fails for the
  exact law on $\Omega$ at $M = 1, n = 2000, d_0 = 1000, s = 3$
  (`abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000`).
-/

@[expose] public section

namespace Papers.arxiv_2506_12844

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat Topology

/-! ### 1. Combinatorial Structure and Cardinality of `RegularIndegreeMap` -/

private lemma card_finset_preimage_eq_ncard {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (y : β) :
    #{x : α | f x = y} = Set.ncard (f ⁻¹' {y}) := by
  have hsub : ((Finset.univ.filter (fun x : α ↦ f x = y) : Finset α) : Set α) = f ⁻¹' {y} := by
    ext x; simp
  rw [← Set.ncard_coe_finset, hsub]

private lemma card_filter_split_compl {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) (y : β) :
    #{x : α | f x = y} = #{x ∈ A | f x = y} + #{x : {z : α // z ∉ A} | f x.1 = y} := by
  have hpart : #{x : α | f x = y} =
      #{x ∈ A | f x = y} + #{x ∈ Finset.univ \ A | f x = y} := by
    rw [← Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hpart]; congr 1
  refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2⟩)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x hx ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩,
      (Finset.mem_filter.mp hx).2⟩, rfl⟩)

private lemma card_fixedProfileMaps_aux {β : Type*} [Fintype β] [DecidableEq β] :
    ∀ (s : Finset β) (k : ℕ) (v : β → ℕ),
      (∀ y ∉ s, v y = 0) → ∑ y ∈ s, v y = k →
      #{f : Fin k → β | ∀ y : β, #{x : Fin k | f x = y} = v y} = Nat.multinomial s v := by
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    intro k v hv0 hsum
    rw [Finset.sum_empty] at hsum; subst hsum; rw [Nat.multinomial_empty]
    have huniq : ({f : Fin 0 → β | ∀ y : β, #{x : Fin 0 | f x = y} = v y} :
        Finset (Fin 0 → β)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x,
        fun _ y ↦ by rw [hv0 y (Finset.notMem_empty y)]; simp⟩
    rw [huniq, Finset.card_singleton]
  | cons b s hbs ih =>
    intro k v hv0 hsum
    rw [Finset.sum_cons] at hsum; rw [Nat.multinomial_cons]
    let fibMap : (Fin k → β) → Finset (Fin k) := fun f ↦ {x : Fin k | f x = b}
    have hmaps : ∀ f ∈ ({f : Fin k → β | ∀ y : β, #{x : Fin k | f x = y} = v y} :
        Finset (Fin k → β)),
        fibMap f ∈ (Finset.univ : Finset (Fin k)).powersetCard (v b) := fun f hf ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2 b⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_card : ∀ A ∈ (Finset.univ : Finset (Fin k)).powersetCard (v b),
        #{f : Fin k → β | (∀ y : β, #{x : Fin k | f x = y} = v y) ∧ fibMap f = A} =
          Nat.multinomial s v := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      let v' : β → ℕ := Function.update v b 0
      have hv'0 : ∀ y ∉ s, v' y = 0 := fun y hy ↦ by
        by_cases hyb : y = b
        · simp [v', hyb]
        · simp [v', hyb, hv0 y (by simp [hyb, hy])]
      have hcard_compl : Fintype.card {x : Fin k // x ∉ A} = ∑ y ∈ s, v y := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA.2, ← hsum,
          Nat.add_sub_cancel_left]
      let eY : {x : Fin k // x ∉ A} ≃ Fin (∑ y ∈ s, v y) :=
        Fintype.equivFinOfCardEq hcard_compl
      have hcongr_v : ∀ y ∈ s, v' y = v y := fun y hy ↦ by
        have hyb : y ≠ b := fun h ↦ hbs (h ▸ hy)
        exact Function.update_of_ne hyb 0 v
      rw [← Nat.multinomial_congr hcongr_v, ← ih (∑ y ∈ s, v y) v' hv'0
        (Finset.sum_congr rfl hcongr_v)]
      refine Finset.card_bij (fun (f : Fin k → β) _ i ↦ f (eY.symm i).1)
        (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun g hg ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        intro y
        by_cases hyb : y = b
        · simp only [hyb, v', Function.update_self, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
          intro i hfi
          have hxA : (eY.symm i).1 ∈ fibMap f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
          rw [hf.2] at hxA
          exact (eY.symm i).2 hxA
        · simp only [v', Function.update_of_ne hyb]; rw [← hf.1 y]
          refine Finset.card_bij (fun i _ ↦ (eY.symm i).1) (fun _ hi ↦ by simpa using hi)
            (fun _ _ _ _ h ↦ eY.symm.injective (Subtype.ext h)) (fun x hx ↦ ?_)
          have hx' : f x = y := (Finset.mem_filter.mp hx).2
          have hxnotA : x ∉ A := fun hxA ↦
            hyb (hx'.symm.trans (Finset.mem_filter.mp (hf.2.symm ▸ hxA : x ∈ fibMap f)).2)
          exact ⟨eY ⟨x, hxnotA⟩, by simp [hx'], by simp⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        funext x
        by_cases hxA : x ∈ A
        · rw [(Finset.mem_filter.mp (hf₁.2.symm ▸ hxA : x ∈ fibMap f₁)).2,
            (Finset.mem_filter.mp (hf₂.2.symm ▸ hxA : x ∈ fibMap f₂)).2]
        · simpa using congrFun heq (eY ⟨x, hxA⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        let f : Fin k → β := fun x ↦ if hx : x ∈ A then b else g (eY ⟨x, hx⟩)
        have hfib : fibMap f = A := by
          ext x
          simp only [fibMap, Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with hx
          · simp [hx]
          · refine ⟨fun hgb ↦ False.elim ?_, fun hxA ↦ absurd hxA hx⟩
            have h0 := hg b
            simp only [v', Function.update_self, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left] at h0
            exact h0 hgb
        refine ⟨f, ⟨fun y ↦ ?_, hfib⟩, funext fun i ↦ by simp [f, (eY.symm i).2]⟩
        by_cases hyb : y = b
        · rw [hyb]; change #(fibMap f) = v b; rw [hfib, hA.2]
        · have hgy : #{x | g x = y} = v y := by simpa [v', hyb] using hg y
          rw [← hgy]
          refine Finset.card_bij (fun x hx ↦ eY ⟨x, fun hxA ↦ hyb (by
              have := (Finset.mem_filter.mp hx).2; simp [f, hxA] at this; exact this.symm)⟩)
            (fun x hx ↦ by
              have hfx := (Finset.mem_filter.mp hx).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hfx ⊢
              split_ifs at hfx with hxA
              · exact absurd hfx.symm hyb
              · exact hfx)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (eY.injective h))
            (fun i hi ↦ ⟨(eY.symm i).1,
              by simp [f, (eY.symm i).2, (Finset.mem_filter.mp hi).2], by simp⟩)
    have hcongr : ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard (v b),
        #{f ∈ ({f : Fin k → β | ∀ y : β, #{x : Fin k | f x = y} = v y} :
          Finset (Fin k → β)) | fibMap f = A} =
        ∑ _A ∈ (Finset.univ : Finset (Fin k)).powersetCard (v b), Nat.multinomial s v :=
      Finset.sum_congr rfl fun A hA ↦ by rw [Finset.filter_filter]; exact hfib_card A hA
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      ← hsum, smul_eq_mul]

private lemma card_fixedProfileMaps {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (w : β → ℕ) (hw : ∑ y : β, w y = Fintype.card α) :
    #{f : α → β | ∀ y : β, #{x : α | f x = y} = w y} = Nat.multinomial Finset.univ w := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← card_fixedProfileMaps_aux Finset.univ (Fintype.card α) w
    (fun _ hy ↦ absurd (Finset.mem_univ _) hy) hw]
  refine Finset.card_bij (fun (f : α → β) _ i ↦ f (e.symm i))
    (fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ by
      rw [← (Finset.mem_filter.mp hf).2 y]
      exact Finset.card_bij (fun i _ ↦ e.symm i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, by simpa using hx, by simp⟩)⟩)
    (fun _ _ _ _ h ↦ funext fun x ↦ by simpa using congrFun h (e x))
    (fun g hg ↦ ⟨fun x ↦ g (e x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ by
      rw [← (Finset.mem_filter.mp hg).2 y]
      exact Finset.card_bij (fun x _ ↦ e x) (fun _ hx ↦ by simpa using hx)
        (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ⟨e.symm i, by simpa using hi, by simp⟩)⟩,
      funext fun i ↦ by simp⟩)

/-- Every modulus $n \ge 1$ and divisor $d \ge 1$ of $n$ admits at least one self-map in
$\mathcal{F}_n^d$. -/
theorem regularIndegreeFns_nonempty {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    (regularIndegreeFns n d).Nonempty := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  obtain ⟨m, hm⟩ := hdn
  have hm_le : m ≤ n := by
    have : 1 * m ≤ d * m := Nat.mul_le_mul_right m hd
    omega
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (ZMod n))) (by simpa [ZMod.card n] using hm_le)
  let w : ZMod n → ℕ := fun y ↦ if y ∈ S then d else 0
  have hw : ∑ y : ZMod n, w y = Fintype.card (ZMod n) := by
    simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      hS_card, ZMod.card n]
    rw [hm, Nat.mul_comm]
  have hpos : 0 < #{f : ZMod n → ZMod n | ∀ y : ZMod n, #{x : ZMod n | f x = y} = w y} := by
    rw [card_fixedProfileMaps w hw]; exact Nat.multinomial_pos _ _
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  refine ⟨f, mem_regularIndegreeFns_iff.mpr fun y ↦ ?_⟩
  rw [← card_finset_preimage_eq_ncard, (Finset.mem_filter.mp hf).2 y]
  by_cases hy : y ∈ S <;> simp [w, hy]

/-- Nonemptiness of the type carrier $\mathcal{F}_n^d$ for $1 \le n$, $1 \le d$, and $d \mid n$. -/
theorem nonempty_regularIndegreeMap {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    Nonempty (RegularIndegreeMap n d) :=
  let ⟨f, hf⟩ := regularIndegreeFns_nonempty hn hd hdn; ⟨⟨f, hf⟩⟩

/-- Nonemptiness of a single Pollard rho machine's state space $\mathbb{Z}/n\mathbb{Z} \times
\mathcal{F}_n^d$. -/
theorem nonempty_machineState {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    Nonempty (MachineState n d) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨g⟩ := nonempty_regularIndegreeMap hn hd hdn
  exact ⟨(0, g)⟩

/-- Nonemptiness of the $M$-machine product sample space $\Omega = \prod_{i=1}^M
(\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i})$. -/
theorem nonempty_sampleSpace {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) :
    Nonempty (SampleSpace M n d) :=
  ⟨fun i ↦ Classical.choice (nonempty_machineState hn (hd i).1 (hd i).2)⟩

/-- Under the standing hypotheses $1 \le n$ and $\forall i,\, 1 \le d_i \land d_i \mid n$, the
uniform measure $P$ on $\Omega$ is a genuine probability measure. -/
theorem probMeasure_isProbabilityMeasure {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) :
    IsProbabilityMeasure (probMeasure M n d) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : Nonempty (SampleSpace M n d) := nonempty_sampleSpace hn hd
  rw [probMeasure_def]; infer_instance

private lemma image_card_of_mem_regularIndegreeFns {n d : ℕ} [NeZero n] (hd : 1 ≤ d)
    {f : ZMod n → ZMod n} (hf : f ∈ regularIndegreeFns n d) :
    #(Finset.univ.image f) * d = n ∧
      ∀ y : ZMod n, Set.ncard (f ⁻¹' {y}) = if y ∈ Finset.univ.image f then d else 0 := by
  classical
  have hfib : ∀ y : ZMod n, Set.ncard (f ⁻¹' {y}) = if y ∈ Finset.univ.image f then d else 0 := by
    intro y
    rcases mem_regularIndegreeFns_iff.mp hf y with h0 | hd_eq
    · split_ifs with hy
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        rw [← card_finset_preimage_eq_ncard] at h0
        have hpos : 0 < #{z : ZMod n | f z = f x} := Finset.card_pos.mpr ⟨x, by simp⟩
        omega
      · exact h0
    · split_ifs with hy
      · exact hd_eq
      · rw [← card_finset_preimage_eq_ncard] at hd_eq
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{z : ZMod n | f z = y})
        exact absurd (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩) hy
  refine ⟨?_, hfib⟩
  have hsum : ∑ y : ZMod n, #{x : ZMod n | f x = y} = n := by
    simpa [ZMod.card n] using (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (fun x _ ↦ Finset.mem_univ (f x))).symm
  have hsum2 : ∑ y : ZMod n, #{x : ZMod n | f x = y} = #(Finset.univ.image f) * d := by
    calc
      ∑ y : ZMod n, #{x : ZMod n | f x = y}
        = ∑ y : ZMod n, if y ∈ Finset.univ.image f then d else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by rw [card_finset_preimage_eq_ncard, hfib y]
      _ = #(Finset.univ.image f) * d := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  omega

private lemma image_eq_of_fiber_card {n d : ℕ} [NeZero n] (hd : 1 ≤ d) {f : ZMod n → ZMod n}
    {S : Finset (ZMod n)}
    (hfib : ∀ y : ZMod n, #{x : ZMod n | f x = y} = if y ∈ S then d else 0) :
    Finset.univ.image f = S := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_contra hyS
    have h0 : #{z : ZMod n | f z = f x} = 0 := by simpa [hyS] using hfib (f x)
    have hpos : 0 < #{z : ZMod n | f z = f x} := Finset.card_pos.mpr ⟨x, by simp⟩
    omega
  · intro hyS
    have hd_eq : #{z : ZMod n | f z = y} = d := by simpa [hyS] using hfib y
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #{z : ZMod n | f z = y})
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩

/-- Clearing-denominators form of the exact cardinality of $\mathcal{F}_n^d$:
$\lvert\mathcal{F}_n^d\rvert \cdot (d!)^{n/d} = \binom{n}{n/d} \cdot n!$. -/
theorem card_regularIndegreeMap_mul_pow_factorial {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) :
    Nat.card (RegularIndegreeMap n d) * (d ! ^ (n / d)) = n.choose (n / d) * n ! := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  let m := n / d
  have hmd : m * d = n := Nat.div_mul_cancel hdn
  have hcard_eq : Nat.card (RegularIndegreeMap n d) =
      #{f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d} := by
    let e : RegularIndegreeMap n d ≃ {f : ZMod n → ZMod n // f ∈ regularIndegreeFns n d} :=
      { toFun := fun g ↦ ⟨g, g.mem_regularIndegreeFns⟩
        invFun := fun g ↦ ⟨g.1, g.2⟩
        left_inv := fun _ ↦ RegularIndegreeMap.ext fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_eq]
  let imgMap : (ZMod n → ZMod n) → Finset (ZMod n) := fun f ↦ Finset.univ.image f
  have hmaps : ∀ f ∈ ({f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d} :
      Finset (ZMod n → ZMod n)),
      imgMap f ∈ (Finset.univ : Finset (ZMod n)).powersetCard m := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Nat.eq_of_mul_eq_mul_right (by omega)
        ((image_card_of_mem_regularIndegreeFns hd (Finset.mem_filter.mp hf).2).1.trans hmd.symm)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  have hfib : ∀ S ∈ (Finset.univ : Finset (ZMod n)).powersetCard m,
      #{f ∈ ({f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d} : Finset (ZMod n → ZMod n)) |
        imgMap f = S} * (d ! ^ m) = n ! := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    let w : ZMod n → ℕ := fun y ↦ if y ∈ S then d else 0
    have hset_eq :
        ({f ∈ ({f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d} : Finset (ZMod n → ZMod n)) |
          imgMap f = S} : Finset (ZMod n → ZMod n)) =
        ({f : ZMod n → ZMod n | ∀ y : ZMod n, #{x : ZMod n | f x = y} = w y} :
          Finset (ZMod n → ZMod n)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, imgMap, w]
      refine ⟨fun ⟨hf, himg⟩ y ↦ ?_, fun hfw ↦ ⟨mem_regularIndegreeFns_iff.mpr fun y ↦ ?_,
        image_eq_of_fiber_card hd hfw⟩⟩
      · rw [card_finset_preimage_eq_ncard, ← himg]
        exact (image_card_of_mem_regularIndegreeFns hd hf).2 y
      · rw [← card_finset_preimage_eq_ncard, hfw y]; by_cases hy : y ∈ S <;> simp [hy]
    rw [hset_eq]
    have hw_sum : ∑ y : ZMod n, w y = Fintype.card (ZMod n) := by
      simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        hS.2, ZMod.card n, hmd]
    rw [card_fixedProfileMaps w hw_sum]
    have hprod : (∏ y : ZMod n, (w y)!) = d ! ^ m := by
      calc
        (∏ y : ZMod n, (w y)!) = ∏ y : ZMod n, if y ∈ S then d ! else 1 :=
          Finset.prod_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [w, hy]
        _ = d ! ^ m := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS.2]
    have hspec := Nat.multinomial_spec Finset.univ w
    rw [hprod, show ∑ y : ZMod n, w y = n by simpa [ZMod.card n] using hw_sum, mul_comm] at hspec
    exact hspec
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    ZMod.card n, smul_eq_mul]

/-- Exact cardinality formula for $\mathcal{F}_n^d$:
$\lvert\mathcal{F}_n^d\rvert = \binom{n}{n/d} \cdot \frac{n!}{(d!)^{n/d}}$. -/
theorem card_regularIndegreeMap {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    Nat.card (RegularIndegreeMap n d) = n.choose (n / d) * (n ! / (d ! ^ (n / d))) := by
  have hdvd : d ! ^ (n / d) ∣ n ! := by
    have _ : NeZero n := ⟨by omega⟩
    classical
    obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod n)))
      (n := n / d) (by rw [Finset.card_univ, ZMod.card n]; exact Nat.div_le_self n d)
    let w : ZMod n → ℕ := fun y ↦ if y ∈ S then d else 0
    have hspec := Nat.multinomial_spec Finset.univ w
    have hprod : (∏ y : ZMod n, (w y)!) = d ! ^ (n / d) := by
      calc
        (∏ y : ZMod n, (w y)!) = ∏ y : ZMod n, if y ∈ S then d ! else 1 :=
          Finset.prod_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [w, hy]
        _ = d ! ^ (n / d) := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS_card]
    have hsum : (∑ y : ZMod n, w y) = n := by
      simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hS_card]
      exact Nat.div_mul_cancel hdn
    rw [hprod, hsum] at hspec
    exact ⟨Nat.multinomial Finset.univ w, hspec.symm⟩
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (Nat.factorial_pos d))
    ((card_regularIndegreeMap_mul_pow_factorial hn hd hdn).trans
      (by rw [mul_assoc, Nat.div_mul_cancel hdvd]))

/-- On any finite type, the rho length $\rho(f, x)$ is at least $1$ since $f^0(x) = x$ belongs to
the forward orbit. -/
theorem one_le_rhoLength {α : Type*} [Finite α] (f : α → α) (x : α) :
    1 ≤ rhoLength f x := by
  rw [rhoLength_def]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, ⟨0, rfl⟩⟩

/-- Every $f \in \mathcal{F}_n^d$ and $x \in \mathbb{Z}/n\mathbb{Z}$ satisfies
$\rho(f, x) \le n / d + 1$ whenever $1 \le n$, $1 \le d$, and $d \mid n$. -/
theorem rhoLength_le_div_add_one {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n)
    {f : ZMod n → ZMod n} (hf : f ∈ regularIndegreeFns n d) (x : ZMod n) :
    rhoLength f x ≤ n / d + 1 := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  have hsub : Set.range (fun j : ℕ ↦ f^[j] x) ⊆ insert x (Set.range f) := by
    rintro _ ⟨j, rfl⟩
    cases j with
    | zero => exact Set.mem_insert x _
    | succ j =>
      change f^[j + 1] x ∈ insert x (Set.range f)
      rw [Function.iterate_succ_apply']
      exact Set.mem_insert_of_mem x ⟨f^[j] x, rfl⟩
  have hle1 : rhoLength f x ≤ Set.ncard (insert x (Set.range f)) := by
    rw [rhoLength_def]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 := Set.ncard_insert_le x (Set.range f)
  have hrange_eq : ((Finset.univ.image f : Finset (ZMod n)) : Set (ZMod n)) = Set.range f := by
    ext y; simp
  have hrange_card : Set.ncard (Set.range f) = n / d := by
    rw [← hrange_eq, Set.ncard_coe_finset]
    exact Nat.eq_of_mul_eq_mul_right (by omega)
      ((image_card_of_mem_regularIndegreeFns hd hf).1.trans (Nat.div_mul_cancel hdn).symm)
  omega

/-- Combined lower and upper bounds $1 \le \rho(f, x) \le n / d + 1$ for $f \in \mathcal{F}_n^d$. -/
theorem rhoLength_bounds_of_mem_regularIndegreeFns {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) {f : ZMod n → ZMod n} (hf : f ∈ regularIndegreeFns n d) (x : ZMod n) :
    1 ≤ rhoLength f x ∧ rhoLength f x ≤ n / d + 1 := by
  have _ : NeZero n := ⟨by omega⟩
  exact ⟨one_le_rhoLength f x, rhoLength_le_div_add_one hn hd hdn hf x⟩

/-! ### 2. Exact Path-Counting and Probability Law of `stepCount` -/

private lemma s_le_rhoLength_iff_injOn_fin {α : Type*} [Finite α] (f : α → α) (x : α) (s : ℕ) :
    s ≤ rhoLength f x ↔ Function.Injective (fun i : Fin s ↦ f^[i.1] x) := by
  classical
  cases nonempty_fintype α
  constructor
  · intro hs
    by_contra hnot_inj
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot_inj
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm hne.symm (by omega)
    let p := j.1 - i.1
    have hloop : ∀ r : ℕ, f^[i.1 + r] x = f^[i.1 + r % p] x := fun r ↦ by
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr : r < p
        · rw [Nat.mod_eq_of_lt hr]
        · have h1 : f^[i.1 + r] x = f^[r - p] (f^[j.1] x) := by
            rw [show i.1 + r = (r - p) + j.1 by omega, Function.iterate_add_apply]
          have h2 : f^[i.1 + (r - p)] x = f^[r - p] (f^[i.1] x) := by
            rw [Nat.add_comm i.1 (r - p), Function.iterate_add_apply]
          rw [h1, ← hij, ← h2, ih (r - p) (by omega), Nat.mod_eq_sub_mod (le_of_not_gt hr)]
    have hsub : Set.range (fun k : ℕ ↦ f^[k] x) ⊆
        (Finset.range j.1).image (fun k : ℕ ↦ f^[k] x) := by
      rintro _ ⟨k, rfl⟩
      rw [Finset.mem_coe, Finset.mem_image]
      by_cases hk : k < i.1
      · exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · exact ⟨i.1 + (k - i.1) % p,
          Finset.mem_range.mpr (by have := Nat.mod_lt (k - i.1) (by omega : 0 < p); omega),
          by simpa [show i.1 + (k - i.1) = k by omega] using (hloop (k - i.1)).symm⟩
    have hcard_le : rhoLength f x ≤ j.1 := by
      rw [rhoLength_def]
      calc
        Set.ncard (Set.range fun k : ℕ ↦ f^[k] x)
          ≤ Set.ncard (((Finset.range j.1).image fun k : ℕ ↦ f^[k] x : Finset α) : Set α) :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = #((Finset.range j.1).image fun k : ℕ ↦ f^[k] x) := Set.ncard_coe_finset _
        _ ≤ #(Finset.range j.1) := Finset.card_image_le
        _ = j.1 := Finset.card_range j.1
    omega
  · intro hinj
    rw [rhoLength_def, ← Nat.card_coe_set_eq]
    let emb : Fin s ↪ Set.range (fun k : ℕ ↦ f^[k] x) :=
      ⟨fun i ↦ ⟨f^[i.1] x, ⟨i.1, rfl⟩⟩, fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
    have hle := Nat.card_le_card_of_injective emb emb.injective
    rwa [Nat.card_fin] at hle

private lemma card_maps_extending_path_fiber {n d k : ℕ} [NeZero n] (hd : 1 ≤ d) (hdn : d ∣ n)
    (hk : k ≤ n / d) (u : Fin (k + 1) ↪ ZMod n)
    (S' : Finset (ZMod n))
    (hS' : S' ∈ (Finset.univ \ Finset.univ.image (fun j : Fin k ↦ u j.succ)).powersetCard
      (n / d - k)) :
    Set.ncard {f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
        ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧
        Finset.univ.image f \ Finset.univ.image (fun j : Fin k ↦ u j.succ) = S'} *
      ((d - 1)! ^ k * d ! ^ (n / d - k)) = (n - k)! := by
  classical
  let m := n / d
  have hmd : m * d = n := Nat.div_mul_cancel hdn
  have hinjA : Function.Injective (fun j : Fin k ↦ u j.castSucc) :=
    fun _ _ h ↦ Fin.castSucc_inj.mp (u.injective h)
  have hinjB : Function.Injective (fun j : Fin k ↦ u j.succ) :=
    fun _ _ h ↦ Fin.succ_inj.mp (u.injective h)
  let A : Finset (ZMod n) := Finset.univ.image (fun j : Fin k ↦ u j.castSucc)
  let B : Finset (ZMod n) := Finset.univ.image (fun j : Fin k ↦ u j.succ)
  have hcardA : #A = k := by simp [A, Finset.card_image_of_injective _ hinjA]
  have hcardB : #B = k := by simp [B, Finset.card_image_of_injective _ hinjB]
  rw [Finset.mem_powersetCard] at hS'
  have hdisj : Disjoint B S' := Disjoint.mono_right hS'.1 disjoint_sdiff_self_right
  let Y := {x : ZMod n // x ∉ A}
  have hcardY : Fintype.card Y = n - k := by
    rw [Fintype.card_subtype_compl, ZMod.card n, Fintype.card_coe, hcardA]
  let w : ZMod n → ℕ := fun y ↦ if y ∈ B then d - 1 else if y ∈ S' then d else 0
  have hfA_count : ∀ (f : ZMod n → ZMod n), (∀ j : Fin k, f (u j.castSucc) = u j.succ) →
      ∀ y : ZMod n, #{x ∈ A | f x = y} = if y ∈ B then 1 else 0 := fun f hfpath y ↦ by
    by_cases hyB : y ∈ B
    · simp only [hyB, ↓reduceIte]
      obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin k, u j₀.succ = y := by simpa [B] using hyB
      have hsing : ({x ∈ A | f x = u j₀.succ} : Finset (ZMod n)) = {u j₀.castSucc} := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨⟨j, hj⟩, hfx⟩ ↦ by
            have hj' : j = j₀ := hinjB (by dsimp only; rw [← hfpath j, hj, hfx])
            rw [← hj, hj'],
          fun h ↦ h ▸ ⟨⟨j₀, rfl⟩, hfpath j₀⟩⟩
      rw [hsing, Finset.card_singleton]
    · simp only [hyB, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxA hfx
      obtain ⟨j, rfl⟩ : ∃ j : Fin k, u j.castSucc = x := by simpa [A] using hxA
      exact hyB (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (hfpath j).symm.trans hfx⟩)
  have hw_sum : ∑ y : ZMod n, w y = Fintype.card Y := by
    have hunion : ∑ y : ZMod n, w y = ∑ y ∈ B ∪ S', w y :=
      (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ by
        rw [Finset.mem_union, not_or] at hy; simp [w, hy.1, hy.2]).symm
    have hsumB : ∑ y ∈ B, w y = k * (d - 1) := by
      calc ∑ y ∈ B, w y = ∑ _y ∈ B, (d - 1) := Finset.sum_congr rfl fun y hy ↦ by simp [w, hy]
        _ = k * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, hcardB]
    have hsumS : ∑ y ∈ S', w y = (m - k) * d := by
      calc ∑ y ∈ S', w y = ∑ _y ∈ S', d :=
          Finset.sum_congr rfl fun y hy ↦ by simp [w, Finset.disjoint_right.mp hdisj hy, hy]
        _ = (m - k) * d := by rw [Finset.sum_const, smul_eq_mul, hS'.2]
    rw [hunion, Finset.sum_union hdisj, hsumB, hsumS, hcardY, Nat.mul_sub_one, Nat.sub_mul]
    have hkd_le : k * d ≤ m * d := Nat.mul_le_mul_right d hk
    have hk_le_kd : k ≤ k * d := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hncard_fib : Set.ncard {f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
      ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧ Finset.univ.image f \ B = S'} =
      #{f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
      ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧ Finset.univ.image f \ B = S'} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext f; simp
  have hbij : #{f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
        ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧ Finset.univ.image f \ B = S'} =
      #{g : Y → ZMod n | ∀ y : ZMod n, #{x : Y | g x = y} = w y} := by
    refine Finset.card_bij (fun (f : ZMod n → ZMod n) _ (x : Y) ↦ f x.1)
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun g hg ↦ ?_)
    · have hf' := (Finset.mem_filter.mp hf).2
      have hsubB : B ⊆ Finset.univ.image f := fun y hy ↦ by
        obtain ⟨j, rfl⟩ : ∃ j : Fin k, u j.succ = y := by simpa [B] using hy
        exact Finset.mem_image.mpr ⟨u j.castSucc, Finset.mem_univ _, hf'.1.2 j⟩
      have himg_eq : Finset.univ.image f = B ∪ S' := by
        rw [← hf'.2, Finset.union_sdiff_of_subset hsubB]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y ↦ ?_⟩
      have htot : #{x : ZMod n | f x = y} = #{x ∈ A | f x = y} + #{x : Y | f x.1 = y} :=
        card_filter_split_compl A f y
      have hfib_tot := (image_card_of_mem_regularIndegreeFns hd hf'.1.1).2 y
      rw [← card_finset_preimage_eq_ncard, himg_eq] at hfib_tot
      rw [hfib_tot, hfA_count f hf'.1.2 y] at htot
      by_cases hyB : y ∈ B
      · simp only [hyB, Finset.mem_union_left _ hyB, ↓reduceIte, w] at htot ⊢; omega
      · by_cases hyS' : y ∈ S'
        · simp only [hyB, hyS', Finset.mem_union_right _ hyS', ↓reduceIte, w] at htot ⊢; omega
        · have hyBS : y ∉ B ∪ S' := by simp [hyB, hyS']
          simp only [hyB, hyS', hyBS, ↓reduceIte, w] at htot ⊢; omega
    · funext x
      by_cases hxA : x ∈ A
      · obtain ⟨j, rfl⟩ : ∃ j : Fin k, u j.castSucc = x := by simpa [A] using hxA
        rw [(Finset.mem_filter.mp hf₁).2.1.2 j, (Finset.mem_filter.mp hf₂).2.1.2 j]
      · exact congrFun heq ⟨x, hxA⟩
    · have hg' := (Finset.mem_filter.mp hg).2
      have hex_j : ∀ x ∈ A, ∃ j : Fin k, u j.castSucc = x := fun x hx ↦ by simpa [A] using hx
      let f : ZMod n → ZMod n := fun x ↦
        if hx : x ∈ A then u (Classical.choose (hex_j x hx)).succ else g ⟨x, hx⟩
      have hfpath : ∀ j : Fin k, f (u j.castSucc) = u j.succ := fun j ↦ by
        have hxA : u j.castSucc ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        have hj_eq : Classical.choose (hex_j (u j.castSucc) hxA) = j :=
          hinjA (Classical.choose_spec (hex_j (u j.castSucc) hxA))
        simp only [f, dite_eq_left hxA, hj_eq]
      have htot : ∀ y : ZMod n, #{x : ZMod n | f x = y} = if y ∈ B ∪ S' then d else 0 := fun y ↦ by
        have hpart := card_filter_split_compl A f y
        have hcompl : #{x : Y | f x.1 = y} = #{x : Y | g x = y} := by
          congr 1; ext x; simp [f, x.2]
        rw [hcompl, hfA_count f hfpath y, hg' y] at hpart; rw [hpart]
        by_cases hyB : y ∈ B
        · simp only [hyB, Finset.mem_union_left _ hyB, ↓reduceIte, w]; omega
        · by_cases hyS' : y ∈ S'
          · simp only [hyB, hyS', Finset.mem_union_right _ hyS', ↓reduceIte, w, zero_add]
          · have hyBS : y ∉ B ∪ S' := by simp [hyB, hyS']
            simp only [hyB, hyS', hyBS, ↓reduceIte, w, zero_add]
      have hf_reg : f ∈ regularIndegreeFns n d := mem_regularIndegreeFns_iff.mpr fun y ↦ by
        rw [← card_finset_preimage_eq_ncard, htot y]
        by_cases hy : y ∈ B ∪ S' <;> simp [hy]
      have hextra : Finset.univ.image f \ B = S' := by
        rw [image_eq_of_fiber_card hd htot]; exact Finset.union_sdiff_cancel_left hdisj
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, ⟨hf_reg, hfpath⟩, hextra⟩,
        funext fun x ↦ by simp [f, x.2]⟩
  rw [show Set.ncard {f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
      ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧
      Finset.univ.image f \ Finset.univ.image (fun j : Fin k ↦ u j.succ) = S'} =
      Set.ncard {f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
      ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧ Finset.univ.image f \ B = S'} from rfl,
    hncard_fib, hbij, card_fixedProfileMaps w hw_sum]
  have hprod : (∏ y : ZMod n, (w y)!) = (d - 1)! ^ k * d ! ^ (m - k) := by
    have hunion : (∏ y : ZMod n, (w y)!) = ∏ y ∈ B ∪ S', (w y)! :=
      (Finset.prod_subset (Finset.subset_univ _) fun y _ hy ↦ by
        rw [Finset.mem_union, not_or] at hy; simp [w, hy.1, hy.2]).symm
    have hprodB : ∏ y ∈ B, (w y)! = (d - 1)! ^ k := by
      calc ∏ y ∈ B, (w y)! = ∏ _y ∈ B, (d - 1)! := Finset.prod_congr rfl fun y hy ↦ by simp [w, hy]
        _ = (d - 1)! ^ k := by rw [Finset.prod_const, hcardB]
    have hprodS : ∏ y ∈ S', (w y)! = d ! ^ (m - k) := by
      calc ∏ y ∈ S', (w y)! = ∏ _y ∈ S', d ! :=
          Finset.prod_congr rfl fun y hy ↦ by simp [w, Finset.disjoint_right.mp hdisj hy, hy]
        _ = d ! ^ (m - k) := by rw [Finset.prod_const, hS'.2]
    rw [hunion, Finset.prod_union hdisj, hprodB, hprodS]
  have hspec := Nat.multinomial_spec Finset.univ w
  rw [hprod, hw_sum.trans hcardY, mul_comm] at hspec
  exact hspec

private lemma card_maps_extending_path {n d k : ℕ} [NeZero n] (hd : 1 ≤ d) (hdn : d ∣ n)
    (hk : k ≤ n / d) (u : Fin (k + 1) ↪ ZMod n) :
    Set.ncard {f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d ∧
        ∀ j : Fin k, f (u j.castSucc) = u j.succ} *
      ((d - 1)! ^ k * d ! ^ (n / d - k)) =
      (n - k).choose (n / d - k) * (n - k)! := by
  classical
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
  have hinjB : Function.Injective (fun j : Fin k ↦ u j.succ) :=
    fun _ _ h ↦ Fin.succ_inj.mp (u.injective h)
  let B : Finset (ZMod n) := Finset.univ.image (fun j : Fin k ↦ u j.succ)
  have hcardB : #B = k := by simp [B, Finset.card_image_of_injective _ hinjB]
  let validSet : Finset (ZMod n → ZMod n) :=
    {f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d ∧ ∀ j : Fin k, f (u j.castSucc) = u j.succ}
  have hncard_eq : Set.ncard {f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d ∧
      ∀ j : Fin k, f (u j.castSucc) = u j.succ} = #validSet := by
    rw [← Set.ncard_coe_finset validSet]; congr 1; ext f; simp [validSet]
  rw [hncard_eq]
  have hmaps : ∀ f ∈ validSet,
      Finset.univ.image f \ B ∈ (Finset.univ \ B : Finset (ZMod n)).powersetCard (n / d - k) := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    have hsubB : B ⊆ Finset.univ.image f := fun y hy ↦ by
      obtain ⟨j, rfl⟩ : ∃ j : Fin k, u j.succ = y := by simpa [B] using hy
      exact Finset.mem_image.mpr ⟨u j.castSucc, Finset.mem_univ _, hf'.2 j⟩
    have himg_card : #(Finset.univ.image f) = n / d := Nat.eq_of_mul_eq_mul_right (by omega)
      ((image_card_of_mem_regularIndegreeFns hd hf'.1).1.trans hmd.symm)
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hsubB, himg_card, hcardB]⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  have hsum :
      ∑ S' ∈ (Finset.univ \ B : Finset (ZMod n)).powersetCard (n / d - k),
        #{f ∈ validSet | Finset.univ.image f \ B = S'} * ((d - 1)! ^ k * d ! ^ (n / d - k)) =
      ∑ _S' ∈ (Finset.univ \ B : Finset (ZMod n)).powersetCard (n / d - k), (n - k)! :=
    Finset.sum_congr rfl fun S' hS' ↦ by
      have hcard_eq : #{f ∈ validSet | Finset.univ.image f \ B = S'} =
          Set.ncard {f : ZMod n → ZMod n | (f ∈ regularIndegreeFns n d ∧
            ∀ j : Fin k, f (u j.castSucc) = u j.succ) ∧ Finset.univ.image f \ B = S'} := by
        rw [← Set.ncard_coe_finset]; congr 1; ext f; simp [validSet]
      rw [hcard_eq]
      exact card_maps_extending_path_fiber hd hdn hk u S' hS'
  have hcard_sdiff : #(Finset.univ \ B : Finset (ZMod n)) = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, ZMod.card n, hcardB]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, hcard_sdiff, smul_eq_mul]

private lemma card_machineState_survival_mul {n d k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n)
    (hk : k ≤ n / d) :
    Set.ncard {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} *
      ((d - 1)! ^ k * d ! ^ (n / d - k)) =
      n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!) := by
  have _ : NeZero n := ⟨by omega⟩
  classical
  cases nonempty_fintype (MachineState n d)
  let validPairs : Finset (MachineState n d) :=
    {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1}
  have hncard_eq :
      Set.ncard {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} =
        #validPairs := by
    rw [← Set.ncard_coe_finset validPairs]; congr 1; ext p; simp [validPairs]
  rw [hncard_eq]
  let tupleOf : MachineState n d → (Fin (k + 1) → ZMod n) :=
    fun p i ↦ (p.2 : ZMod n → ZMod n)^[i.1] p.1
  let injTuples : Finset (Fin (k + 1) → ZMod n) := {u : Fin (k + 1) → ZMod n | Function.Injective u}
  have hmaps : ∀ p ∈ validPairs, tupleOf p ∈ injTuples := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (s_le_rhoLength_iff_injOn_fin (p.2 : ZMod n → ZMod n) p.1 (k + 1)).mp
        (Finset.mem_filter.mp hp).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  have hfib : ∀ u ∈ injTuples,
      #{p ∈ validPairs | tupleOf p = u} * ((d - 1)! ^ k * d ! ^ (n / d - k)) =
        (n - k).choose (n / d - k) * (n - k)! := by
    intro u hu
    have hu_inj : Function.Injective u := (Finset.mem_filter.mp hu).2
    let emb : Fin (k + 1) ↪ ZMod n := ⟨u, hu_inj⟩
    rw [← card_maps_extending_path hd hdn hk emb]; congr 1
    let extSet : Finset (ZMod n → ZMod n) :=
      {f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d ∧
        ∀ j : Fin k, f (u j.castSucc) = u j.succ}
    have hext_ncard :
        Set.ncard {f : ZMod n → ZMod n | f ∈ regularIndegreeFns n d ∧
          ∀ j : Fin k, f (emb j.castSucc) = emb j.succ} = #extSet := by
      rw [← Set.ncard_coe_finset extSet]; congr 1; ext f; simp [extSet, emb]
    rw [hext_ncard]
    refine Finset.card_bij (fun (p : MachineState n d) _ ↦ (p.2 : ZMod n → ZMod n))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun f hf ↦ ?_)
    · have htu : tupleOf p = u := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.mem_regularIndegreeFns, fun j ↦ ?_⟩
      have hj0 : (p.2 : ZMod n → ZMod n)^[j.1] p.1 = u j.castSucc := by
        simpa [tupleOf, Fin.val_castSucc] using congrFun htu j.castSucc
      have hj1 : (p.2 : ZMod n → ZMod n)^[j.1 + 1] p.1 = u j.succ := by
        simpa [tupleOf, Fin.val_succ] using congrFun htu j.succ
      rw [← hj0, ← hj1, Function.iterate_succ_apply']
    · have hx₁ : p₁.1 = u 0 := by simpa [tupleOf] using congrFun (Finset.mem_filter.mp hp₁).2 0
      have hx₂ : p₂.1 = u 0 := by simpa [tupleOf] using congrFun (Finset.mem_filter.mp hp₂).2 0
      exact Prod.ext (hx₁.trans hx₂.symm) (RegularIndegreeMap.ext (congrFun heq))
    · have hf' := (Finset.mem_filter.mp hf).2
      let p : MachineState n d := (u 0, ⟨f, hf'.1⟩)
      have htuple : tupleOf p = u := funext fun ⟨i_val, hi_lt⟩ ↦ by
        induction i_val with
        | zero => rfl
        | succ r ih =>
          have hprev : f^[r] (u 0) = u ⟨r, by omega⟩ := ih (by omega)
          have hstep : f (u ⟨r, by omega⟩) = u ⟨r + 1, hi_lt⟩ := hf'.2 ⟨r, by omega⟩
          change f^[r + 1] (u 0) = u ⟨r + 1, hi_lt⟩
          rw [Function.iterate_succ_apply', hprev, hstep]
      have hrho : k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1 := by
        rw [s_le_rhoLength_iff_injOn_fin]; change Function.Injective (tupleOf p); rwa [htuple]
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hrho⟩, htuple⟩,
        rfl⟩
  have hcard_inj : #injTuples = n.descFactorial (k + 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card n]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, hcard_inj, smul_eq_mul]

/-- Exact survival probability $P(S_i \ge s)$ for a random pair
$(x, g) \in \mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^d$: equal to $1$ for $s = 0$,
$\frac{n - s + 1}{n} \prod_{j=0}^{s-2} \bigl(1 - \frac{j (d - 1)}{n - j}\bigr)$ for
$1 \le s \le n / d + 1$, and $0$ for $s > n / d + 1$. -/
noncomputable def exactStepSurvival (n d s : ℕ) : ℝ :=
  if s = 0 then 1
  else if s ≤ n / d + 1 then
    (((n : ℝ) - (s : ℝ) + 1) / (n : ℝ)) *
      ∏ j ∈ Finset.range (s - 1), (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
  else 0

lemma exactStepSurvival_def (n d s : ℕ) :
    exactStepSurvival n d s =
      if s = 0 then 1
      else if s ≤ n / d + 1 then
        (((n : ℝ) - (s : ℝ) + 1) / (n : ℝ)) *
          ∏ j ∈ Finset.range (s - 1), (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
      else 0 := rfl

/-- Exact point-mass probability $P(S_i = s)$ for a random pair
$(x, g) \in \mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^d$: equal to
$\bigl(\frac{(s - 1)(d - 1)}{n} + \frac{n - (s - 1) d}{n (n - s + 1)}\bigr)
\prod_{j=0}^{s-2} \bigl(1 - \frac{j (d - 1)}{n - j}\bigr)$ for $1 \le s \le n / d + 1$, and $0$
otherwise. -/
noncomputable def exactStepProb (n d s : ℕ) : ℝ :=
  if 1 ≤ s ∧ s ≤ n / d + 1 then
    ((((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ)) +
        (((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1)))) *
      ∏ j ∈ Finset.range (s - 1), (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
  else 0

lemma exactStepProb_def (n d s : ℕ) :
    exactStepProb n d s =
      if 1 ≤ s ∧ s ≤ n / d + 1 then
        ((((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ)) +
            (((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1)))) *
          ∏ j ∈ Finset.range (s - 1), (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
      else 0 := rfl

@[simp]
lemma exactStepProb_zero (n d : ℕ) : exactStepProb n d 0 = 0 := by simp [exactStepProb]

/-- The exact step-count probability vanishes whenever $s > n / d + 1$. -/
lemma exactStepProb_of_gt {n d s : ℕ} (hs : n / d + 1 < s) : exactStepProb n d s = 0 := by
  rw [exactStepProb_def, ite_eq_right (by omega)]

/-- The survival function `exactStepSurvival n d` telescopes to `exactStepProb n d`:
$P(S_i = s) = P(S_i \ge s) - P(S_i \ge s + 1)$ for every $s \ge 1$. -/
theorem exactStepProb_eq_survival_sub {n d s : ℕ} (hn : 1 ≤ n) (hdn : d ∣ n) (hs : 1 ≤ s) :
    exactStepProb n d s = exactStepSurvival n d s - exactStepSurvival n d (s + 1) := by
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  by_cases hs_le : s ≤ n / d + 1
  · rw [exactStepProb_def, ite_eq_left ⟨hs, hs_le⟩,
      exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left hs_le]
    by_cases hs_eq : s = n / d + 1
    · subst hs_eq
      rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      have hmd_cast : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast hmd
      have hsub_zero : (n : ℝ) - (((n / d + 1 : ℕ) : ℝ) - 1) * (d : ℝ) = 0 := by
        push_cast; linarith
      rw [hsub_zero, zero_div, add_zero]; congr 1
      field_simp [hn_ne]; push_cast; linarith
    · have hs_le_n : s ≤ n := le_trans (by omega : s ≤ n / d) (Nat.div_le_self n d)
      have hcast_le : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
      have hden_ne : (n : ℝ) - (s : ℝ) + 1 ≠ 0 := by linarith
      have hden2_ne : (n : ℝ) - ((s : ℝ) - 1) ≠ 0 := by linarith
      rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left (by omega),
        show s + 1 - 1 = (s - 1) + 1 by omega, Finset.prod_range_succ]
      let P : ℝ := ∏ j ∈ Finset.range (s - 1),
        (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
      change (((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ) +
          ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1))) * P =
        ((n : ℝ) - (s : ℝ) + 1) / (n : ℝ) * P -
          ((n : ℝ) - ((s + 1 : ℕ) : ℝ) + 1) / (n : ℝ) *
            (P * (1 - ((s - 1 : ℕ) : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) - ((s - 1 : ℕ) : ℝ))))
      rw [Nat.cast_sub hs, Nat.cast_add, Nat.cast_one]
      field_simp [hn_ne, hden_ne, hden2_ne]; ring
  · rw [exactStepProb_of_gt (by omega), exactStepSurvival_def, ite_eq_right (by omega),
      ite_eq_right hs_le, exactStepSurvival_def, ite_eq_right (by omega), ite_eq_right (by omega),
      sub_self]

/-- Every point-mass value `exactStepProb n d s` is nonnegative under $1 \le n$, $1 \le d$, and
$d \mid n$. -/
theorem exactStepProb_nonneg {n d s : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    0 ≤ exactStepProb n d s := by
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
  by_cases h : 1 ≤ s ∧ s ≤ n / d + 1
  · rw [exactStepProb_def, ite_eq_left h]
    refine mul_nonneg (add_nonneg ?_ ?_) (Finset.prod_nonneg fun j hj ↦ ?_)
    · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h.1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    · have hs1_le : (s - 1) * d ≤ n := (Nat.mul_le_mul_right d (by omega)).trans hmd.le
      have hcast : ((s - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs1_le
      rw [Nat.cast_sub h.1, Nat.cast_one] at hcast
      have hs_le_n1 : (s : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by have := Nat.div_le_self n d; omega : s ≤ n + 1)
      exact div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
    · rw [Finset.mem_range] at hj
      have hjd_le : j * d ≤ n := (Nat.mul_le_mul_right d (by omega)).trans hmd.le
      have hj_lt_n : j < n := by
        have := Nat.le_mul_of_pos_right (n / d) (by omega : 0 < d); omega
      have hden_pos : 0 < (n : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj_lt_n
        linarith
      rw [sub_nonneg, div_le_one hden_pos]
      have hcast : (j : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjd_le
      linarith
  · rw [exactStepProb_def, ite_eq_right h]

/-- Finite-range normalization $\sum_{s=0}^{n+1} \mathrm{exactStepProb}(n, d, s) = 1$. -/
theorem sum_exactStepProb_eq_one {n d : ℕ} (hn : 1 ≤ n) (hdn : d ∣ n) :
    ∑ s ∈ Finset.range (n + 2), exactStepProb n d s = 1 := by
  rw [Finset.sum_range_succ', exactStepProb_zero, add_zero,
    Finset.sum_congr rfl fun k _ ↦ exactStepProb_eq_survival_sub hn hdn (by omega),
    Finset.sum_range_sub' (fun k ↦ exactStepSurvival n d (k + 1)) (n + 1)]
  have h1 : exactStepSurvival n d 1 = 1 := by
    rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left (Nat.le_add_left 1 (n / d))]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    simp [hn_ne]
  have hlast : exactStepSurvival n d (n + 1 + 1) = 0 := by
    have := Nat.div_le_self n d
    rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, hlast, sub_zero]

/-- Summability of `exactStepProb n d` over $\mathbb{N}$. -/
theorem summable_exactStepProb (n d : ℕ) : Summable (exactStepProb n d) :=
  summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun s hs ↦ by
    rw [Finset.mem_range] at hs; have := Nat.div_le_self n d; exact exactStepProb_of_gt (by omega)

/-- Series normalization $\sum_{s=0}^\infty \mathrm{exactStepProb}(n, d, s) = 1$. -/
theorem tsum_exactStepProb_eq_one {n d : ℕ} (hn : 1 ≤ n) (hdn : d ∣ n) :
    ∑' s : ℕ, exactStepProb n d s = 1 := by
  rw [tsum_eq_sum (s := Finset.range (n + 2)) fun s hs ↦ by
    rw [Finset.mem_range] at hs; have := Nat.div_le_self n d; exact exactStepProb_of_gt (by omega)]
  exact sum_exactStepProb_eq_one hn hdn

private lemma nat_survival_ratio_identity {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdn : d ∣ n) :
    ∀ k ≤ n / d,
      (((n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) : ℕ) : ℝ) /
        (((n : ℝ) * (Nat.card (RegularIndegreeMap n d) : ℝ)) *
          (((d - 1)! ^ k * d ! ^ (n / d - k) : ℕ) : ℝ)) =
      exactStepSurvival n d (k + 1) := by
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
  have hcard_mul := card_regularIndegreeMap_mul_pow_factorial hn hd hdn
  intro k
  induction k with
  | zero =>
    intro _
    rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left (Nat.le_add_left 1 (n / d))]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [show (((n : ℝ) - ((0 + 1 : ℕ) : ℝ) + 1) / (n : ℝ)) * ∏ j ∈ Finset.range (0 + 1 - 1),
      (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ))) = 1 by simp [hn_ne]]
    simp only [zero_add, Nat.descFactorial_one, Nat.sub_zero, pow_zero, one_mul]
    have hcard_cast : (Nat.card (RegularIndegreeMap n d) : ℝ) * ((d ! ^ (n / d) : ℕ) : ℝ) =
        (n.choose (n / d) : ℝ) * (n ! : ℝ) := by exact_mod_cast hcard_mul
    have hchoose_pos : 0 < n.choose (n / d) := Nat.choose_pos (Nat.div_le_self n d)
    have hfac_pos : 0 < n ! := Nat.factorial_pos n
    have hden_pos : 0 < (n : ℝ) * ((n.choose (n / d) : ℝ) * (n ! : ℝ)) := by positivity
    rw [mul_assoc, hcard_cast]; push_cast; exact div_self (ne_of_gt hden_pos)
  | succ k ih =>
    intro hk1
    have hk : k ≤ n / d := by omega
    have hk1_le_n : k + 1 ≤ n :=
      le_trans hk1 ((Nat.le_mul_of_pos_right (n / d) (by omega : 0 < d)).trans hmd.le)
    have hchoose_rel :
        (n - k) * (n - (k + 1)).choose (n / d - (k + 1)) =
          (n / d - k) * (n - k).choose (n / d - k) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, show n / d - k = (n / d - (k + 1)) + 1 by omega]
      linarith [Nat.add_one_mul_choose_eq (n - (k + 1)) (n / d - (k + 1))]
    have hfac_nk : (n - k)! = (n - k) * (n - (k + 1))! := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have hpow_d : (d - 1)! ^ k * d ! ^ (n / d - k) =
        d * ((d - 1)! ^ (k + 1) * d ! ^ (n / d - (k + 1))) := by
      have hdfac : d ! = d * (d - 1)! := by
        cases d with | zero => omega | succ d' => simp [Nat.factorial_succ]
      rw [show n / d - k = (n / d - (k + 1)) + 1 by omega, pow_succ, pow_succ, hdfac]; ring
    have hnum_rel :
        d * ((n - k) * (n - k) * (n.descFactorial (k + 2) *
          ((n - (k + 1)).choose (n / d - (k + 1)) * (n - (k + 1))!))) =
        (n - (k + 1)) * (n - k * d) *
          (n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) := by
      calc
        d * ((n - k) * (n - k) * (n.descFactorial (k + 2) *
            ((n - (k + 1)).choose (n / d - (k + 1)) * (n - (k + 1))!)))
          = d * (n - (k + 1)) * n.descFactorial (k + 1) *
              ((n - k) * (n - (k + 1)).choose (n / d - (k + 1))) *
              ((n - k) * (n - (k + 1))!) := by rw [Nat.descFactorial_succ]; ring
        _ = ((n / d - k) * d) * (n - (k + 1)) *
              (n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) := by
            rw [hchoose_rel, ← hfac_nk]; ring
        _ = (n - (k + 1)) * (n - k * d) *
              (n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) := by
            rw [Nat.sub_mul, hmd]; ring
    have hsurv_step :
        exactStepSurvival n d (k + 2) =
          exactStepSurvival n d (k + 1) *
            ((((n - (k + 1) : ℕ) : ℝ) * ((n - k * d : ℕ) : ℝ)) /
              (((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ))) := by
      rw [exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left (by omega),
        exactStepSurvival_def, ite_eq_right (by omega), ite_eq_left (by omega),
        show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, Finset.prod_range_succ]
      let P : ℝ := ∏ j ∈ Finset.range k, (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
      change ((n : ℝ) - ((k + 2 : ℕ) : ℝ) + 1) / (n : ℝ) *
          (P * (1 - (k : ℝ) * ((d : ℝ) - 1) / ((n : ℝ) - (k : ℝ)))) =
        ((n : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / (n : ℝ) * P *
          ((((n - (k + 1) : ℕ) : ℝ) * ((n - k * d : ℕ) : ℝ)) /
            (((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)))
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hnk_pos : 0 < n - k := by omega
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hkd_le : k * d ≤ n := (Nat.mul_le_mul_right d hk).trans hmd.le
      have hnk_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by rw [← hnk_cast]; positivity
      rw [hnk_cast, Nat.cast_sub hk1_le_n, Nat.cast_sub hkd_le, Nat.cast_mul]
      push_cast; field_simp [hn_ne, hnk_ne]; ring
    have hk_eq : k + 1 + 1 = k + 2 := rfl
    rw [hk_eq, hsurv_step, ← ih hk]
    have hcard_pos : 0 < Nat.card (RegularIndegreeMap n d) := by
      have _ : Nonempty (RegularIndegreeMap n d) := nonempty_regularIndegreeMap hn hd hdn
      have _ : NeZero n := ⟨by omega⟩
      exact Nat.card_pos
    let D0 : ℝ := ((n : ℝ) * (Nat.card (RegularIndegreeMap n d) : ℝ)) *
      (((d - 1)! ^ k * d ! ^ (n / d - k) : ℕ) : ℝ)
    let D1 : ℝ := ((n : ℝ) * (Nat.card (RegularIndegreeMap n d) : ℝ)) *
      (((d - 1)! ^ (k + 1) * d ! ^ (n / d - (k + 1)) : ℕ) : ℝ)
    have hD0_eq : D0 = (d : ℝ) * D1 := by
      have hpow_cast : (((d - 1)! ^ k * d ! ^ (n / d - k) : ℕ) : ℝ) =
          (d : ℝ) * (((d - 1)! ^ (k + 1) * d ! ^ (n / d - (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hpow_d
      simp only [D0, D1, hpow_cast]; ring
    have hD1_pos : 0 < D1 := by
      have hp12 : 0 < (d - 1)! ^ (k + 1) * d ! ^ (n / d - (k + 1)) :=
        Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pow_pos (Nat.factorial_pos _))
      simp only [D1]; positivity
    have hnk_pos : 0 < n - k := by omega
    have hnum_cast :
        (d : ℝ) * (((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) *
          (((n.descFactorial (k + 2) *
            ((n - (k + 1)).choose (n / d - (k + 1)) * (n - (k + 1))!)) : ℕ) : ℝ)) =
        ((n - (k + 1) : ℕ) : ℝ) * ((n - k * d : ℕ) : ℝ) *
          (((n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) : ℕ) : ℝ) := by
      exact_mod_cast hnum_rel
    change (((n.descFactorial (k + 2) *
        ((n - (k + 1)).choose (n / d - (k + 1)) * (n - (k + 1))!)) : ℕ) : ℝ) / D1 =
      ((((n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) : ℕ) : ℝ) / D0) *
        ((((n - (k + 1) : ℕ) : ℝ) * ((n - k * d : ℕ) : ℝ)) /
          (((n - k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)))
    rw [hD0_eq]
    field_simp [ne_of_gt hD1_pos, (by positivity : (d : ℝ) ≠ 0),
      (by positivity : ((n - k : ℕ) : ℝ) ≠ 0)]
    linarith [hnum_cast]

private lemma uniformOn_machineState_survival_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) (s : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n d))).real
      {p : MachineState n d | s ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} =
      exactStepSurvival n d s := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : Nonempty (MachineState n d) := nonempty_machineState hn hd hdn
  classical
  cases nonempty_fintype (MachineState n d)
  have hreal : ∀ E : Set (MachineState n d),
      (ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n d))).real E =
        (Set.ncard E : ℝ) / (Nat.card (MachineState n d) : ℝ) := fun E ↦ by
    rw [Measure.real_def, ProbabilityTheory.uniformOn_univ,
      Measure.count_apply_finite E (Set.toFinite E),
      ← Set.ncard_eq_toFinset_card E (Set.toFinite E),
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_eq_fintype_card]
  have hcard_ms : Nat.card (MachineState n d) = n * Nat.card (RegularIndegreeMap n d) := by
    let e : MachineState n d ≃ ZMod n × RegularIndegreeMap n d := Equiv.refl _
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  cases s with
  | zero =>
    rw [show {p : MachineState n d | 0 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} = Set.univ by
      ext p; simp, exactStepSurvival_def, ite_eq_left rfl, probReal_univ]
  | succ k =>
    by_cases hk : k ≤ n / d
    · rw [hreal, hcard_ms, Nat.cast_mul, ← nat_survival_ratio_identity hn hd hdn k hk]
      have hcnt_cast :
          (Set.ncard {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} : ℝ) *
            (((d - 1)! ^ k * d ! ^ (n / d - k) : ℕ) : ℝ) =
          (((n.descFactorial (k + 1) * ((n - k).choose (n / d - k) * (n - k)!)) : ℕ) : ℝ) := by
        exact_mod_cast card_machineState_survival_mul hn hd hdn hk
      have hpow_pos : 0 < (((d - 1)! ^ k * d ! ^ (n / d - k) : ℕ) : ℝ) := by
        have : 0 < (d - 1)! ^ k * d ! ^ (n / d - k) :=
          Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pow_pos (Nat.factorial_pos _))
        positivity
      rw [← hcnt_cast, mul_div_mul_right _ _ (ne_of_gt hpow_pos)]
    · have hempty :
          {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have := rhoLength_le_div_add_one hn hd hdn p.2.mem_regularIndegreeFns p.1
        omega
      rw [hempty, measureReal_empty, exactStepSurvival_def,
        ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma uniformOn_machineState_eq_exactStepProb {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hdn : d ∣ n) (s : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n d))).real
      {p : MachineState n d | rhoLength (p.2 : ZMod n → ZMod n) p.1 = s} =
      exactStepProb n d s := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : Nonempty (MachineState n d) := nonempty_machineState hn hd hdn
  let μ : Measure (MachineState n d) :=
    ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n d))
  cases s with
  | zero =>
    have hempty : {p : MachineState n d | rhoLength (p.2 : ZMod n → ZMod n) p.1 = 0} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have := one_le_rhoLength (p.2 : ZMod n → ZMod n) p.1; omega
    rw [hempty, measureReal_empty, exactStepProb_zero]
  | succ k =>
    have hsplit : {p : MachineState n d | k + 1 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} =
        {p : MachineState n d | rhoLength (p.2 : ZMod n → ZMod n) p.1 = k + 1} ∪
          {p : MachineState n d | k + 2 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have hdisj : Disjoint
        {p : MachineState n d | rhoLength (p.2 : ZMod n → ZMod n) p.1 = k + 1}
        {p : MachineState n d | k + 2 ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1} :=
      Set.disjoint_left.mpr fun p hp1 hp2 ↦ by simp only [Set.mem_ofPred_eq] at hp1 hp2; omega
    have hunion := measureReal_union (μ := μ) hdisj (Set.toFinite _).measurableSet
      (measure_ne_top μ _) (measure_ne_top μ _)
    have hsurv1 := uniformOn_machineState_survival_eq hn hd hdn (k + 1)
    have hsurv2 := uniformOn_machineState_survival_eq hn hd hdn (k + 2)
    change μ.real _ = _ at hsurv1 hsurv2 ⊢
    rw [hsplit, hunion] at hsurv1
    rw [exactStepProb_eq_survival_sub hn hdn (by omega), ← hsurv1, ← hsurv2]; ring

/-- The uniform measure `probMeasure M n d` on the parallel sample space $\Omega$ factors as the
product `Measure.pi` of the uniform measures on each machine's state space
$\mathbb{Z}/n\mathbb{Z} \times \mathcal{F}_n^{d_i}$. -/
theorem probMeasure_eq_pi {M n : ℕ} (d : Fin M → ℕ) [NeZero n] :
    probMeasure M n d =
      (Measure.pi (fun i : Fin M ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n (d i)))) :
          Measure (SampleSpace M n d)) := by
  classical
  have _ : ∀ i : Fin M, Fintype (MachineState n (d i)) := fun i ↦ Fintype.ofFinite _
  rw [probMeasure_def]
  change (ProbabilityTheory.uniformOn (Set.univ : Set (∀ i : Fin M, MachineState n (d i)))) =
    Measure.pi (fun i : Fin M ↦
      ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n (d i))))
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  lift t to ∀ i : Fin M, Finset (MachineState n (d i)) using fun i ↦ Set.toFinite (t i)
  have huniv : (Set.univ : Set (∀ i : Fin M, MachineState n (d i))) =
      ((Fintype.piFinset fun i : Fin M ↦
        (Finset.univ : Finset (MachineState n (d i)))) :
          Set (∀ i : Fin M, MachineState n (d i))) := by ext ω; simp
  have hpi : (Set.univ.pi (fun i : Fin M ↦ (t i : Set (MachineState n (d i))))) =
      ((Fintype.piFinset t : Finset (∀ i : Fin M, MachineState n (d i))) :
        Set (∀ i : Fin M, MachineState n (d i))) := by rw [Fintype.coe_piFinset]
  rw [huniv, hpi, ProbabilityTheory.uniformOn_apply_finset]
  have hinter : (Fintype.piFinset fun i : Fin M ↦ (Finset.univ : Finset (MachineState n (d i)))) ∩
      Fintype.piFinset t = Fintype.piFinset t := by ext ω; simp
  rw [hinter, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Nat.cast_prod]
  rw [← ENNReal.prod_div_distrib_of_ne_top (by simp)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have huniv_i : (Set.univ : Set (MachineState n (d i))) =
      ((Finset.univ : Finset (MachineState n (d i))) : Set (MachineState n (d i))) := by simp
  rw [huniv_i, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter]

private lemma probMeasure_eval_preimage {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) (E : Set (MachineState n (d i))) :
    (probMeasure M n d).real {ω | ω i ∈ E} =
      (ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n (d i)))).real E := by
  have _ : NeZero n := ⟨by omega⟩
  let ν : ∀ j : Fin M, Measure (MachineState n (d j)) :=
    fun j ↦ ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n (d j)))
  have _ : ∀ j : Fin M, IsProbabilityMeasure (ν j) := fun j ↦ by
    have _ : Nonempty (MachineState n (d j)) := nonempty_machineState hn (hd j).1 (hd j).2
    dsimp [ν]; infer_instance
  have h1 : (probMeasure M n d) {ω | ω i ∈ E} = (Measure.pi ν) ((Function.eval i) ⁻¹' E) := by
    rw [probMeasure_eq_pi]; rfl
  rw [Measure.real_def, h1,
    (measurePreserving_eval ν i).measure_preimage (Set.toFinite E).measurableSet.nullMeasurableSet,
    ← Measure.real_def]

/-- Exact survival probability of the $i$-th machine's step count $S_i$ on $\Omega$. -/
theorem probMeasure_stepCount_ge_eq {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) (s : ℕ) :
    (probMeasure M n d).real {ω | s ≤ stepCount i ω} = exactStepSurvival n (d i) s := by
  have h := probMeasure_eval_preimage hn hd i
    {p : MachineState n (d i) | s ≤ rhoLength (p.2 : ZMod n → ZMod n) p.1}
  exact h.trans (uniformOn_machineState_survival_eq hn (hd i).1 (hd i).2 s)

/-- Exact point-mass probability law of the $i$-th machine's step count $S_i$ on $\Omega$. -/
theorem probMeasure_stepCount_eq {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) (s : ℕ) :
    (probMeasure M n d).real {ω | stepCount i ω = s} = exactStepProb n (d i) s := by
  have h := probMeasure_eval_preimage hn hd i
    {p : MachineState n (d i) | rhoLength (p.2 : ZMod n → ZMod n) p.1 = s}
  exact h.trans (uniformOn_machineState_eq_exactStepProb hn (hd i).1 (hd i).2 s)

/-- Vanishing of the step-count probability $P(S_i = s)$ outside $1 \le s \le n / d_i + 1$. -/
theorem probMeasure_stepCount_eq_zero_of_gt {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) {s : ℕ}
    (hs : s = 0 ∨ n / d i + 1 < s) :
    (probMeasure M n d).real {ω | stepCount i ω = s} = 0 := by
  rw [probMeasure_stepCount_eq hn hd i s]
  rcases hs with rfl | hgt
  · exact exactStepProb_zero n (d i)
  · exact exactStepProb_of_gt hgt

/-! ### 3. Coordinate Independence and Expectation Decomposition -/

/-- Joint product law of the step-count vector $(S_1, \dots, S_M)$ under the uniform measure $P$ on
$\Omega$: $P(\forall i,\, S_i = s_i) = \prod_{i=1}^M P(S_i = s_i)$. -/
theorem probMeasure_forall_stepCount_eq {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) (s : Fin M → ℕ) :
    (probMeasure M n d).real {ω | ∀ i, stepCount i ω = s i} =
      ∏ i : Fin M, (probMeasure M n d).real {ω | stepCount i ω = s i} := by
  have _ : NeZero n := ⟨by omega⟩
  let ν : ∀ i : Fin M, Measure (MachineState n (d i)) :=
    fun i ↦ ProbabilityTheory.uniformOn (Set.univ : Set (MachineState n (d i)))
  have _ : ∀ i : Fin M, IsProbabilityMeasure (ν i) := fun i ↦ by
    have _ : Nonempty (MachineState n (d i)) := nonempty_machineState hn (hd i).1 (hd i).2
    dsimp [ν]; infer_instance
  let E : ∀ i : Fin M, Set (MachineState n (d i)) :=
    fun i ↦ {p : MachineState n (d i) | rhoLength (p.2 : ZMod n → ZMod n) p.1 = s i}
  have hpi_meas : (probMeasure M n d) {ω | ∀ i, stepCount i ω = s i} =
      ∏ i : Fin M, ν i (E i) := by
    have hset : ({ω : SampleSpace M n d | ∀ i, stepCount i ω = s i} :
        Set (∀ i : Fin M, MachineState n (d i))) = Set.univ.pi E := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, E, stepCount_apply]
      rfl
    rw [probMeasure_eq_pi, ← Measure.pi_pi]
    exact congrArg (Measure.pi ν) hset
  rw [Measure.real_def, hpi_meas, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.real_def]
  exact (probMeasure_eval_preimage hn hd i (E i)).symm

/-- Finite-support decomposition of the expected minimum running time over
`Fintype.piFinset (fun _ : Fin M ↦ Finset.range (n + 2))`. -/
theorem integral_minRunningTime_eq_sum_range {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) (lam : Fin M → ℝ) :
    ∫ ω, minRunningTime lam ω ∂(probMeasure M n d) =
      ∑ s ∈ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)),
        (∏ i : Fin M, (probMeasure M n d).real {ω | stepCount i ω = s i}) *
          tupleMin (fun i ↦ lam i * (s i : ℝ)) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : IsProbabilityMeasure (probMeasure M n d) := probMeasure_isProbabilityMeasure hn hd
  classical
  cases nonempty_fintype (SampleSpace M n d)
  rw [integral_fintype Integrable.of_finite]
  let S_fin : Finset (Fin M → ℕ) := Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)
  let stepVec : SampleSpace M n d → (Fin M → ℕ) := fun ω i ↦ stepCount i ω
  have hmaps : ∀ ω ∈ (Finset.univ : Finset (SampleSpace M n d)), stepVec ω ∈ S_fin := fun ω _ ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (by
      have hle := rhoLength_le_div_add_one hn (hd i).1 (hd i).2
        (ω i).2.mem_regularIndegreeFns (ω i).1
      have := Nat.div_le_self n (d i)
      simp only [stepVec, stepCount_apply]; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : SampleSpace M n d ↦ stepVec ω = s),
      (probMeasure M n d).real {ω} • minRunningTime lam ω =
        (probMeasure M n d).real {ω} * tupleMin (fun i ↦ lam i * (s i : ℝ)) := fun ω hω ↦ by
    rw [smul_eq_mul]; congr 1
    simp only [minRunningTime_apply, runningTime_apply]; congr 1; funext i
    rw [← congrFun (Finset.mem_filter.mp hω).2 i]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]; congr 1
  let F : Finset (SampleSpace M n d) := Finset.univ.filter fun ω ↦ stepVec ω = s
  have hF_meas :
      (∑ ω ∈ F, (probMeasure M n d).real {ω}) = (probMeasure M n d).real (F : Set _) := by
    have hunion : (F : Set (SampleSpace M n d)) = ⋃ ω ∈ F, ({ω} : Set (SampleSpace M n d)) := by
      ext ω; simp
    rw [hunion, Measure.real_def,
      measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a),
      ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _)]
    rfl
  have hset_eq : (F : Set (SampleSpace M n d)) =
      {ω : SampleSpace M n d | ∀ i, stepCount i ω = s i} := by
    ext ω; simp [F, stepVec, funext_iff]
  change ∑ ω ∈ F, (probMeasure M n d).real {ω} = _
  rw [hF_meas, hset_eq, probMeasure_forall_stepCount_eq hn hd s]

private lemma prod_stepProb_eq_zero_of_notMem_piFinset {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) {s : Fin M → ℕ}
    (hs : s ∉ (Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2))) :
    (∏ i : Fin M, (probMeasure M n d).real {ω | stepCount i ω = s i}) = 0 := by
  rw [Fintype.mem_piFinset] at hs; push Not at hs
  obtain ⟨i, hi⟩ := hs
  rw [Finset.mem_range, not_lt] at hi
  have := Nat.div_le_self n (d i)
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (probMeasure_stepCount_eq_zero_of_gt hn hd i (Or.inr (by omega)))

/-- Summability of the multi-indexed expectation series
$s \mapsto \bigl(\prod_{i=1}^M P(S_i = s_i)\bigr) \min_{i=1}^M (\lambda_i s_i)$. -/
theorem summable_stepProb_prod_min {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) (lam : Fin M → ℝ) :
    Summable (fun s : Fin M → ℕ ↦
      (∏ i : Fin M, (probMeasure M n d).real {ω | stepCount i ω = s i}) *
        tupleMin (fun i ↦ lam i * (s i : ℝ))) :=
  summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2))
    fun _ hs ↦ by rw [prod_stepProb_eq_zero_of_notMem_piFinset hn hd hs, zero_mul]

/-- Exact series decomposition of the expected minimum running time across $M$ independent
Pollard rho machines:
$\mathbb{E}\bigl(\min_{i=1}^M X_i\bigr) = \sum_{s \in \mathbb{N}^M}
\bigl(\prod_{i=1}^M P(S_i = s_i)\bigr) \min_{i=1}^M (\lambda_i s_i)$. -/
theorem integral_minRunningTime_eq_tsum {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 1 ≤ d i ∧ d i ∣ n) (lam : Fin M → ℝ) :
    ∫ ω, minRunningTime lam ω ∂(probMeasure M n d) =
      ∑' s : Fin M → ℕ,
        (∏ i : Fin M, (probMeasure M n d).real {ω | stepCount i ω = s i}) *
          tupleMin (fun i ↦ lam i * (s i : ℝ)) := by
  rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin M ↦ Finset.range (n + 2)) fun _ hs ↦ by
    rw [prod_stepProb_eq_zero_of_notMem_piFinset hn hd hs, zero_mul]]
  exact integral_minRunningTime_eq_sum_range hn hd lam

/-! ### 4. Boundary Laws and Counterexamples to Statement Discrepancies -/

/-- Exact uniform step-count law when $d_i = 1$ (bijective maps on $\mathbb{Z}/n\mathbb{Z}$):
$P(S_i = s) = 1 / n$ for $1 \le s \le n$ and $0$ otherwise. -/
theorem probMeasure_stepCount_eq_of_indegree_one {M n : ℕ} {d : Fin M → ℕ} (hn : 1 ≤ n)
    (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) {i : Fin M} (hdi : d i = 1) (s : ℕ) :
    (probMeasure M n d).real {ω | stepCount i ω = s} =
      if 1 ≤ s ∧ s ≤ n then (n : ℝ)⁻¹ else 0 := by
  rw [probMeasure_stepCount_eq hn hd i s, hdi, exactStepProb_def, Nat.div_one]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  by_cases hs : 1 ≤ s ∧ s ≤ n
  · rw [ite_eq_left hs, ite_eq_left ⟨hs.1, by omega⟩,
      Finset.prod_eq_one fun _ _ ↦ by simp, mul_one]
    have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.2
    have hden_ne : (n : ℝ) - (s : ℝ) + 1 ≠ 0 := by linarith
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_add, mul_one]
    field_simp [hn_ne, hden_ne]; ring
  · rw [ite_eq_right hs]
    by_cases hs1 : s = n + 1
    · subst hs1; rw [ite_eq_left ⟨by omega, le_rfl⟩]; simp
    · rw [ite_eq_right (by omega)]

private lemma sum_range_succ_real (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

/-- For $M = 1$ and $d_0 = 1$, the expected running time is exactly $\lambda_0 (n + 1) / 2$,
growing linearly in $n$ rather than as $\Theta(\sqrt{n})$ when all maps are bijections. -/
theorem integral_minRunningTime_of_indegree_one {n : ℕ} (hn : 1 ≤ n) (lam : Fin 1 → ℝ) :
    ∫ ω, minRunningTime lam ω ∂(probMeasure 1 n (fun _ ↦ 1)) =
      lam 0 * ((n : ℝ) + 1) / 2 := by
  have hd : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) i ∧ (fun _ : Fin 1 ↦ 1) i ∣ n :=
    fun _ ↦ ⟨le_rfl, one_dvd n⟩
  rw [integral_minRunningTime_eq_sum_range hn hd lam]
  have hbij :
      ∑ s ∈ (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (n + 2)),
        (∏ i : Fin 1, (probMeasure 1 n (fun _ ↦ 1)).real {ω | stepCount i ω = s i}) *
          tupleMin (fun i ↦ lam i * (s i : ℝ)) =
      ∑ k ∈ Finset.range (n + 2),
        (probMeasure 1 n (fun _ ↦ 1)).real {ω | stepCount 0 ω = k} * (lam 0 * (k : ℝ)) := by
    refine Finset.sum_bij (fun (s : Fin 1 → ℕ) _ ↦ s 0)
      (fun s hs ↦ (Fintype.mem_piFinset.mp hs) 0)
      (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
      (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩)
      (fun s _ ↦ ?_)
    have hmin : tupleMin (fun i : Fin 1 ↦ lam i * (s i : ℝ)) = lam 0 * (s 0 : ℝ) := by
      rw [tupleMin_eq_inf' ⟨0, Finset.mem_univ 0⟩]; simp
    rw [Fin.prod_univ_one, hmin]
  rw [hbij,
    Finset.sum_congr rfl fun k _ ↦ by rw [probMeasure_stepCount_eq_of_indegree_one hn hd rfl k],
    Finset.sum_range_succ, ite_eq_right (by omega), zero_mul, add_zero,
    Finset.sum_range_succ', ite_eq_right (by omega), zero_mul, add_zero]
  have hsum_inner :
      ∑ j ∈ Finset.range n,
        (if 1 ≤ j + 1 ∧ j + 1 ≤ n then (n : ℝ)⁻¹ else 0) * (lam 0 * ((j + 1 : ℕ) : ℝ)) =
      ((n : ℝ)⁻¹ * lam 0) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left ⟨by omega, by omega⟩, Nat.cast_add, Nat.cast_one]; ring
  rw [hsum_inner, sum_range_succ_real]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]

/-- At $M = 1$, $n = 4$, $d_0 = 2$, $s = 2$, the exact step-count probability under `probMeasure`
equals $5/12$, whereas the Brent–Pollard collision-probability kernel `brentPollardProb`
evaluates to $3/8$, showing they are not identically equal on finite $\Omega$. -/
theorem probMeasure_stepCount_ne_brentPollardProb_four_two :
    (probMeasure 1 4 (fun _ ↦ 2)).real {ω | stepCount 0 ω = 2} = 5 / 12 ∧
      brentPollardProb (effParam 4 2) 2 = 3 / 8 ∧
      (probMeasure 1 4 (fun _ ↦ 2)).real {ω | stepCount 0 ω = 2} ≠
        brentPollardProb (effParam 4 2) 2 := by
  have hd : ∀ j : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 2) j ∧ (fun _ : Fin 1 ↦ 2) j ∣ 4 :=
    fun _ ↦ ⟨by norm_num, ⟨2, by norm_num⟩⟩
  have hp : (probMeasure 1 4 (fun _ ↦ 2)).real {ω | stepCount 0 ω = 2} = 5 / 12 := by
    rw [probMeasure_stepCount_eq (by omega) hd 0 2, exactStepProb_def, ite_eq_left (by omega)]
    norm_num [Finset.prod_range_one]
  have hbp : brentPollardProb (effParam 4 2) 2 = 3 / 8 := by
    rw [brentPollardProb_def, effParam_apply,
      ite_eq_left (by norm_num : ((2 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)),
      Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  exact ⟨hp, hbp, by rw [hp, hbp]; norm_num⟩

/-- At $M = 1$, $n = 2000$, $d_0 = 1000$, $s = 3$ (satisfying $1 \le n$, $2 \le d_0$, and
$d_0 \mid n$), the exact discrepancy $|Q_q(3) - P(S_0 = 3)|$ strictly exceeds
$\frac{3}{q} e^{-(3 - 1) \cdot 3 / (2q)}$ for $q = \mathrm{effParam}(2000, 1000) = 2000 / 999$. -/
theorem abs_rayleighDensity_sub_probMeasure_stepCount_gt_of_2000_1000 :
    let q := effParam 2000 1000
    ((3 : ℝ) / q) * Real.exp (-((3 : ℝ) - 1) * 3 / (2 * q)) <
      |rayleighDensity q 3 -
        (probMeasure 1 2000 (fun _ ↦ 1000)).real {ω | stepCount 0 ω = 3}| := by
  dsimp only
  set q : ℝ := effParam 2000 1000
  have hq : q = 2000 / 999 := by
    rw [show q = effParam 2000 1000 from rfl, effParam_apply]; norm_num
  have hd : ∀ j : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1000) j ∧ (fun _ : Fin 1 ↦ 1000) j ∣ 2000 :=
    fun _ ↦ ⟨by norm_num, ⟨2, by norm_num⟩⟩
  have hp : (probMeasure 1 2000 (fun _ ↦ 1000)).real {ω | stepCount 0 ω = 3} = 999 / 1999 := by
    rw [probMeasure_stepCount_eq (by omega) hd 0 3, exactStepProb_def,
      ite_eq_left (by omega), Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  let x1 : ℝ := (3 : ℝ) ^ 2 / (2 * q)
  let x2 : ℝ := ((3 : ℝ) - 1) * 3 / (2 * q)
  have hx1_val : x1 = 8991 / 4000 := by simp [x1, hq]; norm_num
  have hx2_val : x2 = 2997 / 2000 := by simp [x2, hq]; norm_num
  have hexp_bound : ∀ {x c : ℝ}, 0 ≤ x → 0 < c →
      c ≤ ∑ i ∈ Finset.range 6, x ^ i / (i ! : ℝ) → Real.exp (-x) ≤ 1 / c :=
    fun hx hc hsum ↦ by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hc (hsum.trans (Real.sum_le_exp_of_nonneg hx 6))
  have hexp1 : Real.exp (-x1) ≤ 1 / (9.2 : ℝ) := by
    apply hexp_bound (by rw [hx1_val]; norm_num) (by norm_num)
    rw [hx1_val]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp2 : Real.exp (-x2) ≤ 1 / (4.45 : ℝ) := by
    apply hexp_bound (by rw [hx2_val]; norm_num) (by norm_num)
    rw [hx2_val]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hray_eq : rayleighDensity q 3 = (3 / q) * Real.exp (-x1) := by
    rw [rayleighDensity_apply, show -(3 : ℝ) ^ 2 / (2 * q) = -x1 by simp [x1]; ring]
  have hrhs_eq : ((3 : ℝ) / q) * Real.exp (-((3 : ℝ) - 1) * 3 / (2 * q)) =
      (3 / q) * Real.exp (-x2) := by
    rw [show -((3 : ℝ) - 1) * 3 / (2 * q) = -x2 by simp [x2]; ring]
  have h3q_pos : 0 ≤ (3 : ℝ) / q := by rw [hq]; norm_num
  have hQ_le : rayleighDensity q 3 ≤ (3 / q) * (1 / 9.2) :=
    hray_eq.le.trans (mul_le_mul_of_nonneg_left hexp1 h3q_pos)
  have hR_le : ((3 : ℝ) / q) * Real.exp (-((3 : ℝ) - 1) * 3 / (2 * q)) ≤
      (3 / q) * (1 / 4.45) :=
    hrhs_eq.le.trans (mul_le_mul_of_nonneg_left hexp2 h3q_pos)
  have hsum_lt : (3 / q) * (1 / 9.2) + (3 / q) * (1 / 4.45) < 999 / 1999 := by
    rw [hq]; norm_num
  rw [hp]
  have hlt_abs : 999 / 1999 - rayleighDensity q 3 ≤ |rayleighDensity q 3 - 999 / 1999| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

end Papers.arxiv_2506_12844
