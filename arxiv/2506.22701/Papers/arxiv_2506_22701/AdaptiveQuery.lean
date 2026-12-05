module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Adaptive Matrix-Vector Query Protocols and Gram–Schmidt Orthonormalization

Formalization of the adaptive deterministic $n$-query matrix-vector protocol model and
measurable Gram–Schmidt orthonormalization used in Section 4 (`\label{sec:wishart}`) of
Shi Jie Yu, *Lower bounds for trace estimation via Block Krylov and other methods*
(`arXiv:2506.22701`).

## Main declarations

- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.responses`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.queries`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.IsOrthonormal`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.IsLinearlyIndependent`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.exists_orthonormal_refinement`
- `Papers.«arxiv-2506.22701».AdaptiveQueryProtocol.exists_orthonormal_equiv`

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:wishart}`):
  adaptive matrix-vector query model for `\label{prop:wishart_posterior}`,
  `\label{thm:inv_trace_lower_bd_rephrased_rephrased}`, and
  `\label{thm:inv_power_trace_estimation}`.
-/

public section

noncomputable section

open MeasureTheory Matrix Real Set
open scoped BigOperators

namespace Papers.arxiv_2506_22701

/-! ### 0. Shared measurability helpers -/

section MeasHelpers

private lemma measurable_dotProduct_fun {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f g : α → Fin d → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ f a ⬝ᵥ g a := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private lemma measurable_smul_vec_fun {α : Type*} [MeasurableSpace α] {d : ℕ}
    {c : α → ℝ} {v : α → Fin d → ℝ} (hc : Measurable c) (hv : Measurable v) :
    Measurable fun a ↦ c a • v a :=
  measurable_pi_iff.mpr fun i ↦ hc.mul ((measurable_pi_apply i).comp hv)

private lemma measurable_mulVec_fun {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {M : α → Matrix (Fin m) (Fin n) ℝ} {v : α → Fin n → ℝ}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable fun a ↦ M a *ᵥ v a := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul ((measurable_pi_apply j).comp hv)

private lemma measurable_snoc_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {f : α → Fin k → β} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ (Fin.snoc (f a) (g a) : Fin (k + 1) → β) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last] using hg
  | cast j =>
    change Measurable fun a ↦ (Fin.snoc (f a) (g a) : Fin (k + 1) → β) j.castSucc
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hf

private lemma measurable_cons_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {g : α → β} {f : α → Fin k → β} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun a ↦ (Fin.cons (g a) (f a) : Fin (k + 1) → β) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  induction i using Fin.cases with
  | zero =>
    simpa only [Fin.cons_zero] using hg
  | succ j =>
    change Measurable fun a ↦ (Fin.cons (g a) (f a) : Fin (k + 1) → β) j.succ
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hf

private lemma measurable_finInit {β : Type*} [MeasurableSpace β] {k : ℕ} :
    Measurable (Fin.init : (Fin (k + 1) → β) → (Fin k → β)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc

end MeasHelpers

/-! ### 1. Adaptive Matrix-Vector Query Protocol -/

section AdaptiveProtocol

/-- An adaptive deterministic `n`-query matrix-vector protocol on `d × d` real matrices:
at step `k : Fin n`, the query vector `query k` is a measurable function of the preceding
responses `Fin k → Fin d → ℝ`. -/
structure AdaptiveQueryProtocol (d n : ℕ) where
  /-- The query map at step `k`, taking the history of the first `k` responses. -/
  query : ∀ k : Fin n, (Fin k → Fin d → ℝ) → (Fin d → ℝ)
  /-- Measurability of the query map at each step `k`. -/
  measurable_query : ∀ k : Fin n, Measurable (query k)

private def prefixRestrict {d k m : ℕ} (hkm : k ≤ m)
    (t : Fin m → Fin d → ℝ) : Fin k → Fin d → ℝ :=
  fun i ↦ t ⟨i.1, lt_of_lt_of_le i.2 hkm⟩

/-- Truncated response transcript of an adaptive query protocol `P` on matrix `W` up to step
`k ≤ n`, defined by recursion on `k`. -/
@[expose] def AdaptiveQueryProtocol.responsesUpTo {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) : ∀ k : ℕ, k ≤ n → (Fin k → Fin d → ℝ)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := P.responsesUpTo W k (Nat.le_of_succ_le hk)
    Fin.snoc prev (W *ᵥ P.query ⟨k, hk⟩ prev)

/-- Full `n`-step response transcript `w_0, ..., w_{n-1}` of `P` on `W`. -/
@[expose] def AdaptiveQueryProtocol.responses {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) : Fin n → Fin d → ℝ :=
  P.responsesUpTo W n le_rfl

/-- Full `n`-step query vector sequence `v_0, ..., v_{n-1}` generated by `P` on `W`. -/
@[expose] def AdaptiveQueryProtocol.queries {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) : Fin n → Fin d → ℝ :=
  fun k ↦ P.query k (fun j : Fin k.1 ↦ P.responses W ⟨j.1, lt_trans j.2 k.2⟩)

/-- Definitional unfolding of `AdaptiveQueryProtocol.responses`. -/
theorem AdaptiveQueryProtocol.responses_def {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    P.responses W = P.responsesUpTo W n le_rfl := rfl

/-- Definitional unfolding of `AdaptiveQueryProtocol.queries`. -/
theorem AdaptiveQueryProtocol.queries_def {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    P.queries W = fun k ↦ P.query k (fun j : Fin k.1 ↦ P.responses W ⟨j.1, lt_trans j.2 k.2⟩) :=
  rfl

private lemma responsesUpTo_castLE {d n : ℕ} (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (i : Fin k),
      P.responsesUpTo W m hm ⟨i.1, lt_of_lt_of_le i.2 hkm⟩ =
        P.responsesUpTo W k (le_trans hkm hm) i
  | k, 0, hkm, _, i => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0; exact Fin.elim0 i
  | k, m + 1, hkm, hm, i => by
    by_cases hlt : k ≤ m
    · have him : i.1 < m := lt_of_lt_of_le i.2 hlt
      have hcast : (⟨i.1, lt_of_lt_of_le i.2 hkm⟩ : Fin (m + 1)) =
          Fin.castSucc ⟨i.1, him⟩ := rfl
      rw [AdaptiveQueryProtocol.responsesUpTo, hcast, Fin.snoc_castSucc]
      exact responsesUpTo_castLE P W hlt (Nat.le_of_succ_le hm) i
    · have hkm_eq : k = m + 1 := by omega
      subst hkm_eq; rfl

theorem AdaptiveQueryProtocol.responsesUpTo_eq_prefix {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) (W : Matrix (Fin d) (Fin d) ℝ) {k : ℕ} (hk : k ≤ n) :
    P.responsesUpTo W k hk = fun i : Fin k ↦ P.responses W ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
  funext i
  rw [AdaptiveQueryProtocol.responses_def]
  exact (responsesUpTo_castLE P W hk le_rfl i).symm

@[simp] theorem AdaptiveQueryProtocol.queries_apply {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) (W : Matrix (Fin d) (Fin d) ℝ) (k : Fin n) :
    P.queries W k = P.query k (fun j ↦ P.responses W ⟨j.1, lt_trans j.2 k.2⟩) := rfl

theorem AdaptiveQueryProtocol.responses_apply {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) (W : Matrix (Fin d) (Fin d) ℝ) (k : Fin n) :
    P.responses W k = W *ᵥ P.queries W k := by
  have hk1 : k.1 + 1 ≤ n := k.2
  have h1 := responsesUpTo_castLE P W hk1 le_rfl (Fin.last k.1)
  have hcast : (⟨(Fin.last k.1 : Fin (k.1 + 1)).1, lt_of_lt_of_le (Fin.last k.1).2 hk1⟩ :
      Fin n) = k := Fin.ext rfl
  rw [AdaptiveQueryProtocol.responses_def, ← hcast, h1, AdaptiveQueryProtocol.responsesUpTo,
    Fin.snoc_last, AdaptiveQueryProtocol.responsesUpTo_eq_prefix,
    AdaptiveQueryProtocol.queries_apply]
  rfl

private lemma measurable_responsesUpTo {d n : ℕ} (P : AdaptiveQueryProtocol d n) :
    ∀ (k : ℕ) (hk : k ≤ n), Measurable (fun W : Matrix (Fin d) (Fin d) ℝ ↦
      P.responsesUpTo W k hk)
  | 0, _ => measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
  | k + 1, hk => by
    have hprev := measurable_responsesUpTo P k (Nat.le_of_succ_le hk)
    have hq := (P.measurable_query ⟨k, hk⟩).comp hprev
    exact measurable_snoc_fun hprev (measurable_mulVec_fun measurable_id hq)

/-- The full response map `W ↦ P.responses W` is measurable. -/
@[fun_prop] theorem AdaptiveQueryProtocol.measurable_responses {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) : Measurable P.responses :=
  measurable_responsesUpTo P n le_rfl

/-- The full query map `W ↦ P.queries W` is measurable. -/
@[fun_prop] theorem AdaptiveQueryProtocol.measurable_queries {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) : Measurable P.queries := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  change Measurable fun W ↦ P.query k (fun j ↦ P.responses W ⟨j.1, lt_trans j.2 k.2⟩)
  refine (P.measurable_query k).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  exact (measurable_pi_apply _).comp P.measurable_responses

/-- An adaptive protocol is orthonormal if for every step `k` and every history `hist`,
the query vector `P.query k hist` has unit Euclidean norm and is orthogonal to all earlier
queries generated from prefixes of `hist`. -/
def AdaptiveQueryProtocol.IsOrthonormal {d n : ℕ} (P : AdaptiveQueryProtocol d n) : Prop :=
  ∀ (k : Fin n) (hist : Fin k.1 → Fin d → ℝ),
    P.query k hist ⬝ᵥ P.query k hist = 1 ∧
    ∀ j : Fin k.1,
      P.query k hist ⬝ᵥ P.query ⟨j.1, lt_trans j.2 k.2⟩
        (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩) = 0

/-- Characterization of `AdaptiveQueryProtocol.IsOrthonormal`. -/
@[simp] theorem AdaptiveQueryProtocol.isOrthonormal_iff {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) :
    P.IsOrthonormal ↔
      ∀ (k : Fin n) (hist : Fin k.1 → Fin d → ℝ),
        P.query k hist ⬝ᵥ P.query k hist = 1 ∧
        ∀ j : Fin k.1,
          P.query k hist ⬝ᵥ P.query ⟨j.1, lt_trans j.2 k.2⟩
            (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩) = 0 := Iff.rfl

/-- An adaptive protocol is linearly independent if for every step `k` and every history
`hist`, `P.query k hist` does not lie in the span of the preceding query vectors. -/
def AdaptiveQueryProtocol.IsLinearlyIndependent {d n : ℕ} (P : AdaptiveQueryProtocol d n) : Prop :=
  ∀ (k : Fin n) (hist : Fin k.1 → Fin d → ℝ),
    P.query k hist ∉ Submodule.span ℝ (Set.range fun j : Fin k.1 ↦
      P.query ⟨j.1, lt_trans j.2 k.2⟩ (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩))

/-- Characterization of `AdaptiveQueryProtocol.IsLinearlyIndependent`. -/
@[simp] theorem AdaptiveQueryProtocol.isLinearlyIndependent_iff {d n : ℕ}
    (P : AdaptiveQueryProtocol d n) :
    P.IsLinearlyIndependent ↔
      ∀ (k : Fin n) (hist : Fin k.1 → Fin d → ℝ),
        P.query k hist ∉ Submodule.span ℝ (Set.range fun j : Fin k.1 ↦
          P.query ⟨j.1, lt_trans j.2 k.2⟩ (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩)) := Iff.rfl

theorem AdaptiveQueryProtocol.IsOrthonormal.isLinearlyIndependent {d n : ℕ}
    {P : AdaptiveQueryProtocol d n} (hP : P.IsOrthonormal) : P.IsLinearlyIndependent := by
  intro k hist hmem
  obtain ⟨hnorm, horth⟩ := hP k hist
  set q := P.query k hist
  set prev : Fin k.1 → Fin d → ℝ :=
    fun j ↦ P.query ⟨j.1, lt_trans j.2 k.2⟩ (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩)
  have hperp : ∀ y ∈ Submodule.span ℝ (Set.range prev), q ⬝ᵥ y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact horth j
    | zero => simp
    | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
    | smul a x _ hx => simp [dotProduct_smul, hx]
  have h0 := hperp q hmem
  linarith

end AdaptiveProtocol

/-! ### 2. Orthonormalization of Adaptive Query Protocols (`n ≤ d`) -/

section Orthonormalization

private def gsResidual {d k : ℕ} (u : Fin k → Fin d → ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  v - ∑ j : Fin k, (v ⬝ᵥ u j) • u j

private lemma measurable_gsResidual {α : Type*} [MeasurableSpace α] {d k : ℕ}
    {u : α → Fin k → Fin d → ℝ} {v : α → Fin d → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ gsResidual (u a) (v a) := by
  refine hv.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have huj := (measurable_pi_apply j).comp hu
  exact measurable_smul_vec_fun (measurable_dotProduct_fun hv huj) huj

private lemma gsResidual_dotProduct_self_eq {d k : ℕ} {u : Fin k → Fin d → ℝ}
    (hu : ∀ i j : Fin k, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (v : Fin d → ℝ) (j : Fin k) :
    gsResidual u v ⬝ᵥ u j = 0 := by
  simp only [gsResidual, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsum : ∑ i : Fin k, v ⬝ᵥ u i * (u i ⬝ᵥ u j) = v ⬝ᵥ u j := by
    simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

private lemma exists_stdBasis_gsResidual_ne_zero {d k : ℕ} (hkd : k < d)
    (u : Fin k → Fin d → ℝ) :
    ∃ m : Fin d, gsResidual u (Pi.single m (1 : ℝ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hspan_basis : ∀ m : Fin d, (Pi.single m (1 : ℝ) : Fin d → ℝ) ∈
      Submodule.span ℝ (Set.range u) := fun m ↦ by
    have heq : (Pi.single m (1 : ℝ) : Fin d → ℝ) =
        ∑ j : Fin k, (Pi.single m (1 : ℝ) ⬝ᵥ u j) • u j := sub_eq_zero.mp (hall m)
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  have htop : (⊤ : Submodule ℝ (Fin d → ℝ)) ≤ Submodule.span ℝ (Set.range u) := fun x _ ↦ by
    have hx : x = ∑ m : Fin d, x m • (Pi.single m (1 : ℝ) : Fin d → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hspan_basis m)
  have hrank1 :
      Module.finrank ℝ (Fin d → ℝ) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
    rw [← finrank_top]; exact Submodule.finrank_mono htop
  have hrank2 : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ k :=
    (finrank_span_le_card (Set.range u)).trans (by
      simpa [Set.toFinset_range, Fintype.card_fin] using
        Finset.card_image_le (f := u) (s := Finset.univ))
  have hrank0 : Module.finrank ℝ (Fin d → ℝ) = d := by simp
  omega

private def pickCompletionVecAux {d k : ℕ} (hkd : k < d) (u : Fin k → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => gsResidual u (Pi.single ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hkd⟩ (1 : ℝ))
  | m + 1 =>
    if hm : m < d then
      let r := gsResidual u (Pi.single ⟨d - 1 - m, by omega⟩ (1 : ℝ))
      if r = 0 then pickCompletionVecAux hkd u m else r
    else pickCompletionVecAux hkd u m

private def pickCompletionVec {d k : ℕ} (hkd : k < d) (u : Fin k → Fin d → ℝ) : Fin d → ℝ :=
  pickCompletionVecAux hkd u d

private lemma pickCompletionVecAux_spec {d k : ℕ} (hkd : k < d) (u : Fin k → Fin d → ℝ) :
    ∀ s : ℕ, s ≤ d →
      (∃ m : Fin d, d - s ≤ m.1 ∧ gsResidual u (Pi.single m (1 : ℝ)) ≠ 0) →
        pickCompletionVecAux hkd u s ≠ 0 ∧
        ∃ m : Fin d, pickCompletionVecAux hkd u s = gsResidual u (Pi.single m (1 : ℝ))
  | 0, _, hex => by obtain ⟨m, hm, _⟩ := hex; omega
  | m + 1, hs, hex => by
    have hm_lt : m < d := hs
    let idx : Fin d := ⟨d - 1 - m, by omega⟩
    let r := gsResidual u (Pi.single idx (1 : ℝ))
    classical
    by_cases h0 : r = 0
    · have hex' : ∃ j : Fin d, d - m ≤ j.1 ∧ gsResidual u (Pi.single j (1 : ℝ)) ≠ 0 := by
        obtain ⟨j, hj1, hj2⟩ := hex
        have hj_ne : j ≠ idx := fun hjeq ↦ hj2 (hjeq ▸ h0)
        have hj_val_ne : j.1 ≠ d - 1 - m := fun h ↦ hj_ne (Fin.ext h)
        exact ⟨j, by omega, hj2⟩
      obtain ⟨h1, h2⟩ := pickCompletionVecAux_spec hkd u m (Nat.le_of_lt hm_lt) hex'
      simpa [pickCompletionVecAux, hm_lt, h0, idx, r] using And.intro h1 h2
    · simpa [pickCompletionVecAux, hm_lt, h0, idx, r] using And.intro h0 ⟨idx, rfl⟩

private lemma pickCompletionVec_ne_zero {d k : ℕ} (hkd : k < d) (u : Fin k → Fin d → ℝ) :
    pickCompletionVec hkd u ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_stdBasis_gsResidual_ne_zero hkd u
  exact (pickCompletionVecAux_spec hkd u d le_rfl ⟨m, by omega, hm⟩).1

private lemma pickCompletionVec_dotProduct_eq_zero {d k : ℕ} (hkd : k < d)
    {u : Fin k → Fin d → ℝ} (hu : ∀ i j : Fin k, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (j : Fin k) :
    pickCompletionVec hkd u ⬝ᵥ u j = 0 := by
  obtain ⟨m, hm⟩ := exists_stdBasis_gsResidual_ne_zero hkd u
  obtain ⟨m', hm'⟩ := (pickCompletionVecAux_spec hkd u d le_rfl ⟨m, by omega, hm⟩).2
  change pickCompletionVecAux hkd u d ⬝ᵥ u j = 0
  rw [hm']; exact gsResidual_dotProduct_self_eq hu _ j

private lemma measurable_pickCompletionVec {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (hkd : k < d) {u : α → Fin k → Fin d → ℝ} (hu : Measurable u) :
    Measurable fun a ↦ pickCompletionVec hkd (u a) := by
  classical
  have haux : ∀ s : ℕ, Measurable fun a ↦ pickCompletionVecAux hkd (u a) s := by
    intro s; induction s with
    | zero => exact measurable_gsResidual hu measurable_const
    | succ m ih =>
      by_cases hm : m < d
      · have hr := measurable_gsResidual hu
          (measurable_const : Measurable fun _ : α ↦ Pi.single (⟨d - 1 - m, by omega⟩ : Fin d) 1)
        simpa [pickCompletionVecAux, hm] using
          Measurable.ite (measurableSet_eq_fun hr measurable_const) ih hr
      · simpa [pickCompletionVecAux, hm] using ih
  exact haux d

private def normalizeVec {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ :=
  (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

private lemma measurable_normalizeVec {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f : α → Fin d → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ normalizeVec (f a) :=
  measurable_smul_vec_fun (measurable_dotProduct_fun hf hf).sqrt.inv hf

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hv ?_
  ext i
  have hi : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (by linarith [h0.symm]) (mul_self_nonneg (v i)))

private lemma normalizeVec_dotProduct_self {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    normalizeVec v ⬝ᵥ normalizeVec v = 1 := by
  have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
  simp only [normalizeVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  calc (Real.sqrt (v ⬝ᵥ v))⁻¹ * ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v))
      = (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v) := by
          rw [mul_inv, ← mul_assoc]
    _ = (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma normalizeVec_dotProduct_eq_zero {d : ℕ} {v w : Fin d → ℝ} (hvw : v ⬝ᵥ w = 0) :
    normalizeVec v ⬝ᵥ w = 0 := by
  simp [normalizeVec, smul_dotProduct, hvw]

private def gsStepQuery {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ k : ℕ, k ≤ n → (Fin k → Fin d → ℝ) →
      (Fin k → Fin d → ℝ) × (Fin k → Fin d → ℝ)
  | 0, _, _ => (Fin.elim0, Fin.elim0)
  | k + 1, hk, t =>
    let prev := gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)
    let uPrev := prev.1
    let wPrev := prev.2
    let vk := P.query ⟨k, hk⟩ wPrev
    let rk := gsResidual uPrev vk
    let uk := if rk = 0 then normalizeVec (pickCompletionVec (lt_of_lt_of_le hk hn) uPrev)
              else normalizeVec rk
    let wk :=
      (∑ j : Fin k, (vk ⬝ᵥ uPrev j) • Fin.init t j) +
        if rk = 0 then 0 else Real.sqrt (rk ⬝ᵥ rk) • t (Fin.last k)
    (Fin.snoc uPrev uk, Fin.snoc wPrev wk)

private lemma measurable_gsStepQuery {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ (k : ℕ) (hk : k ≤ n), Measurable (gsStepQuery hn P k hk)
  | 0, _ => (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk
      (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)
  | k + 1, hk => by
    let hprev := (measurable_gsStepQuery hn P k (Nat.le_of_succ_le hk)).comp measurable_finInit
    have huPrev := measurable_fst.comp hprev
    have hwPrev := measurable_snd.comp hprev
    have hvk := (P.measurable_query ⟨k, hk⟩).comp hwPrev
    have hrk := measurable_gsResidual huPrev hvk
    have hset : MeasurableSet {t : Fin (k + 1) → Fin d → ℝ | gsResidual
        (gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)).1
        (P.query ⟨k, hk⟩ (gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)).2) = 0} :=
      measurableSet_eq_fun hrk measurable_const
    let q := fun t : Fin (k + 1) → Fin d → ℝ ↦
      gsResidual (gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)).1
        (P.query ⟨k, hk⟩ (gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)).2)
    have huk : Measurable fun t ↦ if q t = 0
        then normalizeVec (pickCompletionVec (lt_of_lt_of_le hk hn)
          (gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)).1)
        else normalizeVec (q t) :=
      Measurable.ite hset
        (measurable_normalizeVec (measurable_pickCompletionVec (lt_of_lt_of_le hk hn) huPrev))
        (measurable_normalizeVec hrk)
    have hsum := Finset.measurable_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      measurable_smul_vec_fun (measurable_dotProduct_fun hvk ((measurable_pi_apply j).comp huPrev))
        ((measurable_pi_apply j).comp measurable_finInit)
    have hlast : Measurable fun t ↦ if q t = 0 then (0 : Fin d → ℝ)
        else Real.sqrt (q t ⬝ᵥ q t) • t (Fin.last k) :=
      Measurable.ite hset measurable_const
        (measurable_smul_vec_fun (measurable_dotProduct_fun hrk hrk).sqrt
          (measurable_pi_apply (Fin.last k)))
    exact (measurable_snoc_fun huPrev huk).prodMk (measurable_snoc_fun hwPrev (hsum.add hlast))

private lemma gsStepQuery_prefix {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) (t : Fin m → Fin d → ℝ) (i : Fin k),
      (gsStepQuery hn P m hm t).1 ⟨i.1, lt_of_lt_of_le i.2 hkm⟩ =
        (gsStepQuery hn P k (le_trans hkm hm) (prefixRestrict hkm t)).1 i ∧
      (gsStepQuery hn P m hm t).2 ⟨i.1, lt_of_lt_of_le i.2 hkm⟩ =
        (gsStepQuery hn P k (le_trans hkm hm) (prefixRestrict hkm t)).2 i
  | _, 0, hkm, _, _, i => by obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero hkm; exact Fin.elim0 i
  | k, m + 1, hkm, hm, t, i => by
    by_cases hlt : k ≤ m
    · have ih := gsStepQuery_prefix hn P hlt (Nat.le_of_succ_le hm) (Fin.init t) i
      change _ at ih
      have hpref : prefixRestrict hlt (Fin.init t) = prefixRestrict hkm t := rfl
      rw [hpref] at ih
      constructor
      · change (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Fin d → ℝ) _ _)
            (Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hlt⟩) = _
        rw [Fin.snoc_castSucc]; exact ih.1
      · change (Fin.snoc (α := fun _ : Fin (m + 1) ↦ Fin d → ℝ) _ _)
            (Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hlt⟩) = _
        rw [Fin.snoc_castSucc]; exact ih.2
    · obtain rfl : k = m + 1 := by omega
      exact ⟨rfl, rfl⟩

private lemma gsStepQuery_orthonormal {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ (k : ℕ) (hk : k ≤ n) (t : Fin k → Fin d → ℝ) (i j : Fin k),
      (gsStepQuery hn P k hk t).1 i ⬝ᵥ (gsStepQuery hn P k hk t).1 j = if i = j then 1 else 0
  | 0, _, _, i, _ => Fin.elim0 i
  | k + 1, hk, t, i, j => by
    classical
    have ih := gsStepQuery_orthonormal hn P k (Nat.le_of_succ_le hk) (Fin.init t)
    set prev := gsStepQuery hn P k (Nat.le_of_succ_le hk) (Fin.init t)
    set vk := P.query ⟨k, hk⟩ prev.2
    set rk := gsResidual prev.1 vk
    set uk := if rk = 0 then normalizeVec (pickCompletionVec (lt_of_lt_of_le hk hn) prev.1)
              else normalizeVec rk
    have huk_norm : uk ⬝ᵥ uk = 1 := by
      by_cases hr : rk = 0
      · simp only [uk, hr, ↓reduceIte]
        exact normalizeVec_dotProduct_self (pickCompletionVec_ne_zero _ _)
      · simp only [uk, hr, ↓reduceIte]; exact normalizeVec_dotProduct_self hr
    have huk_orth : ∀ m : Fin k, uk ⬝ᵥ prev.1 m = 0 := fun m ↦ by
      by_cases hr : rk = 0
      · simp only [uk, hr, ↓reduceIte]
        exact normalizeVec_dotProduct_eq_zero (pickCompletionVec_dotProduct_eq_zero _ ih m)
      · simp only [uk, hr, ↓reduceIte]
        exact normalizeVec_dotProduct_eq_zero (gsResidual_dotProduct_self_eq ih vk m)
    change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) prev.1 uk) i ⬝ᵥ
      (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) prev.1 uk) j = _
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simpa [Fin.snoc_last] using huk_norm
    · rename_i m
      simpa [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last m).ne'] using huk_orth m
    · rename_i i'
      simpa [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i').ne, dotProduct_comm] using
        huk_orth i'
    · rename_i i' j'
      simpa [Fin.snoc_castSucc, Fin.castSucc_inj] using ih i' j'

private def orthonormalProtocol {d n : ℕ} (hn : n ≤ d)
    (P : AdaptiveQueryProtocol d n) : AdaptiveQueryProtocol d n where
  query k hist :=
    let prev := gsStepQuery hn P k.1 (Nat.le_of_lt k.2) hist
    let rk := gsResidual prev.1 (P.query k prev.2)
    if rk = 0 then normalizeVec (pickCompletionVec (lt_of_lt_of_le k.2 hn) prev.1)
    else normalizeVec rk
  measurable_query k := by
    classical
    have hprev := measurable_gsStepQuery hn P k.1 (Nat.le_of_lt k.2)
    have huPrev := measurable_fst.comp hprev
    have hrk :=
      measurable_gsResidual huPrev ((P.measurable_query k).comp (measurable_snd.comp hprev))
    exact Measurable.ite (measurableSet_eq_fun hrk measurable_const)
      (measurable_normalizeVec (measurable_pickCompletionVec _ huPrev))
      (measurable_normalizeVec hrk)

private lemma orthonormalProtocol_isOrthonormal {d n : ℕ} (hn : n ≤ d)
    (P : AdaptiveQueryProtocol d n) :
    (orthonormalProtocol hn P).IsOrthonormal := by
  intro k hist
  classical
  have ih := gsStepQuery_orthonormal hn P k.1 (Nat.le_of_lt k.2) hist
  set prev := gsStepQuery hn P k.1 (Nat.le_of_lt k.2) hist
  set vk := P.query k prev.2
  set rk := gsResidual prev.1 vk
  refine ⟨by by_cases hr : rk = 0 <;> simp [orthonormalProtocol, prev, vk, rk, hr,
      normalizeVec_dotProduct_self, pickCompletionVec_ne_zero], fun j ↦ ?_⟩
  have hpref1 := (gsStepQuery_prefix hn P j.2 (Nat.le_of_lt k.2) hist (Fin.last j.1)).1
  have hj_eq : (⟨(Fin.last j.1).1, lt_of_lt_of_le (Fin.last j.1).2 j.2⟩ : Fin k.1) = j :=
    Fin.ext rfl
  rw [hj_eq] at hpref1
  have hinit_eq : Fin.init (prefixRestrict j.2 hist) =
      fun i : Fin j.1 ↦ hist ⟨i.1, lt_trans i.2 j.2⟩ := rfl
  have hprev_j : prev.1 j = (orthonormalProtocol hn P).query ⟨j.1, lt_trans j.2 k.2⟩
      (fun i ↦ hist ⟨i.1, lt_trans i.2 j.2⟩) := by
    rw [hpref1]; simp only [gsStepQuery, Fin.snoc_last, hinit_eq, orthonormalProtocol]
  rw [← hprev_j]
  change (if rk = 0 then normalizeVec (pickCompletionVec _ prev.1) else normalizeVec rk) ⬝ᵥ
    prev.1 j = 0
  by_cases hr : rk = 0
  · simp only [hr, ↓reduceIte]
    exact normalizeVec_dotProduct_eq_zero (pickCompletionVec_dotProduct_eq_zero _ ih j)
  · simp only [hr, ↓reduceIte]
    exact normalizeVec_dotProduct_eq_zero (gsResidual_dotProduct_self_eq ih vk j)

private lemma gsStepQuery_responsesUpTo {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (W : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (gsStepQuery hn P k hk ((orthonormalProtocol hn P).responsesUpTo W k hk)).1 =
        (fun j : Fin k ↦ (orthonormalProtocol hn P).queries W ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (gsStepQuery hn P k hk ((orthonormalProtocol hn P).responsesUpTo W k hk)).2 =
        P.responsesUpTo W k hk
  | 0, _ => ⟨funext fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    set Q := orthonormalProtocol hn P
    have hinit : Fin.init (Q.responsesUpTo W (k + 1) hk) = Q.responsesUpTo W k hk_le := by
      funext j; simp [Fin.init, AdaptiveQueryProtocol.responsesUpTo, Fin.snoc_castSucc]
    have ih := gsStepQuery_responsesUpTo hn P W k hk_le
    let tPrev := Q.responsesUpTo W k hk_le
    let prev := gsStepQuery hn P k hk_le tPrev
    let vk := P.query ⟨k, hk⟩ (P.responsesUpTo W k hk_le)
    let rk := gsResidual prev.1 vk
    have hQ_query : Q.queries W ⟨k, hk⟩ = Q.query ⟨k, hk⟩ tPrev := by
      rw [AdaptiveQueryProtocol.queries_apply, ← Q.responsesUpTo_eq_prefix W hk_le]
    have ht_last : (Q.responsesUpTo W (k + 1) hk) (Fin.last k) = W *ᵥ Q.query ⟨k, hk⟩ tPrev := by
      simp [Q, AdaptiveQueryProtocol.responsesUpTo, tPrev, Fin.snoc_last]
    have huk_eq : Q.query ⟨k, hk⟩ tPrev =
        if rk = 0 then normalizeVec (pickCompletionVec (lt_of_lt_of_le hk hn) prev.1)
        else normalizeVec rk := by
      change (let p := gsStepQuery hn P k hk_le tPrev
        let r := gsResidual p.1 (P.query ⟨k, hk⟩ p.2)
        if r = 0 then normalizeVec (pickCompletionVec _ p.1) else normalizeVec r) = _
      dsimp only []; rw [ih.2]
    have hwk_eq : (∑ j : Fin k, (vk ⬝ᵥ prev.1 j) • tPrev j) +
          (if rk = 0 then 0 else Real.sqrt (rk ⬝ᵥ rk) • (W *ᵥ Q.query ⟨k, hk⟩ tPrev)) =
        W *ᵥ vk := by
      have ht_mul : ∀ j : Fin k, tPrev j = W *ᵥ prev.1 j := fun j ↦ by
        simp only [tPrev, prev]
        rw [congrFun ih.1 j, congrFun (Q.responsesUpTo_eq_prefix W hk_le) j, Q.responses_apply]
      have hsum : ∑ j : Fin k, (vk ⬝ᵥ prev.1 j) • tPrev j =
          W *ᵥ (∑ j : Fin k, (vk ⬝ᵥ prev.1 j) • prev.1 j) := by
        simp_rw [ht_mul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [hsum]
      by_cases hr : rk = 0
      · simp [hr, (sub_eq_zero.mp hr).symm]
      · have hne := (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero hr)).ne'
        have hsc : Real.sqrt (rk ⬝ᵥ rk) • Q.query ⟨k, hk⟩ tPrev = rk := by
          simp only [huk_eq, hr, ↓reduceIte, normalizeVec, smul_smul, mul_inv_cancel₀ hne, one_smul]
        simp only [hr, ↓reduceIte]
        rw [← Matrix.mulVec_smul, hsc, ← Matrix.mulVec_add]
        congr 1; simp only [rk, gsResidual]; abel
    constructor
    · funext j; induction j using Fin.lastCases with
      | last =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k) = _
        rw [Fin.snoc_last, hinit]
        change (let p := gsStepQuery hn P k hk_le tPrev
          let r := gsResidual p.1 (P.query ⟨k, hk⟩ p.2)
          if r = 0 then normalizeVec (pickCompletionVec _ p.1) else normalizeVec r) = _
        dsimp only []; rw [ih.2, ← huk_eq, ← hQ_query]; rfl
      | cast j' =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc = _
        rw [Fin.snoc_castSucc, hinit]; exact congrFun ih.1 j'
    · funext j; induction j using Fin.lastCases with
      | last =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k) =
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k)
        simp only [Fin.snoc_last, hinit]; rw [ih.2, ht_last]; exact hwk_eq
      | cast j' =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc =
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc
        simp only [Fin.snoc_castSucc, hinit]; exact congrFun ih.2 j'

/-- **Orthonormalization of arbitrary adaptive protocols (`n ≤ d`)**: every measurable adaptive
`n`-query protocol `P` on `ℝ^{d × d}` admits an orthonormal adaptive protocol `Q` and a measurable
reconstruction map recovering `P.responses W` from `Q.responses W` for all matrices `W`. -/
theorem AdaptiveQueryProtocol.exists_orthonormal_refinement {d n : ℕ} (hn : n ≤ d)
    (P : AdaptiveQueryProtocol d n) :
    ∃ (Q : AdaptiveQueryProtocol d n)
      (reconstruct : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)),
      Q.IsOrthonormal ∧ Measurable reconstruct ∧
      ∀ W : Matrix (Fin d) (Fin d) ℝ, reconstruct (Q.responses W) = P.responses W :=
  ⟨orthonormalProtocol hn P, fun t ↦ (gsStepQuery hn P n le_rfl t).2,
    orthonormalProtocol_isOrthonormal hn P,
    measurable_snd.comp (measurable_gsStepQuery hn P n le_rfl),
    fun W ↦ (gsStepQuery_responsesUpTo hn P W n le_rfl).2⟩

private def gsForwardStep {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ k : ℕ, k ≤ n → (Fin k → Fin d → ℝ) → (Fin k → Fin d → ℝ)
  | 0, _, _ => Fin.elim0
  | k + 1, hk, w =>
    let tPrev := gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w)
    let uPrev := (gsStepQuery hn P k (Nat.le_of_succ_le hk) tPrev).1
    let vk := P.query ⟨k, hk⟩ (Fin.init w)
    let rk := gsResidual uPrev vk
    let tk := if rk = 0 then 0 else (Real.sqrt (rk ⬝ᵥ rk))⁻¹ •
      (w (Fin.last k) - ∑ j : Fin k, (vk ⬝ᵥ uPrev j) • tPrev j)
    Fin.snoc tPrev tk

private lemma measurable_gsForwardStep {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n) :
    ∀ (k : ℕ) (hk : k ≤ n), Measurable (gsForwardStep hn P k hk)
  | 0, _ => measurable_pi_iff.mpr fun i ↦ Fin.elim0 i
  | k + 1, hk => by
    let hprev := (measurable_gsForwardStep hn P k (Nat.le_of_succ_le hk)).comp measurable_finInit
    have huPrev := measurable_fst.comp
      ((measurable_gsStepQuery hn P k (Nat.le_of_succ_le hk)).comp hprev)
    have hvk := (P.measurable_query ⟨k, hk⟩).comp measurable_finInit
    have hrk := measurable_gsResidual huPrev hvk
    have hset : MeasurableSet {w : Fin (k + 1) → Fin d → ℝ |
        gsResidual (gsStepQuery hn P k (Nat.le_of_succ_le hk)
          (gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w))).1
          (P.query ⟨k, hk⟩ (Fin.init w)) = 0} :=
      measurableSet_eq_fun hrk measurable_const
    have hsum := Finset.measurable_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      measurable_smul_vec_fun
        (measurable_dotProduct_fun hvk ((measurable_pi_apply j).comp huPrev))
        ((measurable_pi_apply j).comp hprev)
    have htk : Measurable fun w : Fin (k + 1) → Fin d → ℝ ↦
        if gsResidual (gsStepQuery hn P k (Nat.le_of_succ_le hk)
            (gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w))).1
            (P.query ⟨k, hk⟩ (Fin.init w)) = 0
        then (0 : Fin d → ℝ)
        else (Real.sqrt (gsResidual (gsStepQuery hn P k (Nat.le_of_succ_le hk)
            (gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w))).1
            (P.query ⟨k, hk⟩ (Fin.init w)) ⬝ᵥ
          gsResidual (gsStepQuery hn P k (Nat.le_of_succ_le hk)
            (gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w))).1
            (P.query ⟨k, hk⟩ (Fin.init w))))⁻¹ •
          (w (Fin.last k) - ∑ j : Fin k, (P.query ⟨k, hk⟩ (Fin.init w) ⬝ᵥ
            (gsStepQuery hn P k (Nat.le_of_succ_le hk)
              (gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w))).1 j) •
              gsForwardStep hn P k (Nat.le_of_succ_le hk) (Fin.init w) j) :=
      Measurable.ite hset measurable_const
        (measurable_smul_vec_fun (measurable_dotProduct_fun hrk hrk).sqrt.inv
          ((measurable_pi_apply (Fin.last k)).sub hsum))
    exact measurable_snoc_fun hprev htk

private lemma gsForwardStep_responsesUpTo {d n : ℕ} (hn : n ≤ d) (P : AdaptiveQueryProtocol d n)
    (hP : P.IsLinearlyIndependent) (W : Matrix (Fin d) (Fin d) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      gsForwardStep hn P k hk (P.responsesUpTo W k hk) =
        (orthonormalProtocol hn P).responsesUpTo W k hk ∧
      ∀ j : Fin k,
        (gsStepQuery hn P k hk ((orthonormalProtocol hn P).responsesUpTo W k hk)).1 j ∈
          Submodule.span ℝ (Set.range fun i : Fin k ↦ P.queries W ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
  | 0, _ => ⟨funext fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1, hk => by
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ih := gsForwardStep_responsesUpTo hn P hP W k hk_le
    let Q := orthonormalProtocol hn P
    have hinit_w : Fin.init (P.responsesUpTo W (k + 1) hk) = P.responsesUpTo W k hk_le := by
      funext j; simp [Fin.init, AdaptiveQueryProtocol.responsesUpTo, Fin.snoc_castSucc]
    have hinit_t : Fin.init (Q.responsesUpTo W (k + 1) hk) = Q.responsesUpTo W k hk_le := by
      funext j; simp [Fin.init, AdaptiveQueryProtocol.responsesUpTo, Fin.snoc_castSucc]
    have hprev_resp := gsStepQuery_responsesUpTo hn P W k hk_le
    let wPrev := P.responsesUpTo W k hk_le
    let tPrev := Q.responsesUpTo W k hk_le
    let uPrev := (gsStepQuery hn P k hk_le tPrev).1
    let vPrev : Fin k → Fin d → ℝ := fun i ↦ P.queries W ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
    let vk := P.query ⟨k, hk⟩ wPrev
    let rk := gsResidual uPrev vk
    have hvPrev_eq : vPrev = fun j : Fin k ↦ P.query ⟨j.1, lt_trans j.2 hk⟩
        (fun i ↦ wPrev ⟨i.1, lt_trans i.2 j.2⟩) := by
      funext j; simp only [vPrev, AdaptiveQueryProtocol.queries_apply, wPrev,
        P.responsesUpTo_eq_prefix W hk_le]
    have hrk : rk ≠ 0 := by
      intro hr0
      have hspan : vk ∈ Submodule.span ℝ (Set.range uPrev) := by
        rw [sub_eq_zero.mp hr0]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j))
      have hle_span : Submodule.span ℝ (Set.range uPrev) ≤ Submodule.span ℝ (Set.range vPrev) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact ih.2 j
      exact hP ⟨k, hk⟩ wPrev (hvPrev_eq ▸ hle_span hspan)
    have hQ_rk : Q.query ⟨k, hk⟩ tPrev = normalizeVec rk := by
      change (let p := gsStepQuery hn P k hk_le tPrev
        let r := gsResidual p.1 (P.query ⟨k, hk⟩ p.2)
        if r = 0 then normalizeVec (pickCompletionVec _ p.1) else normalizeVec r) = _
      dsimp only []; rw [hprev_resp.2]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hrk
    constructor
    · funext j; induction j using Fin.lastCases with
      | last =>
        have ht_mul : ∀ m : Fin k, tPrev m = W *ᵥ uPrev m := fun m ↦ by
          simp only [tPrev, uPrev]
          rw [congrFun hprev_resp.1 m, congrFun (Q.responsesUpTo_eq_prefix W hk_le) m,
            Q.responses_apply]
        have hsum : ∑ m : Fin k, (vk ⬝ᵥ uPrev m) • tPrev m =
            W *ᵥ (∑ m : Fin k, (vk ⬝ᵥ uPrev m) • uPrev m) := by
          simp_rw [ht_mul, Matrix.mulVec_sum, Matrix.mulVec_smul]
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k) =
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k)
        simp only [Fin.snoc_last, hinit_w, ih.1]
        have hlast_w : P.responsesUpTo W (k + 1) hk (Fin.last k) = W *ᵥ vk := by
          simp [AdaptiveQueryProtocol.responsesUpTo, Fin.snoc_last, vk, wPrev]
        rw [hlast_w]
        change (if rk = 0 then 0 else (Real.sqrt (rk ⬝ᵥ rk))⁻¹ •
          (W *ᵥ vk - ∑ m : Fin k, (vk ⬝ᵥ uPrev m) • tPrev m)) = W *ᵥ Q.query ⟨k, hk⟩ tPrev
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk, hsum, ← Matrix.mulVec_sub]
        change (Real.sqrt (rk ⬝ᵥ rk))⁻¹ • (W *ᵥ rk) = _
        rw [hQ_rk, normalizeVec, Matrix.mulVec_smul]
      | cast j' =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc =
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hinit_w, ih.1]
    · let vSucc : Fin (k + 1) → Fin d → ℝ := fun i ↦ P.queries W ⟨i.1, lt_of_lt_of_le i.2 hk⟩
      have hsub : Submodule.span ℝ (Set.range vPrev) ≤ Submodule.span ℝ (Set.range vSucc) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i.castSucc, rfl⟩
      have hvk_mem : vk ∈ Submodule.span ℝ (Set.range vSucc) :=
        Submodule.subset_span ⟨Fin.last k, by
          simp only [vSucc, AdaptiveQueryProtocol.queries_apply, wPrev,
            P.responsesUpTo_eq_prefix W hk_le, vk]; rfl⟩
      intro j; induction j using Fin.lastCases with
      | last =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) (Fin.last k) ∈ _
        rw [Fin.snoc_last, hinit_t]
        change (let p := gsStepQuery hn P k hk_le tPrev
          let r := gsResidual p.1 (P.query ⟨k, hk⟩ p.2)
          if r = 0 then normalizeVec (pickCompletionVec _ p.1) else normalizeVec r) ∈ _
        dsimp only []; rw [hprev_resp.2]
        change (if rk = 0 then _ else normalizeVec rk) ∈ _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvk_mem
          (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hsub (ih.2 m))))
      | cast j' =>
        change (Fin.snoc (α := fun _ : Fin (k + 1) ↦ Fin d → ℝ) _ _) j'.castSucc ∈ _
        rw [Fin.snoc_castSucc, hinit_t]; exact hsub (ih.2 j')

/-- **Exact converse orthonormalization for linearly independent adaptive protocols (`n ≤ d`)**:
when `P` is linearly independent, there is a measurable map `toOrthonormal` recovering
`Q.responses W` from `P.responses W`, in addition to the measurable `reconstruct` map. -/
theorem AdaptiveQueryProtocol.exists_orthonormal_equiv {d n : ℕ} (hn : n ≤ d)
    (P : AdaptiveQueryProtocol d n) (hP : P.IsLinearlyIndependent) :
    ∃ (Q : AdaptiveQueryProtocol d n)
      (reconstruct toOrthonormal : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)),
      Q.IsOrthonormal ∧ Measurable reconstruct ∧ Measurable toOrthonormal ∧
      (∀ W : Matrix (Fin d) (Fin d) ℝ, reconstruct (Q.responses W) = P.responses W) ∧
      (∀ W : Matrix (Fin d) (Fin d) ℝ, toOrthonormal (P.responses W) = Q.responses W) :=
  ⟨orthonormalProtocol hn P, fun t ↦ (gsStepQuery hn P n le_rfl t).2,
    gsForwardStep hn P n le_rfl, orthonormalProtocol_isOrthonormal hn P,
    measurable_snd.comp (measurable_gsStepQuery hn P n le_rfl),
    measurable_gsForwardStep hn P n le_rfl,
    fun W ↦ (gsStepQuery_responsesUpTo hn P W n le_rfl).2,
    fun W ↦ (gsForwardStep_responsesUpTo hn P hP W n le_rfl).1⟩

end Orthonormalization

end Papers.arxiv_2506_22701
