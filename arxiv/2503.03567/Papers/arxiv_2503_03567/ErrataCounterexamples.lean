module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Mathieu, "Visual tests using
   several safe confidence intervals", arXiv:2503.03567, https://arxiv.org/abs/2503.03567.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03567.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Explicit Counterexamples to Unrepaired Claims in `arXiv:2503.03567`

This module constructs compiling probability-space counterexamples under standard Lean axioms
for three discrepancies identified in Timothée Mathieu, *Visual tests using several safe
confidence intervals* (`arXiv:2503.03567`):

1. **Unrepaired Theorem 7 (`theorem7_nonmonotone_counterexample`)**: In `\label{th:typeIerror}`,
   the Type I error bound is stated assuming only $\mathbb{E}_P[X] = \mathbb{E}_Q[Y]$, $t_0 \ge 0$,
   and deterministic weights for $t \le t_0$, omitting the non-increasing weight assumption used
   later in the proof. On a product Bernoulli space with $t_0 = 1$, $\alpha = 1 / 160$, and
   increasing deterministic weights after $t_0$, the Theorem 7 upper bound equals $9 / 12800$,
   whereas $\mathbb{P}(\exists n, m \ge 1,\, C_n(\alpha; X, W) < C_m(\alpha; Y, W)) \ge (7 / 8)^{52}
   > 9 / 12800$.
2. **Unrepaired Theorem 10 (`theorem10_unscaled_length_counterexample`)**: In
   `\label{eq:length_hoeffding}` and `\label{th:typeII_hoeffding}`, $L_H(P)$ is written with
   $n v / 8 + \log(2 / \alpha)$ in place of $n v (b_P - a_P)^2 / 8 + \log(2 / \alpha)$. On
   $\mathrm{Ber}(0, 20; 1/2)$ vs. $\mathrm{Ber}(5, 25; 1/2)$ with $n = m = 64$,
   $c = 4$, and $\alpha = 2 e^{-2}$, the unscaled formula gives $L_H^{\mathrm{lit}}(P) =
   L_H^{\mathrm{lit}}(Q) = 2 < 5 = \Delta$, yet the overlap probability is at least $225 / 1024 >
   4 e^{-82 / 25}$.
3. **Two-parameter Ville inequality (`two_param_ville_counterexample`)**: In the proof of
   Lemma 6, Ville's inequality is invoked directly for the product
   $M_n N_m$ of two independent nonnegative martingales with $M_0 = N_0 = 1$. On the uniform
   space $\mathrm{Bool} \times \mathrm{Bool}$, two independent stopped martingales satisfy
   $\mathbb{P}(\exists n, m \ge 1,\, M_n N_m \ge 2) = 3 / 4 > 1 / 2$.

## Main declarations

- `Papers.arxiv_2503_03567.theorem7_nonmonotone_counterexample`
- `Papers.arxiv_2503_03567.theorem10_unscaled_length_counterexample`
- `Papers.arxiv_2503_03567.two_param_ville_counterexample`

## Source correspondence

From `article.tex`:
- `\label{th:typeIerror}`: `theorem7_nonmonotone_counterexample`.
- `\label{eq:length_hoeffding}`, `\label{th:typeII_hoeffding}`:
  `theorem10_unscaled_length_counterexample`.
- `\label{lem:elln}` (proof, Eq. `(eq:ville1)`): `two_param_ville_counterexample`.
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_03567

/-! ### Auxiliary product-measure and algebraic helpers -/

section Helpers

private lemma cex_integral_comp_of_measurePreserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hmp : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, (g ∘ φ) x ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

private lemma cex_iIndepFun_fst {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {Y : ι → α → ℝ} (hY : iIndepFun Y μ) :
    iIndepFun (fun i (ω : α × β) ↦ Y i ω.1) (μ.prod ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY ⊢
  intro S s hs
  have hinter : (⋂ i ∈ S, (fun ω : α × β ↦ Y i ω.1) ⁻¹' s i) =
      (⋂ i ∈ S, Y i ⁻¹' s i) ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  have hsingle : ∀ i, (fun ω : α × β ↦ Y i ω.1) ⁻¹' s i = (Y i ⁻¹' s i) ×ˢ Set.univ := by
    intro i; ext ⟨a, b⟩; simp
  rw [hinter, Measure.prod_prod, measure_univ, mul_one, hY S hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hsingle i, Measure.prod_prod, measure_univ, mul_one]

private lemma cex_iIndepFun_snd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : ι → β → ℝ} (hY : iIndepFun Y ν) :
    iIndepFun (fun i (ω : α × β) ↦ Y i ω.2) (μ.prod ν) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY ⊢
  intro S s hs
  have hinter : (⋂ i ∈ S, (fun ω : α × β ↦ Y i ω.2) ⁻¹' s i) =
      Set.univ ×ˢ (⋂ i ∈ S, Y i ⁻¹' s i) := by
    ext ⟨a, b⟩; simp
  have hsingle : ∀ i, (fun ω : α × β ↦ Y i ω.2) ⁻¹' s i = Set.univ ×ˢ (Y i ⁻¹' s i) := by
    intro i; ext ⟨a, b⟩; simp
  rw [hinter, Measure.prod_prod, measure_univ, one_mul, hY S hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hsingle i, Measure.prod_prod, measure_univ, one_mul]

private lemma cex_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma typeIConstant_eq (a_P b_P a_Q b_Q : ℝ) (w_X w_Y : ℕ → ℝ) (t₀ : ℕ) :
    typeIConstant a_P b_P a_Q b_Q w_X w_Y t₀ =
      max
        ((∑ t ∈ Finset.range t₀, w_X t / (1 - w_X t * (b_P - a_P))) /
          (∑ t ∈ Finset.range t₀, w_X t / (1 + w_X t * (b_P - a_P))))
        ((∑ t ∈ Finset.range t₀, w_Y t / (1 - w_Y t * (b_Q - a_Q))) /
          (∑ t ∈ Finset.range t₀, w_Y t / (1 + w_Y t * (b_Q - a_Q)))) :=
  rfl

private lemma hoeffdingFixedWeight_eq (a b : ℝ) (n : ℕ) (c α : ℝ) :
    hoeffdingFixedWeight a b n c α =
      (1 / (b - a)) * (1 / (1 + Real.sqrt ((n : ℝ) / (8 * c ^ 2 * Real.log (2 / α))))) :=
  rfl

private lemma fixedTimeLengthBoundLit_eq (a b : ℝ) (n : ℕ) (c α : ℝ) :
    fixedTimeLengthBoundLit a b n c α =
      let w := hoeffdingFixedWeight a b n c α
      let v := w ^ 2 / (1 - w * (b - a))
      2 * ((n : ℝ) * w - Real.sqrt ((n : ℝ) ^ 2 * w ^ 2 -
        2 * (n : ℝ) * v * ((n : ℝ) * v / 8 + Real.log (2 / α)))) / ((n : ℝ) * v) :=
  rfl

end Helpers

/-! ### 1. Counterexample to unrepaired Theorem 7 (non-monotone weights) -/

section Counterexample7

/-- Sample space `(Fin 52 → Bool) × (Fin 51 → Bool)` for the Theorem 7 counterexample. -/
abbrev Counterexample7Space : Type := (Fin 52 → Bool) × (Fin 51 → Bool)

private noncomputable def cex7ProbX : I := ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def cex7ProbY : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def cex7MeasX : Measure (Fin 52 → Bool) :=
  Measure.pi fun _ : Fin 52 ↦ Ber(true, false, cex7ProbX)

private noncomputable def cex7MeasY : Measure (Fin 51 → Bool) :=
  Measure.pi fun _ : Fin 51 ↦ Ber(true, false, cex7ProbY)

private instance : IsProbabilityMeasure cex7MeasX := by
  unfold cex7MeasX; infer_instance

private instance : IsProbabilityMeasure cex7MeasY := by
  unfold cex7MeasY; infer_instance

/-- Product Bernoulli probability measure on `Counterexample7Space`. -/
noncomputable def counterexample7Measure : Measure Counterexample7Space :=
  cex7MeasX.prod cex7MeasY

instance : IsProbabilityMeasure counterexample7Measure := by
  unfold counterexample7Measure; infer_instance

/-- First sample sequence `X_k` supported on `[0, 1]` with `E[X_k] = 1 / 8`. -/
noncomputable def counterexample7X (k : ℕ) (ω : Counterexample7Space) : ℝ :=
  if h : k < 52 then (if ω.1 ⟨k, h⟩ then 1 else 0) else 1 / 8

/-- Second sample sequence `Y_k` supported on `[1 / 8 - 1 / 500, 1 / 8 + 1 / 500]` with
`E[Y_k] = 1 / 8`. -/
noncomputable def counterexample7Y (k : ℕ) (ω : Counterexample7Space) : ℝ :=
  if h : k < 51 then
    (if ω.2 ⟨k, h⟩ then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ))
  else 1 / 8

/-- Deterministic non-monotone weights `W_k(X)` (`1 / 9` at `k = 0`, `99 / 100` for `k ≥ 1`). -/
noncomputable def counterexample7WX (k : ℕ) : ℝ :=
  if k = 0 then 1 / 9 else 99 / 100

/-- Deterministic non-monotone weights `W_k(Y)` (`250 / 9` at `k = 0`, `495 / 2` for `k ≥ 1`). -/
noncomputable def counterexample7WY (k : ℕ) : ℝ :=
  if k = 0 then 250 / 9 else 495 / 2

private lemma cex7X_mem_Icc (k : ℕ) (ω : Counterexample7Space) :
    counterexample7X k ω ∈ Icc (0 : ℝ) 1 := by
  unfold counterexample7X
  split_ifs <;> constructor <;> norm_num

private lemma cex7Y_mem_Icc (k : ℕ) (ω : Counterexample7Space) :
    counterexample7Y k ω ∈ Icc (1 / 8 - 1 / 500 : ℝ) (1 / 8 + 1 / 500) := by
  unfold counterexample7Y
  split_ifs <;> constructor <;> norm_num

private lemma cex7_integral_X (k : ℕ) :
    ∫ ω, counterexample7X k ω ∂counterexample7Measure = 1 / 8 := by
  unfold counterexample7X counterexample7Measure
  split_ifs with hk
  · let i : Fin 52 := ⟨k, hk⟩
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hcomp : (fun ω : Counterexample7Space ↦ if ω.1 i then (1 : ℝ) else 0) =
        f ∘ (Function.eval i) ∘ Prod.fst := rfl
    have hmp : MeasurePreserving ((Function.eval i) ∘ Prod.fst)
        (cex7MeasX.prod cex7MeasY) Ber(true, false, cex7ProbX) :=
      (measurePreserving_eval _ i).comp measurePreserving_fst
    rw [hcomp, cex_integral_comp_of_measurePreserving hmp (measurable_of_finite f),
      integral_bernoulliMeasure]
    simp [f, cex7ProbX]
  · simp

private lemma cex7_integral_Y (k : ℕ) :
    ∫ ω, counterexample7Y k ω ∂counterexample7Measure = 1 / 8 := by
  unfold counterexample7Y counterexample7Measure
  split_ifs with hk
  · let i : Fin 51 := ⟨k, hk⟩
    let f : Bool → ℝ := fun b ↦ if b then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ)
    have hcomp :
        (fun ω : Counterexample7Space ↦
          if ω.2 i then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ)) =
        f ∘ (Function.eval i) ∘ Prod.snd := rfl
    have hmp : MeasurePreserving ((Function.eval i) ∘ Prod.snd)
        (cex7MeasX.prod cex7MeasY) Ber(true, false, cex7ProbY) :=
      (measurePreserving_eval _ i).comp measurePreserving_snd
    rw [hcomp, cex_integral_comp_of_measurePreserving hmp (measurable_of_finite f),
      integral_bernoulliMeasure]
    simp [f, cex7ProbY]
    norm_num
  · simp

private lemma cex7_iIndepFun_X :
    iIndepFun (fun k : Fin 52 ↦ counterexample7X k) counterexample7Measure := by
  have hind : iIndepFun (fun (k : Fin 52) (f : Fin 52 → Bool) ↦
      if f k then (1 : ℝ) else 0) cex7MeasX :=
    iIndepFun_pi (X := fun (_ : Fin 52) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hcomp : (fun (k : Fin 52) (ω : Counterexample7Space) ↦ counterexample7X k ω) =
      fun k ω ↦ (fun f : Fin 52 → Bool ↦ if f k then (1 : ℝ) else 0) ω.1 := by
    ext k ω
    simp [counterexample7X, k.isLt]
  rw [hcomp]
  exact cex_iIndepFun_fst hind

private lemma cex7_iIndepFun_Y :
    iIndepFun (fun k : Fin 51 ↦ counterexample7Y k) counterexample7Measure := by
  have hind : iIndepFun (fun (k : Fin 51) (f : Fin 51 → Bool) ↦
      if f k then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ)) cex7MeasY :=
    iIndepFun_pi (X := fun (_ : Fin 51) (b : Bool) ↦
        if b then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ))
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hcomp : (fun (k : Fin 51) (ω : Counterexample7Space) ↦ counterexample7Y k ω) =
      fun k ω ↦ (fun f : Fin 51 → Bool ↦
        if f k then (1 / 8 + 1 / 500 : ℝ) else (1 / 8 - 1 / 500 : ℝ)) ω.2 := by
    ext k ω
    simp [counterexample7Y, k.isLt]
  rw [hcomp]
  exact cex_iIndepFun_snd hind

private lemma cex7_typeIConstant :
    typeIConstant 0 1 (1 / 8 - 1 / 500) (1 / 8 + 1 / 500)
      counterexample7WX counterexample7WY 1 = 5 / 4 := by
  rw [typeIConstant_eq]
  simp only [Finset.range_one, Finset.sum_singleton,
    counterexample7WX, counterexample7WY, ↓reduceIte]
  norm_num

private lemma cex7_rhs_val :
    let α : ℝ := 1 / 160
    let C := typeIConstant 0 1 (1 / 8 - 1 / 500) (1 / 8 + 1 / 500)
      counterexample7WX counterexample7WY 1
    α * (α * C / 4) ^ (1 / (1 + C)) +
      (1 / 4) * α ^ 2 * (4 / (α * C)) ^ (C / (1 + C)) = 9 / 12800 := by
  dsimp only
  rw [cex7_typeIConstant]
  have h1 : ((1 / 160 : ℝ) * (5 / 4) / 4) ^ (1 / (1 + (5 / 4 : ℝ))) = 1 / 16 := by
    have hbase : (1 / 160 : ℝ) * (5 / 4) / 4 = (1 / 2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hexp : (1 : ℝ) / (1 + 5 / 4) = 4 / 9 := by norm_num
    rw [hbase, hexp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((4 : ℝ) / ((1 / 160) * (5 / 4))) ^ ((5 / 4 : ℝ) / (1 + 5 / 4)) = 32 := by
    have hbase : (4 : ℝ) / ((1 / 160) * (5 / 4)) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hexp : (5 / 4 : ℝ) / (1 + 5 / 4) = 5 / 9 := by norm_num
    rw [hbase, hexp, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1, h2]
  norm_num

private def cex7Event : Set Counterexample7Space :=
  {ω | ∀ k : Fin 52, ω.1 k = false}

private lemma cex7Event_prob :
    counterexample7Measure.real cex7Event = (7 / 8 : ℝ) ^ 52 := by
  have heq : cex7Event = (Set.univ.pi fun _ : Fin 52 ↦ ({false} : Set Bool)) ×ˢ Set.univ := by
    ext ω
    simp [cex7Event]
  rw [measureReal_def, heq, counterexample7Measure, Measure.prod_prod, measure_univ, mul_one]
  unfold cex7MeasX
  rw [Measure.pi_pi]
  have hsingle : Ber(true, false, cex7ProbX) {false} = ENNReal.ofReal (7 / 8 : ℝ) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) rfl]
    have hnn : unitInterval.toNNReal (σ cex7ProbX) = ⟨7 / 8, by norm_num⟩ := by
      apply Subtype.ext
      change (σ cex7ProbX : ℝ) = 7 / 8
      simp [cex7ProbX]
      norm_num
    rw [hnn]
    exact ENNReal.ofReal_coe_nnreal.symm
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7 / 8),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (7 / 8) ^ 52)]

private lemma cex7Event_subset_sep :
    cex7Event ⊆ {ω | ∃ n ≥ 1, ∃ m ≥ 1,
      intervalLt
        (eConfInterval counterexample7X (fun k _ ↦ counterexample7WX k) (1 / 160) n ω)
        (eConfInterval counterexample7Y (fun k _ ↦ counterexample7WY k) (1 / 160) m ω)} := by
  intro ω hω
  refine ⟨52, by omega, 51, by omega, ?_⟩
  rw [intervalLt_def, ciUpper_def, ciLower_def]
  set CX := eConfInterval counterexample7X (fun k _ ↦ counterexample7WX k) (1 / 160) 52 ω
  set CY := eConfInterval counterexample7Y (fun k _ ↦ counterexample7WY k) (1 / 160) 51 ω
  set z₁ : ℝ := 1 / 8 - 1 / 399
  set z₂ : ℝ := 1 / 8 - 1 / 401
  have h0CX : (0 : ℝ) ∈ CX := by
    rw [mem_eConfInterval_iff, eVarProcess_def]
    have hprod0 : ∀ k ∈ Finset.range 52, counterexample7X k ω - 0 = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp [counterexample7X, hk, hω ⟨k, hk⟩]
    rw [Finset.prod_eq_one fun k hk ↦ by rw [hprod0 k hk, mul_zero, add_zero],
      Finset.prod_eq_one fun k hk ↦ by rw [hprod0 k hk, mul_zero, sub_zero], max_self]
    norm_num
  have hCX_bdd : ∀ u ∈ CX, u ≤ z₁ := by
    intro u hu
    by_contra! hlt
    rw [mem_eConfInterval_iff, eVarProcess_def] at hu
    have hprod : (3203 / 3160 : ℝ) * (357909 / 319200 : ℝ) ^ 51 ≤
        ∏ k ∈ Finset.range 52, (1 - counterexample7WX k * (counterexample7X k ω - u)) := by
      have hsplit : Finset.range 52 = insert 0 (Finset.Ico 1 52) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have h0 : (3203 / 3160 : ℝ) ≤
          1 - counterexample7WX 0 * (counterexample7X 0 ω - u) := by
        have hX0 : counterexample7X 0 ω = 0 := by
          have hk0 : ω.1 0 = false := hω 0
          simp [counterexample7X, hk0]
        rw [hX0, counterexample7WX]
        simp only [↓reduceIte]
        dsimp only [z₁] at hlt
        linarith
      have hrest : (357909 / 319200 : ℝ) ^ 51 ≤
          ∏ k ∈ Finset.Ico 1 52, (1 - counterexample7WX k * (counterexample7X k ω - u)) := by
        have hle_prod : ∏ _k ∈ Finset.Ico 1 52, (357909 / 319200 : ℝ) ≤
            ∏ k ∈ Finset.Ico 1 52, (1 - counterexample7WX k * (counterexample7X k ω - u)) := by
          refine cex_prod_le_prod _ _ _ (fun _ _ ↦ by norm_num) fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hXk : counterexample7X k ω = 0 := by
            have hkk : ω.1 ⟨k, hk.2⟩ = false := hω ⟨k, hk.2⟩
            simp [counterexample7X, hk.2, hkk]
          rw [hXk, counterexample7WX, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          dsimp only [z₁] at hlt
          linarith
        have hconst : ∏ _k ∈ Finset.Ico 1 52, (357909 / 319200 : ℝ) =
            (357909 / 319200 : ℝ) ^ 51 := by
          rw [Finset.prod_const, Nat.card_Ico]
        linarith
      exact mul_le_mul h0 hrest (by norm_num) (by linarith)
    have hmax : (1 / 2 : ℝ) * ((3203 / 3160 : ℝ) * (357909 / 319200 : ℝ) ^ 51) ≤
        (1 / 2 : ℝ) *
          max (∏ k ∈ Finset.range 52, (1 + counterexample7WX k * (counterexample7X k ω - u)))
            (∏ k ∈ Finset.range 52, (1 - counterexample7WX k * (counterexample7X k ω - u))) :=
      mul_le_mul_of_nonneg_left (hprod.trans (le_max_right _ _)) (by norm_num)
    have hnum : (160 : ℝ) < (1 / 2 : ℝ) * ((3203 / 3160 : ℝ) * (357909 / 319200 : ℝ) ^ 51) := by
      norm_num
    linarith
  let Wtot : ℝ := ∑ k ∈ Finset.range 51, counterexample7WY k
  have hWpos : 0 < Wtot := by
    refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, by simp⟩
    unfold counterexample7WY
    split_ifs <;> norm_num
  let zY : ℝ := (∑ k ∈ Finset.range 51, counterexample7WY k * counterexample7Y k ω) / Wtot
  have hzY_mem : zY ∈ CY := by
    rw [mem_eConfInterval_iff, eVarProcess_def]
    have hsum0 : ∑ k ∈ Finset.range 51, counterexample7WY k * (counterexample7Y k ω - zY) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change (∑ k ∈ Finset.range 51, counterexample7WY k * counterexample7Y k ω) -
        Wtot * zY = 0
      dsimp only [zY]
      rw [mul_div_cancel₀ _ hWpos.ne', sub_self]
    have hlo : (1 / 8 - 1 / 500 : ℝ) ≤ zY := by
      rw [le_div_iff₀ hWpos]
      calc
        (1 / 8 - 1 / 500 : ℝ) * Wtot
            = ∑ k ∈ Finset.range 51, counterexample7WY k * (1 / 8 - 1 / 500 : ℝ) := by
              dsimp only [Wtot]; rw [Finset.mul_sum]; congr 1 with k; ring
        _ ≤ ∑ k ∈ Finset.range 51, counterexample7WY k * counterexample7Y k ω := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hw : 0 ≤ counterexample7WY k := by
                unfold counterexample7WY; split_ifs <;> norm_num
              exact mul_le_mul_of_nonneg_left (cex7Y_mem_Icc k ω).1 hw
    have hhi : zY ≤ (1 / 8 + 1 / 500 : ℝ) := by
      rw [div_le_iff₀ hWpos]
      calc
        ∑ k ∈ Finset.range 51, counterexample7WY k * counterexample7Y k ω
            ≤ ∑ k ∈ Finset.range 51, counterexample7WY k * (1 / 8 + 1 / 500 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hw : 0 ≤ counterexample7WY k := by
                unfold counterexample7WY; split_ifs <;> norm_num
              exact mul_le_mul_of_nonneg_left (cex7Y_mem_Icc k ω).2 hw
        _ = (1 / 8 + 1 / 500 : ℝ) * Wtot := by
              dsimp only [Wtot]; rw [Finset.mul_sum]; congr 1 with k; ring
    have hp1 :
        ∏ k ∈ Finset.range 51, (1 + counterexample7WY k * (counterexample7Y k ω - zY)) ≤ 1 := by
      have hle1 :
          ∏ k ∈ Finset.range 51, (1 + counterexample7WY k * (counterexample7Y k ω - zY)) ≤
          ∏ k ∈ Finset.range 51, Real.exp (counterexample7WY k * (counterexample7Y k ω - zY)) := by
        refine cex_prod_le_prod _ _ _ (fun k _ ↦ ?_)
          (fun k _ ↦ by
            linarith [Real.add_one_le_exp (counterexample7WY k * (counterexample7Y k ω - zY))])
        have hdiff : -(1 / 250 : ℝ) ≤ counterexample7Y k ω - zY := by
          linarith [(cex7Y_mem_Icc k ω).1, hhi]
        unfold counterexample7WY
        split_ifs <;> nlinarith
      rw [← Real.exp_sum, hsum0, Real.exp_zero] at hle1
      exact hle1
    have hp2 :
        ∏ k ∈ Finset.range 51, (1 - counterexample7WY k * (counterexample7Y k ω - zY)) ≤ 1 := by
      have hle2 :
          ∏ k ∈ Finset.range 51, (1 - counterexample7WY k * (counterexample7Y k ω - zY)) ≤
          ∏ k ∈ Finset.range 51,
            Real.exp (-(counterexample7WY k * (counterexample7Y k ω - zY))) := by
        refine cex_prod_le_prod _ _ _ (fun k _ ↦ ?_)
          (fun k _ ↦ by
            linarith [Real.add_one_le_exp (-(counterexample7WY k * (counterexample7Y k ω - zY)))])
        have hdiff : counterexample7Y k ω - zY ≤ (1 / 250 : ℝ) := by
          linarith [(cex7Y_mem_Icc k ω).2, hlo]
        unfold counterexample7WY
        split_ifs <;> nlinarith
      rw [← Real.exp_sum, Finset.sum_neg_distrib, hsum0, neg_zero, Real.exp_zero] at hle2
      exact hle2
    have hmax : max (∏ k ∈ Finset.range 51, (1 + counterexample7WY k * (counterexample7Y k ω - zY)))
        (∏ k ∈ Finset.range 51, (1 - counterexample7WY k * (counterexample7Y k ω - zY))) ≤ 1 :=
      max_le hp1 hp2
    linarith
  have hCY_bdd : ∀ v ∈ CY, z₂ ≤ v := by
    intro v hv
    by_contra! hlt
    rw [mem_eConfInterval_iff, eVarProcess_def] at hv
    have hprod : (4065 / 4010 : ℝ) * (90001 / 80200 : ℝ) ^ 50 ≤
        ∏ k ∈ Finset.range 51, (1 + counterexample7WY k * (counterexample7Y k ω - v)) := by
      have hsplit : Finset.range 51 = insert 0 (Finset.Ico 1 51) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have h0 : (4065 / 4010 : ℝ) ≤
          1 + counterexample7WY 0 * (counterexample7Y 0 ω - v) := by
        have hY0 := (cex7Y_mem_Icc 0 ω).1
        rw [counterexample7WY]
        simp only [↓reduceIte]
        dsimp only [z₂] at hlt
        linarith
      have hrest : (90001 / 80200 : ℝ) ^ 50 ≤
          ∏ k ∈ Finset.Ico 1 51, (1 + counterexample7WY k * (counterexample7Y k ω - v)) := by
        have hle_prod : ∏ _k ∈ Finset.Ico 1 51, (90001 / 80200 : ℝ) ≤
            ∏ k ∈ Finset.Ico 1 51, (1 + counterexample7WY k * (counterexample7Y k ω - v)) := by
          refine cex_prod_le_prod _ _ _ (fun _ _ ↦ by norm_num) fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hYk := (cex7Y_mem_Icc k ω).1
          rw [counterexample7WY, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          dsimp only [z₂] at hlt
          linarith
        have hconst : ∏ _k ∈ Finset.Ico 1 51, (90001 / 80200 : ℝ) =
            (90001 / 80200 : ℝ) ^ 50 := by
          rw [Finset.prod_const, Nat.card_Ico]
        linarith
      exact mul_le_mul h0 hrest (by norm_num) (by linarith)
    have hmax : (1 / 2 : ℝ) * ((4065 / 4010 : ℝ) * (90001 / 80200 : ℝ) ^ 50) ≤
        (1 / 2 : ℝ) *
          max (∏ k ∈ Finset.range 51, (1 + counterexample7WY k * (counterexample7Y k ω - v)))
            (∏ k ∈ Finset.range 51, (1 - counterexample7WY k * (counterexample7Y k ω - v))) :=
      mul_le_mul_of_nonneg_left (hprod.trans (le_max_left _ _)) (by norm_num)
    have hnum : (160 : ℝ) < (1 / 2 : ℝ) * ((4065 / 4010 : ℝ) * (90001 / 80200 : ℝ) ^ 50) := by
      norm_num
    linarith
  have hsup : sSup CX ≤ z₁ := csSup_le ⟨0, h0CX⟩ hCX_bdd
  have hinf : z₂ ≤ sInf CY := le_csInf ⟨zY, hzY_mem⟩ hCY_bdd
  have hz12 : z₁ < z₂ := by dsimp only [z₁, z₂]; norm_num
  linarith

/-- **Counterexample to unrepaired Theorem 7**:
Without the omitted hypothesis that the predictable weights `W_t(X)` and `W_t(Y)` are
non-increasing in `t`, the Type I error upper bound in Theorem 7 evaluates to `9 / 12800` for
`t₀ = 1` and `α = 1 / 160`, whereas the actual exceedance probability is at least
`(7 / 8) ^ 52 > 9 / 12800`. -/
theorem theorem7_nonmonotone_counterexample :
    let a_Q : ℝ := 1 / 8 - 1 / 500
    let b_Q : ℝ := 1 / 8 + 1 / 500
    let α : ℝ := 1 / 160
    let C := typeIConstant 0 1 a_Q b_Q counterexample7WX counterexample7WY 1
    (∀ k ω, counterexample7X k ω ∈ Icc (0 : ℝ) 1) ∧
    (∀ k ω, counterexample7Y k ω ∈ Icc a_Q b_Q) ∧
    (∀ k, ∫ ω, counterexample7X k ω ∂counterexample7Measure = 1 / 8) ∧
    (∀ k, ∫ ω, counterexample7Y k ω ∂counterexample7Measure = 1 / 8) ∧
    iIndepFun (fun k : Fin 52 ↦ counterexample7X k) counterexample7Measure ∧
    iIndepFun (fun k : Fin 51 ↦ counterexample7Y k) counterexample7Measure ∧
    (∀ k, 0 < counterexample7WX k ∧ counterexample7WX k * (1 - 0) < 1) ∧
    (∀ k, 0 < counterexample7WY k ∧ counterexample7WY k * (b_Q - a_Q) < 1) ∧
    C = 5 / 4 ∧
    α * (α * C / 4) ^ (1 / (1 + C)) + (1 / 4) * α ^ 2 * (4 / (α * C)) ^ (C / (1 + C)) =
      9 / 12800 ∧
    (9 / 12800 : ℝ) <
      counterexample7Measure.real
        {ω | ∃ n ≥ 1, ∃ m ≥ 1,
          intervalLt
            (eConfInterval counterexample7X (fun k _ ↦ counterexample7WX k) α n ω)
            (eConfInterval counterexample7Y (fun k _ ↦ counterexample7WY k) α m ω)} := by
  refine ⟨cex7X_mem_Icc, cex7Y_mem_Icc, cex7_integral_X, cex7_integral_Y,
    cex7_iIndepFun_X, cex7_iIndepFun_Y, ?_, ?_, cex7_typeIConstant, cex7_rhs_val, ?_⟩
  · intro k; unfold counterexample7WX; split_ifs <;> norm_num
  · intro k; unfold counterexample7WY; split_ifs <;> norm_num
  · have hmono : counterexample7Measure.real cex7Event ≤
        counterexample7Measure.real
          {ω | ∃ n ≥ 1, ∃ m ≥ 1,
            intervalLt
              (eConfInterval counterexample7X (fun k _ ↦ counterexample7WX k) (1 / 160) n ω)
              (eConfInterval counterexample7Y (fun k _ ↦ counterexample7WY k) (1 / 160) m ω)} :=
      measureReal_mono cex7Event_subset_sep
    rw [cex7Event_prob] at hmono
    have hnum : (9 / 12800 : ℝ) < (7 / 8 : ℝ) ^ 52 := by norm_num
    linarith

end Counterexample7

/-! ### 2. Counterexample to unrepaired Theorem 10 (unscaled `L_H(P)`) -/

section Counterexample10

/-- Sample space `(Fin 64 → Bool) × (Fin 64 → Bool)` for the Theorem 10 counterexample. -/
abbrev Counterexample10Space : Type := (Fin 64 → Bool) × (Fin 64 → Bool)

private noncomputable def cex10ProbHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def cex10MeasHalf : Measure (Fin 64 → Bool) :=
  Measure.pi fun _ : Fin 64 ↦ Ber(true, false, cex10ProbHalf)

private instance : IsProbabilityMeasure cex10MeasHalf := by
  unfold cex10MeasHalf; infer_instance

/-- Product fair-Bernoulli probability measure on `Counterexample10Space`. -/
noncomputable def counterexample10Measure : Measure Counterexample10Space :=
  cex10MeasHalf.prod cex10MeasHalf

instance : IsProbabilityMeasure counterexample10Measure := by
  unfold counterexample10Measure; infer_instance

/-- First sample sequence `X_k` supported on `[0, 20]` with `E[X_k] = 10`. -/
noncomputable def counterexample10X (k : ℕ) (ω : Counterexample10Space) : ℝ :=
  if h : k < 64 then (if ω.1 ⟨k, h⟩ then 20 else 0) else 10

/-- Second sample sequence `Y_k` supported on `[5, 25]` with `E[Y_k] = 15`. -/
noncomputable def counterexample10Y (k : ℕ) (ω : Counterexample10Space) : ℝ :=
  if h : k < 64 then (if ω.2 ⟨k, h⟩ then 25 else 5) else 15

private lemma cex10X_mem_Icc (k : ℕ) (ω : Counterexample10Space) :
    counterexample10X k ω ∈ Icc (0 : ℝ) 20 := by
  unfold counterexample10X
  split_ifs <;> constructor <;> norm_num

private lemma cex10Y_mem_Icc (k : ℕ) (ω : Counterexample10Space) :
    counterexample10Y k ω ∈ Icc (5 : ℝ) 25 := by
  unfold counterexample10Y
  split_ifs <;> constructor <;> norm_num

private lemma cex10_integral_X (k : ℕ) :
    ∫ ω, counterexample10X k ω ∂counterexample10Measure = 10 := by
  unfold counterexample10X counterexample10Measure
  split_ifs with hk
  · let i : Fin 64 := ⟨k, hk⟩
    let f : Bool → ℝ := fun b ↦ if b then 20 else 0
    have hcomp : (fun ω : Counterexample10Space ↦ if ω.1 i then (20 : ℝ) else 0) =
        f ∘ (Function.eval i) ∘ Prod.fst := rfl
    have hmp : MeasurePreserving ((Function.eval i) ∘ Prod.fst)
        (cex10MeasHalf.prod cex10MeasHalf) Ber(true, false, cex10ProbHalf) :=
      (measurePreserving_eval _ i).comp measurePreserving_fst
    rw [hcomp, cex_integral_comp_of_measurePreserving hmp (measurable_of_finite f),
      integral_bernoulliMeasure]
    simp [f, cex10ProbHalf]
    norm_num
  · simp

private lemma cex10_integral_Y (k : ℕ) :
    ∫ ω, counterexample10Y k ω ∂counterexample10Measure = 15 := by
  unfold counterexample10Y counterexample10Measure
  split_ifs with hk
  · let i : Fin 64 := ⟨k, hk⟩
    let f : Bool → ℝ := fun b ↦ if b then 25 else 5
    have hcomp : (fun ω : Counterexample10Space ↦ if ω.2 i then (25 : ℝ) else 5) =
        f ∘ (Function.eval i) ∘ Prod.snd := rfl
    have hmp : MeasurePreserving ((Function.eval i) ∘ Prod.snd)
        (cex10MeasHalf.prod cex10MeasHalf) Ber(true, false, cex10ProbHalf) :=
      (measurePreserving_eval _ i).comp measurePreserving_snd
    rw [hcomp, cex_integral_comp_of_measurePreserving hmp (measurable_of_finite f),
      integral_bernoulliMeasure]
    simp [f, cex10ProbHalf]
    norm_num
  · simp

private lemma cex10_iIndepFun_X :
    iIndepFun (fun k : Fin 64 ↦ counterexample10X k) counterexample10Measure := by
  have hind : iIndepFun (fun (k : Fin 64) (f : Fin 64 → Bool) ↦
      if f k then (20 : ℝ) else 0) cex10MeasHalf :=
    iIndepFun_pi (X := fun (_ : Fin 64) (b : Bool) ↦ if b then (20 : ℝ) else 0)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hcomp : (fun (k : Fin 64) (ω : Counterexample10Space) ↦ counterexample10X k ω) =
      fun k ω ↦ (fun f : Fin 64 → Bool ↦ if f k then (20 : ℝ) else 0) ω.1 := by
    ext k ω
    simp [counterexample10X, k.isLt]
  rw [hcomp]
  exact cex_iIndepFun_fst hind

private lemma cex10_iIndepFun_Y :
    iIndepFun (fun k : Fin 64 ↦ counterexample10Y k) counterexample10Measure := by
  have hind : iIndepFun (fun (k : Fin 64) (f : Fin 64 → Bool) ↦
      if f k then (25 : ℝ) else 5) cex10MeasHalf :=
    iIndepFun_pi (X := fun (_ : Fin 64) (b : Bool) ↦ if b then (25 : ℝ) else 5)
      fun _ ↦ (measurable_of_finite _).aemeasurable
  have hcomp : (fun (k : Fin 64) (ω : Counterexample10Space) ↦ counterexample10Y k ω) =
      fun k ω ↦ (fun f : Fin 64 → Bool ↦ if f k then (25 : ℝ) else 5) ω.2 := by
    ext k ω
    simp [counterexample10Y, k.isLt]
  rw [hcomp]
  exact cex_iIndepFun_snd hind

private lemma cex10_log_alpha :
    Real.log (2 / (2 * Real.exp (-2))) = 2 := by
  have hdiv : (2 : ℝ) / (2 * Real.exp (-2)) = Real.exp 2 := by
    rw [div_mul_eq_div_div, div_self (by norm_num), one_div, Real.exp_neg, inv_inv]
  rw [hdiv, Real.log_exp]

private lemma cex10_weight_val :
    hoeffdingFixedWeight 0 20 64 4 (2 * Real.exp (-2)) = 1 / 30 ∧
    hoeffdingFixedWeight 5 25 64 4 (2 * Real.exp (-2)) = 1 / 30 := by
  have hsqrt : Real.sqrt ((64 : ℝ) / (8 * 4 ^ 2 * 2)) = 1 / 2 := by
    rw [show (64 : ℝ) / (8 * 4 ^ 2 * 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h1 : hoeffdingFixedWeight 0 20 64 4 (2 * Real.exp (-2)) = 1 / 30 := by
    rw [hoeffdingFixedWeight_eq, cex10_log_alpha]
    simp only [Nat.cast_ofNat]
    rw [hsqrt]
    norm_num
  have h2 : hoeffdingFixedWeight 5 25 64 4 (2 * Real.exp (-2)) = 1 / 30 := by
    rw [hoeffdingFixedWeight_eq, cex10_log_alpha]
    simp only [Nat.cast_ofNat]
    rw [hsqrt]
    norm_num
  exact ⟨h1, h2⟩

private lemma cex10_length_lit_val :
    fixedTimeLengthBoundLit 0 20 64 4 (2 * Real.exp (-2)) = 2 ∧
    fixedTimeLengthBoundLit 5 25 64 4 (2 * Real.exp (-2)) = 2 := by
  obtain ⟨hw1, hw2⟩ := cex10_weight_val
  have h1 : fixedTimeLengthBoundLit 0 20 64 4 (2 * Real.exp (-2)) = 2 := by
    rw [fixedTimeLengthBoundLit_eq]
    dsimp only
    rw [hw1, cex10_log_alpha]
    simp only [Nat.cast_ofNat]
    have hsqrt :
        Real.sqrt ((64 : ℝ) ^ 2 * (1 / 30) ^ 2 -
          2 * 64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (20 - 0))) *
            (64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (20 - 0))) / 8 + 2)) = 48 / 25 := by
      have hid : (64 : ℝ) ^ 2 * (1 / 30) ^ 2 -
          2 * 64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (20 - 0))) *
            (64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (20 - 0))) / 8 + 2) = (48 / 25 : ℝ) ^ 2 := by
        norm_num
      rw [hid, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have h2 : fixedTimeLengthBoundLit 5 25 64 4 (2 * Real.exp (-2)) = 2 := by
    rw [fixedTimeLengthBoundLit_eq]
    dsimp only
    rw [hw2, cex10_log_alpha]
    simp only [Nat.cast_ofNat]
    have hsqrt :
        Real.sqrt ((64 : ℝ) ^ 2 * (1 / 30) ^ 2 -
          2 * 64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (25 - 5))) *
            (64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (25 - 5))) / 8 + 2)) = 48 / 25 := by
      have hid : (64 : ℝ) ^ 2 * (1 / 30) ^ 2 -
          2 * 64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (25 - 5))) *
            (64 * ((1 / 30) ^ 2 / (1 - 1 / 30 * (25 - 5))) / 8 + 2) = (48 / 25 : ℝ) ^ 2 := by
        norm_num
      rw [hid, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  exact ⟨h1, h2⟩

private lemma cex10_filter_card_sum (f : Fin 64 → Bool) :
    (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card +
      (Finset.univ.filter fun k : Fin 64 ↦ ¬ f k = true).card = 64 := by
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin 64 ↦ f k = true)
      (Finset.univ.filter fun k : Fin 64 ↦ ¬ f k = true) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : (Finset.univ.filter fun k : Fin 64 ↦ f k = true) ∪
      (Finset.univ.filter fun k : Fin 64 ↦ ¬ f k = true) = Finset.univ := by
    ext k; by_cases h : f k = true <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private def cex10Good (f : Fin 64 → Bool) : Prop :=
  32 ≤ (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card ∧
    (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card ≤ 47

private def cex10GoodY (f : Fin 64 → Bool) : Prop :=
  cex10Good fun k ↦ !(f k)

private lemma cex10_flip_mp :
    MeasurePreserving (fun f : Fin 64 → Bool ↦ fun k ↦ !(f k))
      cex10MeasHalf cex10MeasHalf := by
  have h1 : Ber(true, false, cex10ProbHalf).map Bool.not =
      Ber(true, false, cex10ProbHalf) := by
    have hnn : unitInterval.toNNReal (σ cex10ProbHalf) = unitInterval.toNNReal cex10ProbHalf := by
      apply Subtype.ext
      change (σ cex10ProbHalf : ℝ) = (cex10ProbHalf : ℝ)
      simp [cex10ProbHalf]
      norm_num
    rw [map_bernoulliMeasure]
    ext s _
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, hnn]
  refine ⟨measurable_of_finite _, ?_⟩
  unfold cex10MeasHalf
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)]
  simp only [h1]

private lemma cex10_good_prob :
    (15 / 32 : ℝ) ≤ cex10MeasHalf.real {f : Fin 64 → Bool | cex10Good f} := by
  let countT : (Fin 64 → Bool) → ℕ :=
    fun f ↦ (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card
  have hcount_flip : ∀ f : Fin 64 → Bool, countT (fun k ↦ !(f k)) + countT f = 64 := by
    intro f
    have heq : (Finset.univ.filter fun k : Fin 64 ↦ (!f k) = true) =
        (Finset.univ.filter fun k : Fin 64 ↦ ¬ f k = true) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f k <;> decide
    dsimp only [countT]
    rw [heq, add_comm]
    exact cex10_filter_card_sum f
  have hlow_half : (1 / 2 : ℝ) ≤ cex10MeasHalf.real {f | 32 ≤ countT f} := by
    have hpre : (fun f : Fin 64 → Bool ↦ fun k ↦ !(f k)) ⁻¹' {f | 32 ≤ countT f} =
        {f | countT f ≤ 32} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq]
      have hc := hcount_flip f
      omega
    have hsym : cex10MeasHalf.real {f | 32 ≤ countT f} =
        cex10MeasHalf.real {f | countT f ≤ 32} := by
      rw [← hpre, ← cex10_flip_mp.measureReal_preimage
        (MeasurableSet.of_discrete (α := Fin 64 → Bool)).nullMeasurableSet]
    have huniv : ({f | 32 ≤ countT f} : Set (Fin 64 → Bool)) ∪ {f | countT f ≤ 32} = Set.univ := by
      ext f; simp only [Set.mem_union, mem_ofPred_eq, mem_univ, iff_true]; omega
    have hsub : cex10MeasHalf.real Set.univ ≤
        cex10MeasHalf.real {f | 32 ≤ countT f} + cex10MeasHalf.real {f | countT f ≤ 32} := by
      rw [← huniv]
      exact measureReal_union_le _ _
    rw [measureReal_def, measure_univ, ENNReal.toReal_one] at hsub
    linarith
  let S : (Fin 64 → Bool) → ℝ := fun f ↦ ∑ k : Fin 64, (if f k then (1 : ℝ) else -1)
  have hS_eq : ∀ f : Fin 64 → Bool, S f = 2 * (countT f : ℝ) - 64 := by
    classical
    intro f
    dsimp only [S, countT]
    have hsplit : ∑ k : Fin 64, (if f k then (1 : ℝ) else -1) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin 64 ↦ f k = true), (1 : ℝ)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin 64 ↦ ¬ f k = true), (-1 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 64 ↦ f k = true)
        (fun k : Fin 64 ↦ if f k then (1 : ℝ) else -1)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k hk ↦ ?_) (Finset.sum_congr rfl fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hk; simp [hk.2]
      · rw [Finset.mem_filter] at hk; simp [hk.2]
    rw [hsplit]
    have hcomp : (Finset.univ.filter fun k : Fin 64 ↦ ¬ f k = true).card =
        64 - (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card := by
      have := cex10_filter_card_sum f
      omega
    have hle : (Finset.univ.filter fun k : Fin 64 ↦ f k = true).card ≤ 64 := by
      simpa using Finset.card_filter_le Finset.univ (fun k : Fin 64 ↦ f k = true)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, hcomp,
      Nat.cast_sub hle, Nat.cast_ofNat]
    ring
  have hS_sq_int : ∫ f, S f ^ 2 ∂cex10MeasHalf = 64 := by
    let Z : Fin 64 → (Fin 64 → Bool) → ℝ := fun k f ↦ if f k then 1 else -1
    have hZ_int0 : ∀ k : Fin 64, ∫ f, Z k f ∂cex10MeasHalf = 0 := by
      intro k
      have hmp := measurePreserving_eval (fun _ : Fin 64 ↦ Ber(true, false, cex10ProbHalf)) k
      let g : Bool → ℝ := fun b ↦ if b then 1 else -1
      have hcomp : Z k = g ∘ Function.eval k := rfl
      unfold cex10MeasHalf
      rw [hcomp, cex_integral_comp_of_measurePreserving hmp (measurable_of_finite g),
        integral_bernoulliMeasure]
      simp [g, cex10ProbHalf]
      norm_num
    have hZ_indep : iIndepFun Z cex10MeasHalf :=
      iIndepFun_pi (X := fun (_ : Fin 64) (b : Bool) ↦ if b then (1 : ℝ) else -1)
        fun _ ↦ (measurable_of_finite _).aemeasurable
    have hint_sum : ∀ (s : Finset (Fin 64)) (g : Fin 64 → (Fin 64 → Bool) → ℝ),
        ∫ f, ∑ i ∈ s, g i f ∂cex10MeasHalf = ∑ i ∈ s, ∫ f, g i f ∂cex10MeasHalf := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
    have hexp : ∀ f, S f ^ 2 = ∑ i : Fin 64, ∑ j : Fin 64, Z i f * Z j f := by
      intro f
      dsimp only [S, Z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [hint_sum]
    refine Finset.sum_eq_card_nsmul (b := (1 : ℝ)) (fun i _ ↦ ?_) |>.trans (by simp)
    rw [hint_sum, Finset.sum_eq_single i]
    · have hsq1 : ∀ f, Z i f * Z i f = 1 := by
        intro f; dsimp only [Z]; split_ifs <;> norm_num
      simp_rw [hsq1]
      simp
    · intro j _ hji
      have hij : i ≠ j := hji.symm
      simp_rw [← Pi.mul_apply]
      rw [(hZ_indep.indepFun hij).integral_mul_eq_mul_integral
        (Measurable.aestronglyMeasurable (measurable_of_finite _))
        (Measurable.aestronglyMeasurable (measurable_of_finite _)),
        hZ_int0 i, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htail : cex10MeasHalf.real {f | 48 ≤ countT f} ≤ 1 / 32 := by
    have hpre : (fun f : Fin 64 → Bool ↦ fun k ↦ !(f k)) ⁻¹' {f | 48 ≤ countT f} =
        {f | countT f ≤ 16} := by
      ext f
      simp only [mem_preimage, mem_ofPred_eq]
      have hc := hcount_flip f
      omega
    have hsym : cex10MeasHalf.real {f | countT f ≤ 16} =
        cex10MeasHalf.real {f | 48 ≤ countT f} := by
      rw [← hpre]
      exact cex10_flip_mp.measureReal_preimage
        (MeasurableSet.of_discrete (α := Fin 64 → Bool)).nullMeasurableSet
    have hdisj : Disjoint ({f | 48 ≤ countT f} : Set (Fin 64 → Bool)) {f | countT f ≤ 16} := by
      rw [Set.disjoint_left]
      intro f h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      omega
    have hsub : ({f | 48 ≤ countT f} : Set (Fin 64 → Bool)) ∪ {f | countT f ≤ 16} ⊆
        {f | (32 : ℝ) ^ 2 ≤ S f ^ 2} := by
      intro f hf
      simp only [Set.mem_union, mem_ofPred_eq] at hf ⊢
      rw [hS_eq]
      rcases hf with hhi | hlo
      · have : (48 : ℝ) ≤ countT f := Nat.cast_le.mpr hhi
        nlinarith
      · have : (countT f : ℝ) ≤ 16 := Nat.cast_le.mpr hlo
        nlinarith
    have hmarkov : (32 : ℝ) ^ 2 * cex10MeasHalf.real {f | (32 : ℝ) ^ 2 ≤ S f ^ 2} ≤
        ∫ f, S f ^ 2 ∂cex10MeasHalf :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        Integrable.of_finite ((32 : ℝ) ^ 2)
    have hunion_le : cex10MeasHalf.real {f | 48 ≤ countT f} +
        cex10MeasHalf.real {f | countT f ≤ 16} ≤
        cex10MeasHalf.real {f | (32 : ℝ) ^ 2 ≤ S f ^ 2} := by
      rw [← measureReal_union hdisj (MeasurableSet.of_discrete (α := Fin 64 → Bool))]
      exact measureReal_mono hsub
    rw [hS_sq_int] at hmarkov
    linarith
  have hpart : ({f | 32 ≤ countT f} : Set (Fin 64 → Bool)) ⊆
      {f | cex10Good f} ∪ {f | 48 ≤ countT f} := by
    intro f hf
    simp only [mem_ofPred_eq, Set.mem_union, cex10Good] at hf ⊢
    dsimp only [countT] at hf ⊢
    omega
  have hle := (measureReal_mono (μ := cex10MeasHalf) hpart).trans (measureReal_union_le _ _)
  linarith

private lemma cex10_goodY_prob :
    (15 / 32 : ℝ) ≤ cex10MeasHalf.real {f : Fin 64 → Bool | cex10GoodY f} := by
  have hpre : (fun f : Fin 64 → Bool ↦ fun k ↦ !(f k)) ⁻¹' {f | cex10Good f} =
      {f | cex10GoodY f} := rfl
  rw [← hpre, cex10_flip_mp.measureReal_preimage
    (MeasurableSet.of_discrete (α := Fin 64 → Bool)).nullMeasurableSet]
  exact cex10_good_prob

private lemma cex10_exp2_ge : (21 / 20 : ℝ) ^ 40 ≤ Real.exp 2 := by
  have h1 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
    have := Real.add_one_le_exp (1 / 20 : ℝ)
    linarith
  calc
    (21 / 20 : ℝ) ^ 40 ≤ (Real.exp (1 / 20)) ^ 40 := by gcongr
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num

private lemma cex10_overlap_of_good {ω : Counterexample10Space}
    (h1 : cex10Good ω.1) (h2 : cex10GoodY ω.2) :
    let α : ℝ := 2 * Real.exp (-2)
    let wX := hoeffdingFixedWeight 0 20 64 4 α
    let wY := hoeffdingFixedWeight 5 25 64 4 α
    intervalOverlap
      (eConfInterval counterexample10X (fun _ _ ↦ wX) α 64 ω)
      (eConfInterval counterexample10Y (fun _ _ ↦ wY) α 64 ω) := by
  dsimp only
  obtain ⟨hwX, hwY⟩ := cex10_weight_val
  refine ⟨25 / 2, ?_, ?_⟩
  · rw [mem_eConfInterval_iff, eVarProcess_def, hwX]
    have hinv : (1 : ℝ) / (2 * Real.exp (-2)) = (1 / 2 : ℝ) * Real.exp 2 := by
      rw [one_div, mul_inv, Real.exp_neg, inv_inv]; ring
    rw [hinv]
    let S₁ : Finset (Fin 64) := Finset.univ.filter fun k : Fin 64 ↦ ω.1 k = true
    let S₀ : Finset (Fin 64) := Finset.univ.filter fun k : Fin 64 ↦ ¬ ω.1 k = true
    have hcard : S₁.card + S₀.card = 64 := cex10_filter_card_sum ω.1
    have hprod_pos :
        ∏ k ∈ Finset.range 64, (1 + (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2)) =
          (5 / 4 : ℝ) ^ S₁.card * (7 / 12 : ℝ) ^ S₀.card := by
      rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun k : Fin 64 ↦ ω.1 k = true)]
      refine congrArg₂ (· * ·) ?_ ?_
      · calc
          ∏ k ∈ S₁, (1 + (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2))
              = ∏ _k ∈ S₁, (5 / 4 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10X, k.isLt, hk.2]
                norm_num
          _ = (5 / 4 : ℝ) ^ S₁.card := Finset.prod_const _
      · calc
          ∏ k ∈ S₀, (1 + (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2))
              = ∏ _k ∈ S₀, (7 / 12 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10X, k.isLt, hk.2]
                norm_num
          _ = (7 / 12 : ℝ) ^ S₀.card := Finset.prod_const _
    have hprod_neg :
        ∏ k ∈ Finset.range 64, (1 - (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2)) =
          (3 / 4 : ℝ) ^ S₁.card * (17 / 12 : ℝ) ^ S₀.card := by
      rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun k : Fin 64 ↦ ω.1 k = true)]
      refine congrArg₂ (· * ·) ?_ ?_
      · calc
          ∏ k ∈ S₁, (1 - (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2))
              = ∏ _k ∈ S₁, (3 / 4 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10X, k.isLt, hk.2]
                norm_num
          _ = (3 / 4 : ℝ) ^ S₁.card := Finset.prod_const _
      · calc
          ∏ k ∈ S₀, (1 - (1 / 30 : ℝ) * (counterexample10X k ω - 25 / 2))
              = ∏ _k ∈ S₀, (17 / 12 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10X, k.isLt, hk.2]
                norm_num
          _ = (17 / 12 : ℝ) ^ S₀.card := Finset.prod_const _
    have hbound1 : (5 / 4 : ℝ) ^ S₁.card * (7 / 12 : ℝ) ^ S₀.card ≤ (21 / 20 : ℝ) ^ 40 := by
      have hs1_le : S₁.card ≤ 47 := h1.2
      have hs0_ge : 17 ≤ S₀.card := by omega
      have ha : (5 / 4 : ℝ) ^ S₁.card ≤ (5 / 4 : ℝ) ^ 47 :=
        pow_le_pow_right₀ (by norm_num) hs1_le
      have hb : (7 / 12 : ℝ) ^ S₀.card ≤ (7 / 12 : ℝ) ^ 17 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs0_ge
      have hmul : (5 / 4 : ℝ) ^ S₁.card * (7 / 12 : ℝ) ^ S₀.card ≤
          (5 / 4 : ℝ) ^ 47 * (7 / 12 : ℝ) ^ 17 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have hnum : (5 / 4 : ℝ) ^ 47 * (7 / 12 : ℝ) ^ 17 ≤ (21 / 20 : ℝ) ^ 40 := by norm_num
      linarith
    have hbound2 : (3 / 4 : ℝ) ^ S₁.card * (17 / 12 : ℝ) ^ S₀.card ≤ (21 / 20 : ℝ) ^ 40 := by
      have hs1_ge : 32 ≤ S₁.card := h1.1
      have hs0_le : S₀.card ≤ 32 := by omega
      have ha : (3 / 4 : ℝ) ^ S₁.card ≤ (3 / 4 : ℝ) ^ 32 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1_ge
      have hb : (17 / 12 : ℝ) ^ S₀.card ≤ (17 / 12 : ℝ) ^ 32 :=
        pow_le_pow_right₀ (by norm_num) hs0_le
      have hmul : (3 / 4 : ℝ) ^ S₁.card * (17 / 12 : ℝ) ^ S₀.card ≤
          (3 / 4 : ℝ) ^ 32 * (17 / 12 : ℝ) ^ 32 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have hnum : (3 / 4 : ℝ) ^ 32 * (17 / 12 : ℝ) ^ 32 ≤ (21 / 20 : ℝ) ^ 40 := by norm_num
      linarith
    rw [hprod_pos, hprod_neg]
    have hmax : max ((5 / 4 : ℝ) ^ S₁.card * (7 / 12 : ℝ) ^ S₀.card)
        ((3 / 4 : ℝ) ^ S₁.card * (17 / 12 : ℝ) ^ S₀.card) ≤ Real.exp 2 :=
      max_le (hbound1.trans cex10_exp2_ge) (hbound2.trans cex10_exp2_ge)
    nlinarith
  · rw [mem_eConfInterval_iff, eVarProcess_def, hwY]
    have hinv : (1 : ℝ) / (2 * Real.exp (-2)) = (1 / 2 : ℝ) * Real.exp 2 := by
      rw [one_div, mul_inv, Real.exp_neg, inv_inv]; ring
    rw [hinv]
    let T₁ : Finset (Fin 64) := Finset.univ.filter fun k : Fin 64 ↦ ω.2 k = true
    let T₀ : Finset (Fin 64) := Finset.univ.filter fun k : Fin 64 ↦ ¬ ω.2 k = true
    have hcard : T₁.card + T₀.card = 64 := cex10_filter_card_sum ω.2
    have ht0_bounds : 32 ≤ T₀.card ∧ T₀.card ≤ 47 := by
      have heq : T₀ = Finset.univ.filter fun k : Fin 64 ↦ !(ω.2 k) = true := by
        ext k; cases ω.2 k <;> simp [T₀]
      rw [heq]
      exact h2
    have hprod_pos :
        ∏ k ∈ Finset.range 64, (1 + (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2)) =
          (17 / 12 : ℝ) ^ T₁.card * (3 / 4 : ℝ) ^ T₀.card := by
      rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun k : Fin 64 ↦ ω.2 k = true)]
      refine congrArg₂ (· * ·) ?_ ?_
      · calc
          ∏ k ∈ T₁, (1 + (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2))
              = ∏ _k ∈ T₁, (17 / 12 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10Y, k.isLt, hk.2]
                norm_num
          _ = (17 / 12 : ℝ) ^ T₁.card := Finset.prod_const _
      · calc
          ∏ k ∈ T₀, (1 + (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2))
              = ∏ _k ∈ T₀, (3 / 4 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10Y, k.isLt, hk.2]
                norm_num
          _ = (3 / 4 : ℝ) ^ T₀.card := Finset.prod_const _
    have hprod_neg :
        ∏ k ∈ Finset.range 64, (1 - (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2)) =
          (7 / 12 : ℝ) ^ T₁.card * (5 / 4 : ℝ) ^ T₀.card := by
      rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun k : Fin 64 ↦ ω.2 k = true)]
      refine congrArg₂ (· * ·) ?_ ?_
      · calc
          ∏ k ∈ T₁, (1 - (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2))
              = ∏ _k ∈ T₁, (7 / 12 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10Y, k.isLt, hk.2]
                norm_num
          _ = (7 / 12 : ℝ) ^ T₁.card := Finset.prod_const _
      · calc
          ∏ k ∈ T₀, (1 - (1 / 30 : ℝ) * (counterexample10Y k ω - 25 / 2))
              = ∏ _k ∈ T₀, (5 / 4 : ℝ) := by
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_filter] at hk
                simp [counterexample10Y, k.isLt, hk.2]
                norm_num
          _ = (5 / 4 : ℝ) ^ T₀.card := Finset.prod_const _
    have hbound1 : (17 / 12 : ℝ) ^ T₁.card * (3 / 4 : ℝ) ^ T₀.card ≤ (21 / 20 : ℝ) ^ 40 := by
      have ht1_le : T₁.card ≤ 32 := by omega
      have ht0_ge : 32 ≤ T₀.card := ht0_bounds.1
      have ha : (17 / 12 : ℝ) ^ T₁.card ≤ (17 / 12 : ℝ) ^ 32 :=
        pow_le_pow_right₀ (by norm_num) ht1_le
      have hb : (3 / 4 : ℝ) ^ T₀.card ≤ (3 / 4 : ℝ) ^ 32 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht0_ge
      have hmul : (17 / 12 : ℝ) ^ T₁.card * (3 / 4 : ℝ) ^ T₀.card ≤
          (17 / 12 : ℝ) ^ 32 * (3 / 4 : ℝ) ^ 32 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have hnum : (17 / 12 : ℝ) ^ 32 * (3 / 4 : ℝ) ^ 32 ≤ (21 / 20 : ℝ) ^ 40 := by norm_num
      linarith
    have hbound2 : (7 / 12 : ℝ) ^ T₁.card * (5 / 4 : ℝ) ^ T₀.card ≤ (21 / 20 : ℝ) ^ 40 := by
      have ht1_ge : 17 ≤ T₁.card := by omega
      have ht0_le : T₀.card ≤ 47 := ht0_bounds.2
      have ha : (7 / 12 : ℝ) ^ T₁.card ≤ (7 / 12 : ℝ) ^ 17 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1_ge
      have hb : (5 / 4 : ℝ) ^ T₀.card ≤ (5 / 4 : ℝ) ^ 47 :=
        pow_le_pow_right₀ (by norm_num) ht0_le
      have hmul : (7 / 12 : ℝ) ^ T₁.card * (5 / 4 : ℝ) ^ T₀.card ≤
          (7 / 12 : ℝ) ^ 17 * (5 / 4 : ℝ) ^ 47 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have hnum : (7 / 12 : ℝ) ^ 17 * (5 / 4 : ℝ) ^ 47 ≤ (21 / 20 : ℝ) ^ 40 := by norm_num
      linarith
    rw [hprod_pos, hprod_neg]
    have hmax : max ((17 / 12 : ℝ) ^ T₁.card * (3 / 4 : ℝ) ^ T₀.card)
        ((7 / 12 : ℝ) ^ T₁.card * (5 / 4 : ℝ) ^ T₀.card) ≤ Real.exp 2 :=
      max_le (hbound1.trans cex10_exp2_ge) (hbound2.trans cex10_exp2_ge)
    nlinarith

/-- **Counterexample to unrepaired Theorem 10**:
With the unscaled `fixedTimeLengthBoundLit` from `\label{eq:length_hoeffding}`, taking
`X_k ~ Ber(0, 20; 1/2)` and `Y_k ~ Ber(5, 25; 1/2)` with `n = m = 64`, `c = 4`, and
`α = 2 * exp (-2)` yields `L_H^{lit}(P) = L_H^{lit}(Q) = 2 < 5 = Δ`, yet the overlap
probability is at least `225 / 1024 > 4 * exp (-82 / 25)`. -/
theorem theorem10_unscaled_length_counterexample :
    let α : ℝ := 2 * Real.exp (-2)
    let wX := hoeffdingFixedWeight 0 20 64 4 α
    let wY := hoeffdingFixedWeight 5 25 64 4 α
    let Δ : ℝ := 15 - 10
    let LH_P := fixedTimeLengthBoundLit 0 20 64 4 α
    let LH_Q := fixedTimeLengthBoundLit 5 25 64 4 α
    0 < α ∧ α < 1 ∧
    (∀ k ω, counterexample10X k ω ∈ Icc (0 : ℝ) 20) ∧
    (∀ k ω, counterexample10Y k ω ∈ Icc (5 : ℝ) 25) ∧
    (∀ k, ∫ ω, counterexample10X k ω ∂counterexample10Measure = 10) ∧
    (∀ k, ∫ ω, counterexample10Y k ω ∂counterexample10Measure = 15) ∧
    iIndepFun (fun k : Fin 64 ↦ counterexample10X k) counterexample10Measure ∧
    iIndepFun (fun k : Fin 64 ↦ counterexample10Y k) counterexample10Measure ∧
    LH_P = 2 ∧ LH_Q = 2 ∧ LH_P + LH_Q < Δ ∧
    α * (Real.exp (-(Δ - LH_P - LH_Q) * ∑ _t ∈ Finset.range 64, wX / (1 + wX * (20 - 0))) +
      Real.exp (-(Δ - LH_P - LH_Q) * ∑ _t ∈ Finset.range 64, wY / (1 + wY * (25 - 5)))) <
      counterexample10Measure.real
        {ω | intervalOverlap
          (eConfInterval counterexample10X (fun _ _ ↦ wX) α 64 ω)
          (eConfInterval counterexample10Y (fun _ _ ↦ wY) α 64 ω)} := by
  dsimp only
  obtain ⟨hwX, hwY⟩ := cex10_weight_val
  obtain ⟨hLP, hLQ⟩ := cex10_length_lit_val
  have hα0 : 0 < 2 * Real.exp (-2) := by positivity
  have hα1 : 2 * Real.exp (-2) < 1 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 2)⁻¹ ≤ ((21 / 20 : ℝ) ^ 40)⁻¹ :=
      inv_anti₀ (by positivity) cex10_exp2_ge
    have hnum : 2 * ((21 / 20 : ℝ) ^ 40)⁻¹ < 1 := by norm_num
    linarith
  refine ⟨hα0, hα1, cex10X_mem_Icc, cex10Y_mem_Icc, cex10_integral_X, cex10_integral_Y,
    cex10_iIndepFun_X, cex10_iIndepFun_Y, hLP, hLQ, by linarith, ?_⟩
  rw [hwX, hwY, hLP, hLQ]
  have hrhs_eq :
      2 * Real.exp (-2) *
        (Real.exp (-((15 - 10 - 2 - 2 : ℝ)) *
            ∑ _t ∈ Finset.range 64, (1 / 30 : ℝ) / (1 + (1 / 30 : ℝ) * (20 - 0))) +
          Real.exp (-((15 - 10 - 2 - 2 : ℝ)) *
            ∑ _t ∈ Finset.range 64, (1 / 30 : ℝ) / (1 + (1 / 30 : ℝ) * (25 - 5)))) =
      4 * Real.exp (-82 / 25) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    have he1 : -((15 - 10 - 2 - 2 : ℝ)) * (64 * ((1 / 30 : ℝ) / (1 + (1 / 30 : ℝ) * (20 - 0)))) =
        -32 / 25 := by norm_num
    have he2 : -((15 - 10 - 2 - 2 : ℝ)) * (64 * ((1 / 30 : ℝ) / (1 + (1 / 30 : ℝ) * (25 - 5)))) =
        -32 / 25 := by norm_num
    rw [he1, he2, ← two_mul]
    calc
      2 * Real.exp (-2) * (2 * Real.exp (-32 / 25))
          = 4 * (Real.exp (-2) * Real.exp (-32 / 25)) := by ring
      _ = 4 * Real.exp (-2 + -32 / 25) := by rw [← Real.exp_add]
      _ = 4 * Real.exp (-82 / 25) := by norm_num
  rw [hrhs_eq]
  have hsub : ({f | cex10Good f} : Set (Fin 64 → Bool)) ×ˢ {f | cex10GoodY f} ⊆
      {ω | intervalOverlap
        (eConfInterval counterexample10X (fun _ _ ↦ 1 / 30) (2 * Real.exp (-2)) 64 ω)
        (eConfInterval counterexample10Y (fun _ _ ↦ 1 / 30) (2 * Real.exp (-2)) 64 ω)} := by
    intro ω hω
    have hov := cex10_overlap_of_good hω.1 hω.2
    dsimp only at hov
    rwa [hwX, hwY] at hov
  have hprod_prob :
      (225 / 1024 : ℝ) ≤
        counterexample10Measure.real
          ({f | cex10Good f} ×ˢ {f | cex10GoodY f}) := by
    rw [measureReal_def, counterexample10Measure, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
    have hg1 := cex10_good_prob
    have hg2 := cex10_goodY_prob
    nlinarith [measureReal_nonneg (μ := cex10MeasHalf) (s := {f | cex10Good f})]
  have hmono : counterexample10Measure.real ({f | cex10Good f} ×ˢ {f | cex10GoodY f}) ≤
      counterexample10Measure.real
        {ω | intervalOverlap
          (eConfInterval counterexample10X (fun _ _ ↦ 1 / 30) (2 * Real.exp (-2)) 64 ω)
          (eConfInterval counterexample10Y (fun _ _ ↦ 1 / 30) (2 * Real.exp (-2)) 64 ω)} :=
    measureReal_mono hsub
  have hexp_bound : 4 * Real.exp (-82 / 25) < 225 / 1024 := by
    have hstep : (291 / 250 : ℝ) ≤ Real.exp (41 / 250) := by
      have := Real.add_one_le_exp (41 / 250 : ℝ)
      linarith
    have hpow : (291 / 250 : ℝ) ^ 20 ≤ Real.exp (82 / 25) := by
      calc
        (291 / 250 : ℝ) ^ 20 ≤ (Real.exp (41 / 250)) ^ 20 := by
          gcongr
        _ = Real.exp (82 / 25) := by rw [← Real.exp_nat_mul]; norm_num
    have hneg : Real.exp (-82 / 25) ≤ ((291 / 250 : ℝ) ^ 20)⁻¹ := by
      have : (-82 / 25 : ℝ) = -(82 / 25 : ℝ) := by ring
      rw [this, Real.exp_neg]
      exact inv_anti₀ (by positivity) hpow
    have hnum : 4 * ((291 / 250 : ℝ) ^ 20)⁻¹ < 225 / 1024 := by norm_num
    linarith
  linarith

end Counterexample10

/-! ### 3. Counterexample to two-parameter Ville inequality (Lemma 6 proof) -/

section TwoParamVille

/-- Four-point probability space `Bool × Bool` for the two-parameter Ville counterexample. -/
abbrev TwoParamVilleSpace : Type := Bool × Bool

private noncomputable def villeHalfProb : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Uniform probability measure on `Bool × Bool`. -/
noncomputable def twoParamVilleMeasure : Measure TwoParamVilleSpace :=
  Ber(true, false, villeHalfProb).prod Ber(true, false, villeHalfProb)

instance : IsProbabilityMeasure twoParamVilleMeasure := by
  unfold twoParamVilleMeasure
  infer_instance

/-- First nonnegative martingale `M`: `M_0 = M_1 = 1` and `M_n ∈ {0, 2}` for `n ≥ 2`. -/
noncomputable def twoParamVilleM (n : ℕ) (ω : TwoParamVilleSpace) : ℝ :=
  if n ≤ 1 then 1 else if ω.1 then 2 else 0

/-- Second independent nonnegative martingale `N`: `N_0 = N_1 = 1` and `N_m ∈ {0, 2}` for
`m ≥ 2`. -/
noncomputable def twoParamVilleN (m : ℕ) (ω : TwoParamVilleSpace) : ℝ :=
  if m ≤ 1 then 1 else if ω.2 then 2 else 0

/-- Strong measurability of `twoParamVilleM n` on the discrete space `TwoParamVilleSpace`. -/
lemma twoParamVilleM_stronglyMeasurable (n : ℕ) : StronglyMeasurable (twoParamVilleM n) :=
  (measurable_of_finite _).stronglyMeasurable

/-- Strong measurability of `twoParamVilleN m` on the discrete space `TwoParamVilleSpace`. -/
lemma twoParamVilleN_stronglyMeasurable (m : ℕ) : StronglyMeasurable (twoParamVilleN m) :=
  (measurable_of_finite _).stronglyMeasurable

private lemma villeM_martingale :
    Martingale twoParamVilleM (Filtration.natural twoParamVilleM twoParamVilleM_stronglyMeasurable)
      twoParamVilleMeasure := by
  let ℱ := Filtration.natural twoParamVilleM twoParamVilleM_stronglyMeasurable
  refine ⟨Filtration.stronglyAdapted_natural twoParamVilleM_stronglyMeasurable, fun i j hij ↦ ?_⟩
  by_cases hi : i ≤ 1
  · have hℱi : ℱ i = ⊥ := by
      refine le_bot_iff.mp ?_
      dsimp only [ℱ, Filtration.natural]
      refine iSup₂_le fun k hk ↦ ?_
      have hk1 : k ≤ 1 := hk.trans hi
      have hconst : twoParamVilleM k = fun _ ↦ 1 := by
        ext ω; simp [twoParamVilleM, hk1]
      rw [hconst, MeasurableSpace.comap_const]
    rw [hℱi, condExp_bot]
    have hM0 : twoParamVilleM i = fun _ ↦ 1 := by ext ω; simp [twoParamVilleM, hi]
    rw [hM0]
    filter_upwards with _
    by_cases hj : j ≤ 1
    · have hMj : twoParamVilleM j = fun _ ↦ 1 := by ext ω; simp [twoParamVilleM, hj]
      rw [hMj]
      simp
    · have hMj : twoParamVilleM j = (fun b : Bool ↦ if b then (2 : ℝ) else 0) ∘ Prod.fst := by
        ext ω; simp [twoParamVilleM, hj]
      unfold twoParamVilleMeasure
      rw [hMj,
        cex_integral_comp_of_measurePreserving measurePreserving_fst (measurable_of_finite _),
        integral_bernoulliMeasure]
      simp [villeHalfProb]
  · have hj : ¬ j ≤ 1 := by omega
    have hEq : twoParamVilleM j = twoParamVilleM i := by
      ext ω; simp [twoParamVilleM, hi, hj]
    rw [hEq, condExp_of_stronglyMeasurable (ℱ.le i)
      (Filtration.stronglyAdapted_natural twoParamVilleM_stronglyMeasurable i) Integrable.of_finite]

private lemma villeN_martingale :
    Martingale twoParamVilleN (Filtration.natural twoParamVilleN twoParamVilleN_stronglyMeasurable)
      twoParamVilleMeasure := by
  let ℱ := Filtration.natural twoParamVilleN twoParamVilleN_stronglyMeasurable
  refine ⟨Filtration.stronglyAdapted_natural twoParamVilleN_stronglyMeasurable, fun i j hij ↦ ?_⟩
  by_cases hi : i ≤ 1
  · have hℱi : ℱ i = ⊥ := by
      refine le_bot_iff.mp ?_
      dsimp only [ℱ, Filtration.natural]
      refine iSup₂_le fun k hk ↦ ?_
      have hk1 : k ≤ 1 := hk.trans hi
      have hconst : twoParamVilleN k = fun _ ↦ 1 := by
        ext ω; simp [twoParamVilleN, hk1]
      rw [hconst, MeasurableSpace.comap_const]
    rw [hℱi, condExp_bot]
    have hN0 : twoParamVilleN i = fun _ ↦ 1 := by ext ω; simp [twoParamVilleN, hi]
    rw [hN0]
    filter_upwards with _
    by_cases hj : j ≤ 1
    · have hNj : twoParamVilleN j = fun _ ↦ 1 := by ext ω; simp [twoParamVilleN, hj]
      rw [hNj]
      simp
    · have hNj : twoParamVilleN j = (fun b : Bool ↦ if b then (2 : ℝ) else 0) ∘ Prod.snd := by
        ext ω; simp [twoParamVilleN, hj]
      unfold twoParamVilleMeasure
      rw [hNj,
        cex_integral_comp_of_measurePreserving measurePreserving_snd (measurable_of_finite _),
        integral_bernoulliMeasure]
      simp [villeHalfProb]
  · have hj : ¬ j ≤ 1 := by omega
    have hEq : twoParamVilleN j = twoParamVilleN i := by
      ext ω; simp [twoParamVilleN, hi, hj]
    rw [hEq, condExp_of_stronglyMeasurable (ℱ.le i)
      (Filtration.stronglyAdapted_natural twoParamVilleN_stronglyMeasurable i) Integrable.of_finite]

private lemma ville_exceedance_prob :
    twoParamVilleMeasure.real
      {ω | ∃ n ≥ 1, ∃ m ≥ 1, (2 : ℝ) ≤ twoParamVilleM n ω * twoParamVilleN m ω} = 3 / 4 := by
  have hevent :
      {ω : TwoParamVilleSpace |
        ∃ n ≥ 1, ∃ m ≥ 1, (2 : ℝ) ≤ twoParamVilleM n ω * twoParamVilleN m ω} =
      ({(false, false)} : Set TwoParamVilleSpace)ᶜ := by
    ext ⟨a, b⟩
    cases a <;> cases b
    · constructor
      · rintro ⟨n, _, m, _, hle⟩
        simp only [twoParamVilleM, twoParamVilleN, Bool.false_eq_true, ↓reduceIte] at hle
        split_ifs at hle <;> norm_num at hle
      · intro h
        exact absurd rfl h
    · constructor
      · intro _; decide
      · intro _
        refine ⟨1, le_rfl, 2, by omega, ?_⟩
        simp [twoParamVilleM, twoParamVilleN]
    · constructor
      · intro _; decide
      · intro _
        refine ⟨2, by omega, 1, le_rfl, ?_⟩
        simp [twoParamVilleM, twoParamVilleN]
    · constructor
      · intro _; decide
      · intro _
        refine ⟨2, by omega, 2, by omega, ?_⟩
        simp [twoParamVilleM, twoParamVilleN]
  rw [hevent, measureReal_compl (measurableSet_singleton _),
    measureReal_def, measure_univ, ENNReal.toReal_one,
    measureReal_def, twoParamVilleMeasure, ← Set.singleton_prod_singleton, Measure.prod_prod]
  have hff : Ber(true, false, villeHalfProb) {false} = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) rfl]
    have hnn : unitInterval.toNNReal (σ villeHalfProb) = ⟨1 / 2, by norm_num⟩ := by
      apply Subtype.ext
      change (σ villeHalfProb : ℝ) = 1 / 2
      simp [villeHalfProb]
      norm_num
    rw [hnn]
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hff, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- **Counterexample to the two-parameter Ville step in Lemma 6**:
For two independent nonnegative martingales `M` and `N` on `Bool × Bool` with `M_0 = N_0 = 1`,
`P {ω | ∃ n ≥ 1, ∃ m ≥ 1, 2 ≤ M n ω * N m ω} = 3 / 4 > 1 / 2`, refuting a direct
single-parameter Ville bound on the two-parameter product `M_n * N_m`. -/
theorem two_param_ville_counterexample :
    (∀ ω, twoParamVilleM 0 ω = 1) ∧
    (∀ ω, twoParamVilleN 0 ω = 1) ∧
    (∀ n ω, 0 ≤ twoParamVilleM n ω) ∧
    (∀ m ω, 0 ≤ twoParamVilleN m ω) ∧
    Martingale twoParamVilleM (Filtration.natural twoParamVilleM twoParamVilleM_stronglyMeasurable)
      twoParamVilleMeasure ∧
    Martingale twoParamVilleN (Filtration.natural twoParamVilleN twoParamVilleN_stronglyMeasurable)
      twoParamVilleMeasure ∧
    (∀ n m, (twoParamVilleM n) ⟂ᵢ[twoParamVilleMeasure] (twoParamVilleN m)) ∧
    twoParamVilleMeasure.real
        {ω | ∃ n ≥ 1, ∃ m ≥ 1, (2 : ℝ) ≤ twoParamVilleM n ω * twoParamVilleN m ω} = 3 / 4 ∧
    (1 / 2 : ℝ) <
      twoParamVilleMeasure.real
        {ω | ∃ n ≥ 1, ∃ m ≥ 1, (2 : ℝ) ≤ twoParamVilleM n ω * twoParamVilleN m ω} := by
  refine ⟨fun _ ↦ by simp [twoParamVilleM], fun _ ↦ by simp [twoParamVilleN], ?_, ?_,
    villeM_martingale, villeN_martingale, ?_, ville_exceedance_prob, ?_⟩
  · intro n ω; unfold twoParamVilleM; split_ifs <;> norm_num
  · intro m ω; unfold twoParamVilleN; split_ifs <;> norm_num
  · intro n m
    exact indepFun_prod
      (X := fun b : Bool ↦ if n ≤ 1 then (1 : ℝ) else if b then 2 else 0)
      (Y := fun b : Bool ↦ if m ≤ 1 then (1 : ℝ) else if b then 2 else 0)
      (measurable_of_finite _) (measurable_of_finite _)
  · rw [ville_exceedance_prob]
    norm_num

end TwoParamVille

end Papers.arxiv_2503_03567
