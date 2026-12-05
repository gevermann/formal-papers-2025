module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Drapeau, Shreya Banerjee, Stefanos
   Kourtis, "Counting with the quantum alternating operator ansatz", arXiv:2503.07720,
   https://arxiv.org/abs/2503.07720, DOI: https://doi.org/10.1088/2058-9565/ae57d6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Finset.Median
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_07720.GroverSelfReduction
public import Papers.arxiv_2503_07720.PostselectSampling
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# VQCount Algorithm and Sample-Complexity Bounds

Formalization of Algorithm 1 (`alg:vqcount`, `main.tex` Sec. 4, L205–232) and the sample-complexity
comparison with Sundar et al. (`main.tex` L42, L163, L230–231, L321) from
*Counting with the quantum alternating operator ansatz* (`arXiv:2503.07720`).

## Main definitions

* `Papers.arxiv_2503_07720.IsReachableSubproblem`: subproblems reachable from `W` by sequential
  variable-fixing self-reduction (`restrictSolutions`).
* `Papers.arxiv_2503_07720.VQCountTrace`, `decodeTrace`, `decodeOptTrace`, `majorityBit`,
  `bitCount`, `vqCountIdealTrace`, `vqCountRawTrace`: finite trace representation of Algorithm 1
  (`alg:vqcount`) under both ideal uniform postselection and raw quantum measurements via
  `Cslib.Quantum.measure`.
* `Papers.arxiv_2503_07720.vqCountSingleRun` and `vqCountBoosted`: single-run estimator (using
  Chebyshev product-martingale variance control) and median-boosted high-confidence estimator
  (using `Cslib.median`).
* `Papers.arxiv_2503_07720.vqCountTotalShots`, `vqCountSampleComplexity`,
  `sundarSampleComplexity`: exact raw shot count and asymptotic sample-complexity expressions.

## Main results

* `Papers.arxiv_2503_07720.vqCountSingleRun_accuracy`: single-run VQCount achieves multiplicative
  accuracy `1 + ε` with probability at least `3 / 4` using `O(n² / (r ε²))` raw quantum shots.
* `Papers.arxiv_2503_07720.vqCountBoosted_accuracy` and `vqCountTotalShots_le`: median-boosted
  VQCount achieves multiplicative accuracy `1 + ε` with probability at least `1 - δ` using at most
  `7515 · n² log(1 / δ) / (r ε²)` (`= O(n² log(1 / δ) / (r ε²))`) total raw quantum shots.
* `Papers.arxiv_2503_07720.vqCountBoosted_gmQaoa_accuracy`: end-to-end instantiation with
  GM-QAOA states via `postselectMeasure_gmQaoa_eq_uniform`.
* `Papers.arxiv_2503_07720.vqCount_exponential_improvement_over_sundar`: when the solution count
  grows exponentially (`N(n) ≥ c₀ c^n`, `c > 1`), the sample-complexity ratio to Sundar et al.
  decays exponentially to `0`.
* `Papers.arxiv_2503_07720.sundar_smaller_when_N_eq_one`: clarifies the `N = O(2^n)` phrasing at
  L230 vs. exponential `N` at L321.
-/

public section

namespace Papers.arxiv_2503_07720

open Cslib.Quantum Finset

/-! ### Reachable subproblems and finite Algorithm 1 traces -/

/-- Subproblems reachable from `W` by `0` or more variable-fixing steps (`restrictSolutions`). -/
inductive IsReachableSubproblem :
    ∀ {n k : ℕ}, Finset (Fin n → Bool) → Finset (Fin k → Bool) → Prop
  | refl {n : ℕ} (W : Finset (Fin n → Bool)) : IsReachableSubproblem W W
  | step {n k : ℕ} {W : Finset (Fin n → Bool)} {G : Finset (Fin (k + 1) → Bool)}
      (h : IsReachableSubproblem W G) (b : Bool) :
      IsReachableSubproblem W (restrictSolutions G b)

/-- Reachability is transitive across sequential self-reduction steps. -/
theorem IsReachableSubproblem.trans {n m k : ℕ} {W : Finset (Fin n → Bool)}
    {G : Finset (Fin m → Bool)} {H : Finset (Fin k → Bool)}
    (hWG : IsReachableSubproblem W G) (hGH : IsReachableSubproblem G H) :
    IsReachableSubproblem W H := by
  induction hGH with
  | refl _ => exact hWG
  | step _ b ih => exact .step (ih hWG) b

/-- Every reachable subproblem has dimension at most that of the root problem. -/
theorem IsReachableSubproblem.le_dim {n k : ℕ} {W : Finset (Fin n → Bool)}
    {G : Finset (Fin k → Bool)} (h : IsReachableSubproblem W G) : k ≤ n := by
  induction h with
  | refl _ => exact le_rfl
  | step _ _ ih => omega

/-- Finite trace recorded by one execution of VQCount (`alg:vqcount`): at each of the `n` levels,
the chosen majority bit `w ∈ Bool` and its empirical hit count in `Fin (m₂ + 1)`. -/
abbrev VQCountTrace (n m₂ : ℕ) := Fin n → Bool × Fin (m₂ + 1)

/-- Decode a VQCount trace into its real-valued count estimate `∏_{i=0}^{n-1} (m₂ / c_i)`
(`alg:vqcount` line 14, returning `0` if any count `c_i = 0`). -/
noncomputable def decodeTrace (m₂ : ℕ) {n : ℕ} (tr : VQCountTrace n m₂) : ℝ :=
  (∏ i : Fin n, ((tr i).2.1 : ℝ) / (m₂ : ℝ))⁻¹

/-- Decode an optional VQCount trace (returning `0` on postselection underflow `none`). -/
noncomputable def decodeOptTrace (m₂ : ℕ) {n : ℕ} : Option (VQCountTrace n m₂) → ℝ
  | none => 0
  | some tr => decodeTrace m₂ tr

/-- Majority first-bit decision on a batch `v₁` of `m₁` bit strings (`alg:vqcount` line 12). -/
def majorityBit {k m₁ : ℕ} (v₁ : Fin m₁ → Fin (k + 1) → Bool) : Bool :=
  let c₀ : ℕ := (Finset.univ.filter fun j : Fin m₁ ↦ v₁ j 0 = false).card
  let c₁ : ℕ := (Finset.univ.filter fun j : Fin m₁ ↦ v₁ j 0 = true).card
  decide (c₀ < c₁)

/-- Count of bit `b` at coordinate `0` in a batch `v₂` of `m₂` bit strings, valued in
`Fin (m₂ + 1)`. -/
def bitCount {k m₂ : ℕ} (v₂ : Fin m₂ → Fin (k + 1) → Bool) (b : Bool) : Fin (m₂ + 1) :=
  ⟨(Finset.univ.filter fun j : Fin m₂ ↦ v₂ j 0 = b).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- Ideal uniform-postselection trace distribution of VQCount (`alg:vqcount`). -/
noncomputable def vqCountIdealTrace (m₁ m₂ : ℕ) :
    ∀ {n : ℕ}, Finset (Fin n → Bool) → PMF (VQCountTrace n m₂)
  | 0, _ => PMF.pure (fun i ↦ i.elim0)
  | _ + 1, W =>
      if hW : W.Nonempty then
        let u := Cslib.Probability.PMF.uniformOfFinset W hW
        (Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).bind fun v₁ ↦
          let b := majorityBit v₁
          (Cslib.Probability.PMF.pi fun _ : Fin m₂ ↦ u).bind fun v₂ ↦
            let c := bitCount v₂ b
            (vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map fun tail ↦
              Fin.cons (b, c) tail
      else
        PMF.pure (fun _ ↦ (false, 0))

/-- Raw quantum-shot trace distribution of **Algorithm 1 (`alg:vqcount`)**: at each level, draws
`K` shots from `Cslib.Quantum.measure (Ψ (k + 1) W) (hΨ (k + 1) W)`, postselects the first
`m₁ + m₂` solutions in `W`, selects the majority bit from the first `m₁` solutions, estimates its
branch probability from the remaining `m₂` solutions, and self-reduces. -/
noncomputable def vqCountRawTrace
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    (m₁ m₂ K : ℕ) : ∀ {n : ℕ}, Finset (Fin n → Bool) → PMF (Option (VQCountTrace n m₂))
  | 0, _ => PMF.pure (some fun i ↦ i.elim0)
  | k + 1, W =>
      (postselectBatchPMF W (m₁ + m₂) K
        (Cslib.Quantum.measure (Ψ (k + 1) W) (hΨ (k + 1) W))).bind fun opt ↦
        match opt with
        | none => PMF.pure none
        | some v =>
            let pair := splitBatch m₁ m₂ v
            let b := majorityBit pair.1
            let c := bitCount pair.2 b
            (vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).map fun sub ↦
              sub.map (Fin.cons (b, c))

/-- Single-run real-valued output distribution of Algorithm 1 (`alg:vqcount`). -/
noncomputable def vqCountSingleRun
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    (m₁ m₂ K : ℕ) {n : ℕ} (W : Finset (Fin n → Bool)) : PMF ℝ :=
  (vqCountRawTrace Ψ hΨ m₁ m₂ K W).map (decodeOptTrace m₂)

/-- Confidence-boosted VQCount estimator taking the median (`Cslib.median`) of `T` independent
executions of `vqCountRawTrace`. -/
noncomputable def vqCountBoosted
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    (m₁ m₂ K T : ℕ) {n : ℕ} (W : Finset (Fin n → Bool)) : PMF ℝ :=
  (Cslib.Probability.PMF.pi fun _ : Fin T ↦ vqCountRawTrace Ψ hΨ m₁ m₂ K W).map
    fun runs ↦ Cslib.median fun t : Fin T ↦ decodeOptTrace m₂ (runs t)

/-! ### Martingale variance analysis of ideal VQCount (`O(n² / ε²)` postselected samples) -/

private def allBranchesGood {m₂ : ℕ} :
    ∀ {n : ℕ}, Finset (Fin n → Bool) → VQCountTrace n m₂ → Prop
  | 0, _, _ => True
  | _ + 1, W, tr =>
      let b := (tr 0).1
      (1 / 3 : ℝ) ≤ ((restrictSolutions W b).card : ℝ) / (W.card : ℝ) ∧
        allBranchesGood (restrictSolutions W b) (tr ∘ Fin.succ)

private noncomputable def frozenProduct (m₂ : ℕ) :
    ∀ {n : ℕ}, Finset (Fin n → Bool) → VQCountTrace n m₂ → ℝ
  | 0, _, _ => 1
  | _ + 1, W, tr =>
      let b := (tr 0).1
      let c := (tr 0).2
      let p : ℝ := ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)
      if p < 1 / 3 then 1
      else (((c.1 : ℝ) / (m₂ : ℝ)) / p) * frozenProduct m₂ (restrictSolutions W b) (tr ∘ Fin.succ)

private theorem cons_comp_succ {k m₂ : ℕ} (a : Bool × Fin (m₂ + 1)) (tail : VQCountTrace k m₂) :
    Fin.cons a tail ∘ Fin.succ = tail :=
  funext fun i ↦ by simp

private theorem frozenProduct_eq_card_mul_prod {n m₂ : ℕ} (W : Finset (Fin n → Bool))
    (hW : W.Nonempty) (tr : VQCountTrace n m₂) (hgood : allBranchesGood W tr) :
    frozenProduct m₂ W tr = (W.card : ℝ) * ∏ i : Fin n, ((tr i).2.1 : ℝ) / (m₂ : ℝ) := by
  induction n with
  | zero =>
    have hcard : W.card = 1 := by
      obtain ⟨w, hw⟩ := hW
      have hsing : W = {w} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun hx ↦ hx ▸ hw⟩
      rw [hsing, Finset.card_singleton]
    simp [frozenProduct, hcard]
  | succ k ih =>
    obtain ⟨hp_ge, htail_good⟩ := hgood
    set b := (tr 0).1
    set c := (tr 0).2
    set p : ℝ := ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)
    have hnotlt : ¬ p < 1 / 3 := not_lt.mpr hp_ge
    have hWb_ne : (restrictSolutions W b).Nonempty := by
      by_contra hempty
      have h0 : (restrictSolutions W b).card = 0 := Finset.card_eq_zero.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hempty)
      have : p = 0 := by simp [p, h0]
      linarith
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
    have hWbpos : (0 : ℝ) < ((restrictSolutions W b).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hWb_ne)
    have hrec := ih (restrictSolutions W b) hWb_ne (tr ∘ Fin.succ) htail_good
    change (if p < 1 / 3 then 1
      else (((c.1 : ℝ) / (m₂ : ℝ)) / p) * frozenProduct m₂ (restrictSolutions W b) (tr ∘ Fin.succ))
      = _
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnotlt, hrec, Fin.prod_univ_succ]
    change (((c.1 : ℝ) / (m₂ : ℝ)) / (((restrictSolutions W b).card : ℝ) / (W.card : ℝ))) *
        (((restrictSolutions W b).card : ℝ) * ∏ i : Fin k, ((tr i.succ).2.1 : ℝ) / (m₂ : ℝ)) =
      (W.card : ℝ) * (((c.1 : ℝ) / (m₂ : ℝ)) * ∏ i : Fin k, ((tr i.succ).2.1 : ℝ) / (m₂ : ℝ))
    field_simp [hWpos.ne', hWbpos.ne']

private theorem uniformOfFinset_bit_prob {k : ℕ} (W : Finset (Fin (k + 1) → Bool))
    (hW : W.Nonempty) (b : Bool) :
    ((Cslib.Probability.PMF.uniformOfFinset W hW).toOuterMeasure
      {x : Fin (k + 1) → Bool | x 0 = b}).toReal =
      ((restrictSolutions W b).card : ℝ) / (W.card : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal W hW]
  congr 2
  refine Finset.card_bij (fun x _ ↦ x ∘ Fin.succ) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hx
    rw [mem_restrictSolutions_iff]
    have hcons : Fin.cons b (x ∘ Fin.succ) = x := by
      ext i; refine Fin.cases hx.2.symm (fun _ ↦ rfl) i
    exact hcons.symm ▸ hx.1
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hx₁ hx₂
    ext i
    refine Fin.cases (hx₁.2.trans hx₂.2.symm) (fun j ↦ congr_fun heq j) i
  · intro y hy
    rw [mem_restrictSolutions_iff] at hy
    exact ⟨Fin.cons b y, Finset.mem_filter.mpr ⟨hy, rfl⟩, by ext j; rfl⟩

private theorem sum_pi_bitCount_mean_and_sq {k m₂ : ℕ} (hm₂ : 0 < m₂)
    (W : Finset (Fin (k + 1) → Bool)) (hW : W.Nonempty) (b : Bool) :
    let u := Cslib.Probability.PMF.uniformOfFinset W hW
    let p : ℝ := ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)
    (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
        ((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) = p ∧
    (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
        (((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) ^ 2) = p ^ 2 + p * (1 - p) / (m₂ : ℝ) := by
  intro u p
  let f : (Fin (k + 1) → Bool) → ℝ := fun x ↦ if x 0 = b then 1 else 0
  have hM : ∑ x : Fin (k + 1) → Bool, (u x).toReal * f x = p := by
    rw [show p = (u.toOuterMeasure {x : Fin (k + 1) → Bool | x 0 = b}).toReal from
      (uniformOfFinset_bit_prob W hW b).symm,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  have hV : ∑ x : Fin (k + 1) → Bool, (u x).toReal * (f x - p) ^ 2 = p * (1 - p) := by
    have hsq : ∀ x : Fin (k + 1) → Bool, (u x).toReal * (f x - p) ^ 2 =
        (u x).toReal * f x * (1 - 2 * p) + (u x).toReal * p ^ 2 := by
      intro x; by_cases hx : x 0 = b <;> simp only [f, hx, ↓reduceIte] <;> ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hM, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    ring
  have hcount : ∀ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      ((bitCount v₂ b).1 : ℝ) = ∑ i : Fin m₂, f (v₂ i) := fun v₂ ↦ by
    simp [bitCount, f]
  have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hmean_sum : ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal * ((bitCount v₂ b).1 : ℝ) =
      (m₂ : ℝ) * p := by
    simp_rw [hcount]
    rw [Cslib.Probability.PMF.sum_pi_mul_sum (fun _ : Fin m₂ ↦ u) (fun _ ↦ f)]
    simp only [hM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmean : (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
        ((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) = p := by
    rw [← Finset.sum_div, hmean_sum, mul_div_cancel_left₀ _ hm₂R.ne']
  refine ⟨hmean, ?_⟩
  have hvar := sum_pi_sub_mean_sq (ι := Fin m₂) u f
  dsimp only [] at hvar
  rw [hM, hV, Fintype.card_fin] at hvar
  have hexpand : ∀ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      ((bitCount v₂ b).1 : ℝ) ^ 2 =
        (((∑ i : Fin m₂, f (v₂ i)) - (m₂ : ℝ) * p) ^ 2 +
          2 * ((m₂ : ℝ) * p) * ((bitCount v₂ b).1 : ℝ) - ((m₂ : ℝ) * p) ^ 2) := by
    intro v₂; rw [hcount]; ring
  have hsum_sq : ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
      (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal * ((bitCount v₂ b).1 : ℝ) ^ 2 =
      (m₂ : ℝ) * (p * (1 - p)) + ((m₂ : ℝ) * p) ^ 2 := by
    simp_rw [hexpand, mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hvar, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    have hmid : (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
          (2 * ((m₂ : ℝ) * p) * ((bitCount v₂ b).1 : ℝ))) =
        2 * ((m₂ : ℝ) * p) * ((m₂ : ℝ) * p) := by
      have hfactor : ∀ v₂ : Fin m₂ → Fin (k + 1) → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
            (2 * ((m₂ : ℝ) * p) * ((bitCount v₂ b).1 : ℝ)) =
          (2 * ((m₂ : ℝ) * p)) * ((Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
            ((bitCount v₂ b).1 : ℝ)) := fun _ ↦ by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, hmean_sum]
    rw [hmid]
    ring
  calc
    ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
          (((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) ^ 2
        = (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
            (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
              ((bitCount v₂ b).1 : ℝ) ^ 2) / (m₂ : ℝ) ^ 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
    _ = ((m₂ : ℝ) * (p * (1 - p)) + ((m₂ : ℝ) * p) ^ 2) / (m₂ : ℝ) ^ 2 := by rw [hsum_sq]
    _ = p ^ 2 + p * (1 - p) / (m₂ : ℝ) := by field_simp [hm₂R.ne']; ring

private theorem vqCountIdealTrace_frozenProduct_moments {n m₁ m₂ : ℕ} (hm₂ : 0 < m₂) :
    ∀ (W : Finset (Fin n → Bool)), W.Nonempty →
      (∑ tr : VQCountTrace n m₂,
        (vqCountIdealTrace m₁ m₂ W tr).toReal * frozenProduct m₂ W tr) = 1 ∧
      (∑ tr : VQCountTrace n m₂,
        (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr) ^ 2) ≤
        (1 + 2 / (m₂ : ℝ)) ^ n := by
  induction n with
  | zero =>
    intro W _
    have htr : ∀ tr : VQCountTrace 0 m₂, frozenProduct m₂ W tr = 1 := fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · simp_rw [htr, mul_one]; exact Cslib.Probability.PMF.sum_toReal _
    · simp_rw [htr, one_pow, mul_one, pow_zero]
      exact le_of_eq (Cslib.Probability.PMF.sum_toReal _)
  | succ k ih =>
    intro W hW
    let u := Cslib.Probability.PMF.uniformOfFinset W hW
    have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
    have hbase_ge : (1 : ℝ) ≤ 1 + 2 / (m₂ : ℝ) := by
      have : 0 ≤ 2 / (m₂ : ℝ) := by positivity
      linarith
    have hpow_ge : (1 : ℝ) ≤ (1 + 2 / (m₂ : ℝ)) ^ (k + 1) := one_le_pow₀ hbase_ge
    constructor
    · simp only [vqCountIdealTrace, hW, ↓reduceDIte, Cslib.Probability.PMF.sum_bind_mul,
        Cslib.Probability.PMF.sum_map_mul]
      have hinner : ∀ v₁ : Fin m₁ → Fin (k + 1) → Bool,
          ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
            (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
              ∑ tail : VQCountTrace k m₂,
                (vqCountIdealTrace m₁ m₂ (restrictSolutions W (majorityBit v₁)) tail).toReal *
                  frozenProduct m₂ W (Fin.cons (majorityBit v₁, bitCount v₂ (majorityBit v₁)) tail)
          = 1 := by
        intro v₁
        set b := majorityBit v₁
        set p : ℝ := ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)
        by_cases hlt : p < 1 / 3
        · have hconst : ∀ (v₂ : Fin m₂ → Fin (k + 1) → Bool) (tail : VQCountTrace k m₂),
              frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail) = 1 := by
            intro v₂ tail
            change (if p < 1 / 3 then 1 else _) = 1
            exact ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc
          simp_rw [hconst, mul_one, Cslib.Probability.PMF.sum_toReal, mul_one,
            Cslib.Probability.PMF.sum_toReal]
        · have hp_ge : 1 / 3 ≤ p := not_lt.mp hlt
          have hp_pos : 0 < p := by linarith
          have hWb_ne : (restrictSolutions W b).Nonempty := by
            by_contra hempty
            have h0 : (restrictSolutions W b).card = 0 := Finset.card_eq_zero.mpr
              (Finset.not_nonempty_iff_eq_empty.mp hempty)
            have : p = 0 := by simp [p, h0]
            linarith
          have htail_mean := (ih (restrictSolutions W b) hWb_ne).1
          have hstep : ∀ v₂ : Fin m₂ → Fin (k + 1) → Bool,
              (∑ tail : VQCountTrace k m₂,
                (vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                  frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail)) =
              (((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p := by
            intro v₂
            have hfp : ∀ tail : VQCountTrace k m₂,
                frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail) =
                  ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) *
                    frozenProduct m₂ (restrictSolutions W b) tail := by
              intro tail
              change (if p < 1 / 3 then 1
                else ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) *
                  frozenProduct m₂ (restrictSolutions W b)
                    (Fin.cons (b, bitCount v₂ b) tail ∘ Fin.succ)) = _
              rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt, cons_comp_succ]
            simp_rw [hfp]
            have hmul : ∀ tail : VQCountTrace k m₂,
                (vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                  ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p *
                    frozenProduct m₂ (restrictSolutions W b) tail) =
                ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) *
                  ((vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                    frozenProduct m₂ (restrictSolutions W b) tail) := fun _ ↦ by ring
            simp_rw [hmul, ← Finset.mul_sum, htail_mean, mul_one]
          simp_rw [hstep]
          have hmean_v₂ := (sum_pi_bitCount_mean_and_sq hm₂ W hW b).1
          calc
            ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
                (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
                  ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p)
                = (∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
                    (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
                      ((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
            _ = p / p := by rw [hmean_v₂]
            _ = 1 := div_self hp_pos.ne'
      calc
        _ = ∑ v₁ : Fin m₁ → Fin (k + 1) → Bool,
              (Cslib.Probability.PMF.pi (fun _ : Fin m₁ ↦ u) v₁).toReal * 1 :=
            Finset.sum_congr rfl fun v₁ _ ↦ congrArg _ (hinner v₁)
        _ = 1 := by simp_rw [mul_one]; exact Cslib.Probability.PMF.sum_toReal _
    · simp only [vqCountIdealTrace, hW, ↓reduceDIte, Cslib.Probability.PMF.sum_bind_mul,
        Cslib.Probability.PMF.sum_map_mul]
      refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun v₁ ↦ ?_
      set b := majorityBit v₁
      set p : ℝ := ((restrictSolutions W b).card : ℝ) / (W.card : ℝ)
      by_cases hlt : p < 1 / 3
      · have hconst : ∀ (v₂ : Fin m₂ → Fin (k + 1) → Bool) (tail : VQCountTrace k m₂),
            (frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail)) ^ 2 = 1 := by
          intro v₂ tail
          have h1 : frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail) = 1 := by
            change (if p < 1 / 3 then 1 else _) = 1
            exact ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc
          rw [h1, one_pow]
        simp_rw [hconst, mul_one, Cslib.Probability.PMF.sum_toReal, mul_one,
          Cslib.Probability.PMF.sum_toReal]
        exact hpow_ge
      · have hp_ge : 1 / 3 ≤ p := not_lt.mp hlt
        have hp_pos : 0 < p := by linarith
        have hWb_ne : (restrictSolutions W b).Nonempty := by
          by_contra hempty
          have h0 : (restrictSolutions W b).card = 0 := Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hempty)
          have : p = 0 := by simp [p, h0]
          linarith
        have htail_sq := (ih (restrictSolutions W b) hWb_ne).2
        have hstep_le : ∀ v₂ : Fin m₂ → Fin (k + 1) → Bool,
            (∑ tail : VQCountTrace k m₂,
              (vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                (frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail)) ^ 2) ≤
            ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) ^ 2 * (1 + 2 / (m₂ : ℝ)) ^ k := by
          intro v₂
          have hfp : ∀ tail : VQCountTrace k m₂,
              (frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail)) ^ 2 =
                ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) ^ 2 *
                  (frozenProduct m₂ (restrictSolutions W b) tail) ^ 2 := by
            intro tail
            have h1 : frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail) =
                ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) *
                  frozenProduct m₂ (restrictSolutions W b) tail := by
              change (if p < 1 / 3 then 1
                else ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) *
                  frozenProduct m₂ (restrictSolutions W b)
                    (Fin.cons (b, bitCount v₂ b) tail ∘ Fin.succ)) = _
              rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt, cons_comp_succ]
            rw [h1, mul_pow]
          simp_rw [hfp]
          have hmul : ∀ tail : VQCountTrace k m₂,
              (vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                (((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) ^ 2 *
                  (frozenProduct m₂ (restrictSolutions W b) tail) ^ 2) =
              ((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) ^ 2 *
                ((vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                  (frozenProduct m₂ (restrictSolutions W b) tail) ^ 2) := fun _ ↦ by ring
          simp_rw [hmul, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left htail_sq (sq_nonneg _)
        have hsq_v₂ := (sum_pi_bitCount_mean_and_sq hm₂ W hW b).2
        have hratio_le : (1 - p) / p ≤ 2 := by
          rw [div_le_iff₀ hp_pos]; linarith
        have hstep_fac : (p ^ 2 + p * (1 - p) / (m₂ : ℝ)) / p ^ 2 ≤ 1 + 2 / (m₂ : ℝ) := by
          have heq : (p ^ 2 + p * (1 - p) / (m₂ : ℝ)) / p ^ 2 =
              1 + ((1 - p) / p) / (m₂ : ℝ) := by field_simp [hp_pos.ne']
          rw [heq]
          gcongr
        calc
          ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
              (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
                ∑ tail : VQCountTrace k m₂,
                  (vqCountIdealTrace m₁ m₂ (restrictSolutions W b) tail).toReal *
                    (frozenProduct m₂ W (Fin.cons (b, bitCount v₂ b) tail)) ^ 2
              ≤ ∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
                  (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
                    (((((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) / p) ^ 2 * (1 + 2 / (m₂ : ℝ)) ^ k) :=
                Finset.sum_le_sum fun v₂ _ ↦
                  mul_le_mul_of_nonneg_left (hstep_le v₂) ENNReal.toReal_nonneg
          _ = ((∑ v₂ : Fin m₂ → Fin (k + 1) → Bool,
                  (Cslib.Probability.PMF.pi (fun _ : Fin m₂ ↦ u) v₂).toReal *
                    (((bitCount v₂ b).1 : ℝ) / (m₂ : ℝ)) ^ 2) / p ^ 2) *
                (1 + 2 / (m₂ : ℝ)) ^ k := by
                rw [Finset.sum_div, Finset.sum_mul]
                refine Finset.sum_congr rfl fun v₂ _ ↦ by ring
          _ = ((p ^ 2 + p * (1 - p) / (m₂ : ℝ)) / p ^ 2) * (1 + 2 / (m₂ : ℝ)) ^ k := by
                rw [hsq_v₂]
          _ ≤ (1 + 2 / (m₂ : ℝ)) * (1 + 2 / (m₂ : ℝ)) ^ k :=
                mul_le_mul_of_nonneg_right hstep_fac (by positivity)
          _ = (1 + 2 / (m₂ : ℝ)) ^ (k + 1) := by rw [pow_succ']

private theorem exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hpos : 0 < 1 - t := by linarith
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc
      (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  nlinarith

private theorem vqCountIdealTrace_frozen_tail {n m₁ m₂ : ℕ} (hn : 0 < n)
    (W : Finset (Fin n → Bool)) (hW : W.Nonempty) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm₂ : 128 * (n : ℝ) / ε ^ 2 ≤ (m₂ : ℝ)) :
    ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure
      {tr | ε / 2 ≤ |frozenProduct m₂ W tr - 1|}).toReal ≤ 1 / 8 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm₂_pos_R : (0 : ℝ) < (m₂ : ℝ) := lt_of_lt_of_le (by positivity) hm₂
  have hm₂_pos : 0 < m₂ := Nat.cast_pos.mp hm₂_pos_R
  obtain ⟨hmean, hsq⟩ := vqCountIdealTrace_frozenProduct_moments (m₁ := m₁) hm₂_pos W hW
  have hvar_eq : ∑ tr : VQCountTrace n m₂,
      (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr - 1) ^ 2 =
      (∑ tr : VQCountTrace n m₂,
        (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr) ^ 2) - 1 := by
    have hexp : ∀ tr : VQCountTrace n m₂,
        (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr - 1) ^ 2 =
          (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr) ^ 2 -
            2 * ((vqCountIdealTrace m₁ m₂ W tr).toReal * frozenProduct m₂ W tr) +
            (vqCountIdealTrace m₁ m₂ W tr).toReal := fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean,
      Cslib.Probability.PMF.sum_toReal]
    ring
  have hvar_le : ∑ tr : VQCountTrace n m₂,
      (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr - 1) ^ 2 ≤ ε ^ 2 / 32 := by
    have ht_le : 2 * (n : ℝ) / (m₂ : ℝ) ≤ ε ^ 2 / 64 := by
      rw [div_le_div_iff₀ hm₂_pos_R (by norm_num)]
      have h1 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hm₂
      linarith
    have hpow_exp : (1 + 2 / (m₂ : ℝ)) ^ n ≤ Real.exp (2 * (n : ℝ) / (m₂ : ℝ)) := by
      calc
        (1 + 2 / (m₂ : ℝ)) ^ n ≤ (Real.exp (2 / (m₂ : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / (m₂ : ℝ))]) n
        _ = Real.exp ((n : ℝ) * (2 / (m₂ : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (2 * (n : ℝ) / (m₂ : ℝ)) := by congr 1; ring
    have hexp_lin : Real.exp (2 * (n : ℝ) / (m₂ : ℝ)) ≤ 1 + 2 * (2 * (n : ℝ) / (m₂ : ℝ)) :=
      exp_le_one_add_two_mul (by positivity) (ht_le.trans (by nlinarith only [hε, hε1]))
    rw [hvar_eq]
    have hdiff : (1 + 2 / (m₂ : ℝ)) ^ n - 1 ≤ ε ^ 2 / 32 := by
      linarith only [hpow_exp, hexp_lin, ht_le]
    exact (sub_le_sub_right hsq 1).trans hdiff
  have hevent : {tr : VQCountTrace n m₂ | ε / 2 ≤ |frozenProduct m₂ W tr - 1|} =
      {tr : VQCountTrace n m₂ | (ε / 2) ^ 2 ≤ (frozenProduct m₂ W tr - 1) ^ 2} := by
    ext tr
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_abs (frozenProduct m₂ W tr - 1)]
    constructor
    · intro h; nlinarith only [h, hε, abs_nonneg (frozenProduct m₂ W tr - 1)]
    · intro h; nlinarith only [h, hε, abs_nonneg (frozenProduct m₂ W tr - 1)]
  rw [hevent]
  have hmarkov := toOuterMeasure_ge_le_div_sum (vqCountIdealTrace m₁ m₂ W)
    (fun tr ↦ (frozenProduct m₂ W tr - 1) ^ 2) (fun _ ↦ sq_nonneg _)
    (t := (ε / 2) ^ 2) (by positivity)
  calc
    ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure
        {tr | (ε / 2) ^ 2 ≤ (frozenProduct m₂ W tr - 1) ^ 2}).toReal
        ≤ (∑ tr : VQCountTrace n m₂,
            (vqCountIdealTrace m₁ m₂ W tr).toReal * (frozenProduct m₂ W tr - 1) ^ 2) /
          (ε / 2) ^ 2 := hmarkov
    _ ≤ (ε ^ 2 / 32) / (ε / 2) ^ 2 := div_le_div_of_nonneg_right hvar_le (by positivity)
    _ = 1 / 8 := by field_simp [hε.ne']; ring

private theorem vqCountIdealTrace_badBranch_le {n m₁ m₂ : ℕ} (hm₁ : 0 < m₁) :
    ∀ (W : Finset (Fin n → Bool)), W.Nonempty →
      ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure {tr | ¬ allBranchesGood W tr}).toReal ≤
        (n : ℝ) * (9 / (m₁ : ℝ)) := by
  induction n with
  | zero =>
    intro W _
    have hzero : ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure
        {tr | ¬ allBranchesGood W tr}).toReal = 0 := by
      have hempty : {tr : VQCountTrace 0 m₂ | ¬ allBranchesGood W tr} = ∅ := by
        ext tr; simp [allBranchesGood]
      rw [hempty]
      simp
    rw [hzero]; positivity
  | succ k ih =>
    intro W hW
    let u := Cslib.Probability.PMF.uniformOfFinset W hW
    set p₀ : ℝ := ((restrictSolutions W false).card : ℝ) / (W.card : ℝ)
    set p₁ : ℝ := ((restrictSolutions W true).card : ℝ) / (W.card : ℝ)
    have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
    have hp_sum : p₀ + p₁ = 1 := by
      rw [show p₀ + p₁ = (((restrictSolutions W false).card : ℝ) +
        ((restrictSolutions W true).card : ℝ)) / (W.card : ℝ) by ring,
        ← Nat.cast_add, ← card_eq_add_restrictSolutions W, div_self hWpos.ne']
    let goodV₁ : Set (Fin m₁ → Fin (k + 1) → Bool) :=
      {v₁ | (1 / 3 : ℝ) ≤ ((restrictSolutions W (majorityBit v₁)).card : ℝ) / (W.card : ℝ)}
    have hstep := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u)
      (fun v₁ ↦
        let b := majorityBit v₁
        (Cslib.Probability.PMF.pi fun _ : Fin m₂ ↦ u).bind fun v₂ ↦
          let c := bitCount v₂ b
          (vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map fun tail ↦
            Fin.cons (b, c) tail)
      goodV₁
      {tr | ¬ allBranchesGood W tr}
      (error := (k : ℝ) * (9 / (m₁ : ℝ)))
      (by positivity)
      (fun v₁ _ hv₁ ↦ by
        set b := majorityBit v₁
        have hp_ge : (1 / 3 : ℝ) ≤ ((restrictSolutions W b).card : ℝ) / (W.card : ℝ) := hv₁
        have hWb_ne : (restrictSolutions W b).Nonempty := by
          by_contra hempty
          have h0 : (restrictSolutions W b).card = 0 := Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hempty)
          rw [h0, Nat.cast_zero, zero_div] at hp_ge
          linarith
        have hih := ih (restrictSolutions W b) hWb_ne
        rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
        refine Cslib.Probability.PMF.sum_mul_le _ _ _ fun v₂ ↦ ?_
        rw [PMF.toOuterMeasure_map_apply]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans hih
        intro tail hnot hgood
        apply hnot
        refine ⟨hp_ge, ?_⟩
        simpa [cons_comp_succ] using hgood)
    have hbadV₁ : ((Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).toOuterMeasure goodV₁ᶜ).toReal ≤
        9 / (m₁ : ℝ) := by
      let S₀ : Finset (Fin (k + 1) → Bool) := Finset.univ.filter fun x ↦ x 0 = false
      have hS₀ : (u.toOuterMeasure (S₀ : Set (Fin (k + 1) → Bool))).toReal = p₀ := by
        have hset : (S₀ : Set (Fin (k + 1) → Bool)) = {x : Fin (k + 1) → Bool | x 0 = false} := by
          ext x; simp [S₀]
        rw [hset]
        exact uniformOfFinset_bit_prob W hW false
      have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
      have hsub : goodV₁ᶜ ⊆
          {v₁ : Fin m₁ → Fin (k + 1) → Bool | (m₁ : ℝ) / 6 ≤
            |((Finset.univ.filter fun j : Fin m₁ ↦ v₁ j ∈ S₀).card : ℝ) - (m₁ : ℝ) * p₀|} := by
        intro v₁ hv₁
        simp only [Set.mem_compl_iff, goodV₁, Set.mem_ofPred_eq, not_le] at hv₁ ⊢
        set c₀ : ℕ := (Finset.univ.filter fun j : Fin m₁ ↦ v₁ j 0 = false).card
        set c₁ : ℕ := (Finset.univ.filter fun j : Fin m₁ ↦ v₁ j 0 = true).card
        have hc_eq : (Finset.univ.filter fun j : Fin m₁ ↦ v₁ j ∈ S₀).card = c₀ := by
          congr 1; ext j; simp [S₀]
        rw [hc_eq]
        have hc_sum : c₀ + c₁ = m₁ := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin m₁))) (p := fun j : Fin m₁ ↦ v₁ j 0 = false)
          have htrue : (Finset.univ.filter fun j : Fin m₁ ↦ ¬ v₁ j 0 = false) =
              Finset.univ.filter fun j : Fin m₁ ↦ v₁ j 0 = true := by
            ext j; cases hj : v₁ j 0 <;> simp [hj]
          rw [htrue, Finset.card_univ, Fintype.card_fin] at hpart
          exact hpart
        have hc_sumR : (c₀ : ℝ) + (c₁ : ℝ) = (m₁ : ℝ) := by exact_mod_cast hc_sum
        by_cases hlt : c₀ < c₁
        · have hb : majorityBit v₁ = true := decide_eq_true hlt
          rw [hb] at hv₁
          have hp₁_lt : p₁ < 1 / 3 := hv₁
          have hc₀_lt : (c₀ : ℝ) < (m₁ : ℝ) / 2 := by
            have : (c₀ : ℝ) < (c₁ : ℝ) := by exact_mod_cast hlt
            linarith
          rw [le_abs]
          right
          nlinarith
        · have hb : majorityBit v₁ = false := decide_eq_false hlt
          rw [hb] at hv₁
          have hp₀_lt : p₀ < 1 / 3 := hv₁
          have hc₀_ge : (m₁ : ℝ) / 2 ≤ (c₀ : ℝ) := by
            have : (c₁ : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast not_lt.mp hlt
            linarith
          rw [le_abs]
          left
          nlinarith
      have hcheb := toOuterMeasure_pi_indicator_abs_ge_le (ι := Fin m₁) u S₀
        (t := (m₁ : ℝ) / 6) (by positivity)
      dsimp only [] at hcheb
      rw [hS₀, Fintype.card_fin] at hcheb
      have hquad : p₀ * (1 - p₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (p₀ - 1 / 2)]
      calc
        ((Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).toOuterMeasure goodV₁ᶜ).toReal
            ≤ ((Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).toOuterMeasure
                {v₁ : Fin m₁ → Fin (k + 1) → Bool | (m₁ : ℝ) / 6 ≤
                  |((Finset.univ.filter fun j : Fin m₁ ↦ v₁ j ∈ S₀).card : ℝ) -
                    (m₁ : ℝ) * p₀|}).toReal :=
              Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub
        _ ≤ (m₁ : ℝ) * (p₀ * (1 - p₀)) / ((m₁ : ℝ) / 6) ^ 2 := hcheb
        _ ≤ (m₁ : ℝ) * (1 / 4) / ((m₁ : ℝ) / 6) ^ 2 := by gcongr
        _ = 9 / (m₁ : ℝ) := by field_simp [hm₁R.ne']; ring
    simp only [vqCountIdealTrace, hW, ↓reduceDIte]
    calc
      (((Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).bind _).toOuterMeasure _).toReal
          ≤ ((Cslib.Probability.PMF.pi fun _ : Fin m₁ ↦ u).toOuterMeasure goodV₁ᶜ).toReal +
              (k : ℝ) * (9 / (m₁ : ℝ)) := hstep
      _ ≤ 9 / (m₁ : ℝ) + (k : ℝ) * (9 / (m₁ : ℝ)) := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * (9 / (m₁ : ℝ)) := by push_cast; ring

/-! ### Coupling raw quantum Algorithm 1 to ideal uniform postselection -/

private def optBad {α : Type*} (bad : Set α) : Set (Option α) :=
  {opt | opt.elim True (· ∈ bad)}

private theorem vqCountRawTrace_bad_le_ideal
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    (m₁ m₂ K : ℕ) (hKpos : 0 < K) {r : ℝ} (hr : 0 < r)
    (hKr : 2 * ((m₁ + m₂ : ℕ) : ℝ) ≤ (K : ℝ) * r) :
    ∀ {n : ℕ} (W : Finset (Fin n → Bool)), W.Nonempty →
      (∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G → G.Nonempty →
        r ≤ successRate (Ψ (k + 1) G) G) →
      (∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty)
        (hrG : 0 < successRate (Ψ (k + 1) G) G), IsReachableSubproblem W G →
        postselectMeasure (Ψ (k + 1) G) (hΨ (k + 1) G) G hrG =
          Cslib.Probability.PMF.uniformOfFinset G hG) →
      ∀ (bad : Set (VQCountTrace n m₂)),
        (∀ tr : VQCountTrace n m₂, ¬ allBranchesGood W tr → tr ∈ bad) →
        ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (optBad bad)).toReal ≤
          (n : ℝ) * (4 / ((K : ℝ) * r)) +
            ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure bad).toReal := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _ bad _
    have h1 : ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (optBad bad)).toReal =
        ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure bad).toReal := by
      simp only [vqCountRawTrace, vqCountIdealTrace, PMF.toOuterMeasure_pure_apply, optBad,
        Set.mem_ofPred_eq, Option.elim_some]
      by_cases h : (fun i : Fin 0 ↦ i.elim0) ∈ bad <;> simp [h]
    rw [Nat.cast_zero, zero_mul, zero_add]
    exact le_of_eq h1
  | succ k ih =>
    intro W hW hRate hUnif bad hbad
    let μ := Cslib.Quantum.measure (Ψ (k + 1) W) (hΨ (k + 1) W)
    have hrW_ge : r ≤ successRate (Ψ (k + 1) W) W := hRate W (.refl W) hW
    have hrW_pos : 0 < successRate (Ψ (k + 1) W) W := lt_of_lt_of_le hr hrW_ge
    have hμW_eq : (μ.toOuterMeasure (W : Set (Fin (k + 1) → Bool))).toReal =
        successRate (Ψ (k + 1) W) W := by
      rw [Cslib.Quantum.measure_toOuterMeasure_apply,
        ENNReal.toReal_ofReal (Cslib.Quantum.measureProb_nonneg _ _), successRate_eq_measureProb]
    have hμW_supp : ∃ a ∈ (W : Set (Fin (k + 1) → Bool)), a ∈ μ.support :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff μ _).mp (hμW_eq.symm ▸ hrW_pos)
    have hfilter_eq : μ.filter (W : Set (Fin (k + 1) → Bool)) hμW_supp =
        Cslib.Probability.PMF.uniformOfFinset W hW := by
      rw [← postselectMeasure_eq_filter (Ψ (k + 1) W) (hΨ (k + 1) W) W hrW_pos hμW_supp]
      exact hUnif W hW hrW_pos (.refl W)
    let u := Cslib.Probability.PMF.uniformOfFinset W hW
    let Pbatch := postselectBatchPMF W (m₁ + m₂) K μ
    have hnone_le : (Pbatch none).toReal ≤ 4 / ((K : ℝ) * r) := by
      rw [postselectBatchPMF_none_toReal]
      exact prob_hits_lt_le_chebyshev W (m₁ + m₂) K μ hr (hμW_eq.symm ▸ hrW_ge) hKr hKpos
    have hge_le_one : ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ).toOuterMeasure
        {ω | m₁ + m₂ ≤ (collectHits W ω).length}).toReal ≤ 1 := by
      have := Cslib.Probability.PMF.toOuterMeasure_le_one
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦ μ) {ω | m₁ + m₂ ≤ (collectHits W ω).length}
      exact (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ENNReal.one_ne_top).mpr this
    have hbind : ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (optBad bad)).toReal =
        (Pbatch none).toReal +
          ∑ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
            (Pbatch (some v)).toReal *
              let pair := splitBatch m₁ m₂ v
              let b := majorityBit pair.1
              let c := bitCount pair.2 b
              (((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).map
                fun sub ↦ sub.map (Fin.cons (b, c))).toOuterMeasure (optBad bad)).toReal := by
      rw [vqCountRawTrace, Cslib.Probability.PMF.toOuterMeasure_bind_toReal, Fintype.sum_option]
      congr 1
      have hpure : ((PMF.pure (none : Option (VQCountTrace (k + 1) m₂))).toOuterMeasure
          (optBad bad)).toReal = 1 := by
        rw [PMF.toOuterMeasure_pure_apply]
        simp [optBad]
      rw [hpure, mul_one]
    have hsome_bound : ∀ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
        let pair := splitBatch m₁ m₂ v
        let b := majorityBit pair.1
        let c := bitCount pair.2 b
        (((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).map
            fun sub ↦ sub.map (Fin.cons (b, c))).toOuterMeasure (optBad bad)).toReal ≤
          (k : ℝ) * (4 / ((K : ℝ) * r)) +
            (((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map
              fun tail ↦ Fin.cons (b, c) tail).toOuterMeasure bad).toReal := by
      intro v
      dsimp only []
      set pair := splitBatch m₁ m₂ v
      set b := majorityBit pair.1
      set c := bitCount pair.2 b
      let badTail : Set (VQCountTrace k m₂) := {tail | Fin.cons (b, c) tail ∈ bad}
      have hmap_raw : (((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).map
            fun sub ↦ sub.map (Fin.cons (b, c))).toOuterMeasure (optBad bad)).toReal =
          ((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).toOuterMeasure
            (optBad badTail)).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
        congr 2
        ext opt
        cases opt <;> simp [optBad, badTail]
      have hmap_ideal : (((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map
            fun tail ↦ Fin.cons (b, c) tail).toOuterMeasure bad).toReal =
          ((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).toOuterMeasure badTail).toReal := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmap_raw, hmap_ideal]
      by_cases hWb : (restrictSolutions W b).Nonempty
      · refine ih (restrictSolutions W b) hWb ?_ ?_ badTail ?_
        · intro k' G hreach hG
          exact hRate G ((IsReachableSubproblem.step (.refl W) b).trans hreach) hG
        · intro k' G hG hrG hreach
          exact hUnif G hG hrG ((IsReachableSubproblem.step (.refl W) b).trans hreach)
        · intro tail hnot
          apply hbad (Fin.cons (b, c) tail)
          intro hgood
          apply hnot
          simpa [cons_comp_succ] using hgood.2
      · have hbadTail_univ : badTail = Set.univ := by
          ext tail
          simp only [badTail, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          apply hbad (Fin.cons (b, c) tail)
          intro hgood
          have h0 : (restrictSolutions W b).card = 0 := Finset.card_eq_zero.mpr
            (Finset.not_nonempty_iff_eq_empty.mp hWb)
          have hge := hgood.1
          simp only [Fin.cons_zero, h0, Nat.cast_zero, zero_div] at hge
          linarith
        have huniv : ((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).toOuterMeasure
            Set.univ).toReal = 1 := by
          rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
        rw [hbadTail_univ, huniv]
        have hle1 : ((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).toOuterMeasure
            (optBad Set.univ)).toReal ≤ 1 := by
          have := Cslib.Probability.PMF.toOuterMeasure_le_one
            (vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)) (optBad Set.univ)
          exact (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ENNReal.one_ne_top).mpr this
        have hnn : 0 ≤ (k : ℝ) * (4 / ((K : ℝ) * r)) := by positivity
        linarith
    have hPbatch_le : ∀ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
        (Pbatch (some v)).toReal ≤
          (Cslib.Probability.PMF.pi (fun _ : Fin (m₁ + m₂) ↦ u) v).toReal := by
      intro v
      rw [postselectBatchPMF_some_toReal W (m₁ + m₂) K μ hμW_supp v, hfilter_eq]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg hge_le_one
    have hideal_eq : ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure bad).toReal =
        ∑ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin (m₁ + m₂) ↦ u) v).toReal *
            let pair := splitBatch m₁ m₂ v
            let b := majorityBit pair.1
            let c := bitCount pair.2 b
            (((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map
              fun tail ↦ Fin.cons (b, c) tail).toOuterMeasure bad).toReal := by
      let F : (Fin m₁ → Fin (k + 1) → Bool) × (Fin m₂ → Fin (k + 1) → Bool) → ℝ :=
        fun pair ↦
          let b := majorityBit pair.1
          let c := bitCount pair.2 b
          (((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map
            fun tail ↦ Fin.cons (b, c) tail).toOuterMeasure bad).toReal
      have hsplit := Cslib.Probability.PMF.sum_map_mul
        (Cslib.Probability.PMF.pi fun _ : Fin (m₁ + m₂) ↦ u) (splitBatch m₁ m₂) F
      rw [pi_map_splitBatch, Cslib.Probability.PMF.sum_bind_mul] at hsplit
      simp_rw [Cslib.Probability.PMF.sum_map_mul] at hsplit
      rw [← hsplit]
      simp only [vqCountIdealTrace, hW, ↓reduceDIte,
        Cslib.Probability.PMF.toOuterMeasure_bind_toReal, F]
      rfl
    calc
      ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (optBad bad)).toReal
          = (Pbatch none).toReal +
              ∑ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
                (Pbatch (some v)).toReal *
                  let pair := splitBatch m₁ m₂ v
                  let b := majorityBit pair.1
                  let c := bitCount pair.2 b
                  (((vqCountRawTrace Ψ hΨ m₁ m₂ K (restrictSolutions W b)).map
                    fun sub ↦ sub.map (Fin.cons (b, c))).toOuterMeasure
                      (optBad bad)).toReal := hbind
      _ ≤ 4 / ((K : ℝ) * r) +
            ∑ v : Fin (m₁ + m₂) → Fin (k + 1) → Bool,
              (Cslib.Probability.PMF.pi (fun _ : Fin (m₁ + m₂) ↦ u) v).toReal *
                ((k : ℝ) * (4 / ((K : ℝ) * r)) +
                  let pair := splitBatch m₁ m₂ v
                  let b := majorityBit pair.1
                  let c := bitCount pair.2 b
                  (((vqCountIdealTrace m₁ m₂ (restrictSolutions W b)).map
                    fun tail ↦ Fin.cons (b, c) tail).toOuterMeasure bad).toReal) := by
            refine add_le_add hnone_le (Finset.sum_le_sum fun v _ ↦ ?_)
            exact mul_le_mul (hPbatch_le v) (hsome_bound v)
              ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      _ = 4 / ((K : ℝ) * r) +
            (k : ℝ) * (4 / ((K : ℝ) * r)) +
              ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure bad).toReal := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
              one_mul, ← hideal_eq]
            ring
      _ = ((k + 1 : ℕ) : ℝ) * (4 / ((K : ℝ) * r)) +
            ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure bad).toReal := by
            push_cast; ring

/-! ### Explicit parameter schedule and sharp `O(n² log(1 / δ) / (r ε²))` complexity -/

/-- Branch-selection postselected batch size `m₁ = max 1 (288 n)`. -/
def vqCountM1 (n : ℕ) : ℕ := max 1 (288 * n)

/-- Probability-estimation postselected batch size `m₂ = max 1 ⌈128 n / ε²⌉₊`. -/
noncomputable def vqCountM2 (n : ℕ) (ε : ℝ) : ℕ := max 1 ⌈128 * (n : ℝ) / ε ^ 2⌉₊

/-- Total postselected solution samples per level `n_s = m₁ + m₂` (`alg:vqcount`). -/
noncomputable def vqCountNs (n : ℕ) (ε : ℝ) : ℕ := vqCountM1 n + vqCountM2 n ε

/-- Raw quantum circuit shots per self-reduction level `K = max 1 ⌈2 n_s / r⌉₊`. -/
noncomputable def vqCountShotsPerStep (n : ℕ) (r ε : ℝ) : ℕ :=
  max 1 ⌈2 * (vqCountNs n ε : ℝ) / r⌉₊

/-- Number of independent median-boosting repetitions `T = max 1 ⌈8 ln(1 / δ)⌉₊`. -/
noncomputable def vqCountTrials (δ : ℝ) : ℕ := max 1 ⌈8 * Real.log (1 / δ)⌉₊

/-- Total raw quantum circuit shots executed by `vqCountBoosted`: `T · n · K`. -/
noncomputable def vqCountTotalShots (n : ℕ) (r ε δ : ℝ) : ℕ :=
  vqCountTrials δ * (n * vqCountShotsPerStep n r ε)

/-- Asymptotic VQCount sample-complexity expression `n² log(1 / δ) / (r ε²)`
(`main.tex`, L163 & L230). -/
noncomputable def vqCountSampleComplexity (n : ℕ) (r ε δ : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * Real.log (1 / δ) / (r * ε ^ 2)

/-- Asymptotic sample-complexity expression `√(N log(1 / δ)) / (r ε)` of Sundar et al.
(`main.tex`, L230). -/
noncomputable def sundarSampleComplexity (N r ε δ : ℝ) : ℝ :=
  Real.sqrt (N * Real.log (1 / δ)) / (r * ε)

/-- **Single-run VQCount accuracy (`3 / 4` confidence)**: for any `n ≥ 1`, `ε ∈ (0, 1]`, `r > 0`,
if every reachable nonempty subproblem has quantum success rate `≥ r` and uniform postselected
measurement, then `vqCountSingleRun` with `(m₁, m₂, K)` outputs an estimate in
`[(1 + ε)⁻¹ |W|, (1 + ε) |W|]` with probability at least `3 / 4`. -/
theorem vqCountSingleRun_accuracy {n : ℕ} (hn : 0 < n) (W : Finset (Fin n → Bool))
    (hW : W.Nonempty)
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hRate : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G → G.Nonempty →
      r ≤ successRate (Ψ (k + 1) G) G)
    (hUnif : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty)
      (hrG : 0 < successRate (Ψ (k + 1) G) G), IsReachableSubproblem W G →
      postselectMeasure (Ψ (k + 1) G) (hΨ (k + 1) G) G hrG =
        Cslib.Probability.PMF.uniformOfFinset G hG) :
    (3 / 4 : ℝ) ≤
      ((vqCountSingleRun Ψ hΨ (vqCountM1 n) (vqCountM2 n ε)
          (vqCountShotsPerStep n r ε) W).toOuterMeasure
        {C | (1 + ε)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + ε) * (W.card : ℝ)}).toReal := by
  set m₁ := vqCountM1 n
  set m₂ := vqCountM2 n ε
  set K := vqCountShotsPerStep n r ε
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hm₁_ge : 288 * n ≤ m₁ := Nat.le_max_right _ _
  have hm₂_ge : 128 * (n : ℝ) / ε ^ 2 ≤ (m₂ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _))
  have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hKr : 2 * ((m₁ + m₂ : ℕ) : ℝ) ≤ (K : ℝ) * r := by
    have h1 : 2 * ((m₁ + m₂ : ℕ) : ℝ) / r ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _))
    exact (div_le_iff₀ hr).mp h1
  let badTrace : Set (VQCountTrace n m₂) :=
    {tr | ¬ allBranchesGood W tr} ∪ {tr | ε / 2 ≤ |frozenProduct m₂ W tr - 1|}
  have hcouple := vqCountRawTrace_bad_le_ideal Ψ hΨ m₁ m₂ K hKpos hr hKr W hW hRate hUnif
    badTrace (fun _ hnot ↦ Or.inl hnot)
  have hbad_ideal : ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure badTrace).toReal ≤
      (n : ℝ) * (9 / (m₁ : ℝ)) + 1 / 8 := by
    have hunion : (vqCountIdealTrace m₁ m₂ W).toOuterMeasure badTrace ≤
        (vqCountIdealTrace m₁ m₂ W).toOuterMeasure {tr | ¬ allBranchesGood W tr} +
        (vqCountIdealTrace m₁ m₂ W).toOuterMeasure
          {tr | ε / 2 ≤ |frozenProduct m₂ W tr - 1|} :=
      MeasureTheory.measure_union_le _ _
    have htoReal := ENNReal.toReal_le_add hunion
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have h1 := vqCountIdealTrace_badBranch_le (m₂ := m₂) hm₁_pos W hW
    have h2 := vqCountIdealTrace_frozen_tail (m₁ := m₁) hn W hW hε hε1 hm₂_ge
    linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm₁R : 288 * (n : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁_ge
  have hterm1 : (n : ℝ) * (4 / ((K : ℝ) * r)) ≤ 1 / 144 := by
    have hKr_ge : 576 * (n : ℝ) ≤ (K : ℝ) * r := by
      have hm₂_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
      have : 2 * ((m₁ + m₂ : ℕ) : ℝ) = 2 * ((m₁ : ℝ) + (m₂ : ℝ)) := by push_cast; ring
      linarith
    have hdiv : 4 / ((K : ℝ) * r) ≤ 4 / (576 * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hKr_ge
    calc
      (n : ℝ) * (4 / ((K : ℝ) * r)) ≤ (n : ℝ) * (4 / (576 * (n : ℝ))) := by gcongr
      _ = 1 / 144 := by field_simp [hnR.ne']; norm_num
  have hterm2 : (n : ℝ) * (9 / (m₁ : ℝ)) ≤ 1 / 32 := by
    have hdiv : 9 / (m₁ : ℝ) ≤ 9 / (288 * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hm₁R
    calc
      (n : ℝ) * (9 / (m₁ : ℝ)) ≤ (n : ℝ) * (9 / (288 * (n : ℝ))) := by gcongr
      _ = 1 / 32 := by field_simp [hnR.ne']; norm_num
  let target : Set ℝ :=
    {C | (1 + ε)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + ε) * (W.card : ℝ)}
  have hsub : (decodeOptTrace m₂ ⁻¹' targetᶜ) ⊆ optBad badTrace := by
    intro opt hopt
    cases opt with
    | none => trivial
    | some tr =>
      by_contra hnot
      have hgood_br : allBranchesGood W tr := by
        by_contra hnb; exact hnot (Or.inl hnb)
      have hgood_fp : |frozenProduct m₂ W tr - 1| < ε / 2 := by
        by_contra hge; exact hnot (Or.inr (not_lt.mp hge))
      apply hopt
      have hfp_eq := frozenProduct_eq_card_mul_prod W hW tr hgood_br
      set Z : ℝ := frozenProduct m₂ W tr
      have hZ_lo : 1 - ε / 2 < Z := by linarith [(abs_lt.mp hgood_fp).1]
      have hZ_hi : Z < 1 + ε / 2 := by linarith [(abs_lt.mp hgood_fp).2]
      have hZ_pos : 0 < Z := by linarith
      have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
      have hprod_eq : ∏ i : Fin n, ((tr i).2.1 : ℝ) / (m₂ : ℝ) = Z / (W.card : ℝ) := by
        rw [eq_div_iff hWpos.ne', mul_comm, ← hfp_eq]
      have hdec : decodeOptTrace m₂ (some tr) = (W.card : ℝ) / Z := by
        simp only [decodeOptTrace, decodeTrace, hprod_eq, inv_div]
      rw [hdec]
      refine ⟨?_, ?_⟩
      · have h1ε : 0 < 1 + ε := by linarith
        rw [le_div_iff₀ hZ_pos, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h1ε]
        nlinarith only [hZ_hi, hWpos, hε]
      · rw [div_le_iff₀ hZ_pos]
        have hquad : 1 ≤ (1 + ε) * (1 - ε / 2) := by nlinarith only [hε, hε1]
        have h1Z : 1 ≤ (1 + ε) * Z := by nlinarith only [hquad, hZ_lo, hε]
        nlinarith only [h1Z, hWpos]
  have hfail : ((vqCountSingleRun Ψ hΨ m₁ m₂ K W).toOuterMeasure targetᶜ).toReal ≤ 1 / 4 := by
    rw [vqCountSingleRun, PMF.toOuterMeasure_map_apply]
    have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (vqCountRawTrace Ψ hΨ m₁ m₂ K W) hsub
    calc
      ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (decodeOptTrace m₂ ⁻¹' targetᶜ)).toReal
          ≤ ((vqCountRawTrace Ψ hΨ m₁ m₂ K W).toOuterMeasure (optBad badTrace)).toReal := h1
      _ ≤ (n : ℝ) * (4 / ((K : ℝ) * r)) +
            ((vqCountIdealTrace m₁ m₂ W).toOuterMeasure badTrace).toReal := hcouple
      _ ≤ 1 / 144 + (1 / 32 + 1 / 8) := by linarith only [hbad_ideal, hterm1, hterm2]
      _ ≤ 1 / 4 := by norm_num
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (vqCountSingleRun Ψ hΨ m₁ m₂ K W) target]

/-- **Main VQCount theorem (`main.tex`, Algorithm 1 `alg:vqcount` & L163, L230)**:
running `T = max 1 ⌈8 ln(1 / δ)⌉₊` independent copies of `vqCountSingleRun` and outputting their
median (`Cslib.median`) approximates `|W|` within multiplicative factor `1 + ε` with probability
at least `1 - δ`. -/
theorem vqCountBoosted_accuracy {n : ℕ} (hn : 0 < n) (W : Finset (Fin n → Bool))
    (hW : W.Nonempty)
    (Ψ : ∀ k : ℕ, Finset (Fin k → Bool) → Qubits k)
    (hΨ : ∀ (k : ℕ) (G : Finset (Fin k → Bool)), ‖Ψ k G‖ = 1)
    {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hRate : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G → G.Nonempty →
      r ≤ successRate (Ψ (k + 1) G) G)
    (hUnif : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)) (hG : G.Nonempty)
      (hrG : 0 < successRate (Ψ (k + 1) G) G), IsReachableSubproblem W G →
      postselectMeasure (Ψ (k + 1) G) (hΨ (k + 1) G) G hrG =
        Cslib.Probability.PMF.uniformOfFinset G hG) :
    1 - δ ≤
      ((vqCountBoosted Ψ hΨ (vqCountM1 n) (vqCountM2 n ε) (vqCountShotsPerStep n r ε)
          (vqCountTrials δ) W).toOuterMeasure
        {C | (1 + ε)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + ε) * (W.card : ℝ)}).toReal := by
  classical
  set m₁ := vqCountM1 n
  set m₂ := vqCountM2 n ε
  set K := vqCountShotsPerStep n r ε
  set T := vqCountTrials δ
  let target : Set ℝ :=
    {C | (1 + ε)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + ε) * (W.card : ℝ)}
  let raw := vqCountRawTrace Ψ hΨ m₁ m₂ K W
  have hsingle := vqCountSingleRun_accuracy hn W hW Ψ hΨ hr hε hε1 hRate hUnif
  have hsingle_raw : (3 / 4 : ℝ) ≤ (raw.toOuterMeasure (decodeOptTrace m₂ ⁻¹' target)).toReal := by
    rw [vqCountSingleRun, PMF.toOuterMeasure_map_apply] at hsingle
    exact hsingle
  let score : Fin T → Option (VQCountTrace n m₂) → ℝ :=
    fun _ opt ↦ if decodeOptTrace m₂ opt ∈ target then 1 else 0
  have hscore_icc : ∀ (t : Fin T) (opt : Option (VQCountTrace n m₂)),
      opt ∈ raw.support → score t opt ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ opt _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_one : ∑ opt : Option (VQCountTrace n m₂), (raw opt).toReal *
      (if decodeOptTrace m₂ opt ∈ target then (1 : ℝ) else 0) =
      (raw.toOuterMeasure (decodeOptTrace m₂ ⁻¹' target)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun opt _ ↦ ?_
    by_cases h : decodeOptTrace m₂ opt ∈ target <;> simp [h]
  have hhoef := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin T ↦ raw) score hscore_icc (γ := 1 / 4) (by norm_num)
  have hsub : ((fun runs : Fin T → Option (VQCountTrace n m₂) ↦
        Cslib.median fun t : Fin T ↦ decodeOptTrace m₂ (runs t)) ⁻¹' targetᶜ) ⊆
      {runs : Fin T → Option (VQCountTrace n m₂) |
        ∑ t : Fin T, score t (runs t) ≤
          (∑ t : Fin T, ∑ opt, (raw opt).toReal * score t opt) -
            (Fintype.card (Fin T) : ℝ) * (1 / 4)} := by
    intro runs hbad
    rw [Set.mem_preimage, Set.mem_compl_iff] at hbad
    rw [Set.mem_ofPred_eq]
    have hcount_le : 2 * (Finset.univ.filter fun t : Fin T ↦
        decodeOptTrace m₂ (runs t) ∈ target).card ≤ T := by
      by_contra hgt
      have hgt' : Fintype.card (Fin T) <
          2 * (Finset.univ.filter fun t : Fin T ↦ decodeOptTrace m₂ (runs t) ∈ target).card := by
        rw [Fintype.card_fin]; omega
      have hlo_card : (Finset.univ.filter fun t : Fin T ↦
          decodeOptTrace m₂ (runs t) ∈ target).card ≤
          (Finset.univ.filter fun t : Fin T ↦
            (1 + ε)⁻¹ * (W.card : ℝ) ≤ decodeOptTrace m₂ (runs t)).card :=
        Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.1
      have hhi_card : (Finset.univ.filter fun t : Fin T ↦
          decodeOptTrace m₂ (runs t) ∈ target).card ≤
          (Finset.univ.filter fun t : Fin T ↦
            decodeOptTrace m₂ (runs t) ≤ (1 + ε) * (W.card : ℝ)).card :=
        Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2
      exact hbad ⟨Cslib.le_median (by omega), Cslib.median_le (by omega)⟩
    have hsum_eq : ∑ t : Fin T, score t (runs t) =
        ((Finset.univ.filter fun t : Fin T ↦ decodeOptTrace m₂ (runs t) ∈ target).card : ℝ) := by
      simp [score]
    have hmean_sum : ∑ t : Fin T, ∑ opt, (raw opt).toReal * score t opt =
        (T : ℝ) * (raw.toOuterMeasure (decodeOptTrace m₂ ⁻¹' target)).toReal := by
      simp only [score, hmean_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum_eq, hmean_sum, Fintype.card_fin]
    have hcountR : 2 * ((Finset.univ.filter fun t : Fin T ↦
        decodeOptTrace m₂ (runs t) ∈ target).card : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hcount_le
    nlinarith
  have hT_ge : 8 * Real.log (1 / δ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _))
  have hexp_le : Real.exp (-2 * (Fintype.card (Fin T) : ℝ) * (1 / 4 : ℝ) ^ 2) ≤ δ := by
    rw [Fintype.card_fin]
    have harg : -2 * (T : ℝ) * (1 / 4 : ℝ) ^ 2 ≤ -Real.log (1 / δ) := by linarith
    calc
      Real.exp (-2 * (T : ℝ) * (1 / 4 : ℝ) ^ 2)
          ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (Real.log (1 / δ)))⁻¹ := Real.exp_neg _
      _ = (1 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ := by field_simp [hδ.ne']
  have hfail : ((vqCountBoosted Ψ hΨ m₁ m₂ K T W).toOuterMeasure targetᶜ).toReal ≤ δ := by
    rw [vqCountBoosted, PMF.toOuterMeasure_map_apply]
    exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans (hhoef.trans hexp_le)
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (vqCountBoosted Ψ hΨ m₁ m₂ K T W) target]

/-- **Explicit `O(n² log(1 / δ) / (r ε²))` total raw shot bound** (`main.tex`, L163 & L230):
for `n ≥ 1`, `ε ∈ (0, 1]`, `r ∈ (0, 1]`, and `δ ∈ (0, e⁻¹]`, the total raw quantum circuit shots
executed by `vqCountBoosted` satisfy
`vqCountTotalShots n r ε δ ≤ 7515 · n² log(1 / δ) / (r ε²)`. -/
theorem vqCountTotalShots_le {n : ℕ} (hn : 0 < n) {r ε δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδe : δ ≤ 1 / Real.exp 1) :
    (vqCountTotalShots n r ε δ : ℝ) ≤ 7515 * vqCountSampleComplexity n r ε δ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  set q : ℝ := (n : ℝ) / ε ^ 2
  have hq_ge1 : 1 ≤ q := by rw [one_le_div (sq_pos_of_pos hε)]; linarith
  have hm₁_le : (vqCountM1 n : ℝ) ≤ 288 * (n : ℝ) := by
    have : vqCountM1 n = 288 * n := max_eq_right (by omega)
    rw [this]; push_cast; rfl
  have hm₂_le : (vqCountM2 n ε : ℝ) ≤ 129 * q := by
    have harg : 128 * (n : ℝ) / ε ^ 2 = 128 * q := by simp [q, mul_div_assoc]
    have h128 : (1 : ℝ) ≤ 128 * (n : ℝ) / ε ^ 2 := by linarith
    have hceil_pos : 1 ≤ ⌈128 * (n : ℝ) / ε ^ 2⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by linarith)).ne'
    have hmax : vqCountM2 n ε = ⌈128 * (n : ℝ) / ε ^ 2⌉₊ := max_eq_right hceil_pos
    rw [hmax]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 128 * (n : ℝ) / ε ^ 2 by positivity)
    linarith
  have hns_le : (vqCountNs n ε : ℝ) ≤ 417 * q := by
    have hadd : (vqCountNs n ε : ℝ) = (vqCountM1 n : ℝ) + (vqCountM2 n ε : ℝ) := by
      simp [vqCountNs]
    have hn_le_q : (n : ℝ) ≤ q := by rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
    linarith
  have hK_le : (vqCountShotsPerStep n r ε : ℝ) ≤ 835 * (n : ℝ) / (r * ε ^ 2) := by
    have hns_ge1 : (1 : ℝ) ≤ (vqCountNs n ε : ℝ) := by
      have : 1 ≤ vqCountNs n ε := le_trans (Nat.le_max_left 1 _) (Nat.le_add_right _ _)
      exact_mod_cast this
    have harg_ge1 : 1 ≤ 2 * (vqCountNs n ε : ℝ) / r := by
      rw [one_le_div hr]; linarith
    have hceil_pos : 1 ≤ ⌈2 * (vqCountNs n ε : ℝ) / r⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by linarith)).ne'
    have hmax : vqCountShotsPerStep n r ε = ⌈2 * (vqCountNs n ε : ℝ) / r⌉₊ :=
      max_eq_right hceil_pos
    rw [hmax]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (vqCountNs n ε : ℝ) / r by positivity)
    have h1_le : 1 ≤ q / r := by rw [one_le_div hr]; linarith
    have h2ns : 2 * (vqCountNs n ε : ℝ) / r ≤ 834 * (q / r) := by
      rw [div_le_iff₀ hr, show 834 * (q / r) * r = 834 * q by field_simp [hr.ne']]
      linarith
    have h835 : 835 * (n : ℝ) / (r * ε ^ 2) = 835 * (q / r) := by
      simp only [q]; field_simp [hr.ne', hε.ne']
    rw [h835]
    linarith
  have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]
      have := (le_div_iff₀ (Real.exp_pos 1)).mp hδe
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) hinv
  have hT_le : (vqCountTrials δ : ℝ) ≤ 9 * Real.log (1 / δ) := by
    have hceil_pos : 1 ≤ ⌈8 * Real.log (1 / δ)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by linarith)).ne'
    have hmax : vqCountTrials δ = ⌈8 * Real.log (1 / δ)⌉₊ := max_eq_right hceil_pos
    rw [hmax]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * Real.log (1 / δ) by linarith)
    linarith
  have hcast : (vqCountTotalShots n r ε δ : ℝ) =
      (vqCountTrials δ : ℝ) * ((n : ℝ) * (vqCountShotsPerStep n r ε : ℝ)) := by
    simp [vqCountTotalShots]
  rw [hcast, vqCountSampleComplexity]
  calc
    (vqCountTrials δ : ℝ) * ((n : ℝ) * (vqCountShotsPerStep n r ε : ℝ))
        ≤ (9 * Real.log (1 / δ)) * ((n : ℝ) * (835 * (n : ℝ) / (r * ε ^ 2))) := by gcongr
    _ = 7515 * ((n : ℝ) ^ 2 * Real.log (1 / δ) / (r * ε ^ 2)) := by ring

/-- **End-to-end GM-QAOA instantiation of VQCount (`main.tex`, Sec. 4, Algorithm 1)**:
given a family of subproblem Hamiltonians `H` that are constant on every reachable solution set `G`
and fixed GM-QAOA angles `(β, γ)` achieving success rate `≥ r` on every reachable nonempty
subproblem, GM-QAOA's exact uniformity (`postselectMeasure_gmQaoa_eq_uniform`) plugs directly into
`vqCountBoosted_accuracy` to deliver a `(1 + ε, 1 - δ)` count estimate in
`O(n² log(1 / δ) / (r ε²))` total raw quantum shots. -/
theorem vqCountBoosted_gmQaoa_accuracy {n p : ℕ} (hn : 0 < n) (W : Finset (Fin n → Bool))
    (hW : W.Nonempty)
    (H : ∀ k : ℕ, Finset (Fin k → Bool) → (Fin k → Bool) → ℝ)
    (β γ : Fin p → ℝ)
    {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hE : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G →
      ∀ x ∈ G, ∀ y ∈ G, H (k + 1) G x = H (k + 1) G y)
    (hRate : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G → G.Nonempty →
      r ≤ successRate (gmQaoaState (H (k + 1) G) (plusState (k + 1))
        (norm_plusState (k + 1)) β γ) G) :
    1 - δ ≤
      ((vqCountBoosted
          (fun k G ↦ gmQaoaState (H k G) (plusState k) (norm_plusState k) β γ)
          (fun k G ↦ norm_gmQaoaState (H k G) (plusState k) (norm_plusState k) β γ)
          (vqCountM1 n) (vqCountM2 n ε) (vqCountShotsPerStep n r ε)
          (vqCountTrials δ) W).toOuterMeasure
        {C | (1 + ε)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (1 + ε) * (W.card : ℝ)}).toReal :=
  vqCountBoosted_accuracy hn W hW
    (fun k G ↦ gmQaoaState (H k G) (plusState k) (norm_plusState k) β γ)
    (fun k G ↦ norm_gmQaoaState (H k G) (plusState k) (norm_plusState k) β γ)
    hr hε hε1 hδ hRate
    fun G hG hrG hreach ↦
      postselectMeasure_gmQaoa_eq_uniform (H _ G) (plusState _) (norm_plusState _) β γ G hG
        (fun _ _ _ _ ↦ by simp [plusState_apply]) (hE G hreach) hrG

/-! ### Exponential sample-complexity improvement over Sundar et al. (L42, L230–231, L321) -/

/-- Exact ratio between VQCount sample complexity and Sundar et al. sample complexity: the circuit
success rate `r` cancels identically. -/
theorem vqCount_ratio_sundar_eq (n : ℕ) {N r ε δ : ℝ}
    (hN : 0 < N) (hr : 0 < r) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    vqCountSampleComplexity n r ε δ / sundarSampleComplexity N r ε δ =
      ((n : ℝ) ^ 2 / Real.sqrt N) * (Real.sqrt (Real.log (1 / δ)) / ε) := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ]; exact hδ1)
  simp only [vqCountSampleComplexity, sundarSampleComplexity, Real.sqrt_mul hN.le]
  have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hsqL : Real.sqrt (Real.log (1 / δ)) ≠ 0 := (Real.sqrt_pos.mpr hlog).ne'
  field_simp [hr.ne', hε.ne', hsqN, hsqL]
  rw [Real.sq_sqrt hlog.le]

private theorem sqrt_pow_eq {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Real.sqrt (c ^ n) = (Real.sqrt c) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hc k), ih, pow_succ]

/-- **Exponential improvement over Sundar et al.** (`main.tex`, L42, L230–231, L321): whenever the
number of solutions grows exponentially (`c₀ · c^n ≤ N(n)` for constants `c > 1`, `c₀ > 0`), the
ratio of VQCount's sample complexity to Sundar et al.'s sample complexity decays exponentially as
`O(n² / (√c)^n) → 0`. -/
theorem vqCount_exponential_improvement_over_sundar (N : ℕ → ℝ) {c c₀ r ε δ : ℝ}
    (hc : 1 < c) (hc₀ : 0 < c₀) (hN : ∀ n : ℕ, c₀ * c ^ n ≤ N n)
    (hr : 0 < r) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∀ n : ℕ, vqCountSampleComplexity n r ε δ / sundarSampleComplexity (N n) r ε δ ≤
      (Real.sqrt (Real.log (1 / δ)) / (ε * Real.sqrt c₀)) *
        ((n : ℝ) ^ 2 / (Real.sqrt c) ^ n)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ vqCountSampleComplexity n r ε δ / sundarSampleComplexity (N n) r ε δ)
      Filter.atTop (nhds 0) := by
  have hc_pos : 0 < c := by linarith
  have hN_pos : ∀ n : ℕ, 0 < N n := fun n ↦ lt_of_lt_of_le (by positivity) (hN n)
  have hbound : ∀ n : ℕ, vqCountSampleComplexity n r ε δ / sundarSampleComplexity (N n) r ε δ ≤
      (Real.sqrt (Real.log (1 / δ)) / (ε * Real.sqrt c₀)) *
        ((n : ℝ) ^ 2 / (Real.sqrt c) ^ n) := by
    intro n
    rw [vqCount_ratio_sundar_eq n (hN_pos n) hr hε hδ hδ1]
    have hsqrt_le : Real.sqrt c₀ * (Real.sqrt c) ^ n ≤ Real.sqrt (N n) := by
      calc
        Real.sqrt c₀ * (Real.sqrt c) ^ n
            = Real.sqrt c₀ * Real.sqrt (c ^ n) := by rw [sqrt_pow_eq hc_pos.le n]
        _ = Real.sqrt (c₀ * c ^ n) := (Real.sqrt_mul hc₀.le _).symm
        _ ≤ Real.sqrt (N n) := Real.sqrt_le_sqrt (hN n)
    have hdiv_le : (n : ℝ) ^ 2 / Real.sqrt (N n) ≤
        (n : ℝ) ^ 2 / (Real.sqrt c₀ * (Real.sqrt c) ^ n) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsqrt_le
    calc
      ((n : ℝ) ^ 2 / Real.sqrt (N n)) * (Real.sqrt (Real.log (1 / δ)) / ε)
          ≤ ((n : ℝ) ^ 2 / (Real.sqrt c₀ * (Real.sqrt c) ^ n)) *
              (Real.sqrt (Real.log (1 / δ)) / ε) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (Real.sqrt (Real.log (1 / δ)) / (ε * Real.sqrt c₀)) *
            ((n : ℝ) ^ 2 / (Real.sqrt c) ^ n) := by ring
  refine ⟨hbound, ?_⟩
  have hsqrt_gt : 1 < Real.sqrt c := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt c := Real.sqrt_lt_sqrt zero_le_one hc
  have hdecay : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (Real.sqrt c) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hsqrt_gt
    simpa using h
  have hscaled : Filter.Tendsto
      (fun n : ℕ ↦ (Real.sqrt (Real.log (1 / δ)) / (ε * Real.sqrt c₀)) *
        ((n : ℝ) ^ 2 / (Real.sqrt c) ^ n))
      Filter.atTop (nhds 0) := by
    simpa using hdecay.const_mul (Real.sqrt (Real.log (1 / δ)) / (ε * Real.sqrt c₀))
  refine squeeze_zero (fun n ↦ ?_) hbound hscaled
  rw [vqCount_ratio_sundar_eq n (hN_pos n) hr hε hδ hδ1]
  positivity

/-- Clarification of the phrasing `"When N = O(2^n)"` (`main.tex` L230) vs. `"whenever the number
of solutions is exponential"` (Conclusion L321): an upper bound `N ≤ 2^n` alone includes `N = 1`,
for which Sundar et al.'s complexity is strictly smaller than VQCount's whenever `n ≥ 2`,
`0 < ε ≤ 1`, and `δ ≤ e⁻¹`. -/
theorem sundar_smaller_when_N_eq_one {n : ℕ} (hn : 2 ≤ n) {r ε δ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδe : δ ≤ 1 / Real.exp 1) :
    sundarSampleComplexity 1 r ε δ < vqCountSampleComplexity n r ε δ := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe (by
    rw [div_lt_one (Real.exp_pos 1)]
    exact Real.one_lt_exp_iff.mpr one_pos)
  have hlog : 1 ≤ Real.log (1 / δ) := by
    have hinv : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]
      linarith [(le_div_iff₀ (Real.exp_pos 1)).mp hδe]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) hinv
  have hsundar_pos : 0 < sundarSampleComplexity 1 r ε δ := by
    rw [sundarSampleComplexity]
    have hlog_pos : 0 < Real.log (1 / δ) := by linarith
    positivity
  have hratio : 1 < vqCountSampleComplexity n r ε δ / sundarSampleComplexity 1 r ε δ := by
    rw [vqCount_ratio_sundar_eq n one_pos hr hε hδ hδ1, Real.sqrt_one, div_one]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_ge : 1 ≤ Real.sqrt (Real.log (1 / δ)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.log (1 / δ)) := Real.sqrt_le_sqrt hlog
    have hdiv_ge : 1 ≤ Real.sqrt (Real.log (1 / δ)) / ε := by
      rw [one_le_div hε]; linarith
    nlinarith
  exact (one_lt_div hsundar_pos).mp hratio

/-! ### Non-degenerate intended-domain witness of `vqCountBoosted_gmQaoa_accuracy` -/

/-- Non-degenerate 2-qubit witness of `vqCountBoosted_gmQaoa_accuracy` and `vqCountTotalShots_le`:
for `W = {x ∈ {0,1}² | ¬(x 0 ∧ x 1)}` (`|W| = 3`) with depth-1 GM-QAOA at `β = γ = 0`, every
reachable nonempty subproblem has exact uniformity and success rate `≥ 1 / 2`, so `vqCountBoosted`
approximates `|W| = 3` within factor `3 / 2` with probability at least `1 - 1 / e` using at most
`7515 · 2² · 1 / ((1/2) · (1/2)²)` total raw quantum circuit shots. -/
theorem witness_vqCountBoosted_gmQaoa :
    let W : Finset (Fin 2 → Bool) :=
      Finset.univ.filter fun x : Fin 2 → Bool ↦ ¬ (x 0 = true ∧ x 1 = true)
    let H : ∀ k : ℕ, Finset (Fin k → Bool) → (Fin k → Bool) → ℝ :=
      fun _ G x ↦ if x ∈ G then 0 else 1
    let β0 : Fin 1 → ℝ := fun _ ↦ 0
    let γ0 : Fin 1 → ℝ := fun _ ↦ 0
    W.card = 3 ∧
    1 - 1 / Real.exp 1 ≤
      ((vqCountBoosted
          (fun k G ↦ gmQaoaState (H k G) (plusState k) (norm_plusState k) β0 γ0)
          (fun k G ↦ norm_gmQaoaState (H k G) (plusState k) (norm_plusState k) β0 γ0)
          (vqCountM1 2) (vqCountM2 2 (1 / 2)) (vqCountShotsPerStep 2 (1 / 2) (1 / 2))
          (vqCountTrials (1 / Real.exp 1)) W).toOuterMeasure
        {C | (3 / 2 : ℝ)⁻¹ * (W.card : ℝ) ≤ C ∧ C ≤ (3 / 2 : ℝ) * (W.card : ℝ)}).toReal ∧
    (vqCountTotalShots 2 (1 / 2) (1 / 2) (1 / Real.exp 1) : ℝ) ≤
      7515 * vqCountSampleComplexity 2 (1 / 2) (1 / 2) (1 / Real.exp 1) := by
  intro W H β0 γ0
  have hcard : W.card = 3 := by decide
  have hW : W.Nonempty := Finset.card_pos.mp (by omega)
  have hstate : ∀ (k : ℕ) (G : Finset (Fin k → Bool)),
      gmQaoaState (H k G) (plusState k) (norm_plusState k) β0 γ0 = plusState k := by
    intro k G
    simp [gmQaoaState_succ, gmQaoaState_zero, groverMixer_apply, β0, γ0]
  have hsr_plus : ∀ (k : ℕ) (G : Finset (Fin k → Bool)),
      successRate (plusState k) G = (G.card : ℝ) / (2 ^ k : ℝ) := by
    intro k G
    rw [successRate_eq_measureProb, Cslib.Quantum.measureProb]
    have helem : ∀ x ∈ G, ‖(plusState k).ofLp x‖ ^ 2 = ((2 ^ k : ℝ))⁻¹ := by
      intro x _
      simp only [plusState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
      rw [Real.sq_sqrt (by positivity)]
      push_cast; rfl
    rw [Finset.sum_congr rfl helem, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hreach_ge : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)),
      IsReachableSubproblem W G → G.Nonempty → (1 / 2 : ℝ) ≤ (G.card : ℝ) / (2 ^ (k + 1) : ℝ) := by
    intro k G hreach hG
    cases hreach with
    | refl =>
      rw [hcard]; norm_num
    | step hprev b =>
      cases hprev with
      | refl =>
        have hGe1 : (1 : ℝ) ≤ ((restrictSolutions W b).card : ℝ) :=
          by exact_mod_cast Finset.card_pos.mpr hG
        norm_num
        linarith
      | step hprev2 _ =>
        have hdim := hprev2.le_dim
        omega
  have hRate : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G → G.Nonempty →
      (1 / 2 : ℝ) ≤ successRate (gmQaoaState (H (k + 1) G) (plusState (k + 1))
        (norm_plusState (k + 1)) β0 γ0) G := by
    intro k G hreach hG
    rw [hstate (k + 1) G, hsr_plus]
    exact hreach_ge G hreach hG
  have hE : ∀ {k : ℕ} (G : Finset (Fin (k + 1) → Bool)), IsReachableSubproblem W G →
      ∀ x ∈ G, ∀ y ∈ G, H (k + 1) G x = H (k + 1) G y := by
    intro k G _ x hx y hy
    simp [H, hx, hy]
  have hmain := vqCountBoosted_gmQaoa_accuracy (n := 2) (by decide) W hW H β0 γ0
    (r := 1 / 2) (ε := 1 / 2) (δ := 1 / Real.exp 1)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hE hRate
  have hshots := vqCountTotalShots_le (n := 2) (by decide)
    (r := 1 / 2) (ε := 1 / 2) (δ := 1 / Real.exp 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) le_rfl
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hmain
  exact ⟨hcard, hmain, hshots⟩

end Papers.arxiv_2503_07720
