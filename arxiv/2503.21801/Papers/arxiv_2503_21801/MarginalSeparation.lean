module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Alex Lamb, John Langford,
   "Efficient Joint Prediction of Multiple Future Tokens", arXiv:2503.21801,
   https://arxiv.org/abs/2503.21801. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Conditioning
public import Papers.arxiv_2503_21801.Objectives
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation Between Marginal and Joint Multi-Token Prediction (Section 2.2)

Formalization of the 7-token binary sequence counterexample comparing marginal multi-token
prediction (Gloeckle et al., 2024) against joint multi-token prediction (JTP) in Section 2.2 of
Kwangjun Ahn, Alex Lamb, and John Langford, *Efficient Joint Prediction of Multiple Future Tokens*
(`arXiv:2503.21801`, `main.tex:239-253`).

The paper defines a 7-bit sequence `(x_1, ..., x_7)` where `x_1, x_2, x_3, x_4 ∈ {0, 1}` are
sampled i.i.d. uniformly and
`(x_5, x_6, x_7) = (x_1, x_2, x_3)` if `x_4 = 1`, else `(1 - x_1, 1 - x_2, 1 - x_3)` if `x_4 = 0`.

## Main definitions

* `Papers.arxiv_2503_21801.sevenTokenOfSeed`, `sevenTokenDist`: the exact 7-token distribution
  on `Fin 7 → Fin 2` (`main.tex:242-251`).
* `Papers.arxiv_2503_21801.prefixFutureDist` and `condFutureDist`: joint distribution of prefix
  `(x_1, x_2, x_3)` and future window `(x_4, x_5, x_6, x_7)`, and the exact conditional future
  distribution given `(x_1, x_2, x_3)`.
* `Papers.arxiv_2503_21801.expectedMarginalMTPLoss`: expected independent-marginal MTP loss
  (Gloeckle et al., 2024) for an encoder and 4 marginal output heads.

## Main results

* `Papers.arxiv_2503_21801.condFutureDist_marginal_eq_uniform`: for every prefix `(x_1, x_2, x_3)`
  and every future position `k ∈ {0, 1, 2, 3}` (`x_4, x_5, x_6, x_7`), the conditional marginal
  distribution of `x_{4+k}` is uniform on `{0, 1}` (`main.tex:252`).
* `Papers.arxiv_2503_21801.mutualInfo_prefix_futureToken_eq_zero`: each individual future token
  has zero mutual information with `(x_1, x_2, x_3)`.
* `Papers.arxiv_2503_21801.expectedMarginalMTPLoss_ge` and
  `expectedMarginalMTPLoss_constant_encoder`: the global minimum `4 log 2` of the marginal MTP
  objective is achieved by a trivial constant encoder carrying zero bits of information about
  `(x_1, x_2, x_3)`.
* `Papers.arxiv_2503_21801.condFutureDist_injective` and
  `mutualInfo_prefixFutureDist_eq_three`: the conditional joint distribution uniquely identifies
  `(x_1, x_2, x_3)` and carries the full `3` bits of mutual information.
* `Papers.arxiv_2503_21801.jtp_optimal_requires_injective_encoder`: any encoder paired with an
  optimal depth-3 JTP predictor on `prefixFutureDist` must be injective on `{0, 1}³` (requiring at
  least `8` distinct hidden states and encoding all `3` bits of `(x_1, x_2, x_3)`), whereas a
  concrete optimal JTP predictor exists (`exists_optimal_jtpPredictor_sevenToken`).
-/

public section

namespace Papers.arxiv_2503_21801

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Deterministic construction of the 7-bit sequence `(x_1, ..., x_7)` from four independent
uniform bits `s = (x_1, x_2, x_3, x_4) : Fin 4 → Fin 2` (`main.tex:242-251`). -/
def sevenTokenOfSeed (s : Fin 4 → Fin 2) : Fin 7 → Fin 2 := fun i ↦
  if h : i.1 < 4 then s ⟨i.1, h⟩
  else if s 3 = 1 then s ⟨i.1 - 4, by omega⟩
  else 1 - s ⟨i.1 - 4, by omega⟩

/-- The 7-token binary sequence distribution of Section 2.2 (`main.tex:242-251`). -/
noncomputable def sevenTokenDist : PMF (Fin 7 → Fin 2) :=
  (uniformOfFintype (Fin 4 → Fin 2)).map sevenTokenOfSeed

/-- Prefix projection `(x_1, x_2, x_3)` of a 7-token sequence. -/
def seqPrefix (x : Fin 7 → Fin 2) : Fin 3 → Fin 2 :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- Future 4-token window `(x_4, x_5, x_6, x_7)` of a 7-token sequence. -/
def seqFuture (x : Fin 7 → Fin 2) : Fin 4 → Fin 2 :=
  fun j ↦ x ⟨j.1 + 3, by omega⟩

/-- Joint distribution of prefix `(x_1, x_2, x_3)` and future window `(x_4, x_5, x_6, x_7)`. -/
noncomputable def prefixFutureDist : PMF ((Fin 3 → Fin 2) × (Fin 4 → Fin 2)) :=
  sevenTokenDist.map fun x ↦ (seqPrefix x, seqFuture x)

/-- Future window `(x_4, x_5, x_6, x_7)` determined by prefix `p = (x_1, x_2, x_3)` and bit `x_4`.
-/
def futureOfPrefix (p : Fin 3 → Fin 2) (x4 : Fin 2) : Fin 4 → Fin 2 := fun j ↦
  if h : j.1 = 0 then x4
  else if x4 = 1 then p ⟨j.1 - 1, by omega⟩
  else 1 - p ⟨j.1 - 1, by omega⟩

/-- Exact conditional distribution of `(x_4, x_5, x_6, x_7)` given prefix `p = (x_1, x_2, x_3)`. -/
noncomputable def condFutureDist (p : Fin 3 → Fin 2) : PMF (Fin 4 → Fin 2) :=
  (uniformOfFintype (Fin 2)).map (futureOfPrefix p)

/-- Equivalence splitting `Fin 4 → Fin 2` into prefix `Fin 3 → Fin 2` and fourth bit `Fin 2`. -/
private def seedSplitEquiv : (Fin 4 → Fin 2) ≃ (Fin 3 → Fin 2) × Fin 2 where
  toFun s := (fun i ↦ s ⟨i.1, by omega⟩, s 3)
  invFun px := fun i ↦ if h : i.1 < 3 then px.1 ⟨i.1, h⟩ else px.2
  left_inv s := by
    funext i
    fin_cases i <;> rfl
  right_inv px := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

/-- Uniform distribution on `Fin 4 → Fin 2` splits as product of uniforms on prefix and `x_4`. -/
private theorem uniform_seed_map_split :
    (uniformOfFintype (Fin 4 → Fin 2)).map seedSplitEquiv =
      (uniformOfFintype (Fin 3 → Fin 2)).bind fun p ↦
        (uniformOfFintype (Fin 2)).map (p, ·) := by
  ext ⟨p, x4⟩
  rw [map_equiv_apply, bind_map_prodMk_apply]
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin]
  norm_num [← ENNReal.mul_inv]

/-- `prefixFutureDist` decomposes as uniform prefix `p` followed by `condFutureDist p`. -/
theorem prefixFutureDist_eq_bind :
    prefixFutureDist =
      (uniformOfFintype (Fin 3 → Fin 2)).bind fun p ↦
        (condFutureDist p).map (p, ·) := by
  have hcomp : prefixFutureDist =
      ((uniformOfFintype (Fin 4 → Fin 2)).map seedSplitEquiv).map
        (fun px ↦ (px.1, futureOfPrefix px.1 px.2)) := by
    unfold prefixFutureDist sevenTokenDist
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext s
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext j
      fin_cases j <;> rfl
  rw [hcomp, uniform_seed_map_split, PMF.map_bind]
  congr 1
  funext p
  unfold condFutureDist
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- The prefix marginal of `prefixFutureDist` is uniform on `Fin 3 → Fin 2`. -/
theorem prefixFutureDist_map_fst :
    prefixFutureDist.map Prod.fst = uniformOfFintype (Fin 3 → Fin 2) := by
  rw [prefixFutureDist_eq_bind, map_fst_bind_pair]

/-- Conditioning `prefixFutureDist` on any prefix `p` yields `condFutureDist p`. -/
theorem conditionalSnd_prefixFutureDist (p : Fin 3 → Fin 2) :
    conditionalSnd prefixFutureDist p = condFutureDist p := by
  rw [prefixFutureDist_eq_bind]
  exact conditionalSnd_bind_pair _ _ p (by simp)

private theorem fin2_one_sub_ne_self (c : Fin 2) : 1 - c ≠ c := by
  fin_cases c <;> decide

private theorem fin2_if_involution (a b : Fin 2) :
    (if a = 1 then (if a = 1 then b else 1 - b) else 1 - (if a = 1 then b else 1 - b)) = b := by
  fin_cases a <;> fin_cases b <;> decide

/-- For any fixed prefix `p` and future index `k : Fin 4`, the map `x_4 ↦ (futureOfPrefix p x_4) k`
is a bijection on `Fin 2`. -/
private theorem futureOfPrefix_coord_bijective (p : Fin 3 → Fin 2) (k : Fin 4) :
    Function.Bijective (fun x4 : Fin 2 ↦ futureOfPrefix p x4 k) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro a b hab
  fin_cases k
  · simpa [futureOfPrefix] using hab
  · fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      exact fin2_one_sub_ne_self (p 0) (by simpa [futureOfPrefix] using hab)
    · exfalso
      exact fin2_one_sub_ne_self (p 0) (by simpa [futureOfPrefix] using hab.symm)
    · rfl
  · fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      exact fin2_one_sub_ne_self (p 1) (by simpa [futureOfPrefix] using hab)
    · exfalso
      exact fin2_one_sub_ne_self (p 1) (by simpa [futureOfPrefix] using hab.symm)
    · rfl
  · fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      exact fin2_one_sub_ne_self (p 2) (by simpa [futureOfPrefix] using hab)
    · exfalso
      exact fin2_one_sub_ne_self (p 2) (by simpa [futureOfPrefix] using hab.symm)
    · rfl

/-- **Uniform Conditional Marginals** (`main.tex:252`): conditioned on any prefix `(x_1, x_2, x_3)`,
the marginal distribution of each future token `x_4, x_5, x_6, x_7` is uniform on `{0, 1}` and
therefore independent of `(x_1, x_2, x_3)`. -/
theorem condFutureDist_marginal_eq_uniform (p : Fin 3 → Fin 2) (k : Fin 4) :
    (condFutureDist p).map (fun f ↦ f k) = uniformOfFintype (Fin 2) := by
  unfold condFutureDist
  rw [PMF.map_comp]
  have hbij := futureOfPrefix_coord_bijective p k
  let e : Fin 2 ≃ Fin 2 := Equiv.ofBijective _ hbij
  change (uniformOfFintype (Fin 2)).map e = _
  ext b
  rw [map_equiv_apply]
  simp [uniformOfFintype_apply]

/-- **Zero Prefix-to-Marginal Mutual Information** (`main.tex:252`): every individual future token
`x_{4+k}` (`k : Fin 4`) has zero mutual information with `(x_1, x_2, x_3)`. -/
theorem mutualInfo_prefix_futureToken_eq_zero (k : Fin 4) :
    mutualInfo (sevenTokenDist.map fun x ↦ (seqPrefix x, seqFuture x k)) = 0 := by
  have hjoint : (sevenTokenDist.map fun x ↦ (seqPrefix x, seqFuture x k)) =
      (uniformOfFintype (Fin 3 → Fin 2)).bind fun p ↦
        (uniformOfFintype (Fin 2)).map (p, ·) := by
    have h1 : (sevenTokenDist.map fun x ↦ (seqPrefix x, seqFuture x k)) =
        prefixFutureDist.map (fun pf ↦ (pf.1, pf.2 k)) := by
      unfold prefixFutureDist
      rw [PMF.map_comp]
      rfl
    rw [h1, prefixFutureDist_eq_bind, PMF.map_bind]
    congr 1
    funext p
    rw [PMF.map_comp]
    have h2 : (fun pf : (Fin 3 → Fin 2) × (Fin 4 → Fin 2) ↦ (pf.1, pf.2 k)) ∘ (p, ·) =
        (p, ·) ∘ (fun f : Fin 4 → Fin 2 ↦ f k) := rfl
    rw [h2, ← PMF.map_comp, condFutureDist_marginal_eq_uniform p k]
  rw [mutualInfo_eq_zero_iff, hjoint, map_fst_bind_pair]
  have hsnd : ((uniformOfFintype (Fin 3 → Fin 2)).bind fun p ↦
      (uniformOfFintype (Fin 2)).map (p, ·)).map Prod.snd =
      uniformOfFintype (Fin 2) := by
    rw [PMF.map_bind]
    have hconst : ∀ p : Fin 3 → Fin 2,
        ((uniformOfFintype (Fin 2)).map (p, ·)).map Prod.snd =
          uniformOfFintype (Fin 2) := fun p ↦ by
      rw [PMF.map_comp]
      exact PMF.map_id _
    simp_rw [hconst]
    exact PMF.bind_const _ _
  rw [hsnd]

/-- Expected independent-marginal multi-token prediction loss (Gloeckle et al., 2024;
`main.tex:239-252`) for an encoder `enc : (Fin 3 → Fin 2) → H` and four marginal heads
`heads : Fin 4 → H → PMF (Fin 2)` evaluated on `prefixFutureDist`. -/
noncomputable def expectedMarginalMTPLoss {H : Type*}
    (enc : (Fin 3 → Fin 2) → H) (heads : Fin 4 → H → PMF (Fin 2)) : ℝ :=
  ∑ p : Fin 3 → Fin 2, ((uniformOfFintype (Fin 3 → Fin 2)) p).toReal *
    ∑ k : Fin 4, ∑ y : Fin 4 → Fin 2,
      (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal)

/-- Lower bound on `expectedMarginalMTPLoss`: any encoder and full-support marginal heads incur at
least `4 log 2` nats (`4` bits) of marginal cross-entropy loss (`main.tex:239-252`). -/
theorem expectedMarginalMTPLoss_ge {H : Type*}
    (enc : (Fin 3 → Fin 2) → H) (heads : Fin 4 → H → PMF (Fin 2))
    (hsupp : ∀ (p : Fin 3 → Fin 2) (k : Fin 4) (b : Fin 2), b ∈ (heads k (enc p)).support) :
    4 * Real.log 2 ≤ expectedMarginalMTPLoss enc heads := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hperPrefix : ∀ p : Fin 3 → Fin 2,
      4 * Real.log 2 ≤
        ∑ k : Fin 4, ∑ y : Fin 4 → Fin 2,
          (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal) := by
    intro p
    have hstep : ∀ k : Fin 4,
        Real.log 2 ≤ ∑ y : Fin 4 → Fin 2,
          (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal) := by
      intro k
      have hpush : (∑ y : Fin 4 → Fin 2,
          (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal)) =
          ∑ b : Fin 2, ((uniformOfFintype (Fin 2)) b).toReal *
            (-Real.log (heads k (enc p) b).toReal) := by
        rw [← condFutureDist_marginal_eq_uniform p k]
        exact (sum_map_mul (condFutureDist p) (fun f ↦ f k)
          (fun b ↦ -Real.log (heads k (enc p) b).toReal)).symm
      rw [hpush]
      have hgibbs := entropy_le_sum_mul_surprisal
        (p := uniformOfFintype (Fin 2)) (q := heads k (enc p))
        (fun b _ ↦ hsupp p k b)
      have hent : entropy (uniformOfFintype (Fin 2)) = 1 := by
        rw [entropy_uniform, Fintype.card_fin]
        norm_num [Real.logb_self_eq_one]
      rw [hent] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs hlog2
      rw [mul_one, Finset.mul_sum] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
      rw [mul_left_comm, surprisal, Real.logb]
      have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2ne]
    calc
      4 * Real.log 2 = ∑ _k : Fin 4, Real.log 2 := by simp
      _ ≤ ∑ k : Fin 4, ∑ y : Fin 4 → Fin 2,
            (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
  unfold expectedMarginalMTPLoss
  calc
    4 * Real.log 2 =
        ∑ p : Fin 3 → Fin 2,
          ((uniformOfFintype (Fin 3 → Fin 2)) p).toReal * (4 * Real.log 2) := by
      rw [← Finset.sum_mul, sum_toReal, one_mul]
    _ ≤ ∑ p : Fin 3 → Fin 2, ((uniformOfFintype (Fin 3 → Fin 2)) p).toReal *
          ∑ k : Fin 4, ∑ y : Fin 4 → Fin 2,
            (condFutureDist p y).toReal * (-Real.log (heads k (enc p) (y k)).toReal) :=
      Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (hperPrefix p) ENNReal.toReal_nonneg

/-- **Marginal MTP Fails to Force Representation Enrichment** (`main.tex:252`): the trivial
constant encoder `fun _ ↦ ()` into `Unit` (with zero mutual information with the prefix) achieves
the exact global minimum `4 log 2` of `expectedMarginalMTPLoss`. -/
theorem expectedMarginalMTPLoss_constant_encoder :
    expectedMarginalMTPLoss (H := Unit) (fun _ ↦ ())
      (fun _ _ ↦ uniformOfFintype (Fin 2)) = 4 * Real.log 2 ∧
    mutualInfo ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, ())) = 0 := by
  constructor
  · unfold expectedMarginalMTPLoss
    have hinner : ∀ p : Fin 3 → Fin 2,
        (∑ k : Fin 4, ∑ y : Fin 4 → Fin 2,
          (condFutureDist p y).toReal *
            (-Real.log ((uniformOfFintype (Fin 2)) (y k)).toReal)) = 4 * Real.log 2 := by
      intro p
      have hconst : ∀ y : Fin 4 → Fin 2, ∀ k : Fin 4,
          -Real.log ((uniformOfFintype (Fin 2)) (y k)).toReal = Real.log 2 := by
        intro y k
        simp [uniformOfFintype_apply, Real.log_inv]
      simp only [hconst, ← Finset.sum_mul, sum_toReal, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp_rw [hinner, ← Finset.sum_mul, sum_toReal, one_mul]
  · rw [mutualInfo_eq_zero_iff]
    have hmapFst : ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, ())).map Prod.fst
        = uniformOfFintype (Fin 3 → Fin 2) := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    have hmapSnd : ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, ())).map Prod.snd
        = PMF.pure () := by
      rw [PMF.map_comp]
      exact PMF.map_const _ ()
    rw [hmapFst, hmapSnd]
    ext ⟨p, u⟩
    cases u
    rw [bind_map_prodMk_apply, PMF.pure_apply_self, mul_one]
    exact map_apply_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1) p

/-- `futureOfPrefix p` is injective in `x_4 : Fin 2`. -/
private theorem futureOfPrefix_injective (p : Fin 3 → Fin 2) :
    Function.Injective (futureOfPrefix p) := by
  intro a b hab
  have h0 := congrFun hab 0
  simpa [futureOfPrefix] using h0

/-- **Injectivity of Conditional Joint Distribution** (`main.tex:252`): distinct prefixes
`(x_1, x_2, x_3)` induce distinct conditional joint distributions `condFutureDist p` over
`(x_4, x_5, x_6, x_7)`. -/
theorem condFutureDist_injective : Function.Injective condFutureDist := by
  intro p₁ p₂ h
  have hmem1 : futureOfPrefix p₁ 1 ∈ (condFutureDist p₁).support := by
    rw [condFutureDist, PMF.support_map]
    exact ⟨1, mem_support_uniformOfFintype 1, rfl⟩
  rw [h, condFutureDist, PMF.support_map] at hmem1
  rcases hmem1 with ⟨x4, _, hx4⟩
  have h0 : x4 = 1 := by
    have := congrFun hx4 0
    simpa [futureOfPrefix] using this
  subst h0
  funext i
  have hi := congrFun hx4 ⟨i.1 + 1, by omega⟩
  simpa [futureOfPrefix] using hi.symm

/-- Bijection between `(prefix, x_4)` and the future window `(x_4, x_5, x_6, x_7)`. -/
private def pairToFutureEquiv : ((Fin 3 → Fin 2) × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun px := futureOfPrefix px.1 px.2
  invFun f := (fun i ↦ if f 0 = 1 then f ⟨i.1 + 1, by omega⟩ else 1 - f ⟨i.1 + 1, by omega⟩, f 0)
  left_inv px := by
    rcases px with ⟨p, x4⟩
    apply Prod.ext
    · funext i
      simp only [futureOfPrefix, Fin.val_zero, ↓reduceDIte]
      have hne : (⟨i.1 + 1, by omega⟩ : Fin 4).1 ≠ 0 := by simp
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      exact fin2_if_involution x4 (p i)
    · simp [futureOfPrefix]
  right_inv f := by
    funext j
    fin_cases j
    · simp [futureOfPrefix]
    · exact fin2_if_involution (f 0) (f 1)
    · exact fin2_if_involution (f 0) (f 2)
    · exact fin2_if_involution (f 0) (f 3)

/-- The marginal distribution of the joint future window `(x_4, x_5, x_6, x_7)` is uniform on
`Fin 4 → Fin 2`. -/
theorem prefixFutureDist_map_snd :
    prefixFutureDist.map Prod.snd = uniformOfFintype (Fin 4 → Fin 2) := by
  have h1 : prefixFutureDist.map Prod.snd =
      ((uniformOfFintype (Fin 4 → Fin 2)).map seedSplitEquiv).map pairToFutureEquiv := by
    unfold prefixFutureDist sevenTokenDist
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext s
    funext j
    fin_cases j <;> rfl
  rw [h1, PMF.map_comp]
  let e : (Fin 4 → Fin 2) ≃ (Fin 4 → Fin 2) := seedSplitEquiv.trans pairToFutureEquiv
  change (uniformOfFintype (Fin 4 → Fin 2)).map e = _
  ext f
  rw [map_equiv_apply]
  simp [uniformOfFintype_apply]

/-- **Full 3 Bits of Joint Mutual Information** (`main.tex:252`): while every individual future
token has mutual information `0` with `(x_1, x_2, x_3)`, the joint future window
`(x_4, x_5, x_6, x_7)` shares the full `3` bits of mutual information with `(x_1, x_2, x_3)`. -/
theorem mutualInfo_prefixFutureDist_eq_three :
    mutualInfo prefixFutureDist = 3 := by
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, prefixFutureDist_map_snd,
    entropy_uniform, prefixFutureDist_eq_bind, conditionalEntropy_bind_pair]
  have hcond : ∀ p : Fin 3 → Fin 2, entropy (condFutureDist p) = 1 := by
    intro p
    rw [condFutureDist, entropy_map_of_injective _ (futureOfPrefix_injective p), entropy_uniform,
      Fintype.card_fin]
    norm_num [Real.logb_self_eq_one]
  simp_rw [hcond, mul_one, sum_toReal]
  have hcard : (Fintype.card (Fin 4 → Fin 2) : ℝ) = 2 ^ (4 : ℕ) := by
    simp
    norm_num
  rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- **Joint Prediction Forces an Injective Hidden State** (`main.tex:252`): any encoder `enc`
and joint predictor `Q` recovering `conditionalSnd prefixFutureDist p` for every prefix `p` must
encode `(x_1, x_2, x_3)` injectively. -/
theorem joint_predictor_requires_injective_encoder {H : Type*}
    (enc : (Fin 3 → Fin 2) → H) (Q : H → PMF (Fin 4 → Fin 2))
    (hrec : ∀ p : Fin 3 → Fin 2, Q (enc p) = conditionalSnd prefixFutureDist p) :
    Function.Injective enc := by
  intro p₁ p₂ heq
  apply condFutureDist_injective
  rw [← conditionalSnd_prefixFutureDist p₁, ← conditionalSnd_prefixFutureDist p₂,
    ← hrec p₁, ← hrec p₂, heq]

/-- **JTP Representation Enrichment Theorem on the Section 2.2 Counterexample**
(`main.tex:242-253, 466-468`): for any positive balancing weight `λ > 0`, any encoder
`enc : (Fin 3 → Fin 2) → H` and depth-3 `JTPPredictor` achieving the optimal expected JTP loss on
every prefix `p` must:
1. recover the exact conditional joint distribution `condFutureDist p`;
2. encode `(x_1, x_2, x_3)` injectively (`Function.Injective enc`);
3. if `H` is finite, use at least `8` distinct hidden states (`8 ≤ Fintype.card H`) and preserve
   all `3` bits of mutual information with `(x_1, x_2, x_3)`. -/
theorem jtp_optimal_requires_injective_encoder {H : Type*} [Fintype H]
    (enc : (Fin 3 → Fin 2) → H) (pred : JTPPredictor (Fin 2) H)
    {lam : ℝ} (hlam : 0 < lam)
    (hsupp : ∀ p : Fin 3 → Fin 2,
      (conditionalSnd prefixFutureDist p).support ⊆ (jointWindowPMF pred 3 (enc p)).support)
    (hopt : ∀ p : Fin 3 → Fin 2,
      expectedWindowJTPLoss pred 3 lam (enc p) (conditionalSnd prefixFutureDist p) =
        weightedWindowEntropy 3 lam (conditionalSnd prefixFutureDist p)) :
    (∀ p : Fin 3 → Fin 2, jointWindowPMF pred 3 (enc p) = condFutureDist p) ∧
    Function.Injective enc ∧
    8 ≤ Fintype.card H ∧
    mutualInfo ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, enc p)) = 3 := by
  have hrec : ∀ p : Fin 3 → Fin 2,
      jointWindowPMF pred 3 (enc p) = conditionalSnd prefixFutureDist p := fun p ↦
    (expectedWindowJTPLoss_eq_weightedEntropy_iff pred (by norm_num) hlam (enc p)
      (conditionalSnd prefixFutureDist p) (hsupp p)).mp (hopt p)
  have hinj : Function.Injective enc :=
    joint_predictor_requires_injective_encoder enc (jointWindowPMF pred 3) hrec
  have hcard : 8 ≤ Fintype.card H := by
    have hle := Fintype.card_le_of_injective enc hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  have hmi : mutualInfo ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, enc p)) = 3
      := by
    rw [mutualInfo_map]
    have hid : (uniformOfFintype (Fin 3 → Fin 2)).map (fun p ↦ p) =
        uniformOfFintype (Fin 3 → Fin 2) := PMF.map_id _
    have hpair : entropy ((uniformOfFintype (Fin 3 → Fin 2)).map fun p ↦ (p, enc p)) =
        entropy (uniformOfFintype (Fin 3 → Fin 2)) :=
      entropy_map_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)
    have henc : entropy ((uniformOfFintype (Fin 3 → Fin 2)).map enc) =
        entropy (uniformOfFintype (Fin 3 → Fin 2)) :=
      entropy_map_of_injective _ hinj
    have h3 : entropy (uniformOfFintype (Fin 3 → Fin 2)) = 3 := by
      rw [entropy_uniform]
      have h8 : (Fintype.card (Fin 3 → Fin 2) : ℝ) = 2 ^ (3 : ℕ) := by
        simp
        norm_num
      rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hid, hpair, henc, h3]
    ring
  refine ⟨fun p ↦ (hrec p).trans (conditionalSnd_prefixFutureDist p), hinj, hcard, hmi⟩

/-- Concrete optimal depth-3 `JTPPredictor` on hidden space `H = Fin 3 → Fin 2` for the 7-token
separation example (proving non-vacuity of `jtp_optimal_requires_injective_encoder`). -/
noncomputable def sevenTokenOptimalJTP : JTPPredictor (Fin 2) (Fin 3 → Fin 2) where
  ntpHead _ := uniformOfFintype (Fin 2)
  fetch i h pref :=
    if h1 : 1 ≤ i ∧ i ≤ 3 then
      fun _ : Fin 3 ↦
        if pref ⟨0, by omega⟩ = 1 then h ⟨i - 1, by omega⟩
        else 1 - h ⟨i - 1, by omega⟩
    else h
  mtpHead h := PMF.pure (h 0)

/-- Exact recovery of `condFutureDist p` by `sevenTokenOptimalJTP`. -/
theorem sevenTokenOptimalJTP_jointWindowPMF (p : Fin 3 → Fin 2) :
    jointWindowPMF sevenTokenOptimalJTP 3 p = condFutureDist p := by
  ext w
  rw [jointWindowPMF_apply]
  have hcond : condFutureDist p w =
      if w = futureOfPrefix p (w 0) then ((2 : ℝ≥0∞)⁻¹) else 0 := by
    unfold condFutureDist
    rw [PMF.map_apply]
    split_ifs with hw
    · rw [tsum_eq_single (w 0)]
      · split_ifs
        · simp [uniformOfFintype_apply]
        · contradiction
      · intro x4 hx4
        have hne : w ≠ futureOfPrefix p x4 := by
          intro heq
          exact hx4 (futureOfPrefix_injective p (hw.symm.trans heq)).symm
        simp [hne]
    · rw [tsum_eq_zero_iff]
      intro x4
      have hne : w ≠ futureOfPrefix p x4 := by
        intro heq
        have h0 : w 0 = x4 := by simpa [futureOfPrefix] using congrFun heq 0
        exact hw (h0 ▸ heq)
      simp [hne]
  rw [hcond]
  have hstep : ∀ (i : Fin 3),
      sevenTokenOptimalJTP.mtpHead (sevenTokenOptimalJTP.fetch (i.1 + 1) p (windowPrefix w i)) =
        PMF.pure (if w 0 = 1 then p i else 1 - p i) := by
    intro i
    have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ 3 := ⟨by omega, by omega⟩
    have hwp : windowPrefix w i ⟨0, by omega⟩ = w 0 := windowPrefix_apply w i ⟨0, by omega⟩
    simp only [sevenTokenOptimalJTP, hi, and_self, ↓reduceDIte, hwp, Nat.add_sub_cancel, Fin.eta]
  have hntp : sevenTokenOptimalJTP.ntpHead p (w 0) = (2 : ℝ≥0∞)⁻¹ := by
    simp [sevenTokenOptimalJTP, uniformOfFintype_apply]
  rw [hntp, Fin.prod_univ_three, hstep 0, hstep 1, hstep 2]
  by_cases hw : w = futureOfPrefix p (w 0)
  · rw [show (if w = futureOfPrefix p (w 0) then (2 : ℝ≥0∞)⁻¹ else 0) = (2 : ℝ≥0∞)⁻¹ by
      split_ifs; rfl]
    have hw1 : w 1 = if w 0 = 1 then p 0 else 1 - p 0 := by
      have := congrFun hw 1
      simpa [futureOfPrefix] using this
    have hw2 : w 2 = if w 0 = 1 then p 1 else 1 - p 1 := by
      have := congrFun hw 2
      simpa [futureOfPrefix] using this
    have hw3 : w 3 = if w 0 = 1 then p 2 else 1 - p 2 := by
      have := congrFun hw 3
      simpa [futureOfPrefix] using this
    simp [PMF.pure_apply, hw1, hw2, hw3]
  · rw [show (if w = futureOfPrefix p (w 0) then (2 : ℝ≥0∞)⁻¹ else 0) = 0 by
      split_ifs; rfl]
    have hne : w 1 ≠ (if w 0 = 1 then p 0 else 1 - p 0) ∨
        w 2 ≠ (if w 0 = 1 then p 1 else 1 - p 1) ∨
        w 3 ≠ (if w 0 = 1 then p 2 else 1 - p 2) := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h1, h2, h3⟩
      apply hw
      funext j
      fin_cases j
      · simp [futureOfPrefix]
      · simpa [futureOfPrefix] using h1
      · simpa [futureOfPrefix] using h2
      · simpa [futureOfPrefix] using h3
    rcases hne with h1 | h2 | h3
    · simp [PMF.pure_apply, h1]
    · simp [PMF.pure_apply, h2]
    · simp [PMF.pure_apply, h3]

/-- Non-vacuity witness: `sevenTokenOptimalJTP` with the identity encoder `id : (Fin 3 → Fin 2) →
(Fin 3 → Fin 2)` satisfies all hypotheses of `jtp_optimal_requires_injective_encoder` and recovers
the exact conditional joint distribution `condFutureDist p` for every prefix `p`. -/
theorem exists_optimal_jtpPredictor_sevenToken :
    ∃ (pred : JTPPredictor (Fin 2) (Fin 3 → Fin 2)),
      (∀ p : Fin 3 → Fin 2, jointWindowPMF pred 3 p = condFutureDist p) ∧
      (∀ p : Fin 3 → Fin 2,
        (conditionalSnd prefixFutureDist p).support ⊆ (jointWindowPMF pred 3 p).support) ∧
      (∀ p : Fin 3 → Fin 2,
        expectedWindowJTPLoss pred 3 1 p (conditionalSnd prefixFutureDist p) =
          weightedWindowEntropy 3 1 (conditionalSnd prefixFutureDist p)) := by
  refine ⟨sevenTokenOptimalJTP, sevenTokenOptimalJTP_jointWindowPMF, ?_, ?_⟩
  · intro p
    rw [conditionalSnd_prefixFutureDist p, sevenTokenOptimalJTP_jointWindowPMF p]
  · intro p
    have hrec : jointWindowPMF sevenTokenOptimalJTP 3 p = conditionalSnd prefixFutureDist p :=
      (sevenTokenOptimalJTP_jointWindowPMF p).trans (conditionalSnd_prefixFutureDist p).symm
    exact (expectedWindowJTPLoss_eq_weightedEntropy_iff sevenTokenOptimalJTP (by norm_num)
      (by norm_num) p (conditionalSnd prefixFutureDist p) (by rw [hrec])).mpr hrec

/-- **Joint Cross-Entropy Gap of Prefix-Independent Predictors** (`main.tex:252`):
any predictor assigning the same joint distribution `Q` to `(x_4, x_5, x_6, x_7)` regardless of
prefix `(x_1, x_2, x_3)` (such as the marginal-optimal constant encoder) incurs expected joint
negative log-likelihood at least `4 log 2`, strictly exceeding the optimal JTP joint NLL of
`log 2` by `3 log 2` nats (`3` bits). -/
theorem prefixIndependent_joint_nll_ge (Q : PMF (Fin 4 → Fin 2))
    (hsupp : ∀ y : Fin 4 → Fin 2, y ∈ Q.support) :
    4 * Real.log 2 ≤
      ∑ p : Fin 3 → Fin 2, (uniformOfFintype (Fin 3 → Fin 2) p).toReal *
        ∑ y : Fin 4 → Fin 2, (condFutureDist p y).toReal * (-Real.log (Q y).toReal) := by
  have hpush : (∑ p : Fin 3 → Fin 2, (uniformOfFintype (Fin 3 → Fin 2) p).toReal *
        ∑ y : Fin 4 → Fin 2, (condFutureDist p y).toReal * (-Real.log (Q y).toReal)) =
      ∑ y : Fin 4 → Fin 2,
        ((uniformOfFintype (Fin 4 → Fin 2)) y).toReal * (-Real.log (Q y).toReal) := by
    rw [← prefixFutureDist_map_snd, sum_map_mul, prefixFutureDist_eq_bind, sum_bind_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    exact (sum_map_mul (condFutureDist p) (p, ·) (fun pf ↦ -Real.log (Q pf.2).toReal)).symm
  rw [hpush]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hgibbs := entropy_le_sum_mul_surprisal
    (p := uniformOfFintype (Fin 4 → Fin 2)) (q := Q) (fun y _ ↦ hsupp y)
  have hent : entropy (uniformOfFintype (Fin 4 → Fin 2)) = 4 := by
    rw [entropy_uniform]
    have h16 : (Fintype.card (Fin 4 → Fin 2) : ℝ) = 2 ^ (4 : ℕ) := by
      simp
      norm_num
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hent] at hgibbs
  have hmul := mul_le_mul_of_nonneg_left hgibbs hlog2
  rw [Finset.mul_sum] at hmul
  calc
    4 * Real.log 2 = Real.log 2 * 4 := by ring
    _ ≤ ∑ y : Fin 4 → Fin 2, Real.log 2 *
          ((uniformOfFintype (Fin 4 → Fin 2) y).toReal * surprisal Q y) := hmul
    _ = ∑ y : Fin 4 → Fin 2,
          (uniformOfFintype (Fin 4 → Fin 2) y).toReal * (-Real.log (Q y).toReal) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_left_comm, surprisal, Real.logb]
      field_simp [hlog2ne]

end Papers.arxiv_2503_21801
