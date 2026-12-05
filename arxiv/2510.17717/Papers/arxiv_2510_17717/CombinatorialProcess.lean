module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17717.BernoulliEncoding
public import Papers.arxiv_2510_17717.InfoTheory
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Random Transcript Process and Information Helpers (`arxiv-2510.17717`)

Shared information-theoretic lemmas, the Section 3.2 random transcript process
`Z = (M, J, ρ_{<J}, G_{ρ_{<J}}, B_{ρ_{<J}}, S_{ρ_{<J}})` on non-overlapping length-`l` sequences
`ρ` in `Q₁`, support/measure lemmas for `E₂` and `G_{ρ_J}`, and `cl_one_way_to_rectangle`
(`cl:one-way_to_rectangle`, `main.tex:825-849`).

## Main definitions

* `Papers.arxiv_2510_17717.SeqEmb`: non-overlapping length-`l` sequences in `Q₁`.
* `Papers.arxiv_2510_17717.CombOmega`: product sample space `(sVec, t, ρ, j, coin)`.
* `Papers.arxiv_2510_17717.combBasePMF`: base product distribution before conditioning on `E₂`.
* `Papers.arxiv_2510_17717.optGuess`, `bVal`, `ZTuple`, `zVal`, `qVal`, `sVal`, `gCurVal`.

## Main results

* `Papers.arxiv_2510_17717.pmf_filter_apply_of_mem`, `pmf_filter_apply_of_notMem`:
  pointwise mass evaluation for filtered `PMF`s used across the Section 3.2 conditioning chain.
* `Papers.arxiv_2510_17717.cl_one_way_to_rectangle`: Markov rectangle-to-one-way reduction.
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### General Information-Theoretic Helpers for Section 3.2 -/

theorem pmf_filter_apply_of_mem {Ω : Type*} (p : PMF Ω) {E : Set Ω}
    (hE : ∃ ω ∈ E, ω ∈ p.support) {ω : Ω} (hω : ω ∈ E) :
    (p.filter E hE) ω = p ω / p.toOuterMeasure E := by
  rw [PMF.filter_apply, Set.indicator_of_mem hω, ← PMF.toOuterMeasure_apply, div_eq_mul_inv]

theorem pmf_filter_apply_of_notMem {Ω : Type*} (p : PMF Ω) {E : Set Ω}
    (hE : ∃ ω ∈ E, ω ∈ p.support) {ω : Ω} (hω : ω ∉ E) :
    (p.filter E hE) ω = 0 := by
  rw [PMF.filter_apply, Set.indicator_of_notMem hω, zero_mul]

theorem ennreal_div_div_div_cancel_right (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    (a / c) / (b / c) = a / b := by
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hctop)) (Or.inl (ENNReal.inv_ne_top.mpr hc0)),
    inv_inv]
  calc (c * b⁻¹) * (c⁻¹ * a) = (c * c⁻¹) * (b⁻¹ * a) := by ring
    _ = b⁻¹ * a := by rw [ENNReal.mul_inv_cancel hc0 hctop, one_mul]
    _ = a / b := by rw [ENNReal.div_eq_inv_mul]

/-- Binary entropy upper bound: for `p : PMF Bool` with `(p false).toReal ≤ 1 / 2`,
`H(p) ≤ 3 √(p false)`. -/
theorem binary_entropy_le_three_sqrt (p : PMF Bool) (hq : (p false).toReal ≤ 1 / 2) :
    entropy p ≤ 3 * Real.sqrt (p false).toReal := by
  set q := (p false).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hsum : (p true).toReal + q = 1 := by
    have := sum_toReal p; rwa [Fintype.sum_bool] at this
  have ht : (p true).toReal = 1 - q := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [entropy_eq_sum, Fintype.sum_bool, ht]
  have hterm1 : Real.negMulLog q ≤ Real.sqrt q := by
    rcases hq0.eq_or_lt with h0 | hpos
    · simp [← h0, Real.negMulLog]
    · have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hpos
      have hhalf_pos : 0 < (Real.sqrt q)⁻¹ / 2 := by positivity
      have hlog_half : Real.log ((Real.sqrt q)⁻¹ / 2) ≤ (Real.sqrt q)⁻¹ / 2 - 1 :=
        Real.log_le_sub_one_of_pos hhalf_pos
      have hlog : Real.log (Real.sqrt q)⁻¹ ≤ (Real.sqrt q)⁻¹ / 2 := by
        rw [Real.log_div (inv_pos.mpr hsq_pos).ne' (by norm_num)] at hlog_half
        linarith
      have hq_log : -Real.log q = 2 * Real.log (Real.sqrt q)⁻¹ := by
        rw [Real.log_inv, Real.log_sqrt hq0]; ring
      rw [Real.negMulLog, neg_mul, ← mul_neg, hq_log]
      calc q * (2 * Real.log (Real.sqrt q)⁻¹)
          ≤ q * (2 * ((Real.sqrt q)⁻¹ / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) hq0
        _ = Real.sqrt q * Real.sqrt q * (Real.sqrt q)⁻¹ := by
            rw [Real.mul_self_sqrt hq0]; ring
        _ = Real.sqrt q := by rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  have hterm2 : Real.negMulLog (1 - q) ≤ q := by
    have h1q : 0 < 1 - q := by linarith
    have hlog : Real.log (1 - q)⁻¹ ≤ (1 - q)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1q)
    rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
    calc (1 - q) * Real.log (1 - q)⁻¹
        ≤ (1 - q) * ((1 - q)⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog h1q.le
      _ = q := by field_simp; ring
  have hq_le_sq : q ≤ Real.sqrt q := by
    calc q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0).symm
      _ ≤ Real.sqrt q * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by linarith)) (Real.sqrt_nonneg q)
      _ = Real.sqrt q := mul_one _
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [Real.sqrt_nonneg q]

/-- Revealing a random variable `G` in the conditioning increases `I(X; Y | W)` by at most
`H(G)`. -/
theorem condMutualInfo_le_add_entropy_of_cond
    {Ω α β γ δ : Type*} [Finite α] [Finite β] [Finite γ] [Finite δ]
    (ν : PMF Ω) (W : Ω → γ) (G : Ω → δ) (X : Ω → α) (Y : Ω → β) :
    condMutualInfo (ν.map fun ω => ((W ω, G ω), X ω, Y ω)) ≤
      condMutualInfo (ν.map fun ω => (W ω, X ω, Y ω)) + entropy (ν.map G) := by
  have h1 := fact_chain_rule ν X Y W G
  have h2 := fact_chain_rule ν G Y W X
  have hswap : condMutualInfo (ν.map fun ω => (W ω, (X ω, G ω), Y ω)) =
      condMutualInfo (ν.map fun ω => (W ω, (G ω, X ω), Y ω)) := by
    rw [condMutualInfo_symm, condMutualInfo_symm ν W (fun ω => (G ω, X ω)) Y]
    exact condMutualInfo_map_congr ν W Y (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have hI_nn : 0 ≤ condMutualInfo (ν.map fun ω => (W ω, G ω, Y ω)) := condMutualInfo_nonneg _
  have hG_le : condMutualInfo (ν.map fun ω => ((W ω, X ω), G ω, Y ω)) ≤ entropy (ν.map G) := by
    have hcm := condMutualInfo_map ν (fun ω => (W ω, X ω)) G Y
    have hce1 : conditionalEntropy (ν.map fun ω => ((W ω, X ω), G ω)) ≤ entropy (ν.map G) := by
      have := conditionalEntropy_le_entropy_map_snd (ν.map fun ω => ((W ω, X ω), G ω))
      have hm : (ν.map fun ω => ((W ω, X ω), G ω)).map Prod.snd = ν.map G := by
        rw [PMF.map_comp]; rfl
      rwa [hm] at this
    have hce2 : 0 ≤ conditionalEntropy (ν.map fun ω => (((W ω, X ω), Y ω), G ω)) :=
      conditionalEntropy_nonneg _
    have hdef1 : entropy (ν.map fun ω => ((W ω, X ω), G ω)) -
          entropy (ν.map fun ω => (W ω, X ω)) =
        conditionalEntropy (ν.map fun ω => ((W ω, X ω), G ω)) := by
      rw [conditionalEntropy]
      have hf : (ν.map fun ω => ((W ω, X ω), G ω)).map Prod.fst =
          ν.map fun ω => (W ω, X ω) := by rw [PMF.map_comp]; rfl
      rw [hf]
    have hdef2 : entropy (ν.map fun ω => ((W ω, X ω), G ω, Y ω)) -
          entropy (ν.map fun ω => ((W ω, X ω), Y ω)) =
        conditionalEntropy (ν.map fun ω => (((W ω, X ω), Y ω), G ω)) := by
      rw [conditionalEntropy]
      have hf : (ν.map fun ω => (((W ω, X ω), Y ω), G ω)).map Prod.fst =
          ν.map fun ω => ((W ω, X ω), Y ω) := by rw [PMF.map_comp]; rfl
      have hre : entropy (ν.map fun ω => (((W ω, X ω), Y ω), G ω)) =
          entropy (ν.map fun ω => ((W ω, X ω), G ω, Y ω)) :=
        entropy_map_eq_of_comp ν
          (F := fun ω => ((W ω, X ω), G ω, Y ω))
          (G := fun ω => (((W ω, X ω), Y ω), G ω))
          (e := fun t : (γ × α) × δ × β => ((t.1, t.2.2), t.2.1))
          (fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ he => by
            simp only [Prod.mk.injEq] at he
            exact Prod.ext he.1.1 (Prod.ext he.2 he.1.2))
          (fun _ _ => rfl)
      rw [hf, hre]
    linarith
  linarith

/-- Conditioning a distribution `ν` on a `W`-measurable event `P : γ → Prop` scales
`I(X; Y | W)` by `Pr[P(W)]`:
`Pr[P(W)] * I_{ν|P(W)}(X; Y | W) ≤ I_ν(X; Y | W)`. -/
theorem prob_mul_condMutualInfo_filter_le
    {Ω α β γ : Type*} [Finite Ω] [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (W : Ω → γ) (X : Ω → α) (Y : Ω → β) (P : γ → Prop)
    (hE : ∃ ω ∈ {ω | P (W ω)}, ω ∈ ν.support) :
    (ν.toOuterMeasure {ω | P (W ω)}).toReal *
        condMutualInfo ((ν.filter {ω | P (W ω)} hE).map fun ω => (W ω, X ω, Y ω)) ≤
      condMutualInfo (ν.map fun ω => (W ω, X ω, Y ω)) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  let : Fintype γ := Fintype.ofFinite γ
  set E : Set Ω := {ω | P (W ω)}
  set νE := ν.filter E hE
  have hE_pos : (0 : ℝ) < (ν.toOuterMeasure E).toReal :=
    (toOuterMeasure_toReal_pos_iff ν E).mpr hE
  have hE_ne : ν.toOuterMeasure E ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hE_pos; exact lt_irrefl 0 hE_pos
  have hE_top : ν.toOuterMeasure E ≠ ⊤ := toOuterMeasure_ne_top ν E
  rw [condMutualInfo_eq_expect_mutualInfo, condMutualInfo_eq_expect_mutualInfo, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hcP : P c
  · have hmap_eq : (νE.map W) c = (ν.map W) c / ν.toOuterMeasure E := by
      rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ω => ?_
      by_cases hW : c = W ω
      · have hmem : ω ∈ E := by simp [E, ← hW, hcP]
        rw [ite_eq_left hW, ite_eq_left hW, pmf_filter_apply_of_mem ν hE hmem, div_eq_mul_inv]
      · simp [hW]
    have hprob_eq : (ν.toOuterMeasure E).toReal * ((νE.map W) c).toReal = ((ν.map W) c).toReal := by
      rw [← ENNReal.toReal_mul, hmap_eq, ENNReal.mul_div_cancel hE_ne hE_top]
    rw [← mul_assoc, hprob_eq]
    by_cases hc : (ν.map W) c = 0
    · simp [hc]
    have hcE : (νE.map W) c ≠ 0 := by
      rw [hmap_eq]; exact ENNReal.div_ne_zero.mpr ⟨hc, hE_top⟩
    have hcond_eq : conditionalSnd (νE.map fun ω => (W ω, ω)) c =
        conditionalSnd (ν.map fun ω => (W ω, ω)) c := by
      ext ω
      rw [conditionalSnd_map_prodMk_apply νE W hcE ω, conditionalSnd_map_prodMk_apply ν W hc ω]
      by_cases hW : W ω = c
      · have hmem : ω ∈ E := by simp [E, hW, hcP]
        rw [ite_eq_left hW, ite_eq_left hW, pmf_filter_apply_of_mem ν hE hmem, hmap_eq,
          ennreal_div_div_div_cancel_right _ _ hE_ne hE_top]
      · simp [hW]
    rw [hcond_eq]
  · have hmap0 : (νE.map W) c = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hW : c = W ω
      · have hnmem : ω ∉ E := by simp [E, ← hW, hcP]
        rw [ite_eq_left hW, pmf_filter_apply_of_notMem ν hE hnmem]
      · simp [hW]
    rw [hmap0, ENNReal.toReal_zero, zero_mul, mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (mutualInfo_nonneg _)

/-- Prefix telescoping chain rule for `l` random variables `X : Ω → Fin l → α`:
`∑ j : Fin l, I(X_j; Y | W, X_{<j}) = I(X; Y | W)`. -/
theorem condMutualInfo_prefix_telescope.{u}
    {Ω : Type*} {α β : Type u} [Finite α] [Finite β] :
    ∀ {l : ℕ} {γ : Type u} [Finite γ] (ν : PMF Ω) (W : Ω → γ) (X : Ω → Fin l → α) (Y : Ω → β),
      ∑ j : Fin l, condMutualInfo (ν.map fun ω =>
          ((W ω, fun a : Fin l => if a.1 < j.1 then some (X ω a) else none), X ω j, Y ω)) =
        condMutualInfo (ν.map fun ω => (W ω, X ω, Y ω))
  | 0, γ, _, ν, W, X, Y => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    symm
    rw [condMutualInfo_map]
    have h1 : entropy (ν.map fun ω => (W ω, X ω)) = entropy (ν.map W) := by
      refine entropy_map_eq_of_comp ν (F := W) (G := fun ω => (W ω, X ω))
        (e := fun w => (w, Fin.elim0)) (fun _ _ h => (Prod.mk.inj h).1) fun ω _ => ?_
      exact Prod.ext rfl (funext fun i => i.elim0)
    have h2 : entropy (ν.map fun ω => (W ω, X ω, Y ω)) =
        entropy (ν.map fun ω => (W ω, Y ω)) := by
      refine entropy_map_eq_of_comp ν (F := fun ω => (W ω, Y ω))
        (G := fun ω => (W ω, X ω, Y ω)) (e := fun wy => (wy.1, Fin.elim0, wy.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2) fun ω _ => ?_
      exact Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl)
    linarith
  | l + 1, γ, _, ν, W, X, Y => by
    rw [Fin.sum_univ_succ]
    have hhead : condMutualInfo (ν.map fun ω =>
        ((W ω, fun a : Fin (l + 1) => if a.1 < (0 : Fin (l + 1)).1 then some (X ω a) else none),
          X ω 0, Y ω)) =
        condMutualInfo (ν.map fun ω => (W ω, X ω 0, Y ω)) := by
      have hnone : ∀ ω, (fun a : Fin (l + 1) =>
          if a.1 < (0 : Fin (l + 1)).1 then some (X ω a) else none) = fun _ => none := by
        intro ω; funext a; simp
      simp_rw [hnone]
      rw [condMutualInfo_map, condMutualInfo_map]
      have e1 := entropy_map_eq_of_comp ν (F := W)
        (G := fun ω => (W ω, fun _ : Fin (l + 1) => (none : Option α)))
        (e := fun w => (w, fun _ => none)) (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      have e2 := entropy_map_eq_of_comp ν (F := fun ω => (W ω, X ω 0))
        (G := fun ω => ((W ω, fun _ : Fin (l + 1) => (none : Option α)), X ω 0))
        (e := fun p => ((p.1, fun _ => none), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e3 := entropy_map_eq_of_comp ν (F := fun ω => (W ω, Y ω))
        (G := fun ω => ((W ω, fun _ : Fin (l + 1) => (none : Option α)), Y ω))
        (e := fun p => ((p.1, fun _ => none), p.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2) (fun _ _ => rfl)
      have e4 := entropy_map_eq_of_comp ν (F := fun ω => (W ω, X ω 0, Y ω))
        (G := fun ω => ((W ω, fun _ : Fin (l + 1) => (none : Option α)), X ω 0, Y ω))
        (e := fun p => ((p.1, fun _ => none), p.2.1, p.2.2))
        (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2) (fun _ _ => rfl)
      linarith
    have htail (j : Fin l) :
        condMutualInfo (ν.map fun ω =>
          ((W ω, fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none),
            X ω j.succ, Y ω)) =
        condMutualInfo (ν.map fun ω =>
          (((W ω, X ω 0), fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none),
            X ω j.succ, Y ω)) := by
      let enc : (γ × α) × (Fin l → Option α) → γ × (Fin (l + 1) → Option α) := fun p =>
        (p.1.1, Fin.cons (some p.1.2) p.2)
      have henc_inj : Function.Injective enc := by
        rintro ⟨⟨w1, x1⟩, f1⟩ ⟨⟨w2, x2⟩, f2⟩ h
        have hw : w1 = w2 := (Prod.mk.inj h).1
        have hf := (Prod.mk.inj h).2
        have hx : x1 = x2 := Option.some.inj (congrFun hf 0)
        have hft : f1 = f2 := funext fun a => congrFun hf a.succ
        exact Prod.ext (Prod.ext hw hx) hft
      have henc_eq (ω : Ω) :
          (W ω, fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none) =
            enc ((W ω, X ω 0), fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none) := by
        refine Prod.ext rfl ?_
        funext a
        cases a using Fin.cases with
        | zero => simp [enc]
        | succ a' => simp [enc, Fin.val_succ]
      rw [condMutualInfo_map, condMutualInfo_map]
      have e1 := entropy_map_eq_of_comp ν
        (F := fun ω =>
          ((W ω, X ω 0), fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none))
        (G := fun ω =>
          (W ω, fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none))
        (e := enc) henc_inj (fun ω _ => henc_eq ω)
      have e2 := entropy_map_eq_of_comp ν
        (F := fun ω => (((W ω, X ω 0),
          fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none), X ω j.succ))
        (G := fun ω => ((W ω,
          fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none), X ω j.succ))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω) rfl)
      have e3 := entropy_map_eq_of_comp ν
        (F := fun ω => (((W ω, X ω 0),
          fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none), Y ω))
        (G := fun ω => ((W ω,
          fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none), Y ω))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω) rfl)
      have e4 := entropy_map_eq_of_comp ν
        (F := fun ω => (((W ω, X ω 0),
          fun a : Fin l => if a.1 < j.1 then some (X ω a.succ) else none), X ω j.succ, Y ω))
        (G := fun ω => ((W ω,
          fun a : Fin (l + 1) => if a.1 < j.succ.1 then some (X ω a) else none), X ω j.succ, Y ω))
        (e := Prod.map enc id) (henc_inj.prodMap Function.injective_id)
        (fun ω _ => Prod.ext (henc_eq ω) rfl)
      linarith
    rw [hhead]
    simp_rw [htail]
    rw [condMutualInfo_prefix_telescope ν (fun ω => (W ω, X ω 0))
      (fun ω (a : Fin l) => X ω a.succ) Y]
    have hcr := fact_chain_rule ν (fun ω (a : Fin l) => X ω a.succ) Y W (fun ω => X ω 0)
    rw [← hcr]
    let reasm : (Fin l → α) × α ≃ (Fin (l + 1) → α) :=
      (Equiv.prodComm (Fin l → α) α).trans (Fin.consEquiv fun _ => α)
    have hre (ω : Ω) : reasm (fun a => X ω a.succ, X ω 0) = X ω := by
      funext a; cases a using Fin.cases with
      | zero => rfl
      | succ a' => rfl
    rw [condMutualInfo_symm ν W _ Y, condMutualInfo_symm ν W X Y]
    symm
    exact condMutualInfo_map_congr ν W Y (e := reasm) reasm.injective (fun ω _ => (hre ω).symm)

/-- If a joint PMF `p : PMF (α × β)` factors as `p (a, b) = f a * g b`, then `mutualInfo p = 0`. -/
theorem mutualInfo_eq_zero_of_factor {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (hfg : ∀ a b, p (a, b) = f a * g b) :
    mutualInfo p = 0 := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  have hsum : (∑ a : α, f a) * (∑ b : β, g b) = 1 := by
    rw [Finset.sum_mul_sum]
    calc ∑ a : α, ∑ b : β, f a * g b
        = ∑ a : α, ∑ b : β, p (a, b) := by simp_rw [hfg]
      _ = ∑ ab : α × β, p ab := (Fintype.sum_prod_type _).symm
      _ = 1 := by
          have hp := p.tsum_coe
          rwa [tsum_fintype] at hp
  have hfst (a : α) : (p.map Prod.fst) a = f a * ∑ b : β, g b := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [↓reduceIte, hfg, ← Finset.mul_sum]
    · intro a' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsnd (b : β) : (p.map Prod.snd) b = (∑ a : α, f a) * g b := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right, Finset.sum_eq_single b]
    · simp only [↓reduceIte, hfg, ← Finset.sum_mul]
    · intro b' _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [mutualInfo_eq_zero_iff]
  ext ⟨a, b⟩
  have hmap (a' : α) : ((p.map Prod.snd).map (a', ·)) (a, b) =
      if a = a' then (p.map Prod.snd) b else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : a = a'
    · subst ha
      rw [ite_eq_left rfl, Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun b' _ => by
        have : (a, b) ≠ (a', b') := fun h => ha (Prod.mk.inj h).1
        simp [this]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [hfst a, hmap a, ite_eq_left rfl, hsnd b, hfg a b]
    calc f a * g b = (f a * g b) * ((∑ a' : α, f a') * (∑ b' : β, g b')) := by
          rw [hsum, mul_one]
      _ = (f a * ∑ b' : β, g b') * ((∑ a' : α, f a') * g b) := by ring
  · intro a' _ hne; rw [hmap a', ite_eq_right hne.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Variant of `mutualInfo_eq_zero_of_factor` up to a positive finite normalizing factor `c`. -/
theorem mutualInfo_eq_zero_of_factor_mul {α β : Type*} [Finite α] [Finite β]
    (p : PMF (α × β)) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞)
    (hfg : ∀ a b, c * p (a, b) = f a * g b) :
    mutualInfo p = 0 := by
  refine mutualInfo_eq_zero_of_factor p (fun a => f a / c) g fun a b => ?_
  calc p (a, b) = (c * p (a, b)) / c := by
        rw [mul_comm, ENNReal.mul_div_cancel_right hc0 hctop]
    _ = (f a * g b) / c := by rw [hfg a b]
    _ = (f a / c) * g b := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Data processing for conditional mutual information on the left argument when `f` also sees `W`:
`I(f(W, X); Y | W) ≤ I(X; Y | W)`. -/
theorem condMutualInfo_le_of_comp_left
    {Ω α α' β γ : Type*} [Finite α] [Finite α'] [Finite β] [Finite γ]
    (ν : PMF Ω) (W : Ω → γ) (X : Ω → α) (Y : Ω → β) (f : γ → α → α') :
    condMutualInfo (ν.map fun ω => (W ω, f (W ω) (X ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (W ω, X ω, Y ω)) := by
  have hle : condMutualInfo (ν.map fun ω => (W ω, f (W ω) (X ω), Y ω)) ≤
      condMutualInfo (ν.map fun ω => (W ω, (X ω, f (W ω) (X ω)), Y ω)) := by
    rw [fact_chain_rule ν X Y W (fun ω => f (W ω) (X ω))]
    linarith [condMutualInfo_nonneg
      (ν.map fun ω => ((W ω, f (W ω) (X ω)), X ω, Y ω))]
  have heq : condMutualInfo (ν.map fun ω => (W ω, (X ω, f (W ω) (X ω)), Y ω)) =
      condMutualInfo (ν.map fun ω => (W ω, X ω, Y ω)) := by
    rw [condMutualInfo_map, condMutualInfo_map]
    have e1 := entropy_map_eq_of_comp ν (F := fun ω => (W ω, X ω))
      (G := fun ω => (W ω, (X ω, f (W ω) (X ω))))
      (e := fun wx => (wx.1, (wx.2, f wx.1 wx.2)))
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun _ _ => rfl)
    have e2 := entropy_map_eq_of_comp ν (F := fun ω => (W ω, X ω, Y ω))
      (G := fun ω => (W ω, (X ω, f (W ω) (X ω)), Y ω))
      (e := fun wxy => (wxy.1, (wxy.2.1, f wxy.1 wxy.2.1), wxy.2.2))
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1
        (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1
          (Prod.mk.inj (Prod.mk.inj h).2).2))
      (fun _ _ => rfl)
    linarith
  linarith

/-! ### Section 3.2 Random Process `Z` (`main.tex:740-744`) -/

/-- Non-overlapping length-`l` sequences `ρ : Fin l → Fin m` landing inside `Q₁`. -/
abbrev SeqEmb (m : ℕ) (Q₁ : Finset (Fin m)) (l : ℕ) :=
  { ρ : Fin l → Fin m // Function.Injective ρ ∧ ∀ a, ρ a ∈ Q₁ }

theorem seqEmb_nonempty {m l : ℕ} {Q₁ : Finset (Fin m)} (hl : l ≤ Q₁.card) :
    Nonempty (SeqEmb m Q₁ l) := by
  let e : Fin Q₁.card ≃ Q₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe Q₁)).symm
  refine ⟨⟨fun a => (e ⟨a.1, lt_of_lt_of_le a.2 hl⟩).1, ?_, fun a => (e _).2⟩⟩
  intro a₁ a₂ h
  have hsub : e ⟨a₁.1, lt_of_lt_of_le a₁.2 hl⟩ = e ⟨a₂.1, lt_of_lt_of_le a₂.2 hl⟩ := Subtype.ext h
  have hfin : (⟨a₁.1, lt_of_lt_of_le a₁.2 hl⟩ : Fin Q₁.card) = ⟨a₂.1, lt_of_lt_of_le a₂.2 hl⟩ :=
    e.injective hsub
  exact Fin.ext (congrArg (Fin.val (n := Q₁.card)) hfin)

/-- Product sample space for the Section 3.2 random process:
`(sVec, t, ρ, j, coin)` with `sVec : Fin m → α`, `t : τ`, `ρ : SeqEmb m Q₁ l`, `j : Fin l`,
and independent smoothing coins `coin : Fin m → Bool`. -/
abbrev CombOmega (m : ℕ) (Q₁ : Finset (Fin m)) (l : ℕ) (α τ : Type) :=
  (Fin m → α) × τ × SeqEmb m Q₁ l × Fin l × (Fin m → Bool)

/-- Base product distribution `(Svec, T, ρ, J, coin)` before conditioning on `E₂`. -/
noncomputable def combBasePMF {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PMF (CombOmega m Q₁ l α τ) :=
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hl
  have : Nonempty (Fin l) := ⟨⟨0, hl1⟩⟩
  (PMF.pi fun _ : Fin m => μS).bind fun sVec =>
    μT.bind fun t =>
      (PMF.uniformOfFintype (SeqEmb m Q₁ l)).bind fun ρ =>
        (PMF.uniformOfFintype (Fin l)).bind fun j =>
          (iidBernoulli m η hη0 hη1).map fun coin => (sVec, t, ρ, j, coin)

theorem combBasePMF_apply {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ω : CombOmega m Q₁ l α τ) :
    combBasePMF hl hl1 μS μT hη0 hη1 ω =
      (PMF.pi (fun _ : Fin m => μS) ω.1) * μT ω.2.1 *
        ((Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹) * ((l : ℝ≥0∞)⁻¹) *
        iidBernoulli m η hη0 hη1 ω.2.2.2.2 := by
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hl
  have : Nonempty (Fin l) := ⟨⟨0, hl1⟩⟩
  rcases ω with ⟨sVec, t, ρ, j, coin⟩
  dsimp only [combBasePMF]
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single sVec]
  · rw [PMF.bind_apply, tsum_eq_single t]
    · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ρ]
      · rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single j]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single coin]
          · simp [PMF.uniformOfFintype_apply, mul_assoc]
          · intro c _ hne
            have : (sVec, t, ρ, j, coin) ≠ (sVec, t, ρ, j, c) :=
              fun h => hne (by simpa using h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ coin) h
        · intro j' _ hne
          have h0 : ((iidBernoulli m η hη0 hη1).map fun c => (sVec, t, ρ, j', c))
              (sVec, t, ρ, j, coin) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun c _ => ?_
            have : (sVec, t, ρ, j, coin) ≠ (sVec, t, ρ, j', c) := fun h =>
              hne (congrArg (fun x => x.2.2.2.1) h).symm
            simp [this]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro ρ' _ hne
        have h0 : ((PMF.uniformOfFintype (Fin l)).bind fun j' =>
            (iidBernoulli m η hη0 hη1).map fun c => (sVec, t, ρ', j', c))
            (sVec, t, ρ, j, coin) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun j' _ => ?_
          have h1 : ((iidBernoulli m η hη0 hη1).map fun c => (sVec, t, ρ', j', c))
              (sVec, t, ρ, j, coin) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun c _ => ?_
            have : (sVec, t, ρ, j, coin) ≠ (sVec, t, ρ', j', c) := fun h =>
              hne (congrArg (fun x => x.2.2.1) h).symm
            simp [this]
          simp [h1]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ ρ) h
    · intro t' hne
      have h0 : ((PMF.uniformOfFintype (SeqEmb m Q₁ l)).bind fun ρ' =>
          (PMF.uniformOfFintype (Fin l)).bind fun j' =>
            (iidBernoulli m η hη0 hη1).map fun c => (sVec, t', ρ', j', c))
          (sVec, t, ρ, j, coin) = 0 := by
        rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun ρ' _ => ?_
        have h1 : ((PMF.uniformOfFintype (Fin l)).bind fun j' =>
            (iidBernoulli m η hη0 hη1).map fun c => (sVec, t', ρ', j', c))
            (sVec, t, ρ, j, coin) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun j' _ => ?_
          have h2 : ((iidBernoulli m η hη0 hη1).map fun c => (sVec, t', ρ', j', c))
              (sVec, t, ρ, j, coin) = 0 := by
            rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun c _ => ?_
            have : (sVec, t, ρ, j, coin) ≠ (sVec, t', ρ', j', c) := fun h =>
              hne (congrArg (fun x => x.2.1) h).symm
            simp [this]
          simp [h2]
        simp [h1]
      simp [h0]
  · intro s' _ hne
    have h0 : (μT.bind fun t' => (PMF.uniformOfFintype (SeqEmb m Q₁ l)).bind fun ρ' =>
        (PMF.uniformOfFintype (Fin l)).bind fun j' =>
          (iidBernoulli m η hη0 hη1).map fun c => (s', t', ρ', j', c))
        (sVec, t, ρ, j, coin) = 0 := by
      rw [PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun t' => ?_
      have h1 : ((PMF.uniformOfFintype (SeqEmb m Q₁ l)).bind fun ρ' =>
          (PMF.uniformOfFintype (Fin l)).bind fun j' =>
            (iidBernoulli m η hη0 hη1).map fun c => (s', t', ρ', j', c))
          (sVec, t, ρ, j, coin) = 0 := by
        rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun ρ' _ => ?_
        have h2 : ((PMF.uniformOfFintype (Fin l)).bind fun j' =>
            (iidBernoulli m η hη0 hη1).map fun c => (s', t', ρ', j', c))
            (sVec, t, ρ, j, coin) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun j' _ => ?_
          have h3 : ((iidBernoulli m η hη0 hη1).map fun c => (s', t', ρ', j', c))
              (sVec, t, ρ, j, coin) = 0 := by
            rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun c _ => ?_
            have : (sVec, t, ρ, j, coin) ≠ (s', t', ρ', j', c) := fun h =>
              hne (congrArg Prod.fst h).symm
            simp [this]
          simp [h3]
        simp [h2]
      simp [h1]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ sVec) h

/-- Bayes-optimal Boolean guess for query `q` given `(sVec, msg)`. -/
@[expose] noncomputable def optGuess {m C : ℕ} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (sVec : Fin m → α) (msg : Fin (2 ^ C)) (q : Fin m) : Bool :=
  decide (0 ≤ ∑ t : τ, (if M sVec t = msg then (μT t).toReal else 0) * Ψ q (sVec q) t)

theorem boolSign_optGuess_mul {m C : ℕ} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (sVec : Fin m → α) (msg : Fin (2 ^ C)) (q : Fin m) :
    boolSign (optGuess μT Ψ M sVec msg q) *
        (∑ t : τ, (if M sVec t = msg then (μT t).toReal else 0) * Ψ q (sVec q) t) =
      |∑ t : τ, (if M sVec t = msg then (μT t).toReal else 0) * Ψ q (sVec q) t| := by
  dsimp only [optGuess]
  rw [boolSign_eq_ite]
  set v := ∑ t : τ, (if M sVec t = msg then (μT t).toReal else 0) * Ψ q (sVec q) t
  by_cases hv : 0 ≤ v
  · simp [hv, abs_of_nonneg hv]
  · have hlt : v < 0 := not_le.mp hv
    simp [hv, abs_of_neg hlt]

/-- Smoothed Bob response `B_q = optGuess ⊕ coin_q` (`main.tex:966-969`). -/
@[expose] noncomputable def bVal {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (ω : CombOmega m Q₁ l α τ) (q : Fin m) : Bool :=
  xor (optGuess μT Ψ M ω.1 (M ω.1 ω.2.1) q) (ω.2.2.2.2 q)

theorem bVal_apply {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (ω : CombOmega m Q₁ l α τ) (q : Fin m) :
    bVal μT Ψ M ω q = xor (optGuess μT Ψ M ω.1 (M ω.1 ω.2.1) q) (ω.2.2.2.2 q) := rfl

/-- Non-dependent transcript `Z = (M, J, ρ_{<J}, G_{ρ_{<J}}, B_{ρ_{<J}}, S_{ρ_{<J}})`
(`main.tex:742`). -/
abbrev ZTuple (m l C : ℕ) (α : Type) :=
  Fin (2 ^ C) × Fin l × (Fin l → Option (Fin m)) × (Fin l → Option Bool) ×
    (Fin l → Option Bool) × (Fin l → Option α)

/-- Transcript map `zVal : CombOmega → ZTuple`. -/
@[expose] noncomputable def zVal {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (Q₂ : (Fin m → α) → Finset (Fin m)) (ω : CombOmega m Q₁ l α τ) : ZTuple m l C α :=
  (M ω.1 ω.2.1, ω.2.2.2.1,
    fun a => if a.1 < ω.2.2.2.1.1 then some (ω.2.2.1.1 a) else none,
    fun a => if a.1 < ω.2.2.2.1.1 then some (decide (ω.2.2.1.1 a ∈ Q₂ ω.1)) else none,
    fun a => if a.1 < ω.2.2.2.1.1 then some (bVal μT Ψ M ω (ω.2.2.1.1 a)) else none,
    fun a => if a.1 < ω.2.2.2.1.1 then some (ω.1 (ω.2.2.1.1 a)) else none)

theorem zVal_apply {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type} [Fintype τ]
    (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ) (M : (Fin m → α) → τ → Fin (2 ^ C))
    (Q₂ : (Fin m → α) → Finset (Fin m)) (ω : CombOmega m Q₁ l α τ) :
    zVal μT Ψ M Q₂ ω =
      (M ω.1 ω.2.1, ω.2.2.2.1,
        fun a => if a.1 < ω.2.2.2.1.1 then some (ω.2.2.1.1 a) else none,
        fun a => if a.1 < ω.2.2.2.1.1 then some (decide (ω.2.2.1.1 a ∈ Q₂ ω.1)) else none,
        fun a => if a.1 < ω.2.2.2.1.1 then some (bVal μT Ψ M ω (ω.2.2.1.1 a)) else none,
        fun a => if a.1 < ω.2.2.2.1.1 then some (ω.1 (ω.2.2.1.1 a)) else none) := rfl

/-- Selected query `ρ_J`. -/
@[expose] def qVal {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (ω : CombOmega m Q₁ l α τ) : Fin m :=
  ω.2.2.1.1 ω.2.2.2.1

theorem qVal_apply {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (ω : CombOmega m Q₁ l α τ) : qVal ω = ω.2.2.1.1 ω.2.2.2.1 := rfl

/-- Selected query input `S_{ρ_J}`. -/
@[expose] def sVal {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (ω : CombOmega m Q₁ l α τ) : α :=
  ω.1 (qVal ω)

theorem sVal_apply {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (ω : CombOmega m Q₁ l α τ) : sVal ω = ω.1 (qVal ω) := rfl

/-- Good-query indicator `G_{ρ_J} = 1[ρ_J ∈ Q₂(Svec)]`. -/
@[expose] def gCurVal {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (Q₂ : (Fin m → α) → Finset (Fin m)) (ω : CombOmega m Q₁ l α τ) : Bool :=
  decide (qVal ω ∈ Q₂ ω.1)

theorem gCurVal_eq_true_iff {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (Q₂ : (Fin m → α) → Finset (Fin m)) (ω : CombOmega m Q₁ l α τ) :
    gCurVal Q₂ ω = true ↔ qVal ω ∈ Q₂ ω.1 := decide_eq_true_iff

theorem gCurVal_apply {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    (Q₂ : (Fin m → α) → Finset (Fin m)) (ω : CombOmega m Q₁ l α τ) :
    gCurVal Q₂ ω = decide (qVal ω ∈ Q₂ ω.1) := rfl

/-- Remaining unused elements of `Q₁` given prefix `r : Fin l → Option (Fin m)`. -/
@[expose] def remSet {m l : ℕ} (Q₁ : Finset (Fin m)) (r : Fin l → Option (Fin m)) :
    Finset (Fin m) :=
  Q₁.filter fun q => ∀ a : Fin l, r a ≠ some q

/-- For fixed `j : Fin l` and prefix `r` realized by some `ρ₀ : SeqEmb m Q₁ l`, every
`q ∈ remSet` has the same fiber size among `ρ : SeqEmb m Q₁ l` extending `r` with `ρ j = q`, and
`|remSet| = |Q₁| - j`. -/
theorem seqEmb_prefix_uniform {m l : ℕ} {Q₁ : Finset (Fin m)}
    (j : Fin l) (r : Fin l → Option (Fin m))
    (hreal : ∃ ρ₀ : SeqEmb m Q₁ l, (fun a => if a.1 < j.1 then some (ρ₀.1 a) else none) = r) :
    (remSet Q₁ r).card = Q₁.card - j.1 ∧
    ∀ q₁ ∈ remSet Q₁ r, ∀ q₂ ∈ remSet Q₁ r,
      (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
        (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q₁).card =
      (Finset.univ.filter fun ρ : SeqEmb m Q₁ l =>
        (fun a => if a.1 < j.1 then some (ρ.1 a) else none) = r ∧ ρ.1 j = q₂).card := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := hreal
  constructor
  · let prefImg : Finset (Fin m) := (Finset.univ.filter fun a : Fin l => a.1 < j.1).image ρ₀.1
    have hsub : prefImg ⊆ Q₁ := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact ρ₀.2.2 a
    have hcard_pref : prefImg.card = j.1 := by
      rw [Finset.card_image_of_injective _ ρ₀.2.1]
      conv_rhs => rw [← Fintype.card_fin j.1, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (a : Fin l) (ha : a ∈ Finset.univ.filter fun a : Fin l => a.1 < j.1) =>
          (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin j.1)) ?_ ?_ ?_
      · intro a _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val (n := j.1)) h)
      · intro b _
        exact ⟨⟨b.1, lt_trans b.2 j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
    have hrem_eq : remSet Q₁ r = Q₁ \ prefImg := by
      ext q
      simp only [remSet, Finset.mem_filter, Finset.mem_sdiff, prefImg, Finset.mem_image,
        Finset.mem_univ, true_and, not_exists, not_and]
      refine and_congr_right fun _ => ⟨fun h a ha hq => h a ?_, fun h a hEq => ?_⟩
      · rw [← hρ₀]; dsimp only; rw [ite_eq_left ha, hq]
      · rw [← hρ₀] at hEq; dsimp only at hEq
        split_ifs at hEq with ha
        exact h a ha (Option.some.inj hEq)
    rw [hrem_eq, Finset.card_sdiff_of_subset hsub, hcard_pref]
  · intro q₁ hq₁ q₂ hq₂
    let σ := Equiv.swap q₁ q₂
    have hq₁Q : q₁ ∈ Q₁ := (Finset.mem_filter.mp hq₁).1
    have hq₂Q : q₂ ∈ Q₁ := (Finset.mem_filter.mp hq₂).1
    have hq₁_not : ∀ a : Fin l, r a ≠ some q₁ := (Finset.mem_filter.mp hq₁).2
    have hq₂_not : ∀ a : Fin l, r a ≠ some q₂ := (Finset.mem_filter.mp hq₂).2
    let act : SeqEmb m Q₁ l → SeqEmb m Q₁ l := fun ρ =>
      ⟨fun a => σ (ρ.1 a), σ.injective.comp ρ.2.1, fun a => by
        dsimp only
        by_cases h1 : ρ.1 a = q₁
        · rw [h1]; simpa [σ] using hq₂Q
        · by_cases h2 : ρ.1 a = q₂
          · rw [h2]; simpa [σ] using hq₁Q
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ρ.2.2 a⟩
    refine Finset.card_bij (fun ρ _ => act ρ) ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨-, hpref, hqj⟩ := Finset.mem_filter.mp hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [← hpref]; funext a
        split_ifs with ha
        · congr 1
          have hne1 : ρ.1 a ≠ q₁ :=
            fun h => hq₁_not a (by rw [← hpref]; dsimp only; rw [ite_eq_left ha, h])
          have hne2 : ρ.1 a ≠ q₂ :=
            fun h => hq₂_not a (by rw [← hpref]; dsimp only; rw [ite_eq_left ha, h])
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rfl
      · dsimp only [act]; rw [hqj]; exact Equiv.swap_apply_left q₁ q₂
    · intro ρ₁ _ ρ₂ _ h
      apply Subtype.ext; funext a
      exact σ.injective (congrFun (congrArg Subtype.val h) a)
    · intro ρ hρ
      obtain ⟨-, hpref, hqj⟩ := Finset.mem_filter.mp hρ
      refine ⟨act ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [← hpref]; funext a
        split_ifs with ha
        · congr 1
          have hne1 : ρ.1 a ≠ q₁ :=
            fun h => hq₁_not a (by rw [← hpref]; dsimp only; rw [ite_eq_left ha, h])
          have hne2 : ρ.1 a ≠ q₂ :=
            fun h => hq₂_not a (by rw [← hpref]; dsimp only; rw [ite_eq_left ha, h])
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rfl
      · dsimp only [act]; rw [hqj]; exact Equiv.swap_apply_right q₁ q₂
      · apply Subtype.ext; funext a; exact Equiv.swap_apply_self q₁ q₂ (ρ.1 a)

/-- Marginal distribution of `sVal` under `combBasePMF` is `μS`. -/
theorem combBasePMF_map_sVal {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (combBasePMF hl hl1 μS μT hη0 hη1).map sVal = μS := by
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hl
  have : Nonempty (Fin l) := ⟨⟨0, hl1⟩⟩
  dsimp only [combBasePMF]
  simp only [PMF.map_bind, PMF.map_comp]
  have hinner (sVec : Fin m → α) (t : τ) (ρ : SeqEmb m Q₁ l) (j : Fin l) :
      (iidBernoulli m η hη0 hη1).map (sVal ∘ fun coin => (sVec, t, ρ, j, coin)) =
        PMF.pure (sVec (ρ.1 j)) := by
    have : (sVal ∘ fun coin : Fin m → Bool => (sVec, t, ρ, j, coin)) =
        Function.const _ (sVec (ρ.1 j)) := rfl
    rw [this, PMF.map_const]
  simp_rw [hinner, PMF.bind_const]
  rw [PMF.bind_comm]
  have hρ (ρ : SeqEmb m Q₁ l) :
      ((PMF.pi fun _ : Fin m => μS).bind fun sVec =>
        (PMF.uniformOfFintype (Fin l)).bind fun j => PMF.pure (sVec (ρ.1 j))) = μS := by
    rw [PMF.bind_comm]
    have hj (j : Fin l) :
        ((PMF.pi fun _ : Fin m => μS).bind fun sVec => PMF.pure (sVec (ρ.1 j))) = μS :=
      PMF.pi_map_eval (fun _ : Fin m => μS) (ρ.1 j)
    simp_rw [hj, PMF.bind_const]
  simp_rw [hρ, PMF.bind_const]

/-- Support witness for `{ω | ω.1 ∈ E₂}` under `combBasePMF` whenever `Pr[E₂] > 0`. -/
theorem comb_E2_support_nonempty {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) (E₂ : Finset (Fin m → α))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hE₂ : 0 < ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal) :
    ∃ ω ∈ {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂},
      ω ∈ (combBasePMF hl hl1 μS μT hη0 hη1).support := by
  have hex : ∃ sVec ∈ E₂, 0 < (PMF.pi (fun _ : Fin m => μS) sVec).toReal := by
    by_contra hall
    push Not at hall
    have hle : ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal ≤ 0 :=
      Finset.sum_nonpos fun sVec hs => hall sVec hs
    linarith
  obtain ⟨sVec, hsE₂, hs_pos⟩ := hex
  obtain ⟨t, ht⟩ := μT.support_nonempty
  obtain ⟨ρ⟩ := seqEmb_nonempty hl
  obtain ⟨coin, hcoin⟩ := (iidBernoulli m η hη0 hη1).support_nonempty
  refine ⟨(sVec, t, ρ, ⟨0, hl1⟩, coin), hsE₂, ?_⟩
  rw [PMF.mem_support_iff, combBasePMF_apply]
  have hs_ne : PMF.pi (fun _ : Fin m => μS) sVec ≠ 0 := fun h0 => by
    rw [h0, ENNReal.toReal_zero] at hs_pos; exact lt_irrefl 0 hs_pos
  have : Nonempty (SeqEmb m Q₁ l) := ⟨ρ⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne ht)
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) hcoin

/-- Support witness for `{ω | gCurVal Q₂ ω = true}` under `νE = ν.filter E₂`. -/
theorem comb_G_support_nonempty {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hE₂_supp : ∃ ω ∈ {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂},
      ω ∈ (combBasePMF hl hl1 μS μT hη0 hη1).support)
    (hQ₂_sub : ∀ sVec ∈ E₂, Q₂ sVec ⊆ Q₁)
    (hQ₂_ne : ∀ sVec ∈ E₂, (Q₂ sVec).Nonempty) :
    ∃ ω ∈ {ω : CombOmega m Q₁ l α τ | gCurVal Q₂ ω = true},
      ω ∈ ((combBasePMF hl hl1 μS μT hη0 hη1).filter {ω | ω.1 ∈ E₂} hE₂_supp).support := by
  obtain ⟨ω₀, hω₀E, hω₀s⟩ := hE₂_supp
  obtain ⟨q₀, hq₀⟩ := hQ₂_ne ω₀.1 hω₀E
  obtain ⟨ρ₀⟩ := seqEmb_nonempty hl
  let σ := Equiv.swap (ρ₀.1 ⟨0, hl1⟩) q₀
  have hq₀Q₁ : q₀ ∈ Q₁ := hQ₂_sub ω₀.1 hω₀E hq₀
  let ρ₁ : SeqEmb m Q₁ l := ⟨fun a => σ (ρ₀.1 a), σ.injective.comp ρ₀.2.1, fun a => by
    dsimp only
    by_cases h1 : ρ₀.1 a = ρ₀.1 ⟨0, hl1⟩
    · rw [h1]; simpa [σ] using hq₀Q₁
    · by_cases h2 : ρ₀.1 a = q₀
      · rw [h2]; simpa [σ] using ρ₀.2.2 ⟨0, hl1⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ρ₀.2.2 a⟩
  refine ⟨(ω₀.1, ω₀.2.1, ρ₁, ⟨0, hl1⟩, ω₀.2.2.2.2), by simp [gCurVal, qVal, ρ₁, σ, hq₀], ?_⟩
  rw [PMF.mem_support_filter_iff]
  refine ⟨hω₀E, ?_⟩
  rw [PMF.mem_support_iff, combBasePMF_apply] at hω₀s ⊢
  simpa only [combBasePMF_apply] using hω₀s

/-- Exact probability of `{ω | ω.1 ∈ E₂}` under `combBasePMF`. -/
theorem combBasePMF_prob_E2 {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Finite τ] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) (E₂ : Finset (Fin m → α))
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ((combBasePMF hl hl1 μS μT hη0 hη1).toOuterMeasure {ω | ω.1 ∈ E₂}).toReal =
      ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal := by
  have : Fintype τ := Fintype.ofFinite τ
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hl
  have hcard_pos : (0 : ℝ) < Fintype.card (SeqEmb m Q₁ l) := Nat.cast_pos.mpr Fintype.card_pos
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
      (Set.indicator_le_self _ _ x))]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_subset (Finset.subset_univ E₂)]
  · refine Finset.sum_congr rfl fun sVec hsVec => ?_
    have hpt (t : τ) (ρ : SeqEmb m Q₁ l) (j : Fin l) (coin : Fin m → Bool) :
        (Set.indicator {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂}
          (⇑(combBasePMF hl hl1 μS μT hη0 hη1)) (sVec, t, ρ, j, coin)).toReal =
        (PMF.pi (fun _ : Fin m => μS) sVec).toReal * (μT t).toReal *
          (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
          (iidBernoulli m η hη0 hη1 coin).toReal := by
      have hmem : (sVec, t, ρ, j, coin) ∈ {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂} := hsVec
      rw [Set.indicator_of_mem hmem, combBasePMF_apply]
      simp [ENNReal.toReal_mul]
    have hinner (t : τ) (ρ : SeqEmb m Q₁ l) (j : Fin l) :
        ∑ coin : Fin m → Bool,
          (Set.indicator {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂}
            (⇑(combBasePMF hl hl1 μS μT hη0 hη1)) (sVec, t, ρ, j, coin)).toReal =
          (PMF.pi (fun _ : Fin m => μS) sVec).toReal * (μT t).toReal *
            (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ := by
      simp_rw [hpt, ← Finset.mul_sum, sum_toReal, mul_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hstep (t : τ) : (Fintype.card (SeqEmb m Q₁ l) : ℝ) *
          ((l : ℝ) * ((PMF.pi (fun _ : Fin m => μS) sVec).toReal * (μT t).toReal *
            (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹)) =
        (PMF.pi (fun _ : Fin m => μS) sVec).toReal * (μT t).toReal := by field_simp
    simp_rw [hstep, ← Finset.mul_sum, sum_toReal, mul_one]
  · intro sVec _ hsVec
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ρ _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun coin _ => ?_
    have hnmem : (sVec, t, ρ, j, coin) ∉ {ω : CombOmega m Q₁ l α τ | ω.1 ∈ E₂} := hsVec
    rw [Set.indicator_of_notMem hnmem, ENNReal.toReal_zero]

/-- For fixed `j : Fin l`, the fiber size `|{ρ : SeqEmb m Q₁ l | ρ j = q}|` equals
`|SeqEmb m Q₁ l| / |Q₁|` for every `q ∈ Q₁`. -/
theorem seqEmb_eval_fiber_card {m l : ℕ} {Q₁ : Finset (Fin m)}
    (j : Fin l) (q : Fin m) (hq : q ∈ Q₁) :
    Q₁.card * (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card =
      Fintype.card (SeqEmb m Q₁ l) := by
  classical
  have hq_unif (q₁ q₂ : Fin m) (hq₁ : q₁ ∈ Q₁) (hq₂ : q₂ ∈ Q₁) :
      (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q₁).card =
      (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q₂).card := by
    let σ := Equiv.swap q₁ q₂
    let act : SeqEmb m Q₁ l → SeqEmb m Q₁ l := fun ρ =>
      ⟨fun a => σ (ρ.1 a), σ.injective.comp ρ.2.1, fun a => by
        dsimp only
        by_cases h1 : ρ.1 a = q₁
        · rw [h1]; simpa [σ] using hq₂
        · by_cases h2 : ρ.1 a = q₂
          · rw [h2]; simpa [σ] using hq₁
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ρ.2.2 a⟩
    refine Finset.card_bij (fun ρ _ => act ρ) ?_ ?_ ?_
    · intro ρ hρ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [act]; rw [(Finset.mem_filter.mp hρ).2]; exact Equiv.swap_apply_left q₁ q₂
    · intro ρ₁ _ ρ₂ _ h
      apply Subtype.ext; funext a; exact σ.injective (congrFun (congrArg Subtype.val h) a)
    · intro ρ hρ
      refine ⟨act ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Subtype.ext (funext fun a => Equiv.swap_apply_self q₁ q₂ (ρ.1 a))⟩
      dsimp only [act]; rw [(Finset.mem_filter.mp hρ).2]; exact Equiv.swap_apply_right q₁ q₂
  have hpart : (Finset.univ : Finset (SeqEmb m Q₁ l)) =
      Q₁.biUnion (fun q' => Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q') := by
    ext ρ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨ρ.1 j, ρ.2.2 j, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Q₁ : Set (Fin m))
      (fun q' => Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q') := fun q₁ _ q₂ _ hne =>
    Finset.disjoint_left.mpr fun ρ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc Q₁.card * (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card
      = ∑ _q' ∈ Q₁, (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ q' ∈ Q₁, (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q').card :=
        Finset.sum_congr rfl fun q' hq' => hq_unif q q' hq hq'
    _ = (Q₁.biUnion (fun q' => Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q')).card :=
        (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (SeqEmb m Q₁ l) := by rw [← hpart, Finset.card_univ]

/-- Under `νE = combBasePMF.filter E₂`, the bad-query probability `Pr_{νE}[G_{ρ_J} = false]`
is at most `10 δ_err`. -/
theorem combFilteredPMF_prob_G_false_le {m l : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Finite τ] (hl : l ≤ Q₁.card) (hl1 : 1 ≤ l)
    (μS : PMF α) (μT : PMF τ) (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η δ_err : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hE₂_pos : 0 < ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal)
    (hQ₂_sub : ∀ sVec ∈ E₂, Q₂ sVec ⊆ Q₁)
    (hQ₂_card : ∀ sVec ∈ E₂, (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤ ((Q₂ sVec).card : ℝ)) :
    let ν := combBasePMF hl hl1 μS μT hη0 hη1
    let hE₂_supp := comb_E2_support_nonempty hl hl1 μS μT E₂ hη0 hη1 hE₂_pos
    let νE := ν.filter {ω | ω.1 ∈ E₂} hE₂_supp
    (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}ᶜ).toReal ≤ 10 * δ_err := by
  classical
  have : Fintype τ := Fintype.ofFinite τ
  intro ν hE₂_supp νE
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hl
  have hQ₁_pos : (0 : ℝ) < Q₁.card := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < Fintype.card (SeqEmb m Q₁ l) := Nat.cast_pos.mpr Fintype.card_pos
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hprobE₂_eq : (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal =
      ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal :=
    combBasePMF_prob_E2 hl hl1 μS μT E₂ hη0 hη1
  have hprobE₂_pos : 0 < (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal := by linarith
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (PMF.apply_ne_top _ x)
      (Set.indicator_le_self _ _ x))]
  have hsum_eq : ∑ ω : CombOmega m Q₁ l α τ,
        (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) ω).toReal =
      ∑ sVec ∈ E₂, ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
          (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
        (((Q₁ \ Q₂ sVec).card : ℝ) / (Q₁.card : ℝ)) := by
    simp only [Fintype.sum_prod_type]
    rw [← Finset.sum_subset (Finset.subset_univ E₂)]
    · refine Finset.sum_congr rfl fun sVec hsVec => ?_
      have hstep (ρ : SeqEmb m Q₁ l) (j : Fin l) :
          ∑ t : τ, ∑ coin : Fin m → Bool,
            (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal =
          if ρ.1 j ∉ Q₂ sVec then
            ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
              (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
            (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹
          else 0 := by
        by_cases hnot : ρ.1 j ∉ Q₂ sVec
        · rw [ite_eq_left hnot]
          have hmem (t : τ) (coin : Fin m → Bool) :
              (sVec, t, ρ, j, coin) ∈ ({ω | gCurVal Q₂ ω = true}ᶜ : Set _) := by
            simp [gCurVal, qVal, hnot]
          have hpt (t : τ) (coin : Fin m → Bool) :
              (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal =
              (((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
                (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹) *
              ((μT t).toReal * (iidBernoulli m η hη0 hη1 coin).toReal) := by
            rw [Set.indicator_of_mem (hmem t coin)]
            dsimp only [νE]
            rw [pmf_filter_apply_of_mem ν hE₂_supp
                (show (sVec, t, ρ, j, coin) ∈ {ω | ω.1 ∈ E₂} from hsVec),
              ENNReal.toReal_div, combBasePMF_apply]
            simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            ring
          have hcoin1 : ∑ coin : Fin m → Bool, (iidBernoulli m η hη0 hη1 coin).toReal = 1 :=
            sum_toReal _
          have ht1 : ∑ t : τ, (μT t).toReal = 1 := sum_toReal _
          simp_rw [hpt, ← Finset.mul_sum, hcoin1, mul_one, ht1, mul_one]
        · rw [ite_eq_right hnot]
          refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun coin _ => ?_
          have hnmem : (sVec, t, ρ, j, coin) ∉ ({ω | gCurVal Q₂ ω = true}ᶜ : Set _) := by
            simp [gCurVal, qVal, not_not.mp hnot]
          rw [Set.indicator_of_notMem hnmem, ENNReal.toReal_zero]
      have hswap : ∑ t : τ, ∑ ρ : SeqEmb m Q₁ l, ∑ j : Fin l, ∑ coin : Fin m → Bool,
            (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal =
          ∑ j : Fin l, ∑ ρ : SeqEmb m Q₁ l, ∑ t : τ, ∑ coin : Fin m → Bool,
            (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal := by
        rw [Finset.sum_comm]
        have h1 : ∀ ρ, ∑ t : τ, ∑ j : Fin l, ∑ coin : Fin m → Bool,
              (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal =
            ∑ j : Fin l, ∑ t : τ, ∑ coin : Fin m → Bool,
              (Set.indicator {ω | gCurVal Q₂ ω = true}ᶜ (⇑νE) (sVec, t, ρ, j, coin)).toReal :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm
      rw [hswap]
      simp_rw [hstep]
      have hper_j (j : Fin l) :
          ∑ ρ : SeqEmb m Q₁ l,
            (if ρ.1 j ∉ Q₂ sVec then
              ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
                (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
              (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹
            else 0) =
          ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
            (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
            (((Q₁ \ Q₂ sVec).card : ℝ) / (Q₁.card : ℝ)) * (l : ℝ)⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcnt : ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec).card : ℝ) *
            (Q₁.card : ℝ) = ((Q₁ \ Q₂ sVec).card : ℝ) * (Fintype.card (SeqEmb m Q₁ l) : ℝ) := by
          have hpart : (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec) =
              (Q₁ \ Q₂ sVec).biUnion (fun q' =>
                Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q') := by
            ext ρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_sdiff]
            exact ⟨fun h => ⟨ρ.1 j, ⟨ρ.2.2 j, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, heq⟩ => heq ▸ h⟩
          have hnat : (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec).card *
              Q₁.card = (Q₁ \ Q₂ sVec).card * Fintype.card (SeqEmb m Q₁ l) := by
            rw [hpart, Finset.card_biUnion, Finset.sum_mul]
            · calc ∑ q' ∈ Q₁ \ Q₂ sVec,
                    (Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q').card * Q₁.card
                  = ∑ _q' ∈ Q₁ \ Q₂ sVec, Fintype.card (SeqEmb m Q₁ l) :=
                    Finset.sum_congr rfl fun q' hq' => by
                      rw [mul_comm]
                      exact seqEmb_eval_fiber_card j q' (Finset.mem_sdiff.mp hq').1
                _ = (Q₁ \ Q₂ sVec).card * Fintype.card (SeqEmb m Q₁ l) := by
                    rw [Finset.sum_const, smul_eq_mul]
            · intro q₁ _ q₂ _ hne
              exact Finset.disjoint_left.mpr fun ρ h1 h2 =>
                hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          exact_mod_cast hnat
        have hdiv : ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec).card : ℝ) *
            (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ =
            ((Q₁ \ Q₂ sVec).card : ℝ) / (Q₁.card : ℝ) := by
          rw [← div_eq_mul_inv, div_eq_div_iff hcard_pos.ne' hQ₁_pos.ne']
          exact hcnt
        calc ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec).card : ℝ) *
              (((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
                (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
              (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹)
            = ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
                (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
              (((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j ∉ Q₂ sVec).card : ℝ) *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹) * (l : ℝ)⁻¹ := by ring
          _ = _ := by rw [hdiv]
      simp_rw [hper_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm (l : ℝ), mul_assoc, inv_mul_cancel₀ hl_pos.ne', mul_one]
    · intro sVec _ hsVec
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ρ _ =>
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun coin _ => ?_
      have h0 : νE (sVec, t, ρ, j, coin) = 0 :=
        pmf_filter_apply_of_notMem ν hE₂_supp
          (show (sVec, t, ρ, j, coin) ∉ {ω | ω.1 ∈ E₂} from hsVec)
      by_cases hm : (sVec, t, ρ, j, coin) ∈ ({ω | gCurVal Q₂ ω = true}ᶜ : Set _)
      · rw [Set.indicator_of_mem hm, h0, ENNReal.toReal_zero]
      · rw [Set.indicator_of_notMem hm, ENNReal.toReal_zero]
  rw [hsum_eq]
  calc ∑ sVec ∈ E₂, ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
          (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) *
        (((Q₁ \ Q₂ sVec).card : ℝ) / (Q₁.card : ℝ))
      ≤ ∑ sVec ∈ E₂, ((PMF.pi (fun _ : Fin m => μS) sVec).toReal /
          (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal) * (10 * δ_err) := by
        refine Finset.sum_le_sum fun sVec hsVec => mul_le_mul_of_nonneg_left ?_
          (div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le)
        rw [Finset.card_sdiff_of_subset (hQ₂_sub sVec hsVec)]
        have hsub : (Q₂ sVec).card ≤ Q₁.card := Finset.card_le_card (hQ₂_sub sVec hsVec)
        rw [Nat.cast_sub hsub, div_le_iff₀ hQ₁_pos]
        linarith [hQ₂_card sVec hsVec]
    _ = 10 * δ_err := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← hprobE₂_eq, div_self hprobE₂_pos.ne', one_mul]

/-! ### Claim `cl:one-way_to_rectangle` (`main.tex:825-849`) -/

/-- **Claim (`cl:one-way_to_rectangle`, `main.tex:825-849`)**:
For any joint distribution `ν` with `|fbar s t| ≤ 1`, if `‖S|_{A=a} - μS‖₁ ≤ δ₁` and
`E_{s ~ μS}[|E_{T|_{A=a,B=b}}[fbar s T]|] ≤ δ₂`, then
`E_{S|_{A=a,B=b}}[|E_{T|_{A=a,B=b}}[fbar S T]|] ≤ (δ₂ + δ₁) / Pr[B = b | A = a]`. -/
theorem cl_one_way_to_rectangle {Ω α β γ τ : Type*} [Fintype α] [Fintype τ]
    (ν : PMF Ω) (A : Ω → γ) (B : Ω → β) (S : Ω → α) (T : Ω → τ)
    (μS : PMF α) (fbar : α → τ → ℝ) (hfbar : ∀ s t, |fbar s t| ≤ 1)
    {a : γ} {b : β} (hab : (ν.map fun ω => (A ω, B ω)) (a, b) ≠ 0)
    {δ₁ δ₂ : ℝ}
    (h1 : l1Dist ((conditionalSnd (ν.map fun ω => (A ω, ω)) a).map S) μS ≤ δ₁)
    (h2 : ∑ s, (μS s).toReal *
        |∑ t, (((conditionalSnd (ν.map fun ω => ((A ω, B ω), ω)) (a, b)).map T) t).toReal *
          fbar s t| ≤ δ₂) :
    let νa := conditionalSnd (ν.map fun ω => (A ω, ω)) a
    let νab := conditionalSnd (ν.map fun ω => ((A ω, B ω), ω)) (a, b)
    ∑ s, ((νab.map S) s).toReal * |∑ t, ((νab.map T) t).toReal * fbar s t| ≤
      (δ₂ + δ₁) / ((νa.map B) b).toReal := by
  classical
  intro νa νab
  have ha : (ν.map A) a ≠ 0 := by
    intro h0
    have hle : (ν.map fun ω => (A ω, B ω)) (a, b) ≤ (ν.map A) a := by
      have : ν.map A = (ν.map fun ω => (A ω, B ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
      rw [this]; exact le_map_apply _ Prod.fst (a, b)
    exact hab (le_antisymm (h0 ▸ hle) bot_le)
  have hpB_eq : (νa.map B) b = (ν.map fun ω => (A ω, B ω)) (a, b) / (ν.map A) a := by
    rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun ω => ?_
    dsimp only [νa]
    rw [conditionalSnd_map_prodMk_apply ν A ha ω, div_eq_mul_inv]
    by_cases h1' : a = A ω <;> by_cases h2' : b = B ω <;> simp [h1', h2', eq_comm]
  have hpB_ne : (νa.map B) b ≠ 0 := by
    rw [hpB_eq]; exact ENNReal.div_ne_zero.mpr ⟨hab, PMF.apply_ne_top _ _⟩
  have hpB_pos : 0 < ((νa.map B) b).toReal :=
    ENNReal.toReal_pos hpB_ne (PMF.apply_ne_top _ _)
  let h : α → ℝ := fun s => |∑ t, ((νab.map T) t).toReal * fbar s t|
  have hh_nn (s : α) : 0 ≤ h s := abs_nonneg _
  have hh_le1 (s : α) : h s ≤ 1 := by
    calc |∑ t, ((νab.map T) t).toReal * fbar s t|
        ≤ ∑ t, |((νab.map T) t).toReal * fbar s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, ((νab.map T) t).toReal := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hfbar s t)
      _ = 1 := sum_toReal (νab.map T)
  have hstep1 : ∑ s, ((νa.map S) s).toReal * h s ≤ δ₂ + δ₁ := by
    have hdiff : (∑ s, ((νa.map S) s).toReal * h s) - (∑ s, (μS s).toReal * h s) ≤
        l1Dist (νa.map S) μS := by
      rw [← Finset.sum_sub_distrib, l1Dist_eq_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sub_mul]
      calc (((νa.map S) s).toReal - (μS s).toReal) * h s
          ≤ |((νa.map S) s).toReal - (μS s).toReal| * h s :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hh_nn s)
        _ ≤ |((νa.map S) s).toReal - (μS s).toReal| * 1 :=
            mul_le_mul_of_nonneg_left (hh_le1 s) (abs_nonneg _)
        _ = |((νa.map S) s).toReal - (μS s).toReal| := mul_one _
    linarith
  have hstep2 (s : α) :
      ((νa.map B) b).toReal * ((νab.map S) s).toReal ≤ ((νa.map S) s).toReal := by
    rw [← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    have hcond : conditionalSnd (νa.map fun ω => (B ω, ω)) b = νab :=
      conditionalSnd_conditionalSnd_eq ν A B hab
    have hmul : (νa.map B) b * (νab.map S) s = (νa.map fun ω => (B ω, S ω)) (b, s) := by
      conv_lhs => arg 2; rw [← hcond, PMF.map_apply]
      conv_rhs => rw [PMF.map_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun ω => ?_
      rw [conditionalSnd_map_prodMk_apply νa B hpB_ne ω]
      by_cases hB : B ω = b <;> by_cases hS : S ω = s
      · simp only [hB, hS, ↓reduceIte]; exact ENNReal.mul_div_cancel hpB_ne (PMF.apply_ne_top _ _)
      · simp [hB, Ne.symm hS]
      · simp [hB, Ne.symm hB]
      · simp [hB, Ne.symm hB]
    rw [hmul]
    have hm : νa.map S = (νa.map fun ω => (B ω, S ω)).map Prod.snd := by rw [PMF.map_comp]; rfl
    rw [hm]; exact le_map_apply _ Prod.snd (b, s)
  rw [le_div_iff₀' hpB_pos, Finset.mul_sum]
  calc ∑ s, ((νa.map B) b).toReal * (((νab.map S) s).toReal * h s)
      = ∑ s, (((νa.map B) b).toReal * ((νab.map S) s).toReal) * h s :=
        Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s, ((νa.map S) s).toReal * h s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hstep2 s) (hh_nn s)
    _ ≤ δ₂ + δ₁ := hstep1

end Papers.arxiv_2510_17717
