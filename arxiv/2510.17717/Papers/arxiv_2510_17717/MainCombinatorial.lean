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

public import Papers.arxiv_2510_17717.CombinatorialCorr
public import Papers.arxiv_2510_17717.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Combinatorial Lower Bound (`arxiv-2510.17717`, Section 3.2)

Formalizes monotonicity of `oneWayDiscBound` and the main combinatorial one-way advantage upper
bound `thm:main_combinatorial` (`main.tex:728-735, 944-1092`).

## Main results

* `Papers.arxiv_2510_17717.oneWayDiscBound_mono`: monotonicity of `oneWayDiscBound` in `C`.
* `Papers.arxiv_2510_17717.thm_main_combinatorial`: quantitative combinatorial upper bound on
  conditioned one-way advantage (`thm:main_combinatorial`).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Helper Lemmas for One-Way Discrepancy and Conditioning -/

/-- Monotonicity of `oneWayDiscBound` in the message bit-length `C`: any `C₁`-bit protocol embeds
injectively into `C₂` bits for `C₁ ≤ C₂`. -/
theorem oneWayDiscBound_mono {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) {C₁ C₂ : ℕ} (hC : C₁ ≤ C₂) :
    oneWayDiscBound Ψ μQ μT C₁ ≤ oneWayDiscBound Ψ μQ μT C₂ := by
  classical
  rw [oneWayDiscBound_eq_iSup, oneWayDiscBound_eq_iSup]
  refine ciSup_le fun M => ?_
  let e : Fin (2 ^ C₁) → Fin (2 ^ C₂) := Fin.castLE (Nat.pow_le_pow_right (by norm_num) hC)
  have he : Function.Injective e := Fin.castLE_injective _
  have heq : oneWayProtocolAdv Ψ μQ μT M = oneWayProtocolAdv Ψ μQ μT (e ∘ M) := by
    rw [oneWayProtocolAdv_eq_sum_disc, oneWayProtocolAdv_eq_sum_disc]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun _ _ _ _ h => he h)]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      have hmap : (μT.map (e ∘ M)) (e m₁) = (μT.map M) m₁ := by
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        refine Finset.sum_congr rfl fun t _ => by simp [he.eq_iff]
      rw [hmap]
      by_cases hm : (μT.map M) m₁ = 0
      · simp [hm]
      have hm' : (μT.map (e ∘ M)) (e m₁) ≠ 0 := by rwa [hmap]
      congr 2
      ext t
      rw [conditionalSnd_map_prodMk_apply μT (e ∘ M) hm' t,
        conditionalSnd_map_prodMk_apply μT M hm t, hmap]
      simp [he.eq_iff]
    · intro m₂ _ hnot
      have h0 : (μT.map (e ∘ M)) m₂ = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne : m₂ ≠ e (M t) := fun h =>
          hnot (Finset.mem_image.mpr ⟨M t, Finset.mem_univ _, h.symm⟩)
        simp [hne]
      simp [h0]
  exact heq ▸ le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (e ∘ M)

private theorem expect_iidBernoulli_boolSign_xor {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (a : Bool) (q : Fin m) :
    ∑ coin : Fin m → Bool,
        (iidBernoulli m η hη0 hη1 coin).toReal * boolSign (xor a (coin q)) =
      (1 - 2 * η) * boolSign a := by
  have hpt (coin : Fin m → Bool) :
      boolSign (xor a (coin q)) = if coin q then -boolSign a else boolSign a := by
    cases a <;> cases coin q <;> simp
  simp_rw [hpt]
  rw [expect_iidBernoulli_split η hη0 hη1 q (fun _ => boolSign a) (fun _ => -boolSign a)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  simp_rw [← Finset.sum_mul, sum_toReal, one_mul]
  ring

private theorem prob_mul_expect_cond {Ω β τ : Type*} [Fintype Ω] [Fintype τ] [DecidableEq β]
    (ν : PMF Ω) (F : Ω → β) (T : Ω → τ) (b : β) (h : τ → ℝ) :
    ((ν.map F) b).toReal *
        (∑ t, (((conditionalSnd (ν.map fun ω => (F ω, ω)) b).map T) t).toReal * h t) =
      ∑ ω, if F ω = b then (ν ω).toReal * h (T ω) else 0 := by
  by_cases hb : (ν.map F) b = 0
  · simp only [hb, ENNReal.toReal_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with hF
    · have h0 : ν ω = 0 :=
        le_antisymm (by have hl := le_map_apply ν F ω; rwa [hF, hb] at hl) bot_le
      simp [h0]
    · rfl
  · rw [sum_map_mul (conditionalSnd (ν.map fun ω => (F ω, ω)) b) T h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [conditionalSnd_map_prodMk_apply ν F hb ω]
    by_cases hF : F ω = b
    · rw [ite_eq_left hF, ite_eq_left hF, ← mul_assoc, ← ENNReal.toReal_mul,
        ENNReal.mul_div_cancel hb (PMF.apply_ne_top _ _)]
    · rw [ite_eq_right hF, ite_eq_right hF, ENNReal.zero_div, ENNReal.toReal_zero,
        zero_mul, mul_zero]

private theorem expect_abs_cond_le_of_factor {Ω κ γ τ : Type*}
    [Finite Ω] [Fintype κ] [Fintype γ] [Fintype τ]
    (ν : PMF Ω) (K : Ω → κ) (W : Ω → γ) (f : κ → γ) (hf : ∀ ω, W ω = f (K ω))
    (T : Ω → τ) (g : γ → τ → ℝ) :
    ∑ w, ((ν.map W) w).toReal *
        |∑ t, (((conditionalSnd (ν.map fun ω => (W ω, ω)) w).map T) t).toReal * g w t| ≤
      ∑ k, ((ν.map K) k).toReal *
        |∑ t, (((conditionalSnd (ν.map fun ω => (K ω, ω)) k).map T) t).toReal * g (f k) t| := by
  classical
  let := Fintype.ofFinite Ω
  have hrewW (w : γ) :
      ((ν.map W) w).toReal *
          |∑ t, (((conditionalSnd (ν.map fun ω => (W ω, ω)) w).map T) t).toReal * g w t| =
        |∑ ω, if W ω = w then (ν ω).toReal * g w (T ω) else 0| := by
    rw [← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((ν.map W) w).toReal), ← abs_mul,
      prob_mul_expect_cond ν W T w (g w)]
  have hrewK (k : κ) :
      ((ν.map K) k).toReal *
          |∑ t, (((conditionalSnd (ν.map fun ω => (K ω, ω)) k).map T) t).toReal * g (f k) t| =
        |∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0| := by
    rw [← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((ν.map K) k).toReal), ← abs_mul,
      prob_mul_expect_cond ν K T k (g (f k))]
  simp_rw [hrewW, hrewK]
  have hpart (w : γ) :
      ∑ ω, (if W ω = w then (ν ω).toReal * g w (T ω) else 0) =
        ∑ k, if f k = w then
          ∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0 else 0 := by
    have hswap : ∑ k, (if f k = w then
          ∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0 else 0) =
        ∑ ω, ∑ k, if f k = w ∧ K ω = k then (ν ω).toReal * g (f k) (T ω) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hfk : f k = w
      · simp [hfk]
      · simp [hfk]
    rw [hswap]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (K ω)]
    · by_cases hw : f (K ω) = w
      · rw [hf ω, ite_eq_left hw, ite_eq_left ⟨hw, rfl⟩, hw]
      · rw [hf ω, ite_eq_right hw, ite_eq_right (fun h => hw h.1)]
    · intro k _ hne; exact ite_eq_right (fun h => hne h.2.symm)
    · intro h; exact absurd (Finset.mem_univ (K ω)) h
  calc ∑ w, |∑ ω, if W ω = w then (ν ω).toReal * g w (T ω) else 0|
      = ∑ w, |∑ k, if f k = w then
          ∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0 else 0| :=
        Finset.sum_congr rfl fun w _ => congrArg abs (hpart w)
    _ ≤ ∑ w, ∑ k, |if f k = w then
          ∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0 else 0| :=
        Finset.sum_le_sum fun w _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, ∑ w, if f k = w then
          |∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by
          split_ifs <;> simp
    _ = ∑ k, |∑ ω, if K ω = k then (ν ω).toReal * g (f k) (T ω) else 0| :=
        Finset.sum_congr rfl fun k _ => by simp

/-! ### Main Combinatorial Upper Bound (`thm:main_combinatorial`, `main.tex:728-735, 944-1092`) -/

/-- **Theorem (`thm:main_combinatorial`, `main.tex:728-735, 944-1092`)**:
Quantitative combinatorial upper bound on the average one-way advantage attainable by any `C`-bit
message `M(sVec, t)` over queries in `Q₂(sVec) ⊆ Q₁` conditioned on an event `E₂` with
`Pr[E₂] ≥ 9/10`, `|Q₂(sVec)| ≥ (1 - 10 δ_err) |Q₁|`, `4 l ≤ |Q₁|`, `0 < η ≤ 1/4`, `|Ψ| ≤ 1`,
and per-query one-way discrepancy `oneWayDiscBound (Ψ q) μS μT C ≤ δ_hard`. -/
theorem thm_main_combinatorial {m l C : ℕ} {Q₁ : Finset (Fin m)} {α τ : Type}
    [Fintype α] [Fintype τ]
    (hl1 : 1 ≤ l) (hl4 : 4 * l ≤ Q₁.card)
    (μS : PMF α) (μT : PMF τ) (Ψ : Fin m → α → τ → ℝ)
    (hΨ : ∀ q s t, |Ψ q s t| ≤ 1)
    (M : (Fin m → α) → τ → Fin (2 ^ C))
    (E₂ : Finset (Fin m → α)) (Q₂ : (Fin m → α) → Finset (Fin m))
    {η δ_err δ_hard : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hδ90 : 90 * δ_err ≤ 1)
    (hE₂ : (9 / 10 : ℝ) ≤ ∑ sVec ∈ E₂, (PMF.pi (fun _ : Fin m => μS) sVec).toReal)
    (hQ₂_sub : ∀ sVec ∈ E₂, Q₂ sVec ⊆ Q₁)
    (hQ₂_card : ∀ sVec ∈ E₂, (1 - 10 * δ_err) * (Q₁.card : ℝ) ≤ ((Q₂ sVec).card : ℝ))
    (hhard : ∀ q ∈ Q₁, oneWayDiscBound (Ψ q) μS μT C ≤ δ_hard) :
    let μSE := PMF.pi fun _ : Fin m => μS
    let probE₂ := ∑ sVec ∈ E₂, (μSE sVec).toReal
    (1 - 2 * η) * (1 - 10 * δ_err) *
      (∑ sVec ∈ E₂, ((μSE sVec).toReal / probE₂) *
        (if hne : (Q₂ sVec).Nonempty then
          oneWayProtocolAdv (fun q : {q : Fin m // q ∈ Q₂ sVec} => Ψ q.1 (sVec q.1))
            (unifFinsetPMF _ hne) μT (M sVec)
        else 0)) ≤
      Real.sqrt (2 * (4 * (C : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) +
      2 * (5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 100 * δ_err) +
      η⁻¹ * δ_hard := by
  classical
  intro μSE probE₂
  have hlQ : l ≤ Q₁.card := by omega
  have hη0' : 0 ≤ η := hη0.le
  have hη1' : η ≤ 1 := by linarith
  have : Nonempty (SeqEmb m Q₁ l) := seqEmb_nonempty hlQ
  have hQ₁_pos : (0 : ℝ) < Q₁.card := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < Fintype.card (SeqEmb m Q₁ l) := Nat.cast_pos.mpr Fintype.card_pos
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hprobE₂_pos : 0 < probE₂ := by linarith
  set ν := combBasePMF hlQ hl1 μS μT hη0' hη1'
  have hE₂_supp := comb_E2_support_nonempty hlQ hl1 μS μT E₂ hη0' hη1' hprobE₂_pos
  set νE := ν.filter {ω | ω.1 ∈ E₂} hE₂_supp
  have hQ₂_ne (sVec : Fin m → α) (hs : sVec ∈ E₂) : (Q₂ sVec).Nonempty :=
    Finset.card_pos.mp (by
      have hpos : (0 : ℝ) < (Q₂ sVec).card :=
        lt_of_lt_of_le (mul_pos (by linarith) hQ₁_pos) (hQ₂_card sVec hs)
      exact_mod_cast hpos)
  have hG_supp := comb_G_support_nonempty hlQ hl1 μS μT E₂ Q₂ hη0' hη1' hE₂_supp hQ₂_sub hQ₂_ne
  set νG := νE.filter {ω | gCurVal Q₂ ω = true} hG_supp
  let Zq : CombOmega m Q₁ l α τ → ZTuple m l C α × Fin m :=
    fun ω => (zVal μT Ψ M Q₂ ω, qVal ω)
  let Bcur : CombOmega m Q₁ l α τ → Bool := fun ω => bVal μT Ψ M ω (qVal ω)
  let W : CombOmega m Q₁ l α τ → (ZTuple m l C α × Fin m) × Bool := fun ω => (Zq ω, Bcur ω)
  have hprobE₂_eq : (ν.toOuterMeasure {ω | ω.1 ∈ E₂}).toReal = probE₂ :=
    combBasePMF_prob_E2 hlQ hl1 μS μT E₂ hη0' hη1'
  have hE_ne : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ 0 := by
    intro h0; rw [h0, ENNReal.toReal_zero] at hprobE₂_eq; linarith
  have hE_top : ν.toOuterMeasure {ω | ω.1 ∈ E₂} ≠ ⊤ := toOuterMeasure_ne_top _ _
  have hG_ne : νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} ≠ 0 := by
    obtain ⟨ω', hG', hS'⟩ := hG_supp
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hS') (by
      rw [PMF.toOuterMeasure_apply]
      exact le_trans (le_of_eq (Set.indicator_of_mem hG' _).symm)
        (le_tsum (f := Set.indicator {ω | gCurVal Q₂ ω = true} (⇑νE)) ω')))
  have hG_top : νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} ≠ ⊤ := toOuterMeasure_ne_top _ _
  set probG : ℝ := (νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}).toReal
  have hprobG_pos : 0 < probG := ENNReal.toReal_pos hG_ne hG_top
  have hprobG_le1 : probG ≤ 1 := by
    have hle : νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} ≤ 1 := by
      calc _ ≤ νE.toOuterMeasure Set.univ := νE.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  -- Expected signed correlation under `νG`.
  set Eadv : ℝ := ∑ ω, (νG ω).toReal * (boolSign (Bcur ω) * Ψ (qVal ω) (sVal ω) ω.2.1)
  -- Step 1: Lower bound `Eadv ≥ (1 - 2 η) * (1 - 10 δ_err) * lhs`.
  have hEadv_ge :
      (1 - 2 * η) * (1 - 10 * δ_err) *
        (∑ sVec ∈ E₂, ((μSE sVec).toReal / probE₂) *
          (if hne : (Q₂ sVec).Nonempty then
            oneWayProtocolAdv (fun q : {q : Fin m // q ∈ Q₂ sVec} => Ψ q.1 (sVec q.1))
              (unifFinsetPMF _ hne) μT (M sVec)
          else 0)) ≤ Eadv := by
    have hνG_toReal (sVec : Fin m → α) (t : τ) (ρ : SeqEmb m Q₁ l) (j : Fin l)
        (coin : Fin m → Bool) :
        (νG (sVec, t, ρ, j, coin)).toReal =
          if sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec then
            ((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
              (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
              (iidBernoulli m η hη0' hη1' coin).toReal
          else 0 := by
      by_cases h1 : sVec ∈ E₂ <;> by_cases h2 : ρ.1 j ∈ Q₂ sVec
      · have hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true} := by
          simp [gCurVal_eq_true_iff, qVal_apply, h2]
        have hEmem : (sVec, t, ρ, j, coin) ∈ {ω | ω.1 ∈ E₂} := h1
        rw [ite_eq_left ⟨h1, h2⟩]
        dsimp only [νG, νE]
        rw [pmf_filter_apply_of_mem _ hG_supp hGmem, pmf_filter_apply_of_mem _ hE₂_supp hEmem,
          ENNReal.toReal_div, ENNReal.toReal_div, hprobE₂_eq, combBasePMF_apply]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        change (((μSE sVec).toReal * (μT t).toReal * (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ *
          (l : ℝ)⁻¹ * (iidBernoulli m η hη0' hη1' coin).toReal) / probE₂) / probG = _
        ring
      · have hGnot : (sVec, t, ρ, j, coin) ∉ {ω | gCurVal Q₂ ω = true} := by
          simp [gCurVal_eq_true_iff, qVal_apply, h2]
        rw [ite_eq_right (fun h => h2 h.2)]
        dsimp only [νG]
        rw [pmf_filter_apply_of_notMem _ hG_supp hGnot, ENNReal.toReal_zero]
      · have hEnot : (sVec, t, ρ, j, coin) ∉ {ω | ω.1 ∈ E₂} := h1
        rw [ite_eq_right (fun h => h1 h.1)]
        by_cases hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true}
        · dsimp only [νG, νE]
          rw [pmf_filter_apply_of_mem _ hG_supp hGmem, pmf_filter_apply_of_notMem _ hE₂_supp hEnot,
            ENNReal.zero_div, ENNReal.toReal_zero]
        · dsimp only [νG]
          rw [pmf_filter_apply_of_notMem _ hG_supp hGmem, ENNReal.toReal_zero]
      · have hGnot : (sVec, t, ρ, j, coin) ∉ {ω | gCurVal Q₂ ω = true} := by
          simp [gCurVal_eq_true_iff, qVal_apply, h2]
        rw [ite_eq_right (fun h => h1 h.1)]
        dsimp only [νG]
        rw [pmf_filter_apply_of_notMem _ hG_supp hGnot, ENNReal.toReal_zero]
    have hEadv_eq : Eadv = (1 - 2 * η) * ∑ sVec ∈ E₂,
        ((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹ *
          ∑ q ∈ Q₂ sVec, ∑ msg : Fin (2 ^ C),
            ((μT.map (M sVec)) msg).toReal *
              |∑ t, ((conditionalSnd (μT.map fun t => (M sVec t, t)) msg) t).toReal *
                Ψ q (sVec q) t| := by
      dsimp only [Eadv]
      simp only [Fintype.sum_prod_type]
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ E₂)]
      · refine Finset.sum_congr rfl fun sVec hsVec => ?_
        -- First integrate out `coin`.
        have hcoin (t : τ) (ρ : SeqEmb m Q₁ l) (j : Fin l) :
            ∑ coin : Fin m → Bool,
                (νG (sVec, t, ρ, j, coin)).toReal *
                  (boolSign (Bcur (sVec, t, ρ, j, coin)) *
                    Ψ (qVal (sVec, t, ρ, j, coin)) (sVal (sVec, t, ρ, j, coin)) t) =
              if ρ.1 j ∈ Q₂ sVec then
                (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                  (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                  (boolSign (optGuess μT Ψ M sVec (M sVec t) (ρ.1 j)) *
                    Ψ (ρ.1 j) (sVec (ρ.1 j)) t))
              else 0 := by
          by_cases hq : ρ.1 j ∈ Q₂ sVec
          · rw [ite_eq_left hq]
            have hterm (coin : Fin m → Bool) :
                (νG (sVec, t, ρ, j, coin)).toReal *
                    (boolSign (Bcur (sVec, t, ρ, j, coin)) *
                      Ψ (qVal (sVec, t, ρ, j, coin)) (sVal (sVec, t, ρ, j, coin)) t) =
                  (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                    Ψ (ρ.1 j) (sVec (ρ.1 j)) t) *
                  ((iidBernoulli m η hη0' hη1' coin).toReal *
                    boolSign (xor (optGuess μT Ψ M sVec (M sVec t) (ρ.1 j)) (coin (ρ.1 j)))) := by
              rw [hνG_toReal, ite_eq_left ⟨hsVec, hq⟩]
              dsimp only [Bcur]
              rw [bVal_apply, sVal_apply, qVal_apply]
              ring
            simp_rw [hterm, ← Finset.mul_sum, expect_iidBernoulli_boolSign_xor]
            ring
          · rw [ite_eq_right hq]
            refine Finset.sum_eq_zero fun coin _ => ?_
            rw [hνG_toReal, ite_eq_right (fun h => hq h.2), zero_mul]
        simp_rw [hcoin]
        -- Next sum over `ρ` and `j`, collapsing `ρ.1 j` to `q ∈ Q₂ sVec`.
        have hρj (t : τ) :
            ∑ ρ : SeqEmb m Q₁ l, ∑ j : Fin l,
              (if ρ.1 j ∈ Q₂ sVec then
                (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                  (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                  (boolSign (optGuess μT Ψ M sVec (M sVec t) (ρ.1 j)) *
                    Ψ (ρ.1 j) (sVec (ρ.1 j)) t))
              else 0) =
            (1 - 2 * η) * ((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹ *
              ∑ q ∈ Q₂ sVec, (μT t).toReal *
                (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t) := by
          rw [Finset.sum_comm]
          have hj_eq (j : Fin l) :
              ∑ ρ : SeqEmb m Q₁ l,
                (if ρ.1 j ∈ Q₂ sVec then
                  (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                    (boolSign (optGuess μT Ψ M sVec (M sVec t) (ρ.1 j)) *
                      Ψ (ρ.1 j) (sVec (ρ.1 j)) t))
                else 0) =
              (l : ℝ)⁻¹ * ((1 - 2 * η) * ((μSE sVec).toReal / (probE₂ * probG)) *
                (Q₁.card : ℝ)⁻¹ * ∑ q ∈ Q₂ sVec, (μT t).toReal *
                  (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t)) := by
            have hpart :
                ∑ ρ : SeqEmb m Q₁ l,
                  (if ρ.1 j ∈ Q₂ sVec then
                    (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                      (boolSign (optGuess μT Ψ M sVec (M sVec t) (ρ.1 j)) *
                        Ψ (ρ.1 j) (sVec (ρ.1 j)) t))
                  else 0) =
                ∑ q ∈ Q₂ sVec,
                  ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) *
                    ((1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                      (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t))) := by
              have hfib (q : Fin m) :
                  ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) *
                      ((1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                        (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                        (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t))) =
                    ∑ ρ : SeqEmb m Q₁ l,
                      if ρ.1 j = q then
                        (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                          (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                          (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t))
                      else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              simp_rw [hfib]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              by_cases hq : ρ.1 j ∈ Q₂ sVec
              · rw [ite_eq_left hq, Finset.sum_eq_single (ρ.1 j)]
                · simp
                · intro q _ hne; exact ite_eq_right (Ne.symm hne)
                · intro h; exact absurd hq h
              · rw [ite_eq_right hq]
                exact (Finset.sum_eq_zero fun q hqm =>
                  ite_eq_right fun (heq : ρ.1 j = q) => hq (heq ▸ hqm)).symm
            rw [hpart, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hfc := seqEmb_eval_fiber_card j q (hQ₂_sub sVec hsVec hq)
            have hfc_r : (Q₁.card : ℝ) *
                ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) =
                (Fintype.card (SeqEmb m Q₁ l) : ℝ) := by exact_mod_cast hfc
            have hratio : ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ = (Q₁.card : ℝ)⁻¹ := by
              rw [← hfc_r, mul_inv, ← mul_assoc, mul_comm _ (Q₁.card : ℝ)⁻¹, mul_assoc,
                mul_inv_cancel₀ (by
                  intro h0
                  rw [h0, mul_zero] at hfc_r
                  exact hcard_pos.ne' hfc_r.symm), mul_one]
            calc ((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) *
                  ((1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (μT t).toReal *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                    (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t)))
                = (((Finset.univ.filter fun ρ : SeqEmb m Q₁ l => ρ.1 j = q).card : ℝ) *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹) *
                  ((l : ℝ)⁻¹ * ((1 - 2 * η) * ((μSE sVec).toReal / (probE₂ * probG)) *
                    ((μT t).toReal *
                      (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t)))) := by ring
              _ = _ := by rw [hratio]; ring
          simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul]
        simp_rw [hρj]
        rw [← Finset.mul_sum]
        conv_lhs => arg 2; rw [Finset.sum_comm]
        have hmsg_eq (q : Fin m) :
            ∑ t : τ, (μT t).toReal *
                (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t) =
              ∑ msg : Fin (2 ^ C), ((μT.map (M sVec)) msg).toReal *
                |∑ t, ((conditionalSnd (μT.map fun t => (M sVec t, t)) msg) t).toReal *
                  Ψ q (sVec q) t| := by
          have hpart_t :
              ∑ t : τ, (μT t).toReal *
                  (boolSign (optGuess μT Ψ M sVec (M sVec t) q) * Ψ q (sVec q) t) =
                ∑ msg : Fin (2 ^ C), boolSign (optGuess μT Ψ M sVec msg q) *
                  ∑ t : τ, (if M sVec t = msg then (μT t).toReal else 0) * Ψ q (sVec q) t := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single (M sVec t)]
            · simp; ring
            · intro msg _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hpart_t]
          refine Finset.sum_congr rfl fun msg _ => ?_
          rw [boolSign_optGuess_mul,
            ← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((μT.map (M sVec)) msg).toReal),
            ← abs_mul]
          congr 1
          have hpm := prob_mul_expect_cond μT (M sVec) id msg (Ψ q (sVec q))
          have hid : (conditionalSnd (μT.map fun t => (M sVec t, t)) msg).map id =
              conditionalSnd (μT.map fun t => (M sVec t, t)) msg := PMF.map_id _
          rw [hid] at hpm
          rw [hpm]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl fun q _ => hmsg_eq q]
        ring
      · intro sVec _ hsnot
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ρ _ =>
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun coin _ => ?_
        rw [hνG_toReal, ite_eq_right (fun h => hsnot h.1), zero_mul]
    rw [hEadv_eq, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun sVec hsVec => ?_
    have hne := hQ₂_ne sVec hsVec
    rw [dite_eq_left hne]
    have h12η : 0 ≤ 1 - 2 * η := by linarith
    have hQ₂_pos : (0 : ℝ) < (Q₂ sVec).card := Nat.cast_pos.mpr hne.card_pos
    have hadv_eq :
        oneWayProtocolAdv (fun q : {q : Fin m // q ∈ Q₂ sVec} => Ψ q.1 (sVec q.1))
          (unifFinsetPMF _ hne) μT (M sVec) =
        ((Q₂ sVec).card : ℝ)⁻¹ * ∑ q ∈ Q₂ sVec, ∑ msg : Fin (2 ^ C),
          ((μT.map (M sVec)) msg).toReal *
            |∑ t, ((conditionalSnd (μT.map fun t => (M sVec t, t)) msg) t).toReal *
              Ψ q (sVec q) t| := by
      rw [oneWayProtocolAdv_eq_sum_disc]
      simp only [oneWayDiscDist_eq_sum]
      have hu (q : {q : Fin m // q ∈ Q₂ sVec}) :
          (unifFinsetPMF (Q₂ sVec) hne q).toReal = ((Q₂ sVec).card : ℝ)⁻¹ :=
        unifFinsetPMF_toReal (Q₂ sVec) hne q
      simp_rw [hu, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort (Q₂ sVec)]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun msg _ => by ring
    rw [hadv_eq]
    set Sval := ∑ q ∈ Q₂ sVec, ∑ msg : Fin (2 ^ C), ((μT.map (M sVec)) msg).toReal *
      |∑ t, ((conditionalSnd (μT.map fun t => (M sVec t, t)) msg) t).toReal * Ψ q (sVec q) t|
    have hSval_nn : 0 ≤ Sval := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hcoeff :
        (1 - 10 * δ_err) * ((μSE sVec).toReal / probE₂) * ((Q₂ sVec).card : ℝ)⁻¹ ≤
          ((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹ := by
      have hcard_inv : (1 - 10 * δ_err) * ((Q₂ sVec).card : ℝ)⁻¹ ≤ (Q₁.card : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hQ₂_pos, mul_comm (Q₁.card : ℝ)⁻¹,
          ← div_eq_mul_inv, le_div_iff₀ hQ₁_pos]
        linarith [hQ₂_card sVec hsVec]
      have hprob_le : (μSE sVec).toReal / probE₂ ≤ (μSE sVec).toReal / (probE₂ * probG) := by
        have h1 : (μSE sVec).toReal / (probE₂ * probG) =
            ((μSE sVec).toReal / probE₂) * probG⁻¹ := by ring
        rw [h1]
        have hinv1 : 1 ≤ probG⁻¹ := (one_le_inv₀ hprobG_pos).mpr hprobG_le1
        have hnn : 0 ≤ (μSE sVec).toReal / probE₂ := div_nonneg ENNReal.toReal_nonneg hprobE₂_pos.le
        nlinarith
      calc (1 - 10 * δ_err) * ((μSE sVec).toReal / probE₂) * ((Q₂ sVec).card : ℝ)⁻¹
          = ((μSE sVec).toReal / probE₂) * ((1 - 10 * δ_err) * ((Q₂ sVec).card : ℝ)⁻¹) := by ring
        _ ≤ ((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹ :=
            mul_le_mul hprob_le hcard_inv
              (mul_nonneg (by linarith) (inv_nonneg.mpr hQ₂_pos.le))
              (div_nonneg ENNReal.toReal_nonneg (mul_pos hprobE₂_pos hprobG_pos).le)
    calc (1 - 2 * η) * ((1 - 10 * δ_err) * (((μSE sVec).toReal / probE₂) *
            (((Q₂ sVec).card : ℝ)⁻¹ * Sval)))
        = (1 - 2 * η) * (((1 - 10 * δ_err) * ((μSE sVec).toReal / probE₂) *
            ((Q₂ sVec).card : ℝ)⁻¹) * Sval) := by ring
      _ ≤ (1 - 2 * η) * ((((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹) * Sval) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hSval_nn) h12η
      _ = (1 - 2 * η) * (((μSE sVec).toReal / (probE₂ * probG)) * (Q₁.card : ℝ)⁻¹ * Sval) := by
          ring
  -- Step 2: Upper bound `Eadv ≤ termA + termB` via product-distribution triangle inequality.
  set termA : ℝ := ∑ w, ((νG.map W) w).toReal *
    (let μw := (conditionalSnd (νG.map fun ω => (W ω, ω)) w).map fun ω => (sVal ω, ω.2.1)
     l1Dist μw ((μw.map Prod.fst).bind fun s => (μw.map Prod.snd).map (s, ·)))
  set termB : ℝ := ∑ w, ((νG.map W) w).toReal *
    (let νw := conditionalSnd (νG.map fun ω => (W ω, ω)) w
     ∑ s, ((νw.map sVal) s).toReal *
       |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t|)
  have hEadv_le : Eadv ≤ termA + termB := by
    have hsplit : Eadv = ∑ w, ((νG.map W) w).toReal *
        (let μw := (conditionalSnd (νG.map fun ω => (W ω, ω)) w).map fun ω => (sVal ω, ω.2.1)
         ∑ s, ∑ t, (μw (s, t)).toReal * (boolSign w.2 * Ψ w.1.2 s t)) := by
      have hpart : Eadv = ∑ w, ∑ ω, if W ω = w then
          (νG ω).toReal * (boolSign w.2 * Ψ w.1.2 (sVal ω) ω.2.1) else 0 := by
        rw [Finset.sum_comm]
        dsimp only [Eadv]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (W ω)]
        · simp [W, Zq]
        · intro w _ hne; exact ite_eq_right (Ne.symm hne)
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpart]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hpm := prob_mul_expect_cond νG W (fun ω => (sVal ω, ω.2.1)) w
        (fun st => boolSign w.2 * Ψ w.1.2 st.1 st.2)
      rw [Fintype.sum_prod_type] at hpm
      exact hpm.symm
    rw [hsplit]
    dsimp only [termA, termB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set νw := conditionalSnd (νG.map fun ω => (W ω, ω)) w
    set μw := νw.map fun ω => (sVal ω, ω.2.1)
    have hfst : μw.map Prod.fst = νw.map sVal := by rw [PMF.map_comp]; rfl
    have hsnd : μw.map Prod.snd = νw.map fun ω => ω.2.1 := by rw [PMF.map_comp]; rfl
    have hpt (s : α) :
        ∑ t, (μw (s, t)).toReal * (boolSign w.2 * Ψ w.1.2 s t) ≤
          (∑ t, |(μw (s, t)).toReal -
            (((μw.map Prod.fst).bind fun s' => (μw.map Prod.snd).map (s', ·)) (s, t)).toReal|) +
          ((νw.map sVal) s).toReal *
            |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| := by
      have hfactor : ∑ t, (μw (s, t)).toReal * (boolSign w.2 * Ψ w.1.2 s t) =
          boolSign w.2 * ∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [hfactor]
      have hle_abs : boolSign w.2 * ∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t ≤
          |∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t| := by
        calc _ ≤ |boolSign w.2 * ∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t| := le_abs_self _
          _ = |boolSign w.2| * |∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t| := abs_mul _ _
          _ = |∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t| := by rw [abs_boolSign, one_mul]
      refine hle_abs.trans ?_
      have hdecomp : ∑ t, (μw (s, t)).toReal * Ψ w.1.2 s t =
          (∑ t, ((μw (s, t)).toReal -
            (((μw.map Prod.fst).bind fun s' => (μw.map Prod.snd).map (s', ·)) (s, t)).toReal) *
              Ψ w.1.2 s t) +
          ((νw.map sVal) s).toReal *
            (∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [bind_map_prodMk_apply, ENNReal.toReal_mul, hfst, hsnd]
        ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ t, ((μw (s, t)).toReal -
                (((μw.map Prod.fst).bind fun s' =>
                  (μw.map Prod.snd).map (s', ·)) (s, t)).toReal) * Ψ w.1.2 s t|
            ≤ ∑ t, |((μw (s, t)).toReal -
                (((μw.map Prod.fst).bind fun s' =>
                  (μw.map Prod.snd).map (s', ·)) (s, t)).toReal) * Ψ w.1.2 s t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t, |(μw (s, t)).toReal -
                (((μw.map Prod.fst).bind fun s' =>
                  (μw.map Prod.snd).map (s', ·)) (s, t)).toReal| :=
              Finset.sum_le_sum fun t _ => by
                rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) (hΨ w.1.2 s t)
      · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ∑ s, ∑ t, (μw (s, t)).toReal * (boolSign w.2 * Ψ w.1.2 s t)
        ≤ ∑ s, ((∑ t, |(μw (s, t)).toReal -
            (((μw.map Prod.fst).bind fun s' => (μw.map Prod.snd).map (s', ·)) (s, t)).toReal|) +
            ((νw.map sVal) s).toReal *
              |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t|) :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = l1Dist μw ((μw.map Prod.fst).bind fun s' => (μw.map Prod.snd).map (s', ·)) +
            ∑ s, ((νw.map sVal) s).toReal *
              |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| := by
          rw [Finset.sum_add_distrib, l1Dist_eq_sum, Fintype.sum_prod_type]
  -- Step 3: Bound `termA ≤ √(2 * (4 C / l + 25 √δ_err))` via Pinsker + `cl_low_correlation`.
  have htermA : termA ≤ Real.sqrt (2 * (4 * (C : ℝ) / (l : ℝ) + 25 * Real.sqrt δ_err)) := by
    have hpinsk := expect_l1Dist_cond_prod_le_sqrt_two_mul_condMutualInfo νG W sVal (fun ω => ω.2.1)
    have hcorr := cl_low_correlation hl1 hl4 μS μT Ψ M E₂ Q₂ hη0' hη1' hδ90 hE₂ hQ₂_sub hQ₂_card
    exact hpinsk.trans (Real.sqrt_le_sqrt (by linarith))
  -- Step 4: Lower bound `Pr_{νG}[Bcur = b | Zq = zq] ≥ η` via independence of `coin q`.
  have hBcur_ge_eta (zq : ZTuple m l C α × Fin m) (hz : (νG.map Zq) zq ≠ 0) (b : Bool) :
      η ≤ (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal := by
    have hpB_eq : ((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b =
        (νG.map W) (zq, b) / (νG.map Zq) zq := by
      rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun ω => ?_
      rw [conditionalSnd_map_prodMk_apply νG Zq hz ω, div_eq_mul_inv]
      by_cases h1 : zq = Zq ω <;> by_cases h2 : b = Bcur ω <;> simp [W, h1, h2, eq_comm]
    rw [hpB_eq, ENNReal.toReal_div, le_div_iff₀ (ENNReal.toReal_pos hz (PMF.apply_ne_top _ _))]
    have hη_le : ENNReal.ofReal η * (νG.map Zq) zq ≤ (νG.map W) (zq, b) := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.mul_sum]
      set q0 := zq.2
      let eC : (Fin m → Bool) ≃ Bool × ({c : Fin m // c ≠ q0} → Bool) :=
        { toFun := fun coin => (coin q0, fun c => coin c.1)
          invFun := fun p c => if h : c = q0 then p.1 else p.2 ⟨c, h⟩
          left_inv := fun coin => by
            funext c; dsimp only; split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨b0, f⟩ => Prod.ext (by simp) (funext fun c => by simp [c.2]) }
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun sVec _ => Finset.sum_le_sum fun t _ =>
        Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun j _ => ?_
      rw [← Equiv.sum_comp eC.symm, ← Equiv.sum_comp eC.symm, Fintype.sum_prod_type_right,
        Fintype.sum_prod_type_right]
      refine Finset.sum_le_sum fun f _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      -- If `zq = Zq` holds for either bit value of `coin q0`, then `ρ.1 j = q0` and `Zq` does not
      -- read `coin q0` (by injectivity of `ρ`), so `Zq` takes the same value for both bits!
      have hZq_indep (b₁ b₂ : Bool) (hZ : zq = Zq (sVec, t, ρ, j, eC.symm (b₁, f))) :
          Zq (sVec, t, ρ, j, eC.symm (b₂, f)) = zq := by
        have hq_eq : ρ.1 j = q0 := (Prod.mk.inj hZ).2.symm
        rw [hZ]
        dsimp only [Zq]
        rw [zVal_apply, zVal_apply]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (Prod.ext rfl (Prod.ext ?_ rfl))))) rfl
        funext a; simp only [bVal_apply]
        split_ifs with hlt
        · have hne : ρ.1 a ≠ q0 := fun heq => by
            have ha := ρ.2.1 (heq.trans hq_eq.symm)
            have : a.1 = j.1 := congrArg Fin.val ha
            omega
          have hc : eC.symm (b₂, f) (ρ.1 a) = eC.symm (b₁, f) (ρ.1 a) := by simp [eC, hne]
          rw [hc]
        · rfl
      have hνG_split (b₀ : Bool) :
          νG (sVec, t, ρ, j, eC.symm (b₀, f)) =
            bernoulliPMF η hη0' hη1' b₀ *
              (if sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec then
                μSE sVec * μT t * (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
                  (∏ c : {c : Fin m // c ≠ q0}, bernoulliPMF η hη0' hη1' (f c)) /
                  ν.toOuterMeasure {ω | ω.1 ∈ E₂} /
                  νE.toOuterMeasure {ω | gCurVal Q₂ ω = true}
              else 0) := by
        have hbern : iidBernoulli m η hη0' hη1' (eC.symm (b₀, f)) =
            bernoulliPMF η hη0' hη1' b₀ *
              ∏ c : {c : Fin m // c ≠ q0}, bernoulliPMF η hη0' hη1' (f c) := by
          have htop1 : iidBernoulli m η hη0' hη1' (eC.symm (b₀, f)) ≠ ⊤ := PMF.apply_ne_top _ _
          have htop2 : bernoulliPMF η hη0' hη1' b₀ *
              ∏ c : {c : Fin m // c ≠ q0}, bernoulliPMF η hη0' hη1' (f c) ≠ ⊤ :=
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (ENNReal.prod_ne_top fun c _ => PMF.apply_ne_top _ _)
          rw [← ENNReal.toReal_eq_toReal_iff' htop1 htop2, iidBernoulli_toReal,
            ENNReal.toReal_mul, ENNReal.toReal_prod, bernoulliPMF_toReal,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ q0)]
          congr 1
          · simp [eC]
          · symm
            refine Finset.prod_bij (fun c _ => c.1) ?_ ?_ ?_ ?_
            · intro c _; exact Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro c hc; exact ⟨⟨c, (Finset.mem_erase.mp hc).1⟩, Finset.mem_univ _, rfl⟩
            · intro c _; rw [bernoulliPMF_toReal]; simp [eC, c.2]
        by_cases h1 : sVec ∈ E₂ <;> by_cases h2 : ρ.1 j ∈ Q₂ sVec
        · have hGmem : (sVec, t, ρ, j, eC.symm (b₀, f)) ∈ {ω | gCurVal Q₂ ω = true} := by
            simp [gCurVal_eq_true_iff, qVal_apply, h2]
          have hEmem : (sVec, t, ρ, j, eC.symm (b₀, f)) ∈ {ω | ω.1 ∈ E₂} := h1
          rw [ite_eq_left ⟨h1, h2⟩]
          dsimp only [νG, νE]
          rw [pmf_filter_apply_of_mem _ hG_supp hGmem, pmf_filter_apply_of_mem _ hE₂_supp hEmem]
          dsimp only [ν]
          rw [combBasePMF_apply, hbern, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            div_eq_mul_inv]
          ring
        · have hGnot : (sVec, t, ρ, j, eC.symm (b₀, f)) ∉ {ω | gCurVal Q₂ ω = true} := by
            simp [gCurVal_eq_true_iff, qVal_apply, h2]
          rw [ite_eq_right (fun h => h2 h.2), mul_zero]
          exact pmf_filter_apply_of_notMem _ hG_supp hGnot
        · have hEnot : (sVec, t, ρ, j, eC.symm (b₀, f)) ∉ {ω | ω.1 ∈ E₂} := h1
          rw [ite_eq_right (fun h => h1 h.1), mul_zero]
          by_cases hGmem : (sVec, t, ρ, j, eC.symm (b₀, f)) ∈ {ω | gCurVal Q₂ ω = true}
          · dsimp only [νG, νE]
            rw [pmf_filter_apply_of_mem _ hG_supp hGmem,
              pmf_filter_apply_of_notMem _ hE₂_supp hEnot, ENNReal.zero_div]
          · exact pmf_filter_apply_of_notMem _ hG_supp hGmem
        · have hGnot : (sVec, t, ρ, j, eC.symm (b₀, f)) ∉ {ω | gCurVal Q₂ ω = true} := by
            simp [gCurVal_eq_true_iff, qVal_apply, h2]
          rw [ite_eq_right (fun h => h1 h.1), mul_zero]
          exact pmf_filter_apply_of_notMem _ hG_supp hGnot
      by_cases hZ : zq = Zq (sVec, t, ρ, j, eC.symm (false, f))
      · have hZt : zq = Zq (sVec, t, ρ, j, eC.symm (true, f)) :=
          (hZq_indep false true hZ).symm
        have hq_eq : ρ.1 j = q0 := (Prod.mk.inj hZ).2.symm
        set base : ℝ≥0∞ := if sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec then
          μSE sVec * μT t * (Fintype.card (SeqEmb m Q₁ l) : ℝ≥0∞)⁻¹ * (l : ℝ≥0∞)⁻¹ *
            (∏ c : {c : Fin m // c ≠ q0}, bernoulliPMF η hη0' hη1' (f c)) /
            ν.toOuterMeasure {ω | ω.1 ∈ E₂} /
            νE.toOuterMeasure {ω | gCurVal Q₂ ω = true} else 0
        have hlhs_eq :
            ENNReal.ofReal η * (if zq = Zq (sVec, t, ρ, j, eC.symm (true, f))
              then νG (sVec, t, ρ, j, eC.symm (true, f)) else 0) +
            ENNReal.ofReal η * (if zq = Zq (sVec, t, ρ, j, eC.symm (false, f))
              then νG (sVec, t, ρ, j, eC.symm (false, f)) else 0) =
            ENNReal.ofReal η * base := by
          rw [ite_eq_left hZt, ite_eq_left hZ, hνG_split true, hνG_split false, ← mul_add,
            ← add_mul]
          have hb1 : bernoulliPMF η hη0' hη1' true + bernoulliPMF η hη0' hη1' false = 1 := by
            have h := (bernoulliPMF η hη0' hη1').tsum_coe
            rwa [tsum_fintype, Fintype.sum_bool] at h
          rw [hb1, one_mul]
        have hB_t : Bcur (sVec, t, ρ, j, eC.symm (true, f)) =
            !(optGuess μT Ψ M sVec (M sVec t) q0) := by
          dsimp only [Bcur]; rw [bVal_apply, qVal_apply, hq_eq]; simp [eC]
        have hB_f : Bcur (sVec, t, ρ, j, eC.symm (false, f)) =
            optGuess μT Ψ M sVec (M sVec t) q0 := by
          dsimp only [Bcur]; rw [bVal_apply, qVal_apply, hq_eq]; simp [eC]
        have hbase_le : ENNReal.ofReal η * base ≤
            (if (zq, b) = W (sVec, t, ρ, j, eC.symm (true, f))
              then νG (sVec, t, ρ, j, eC.symm (true, f)) else 0) +
            (if (zq, b) = W (sVec, t, ρ, j, eC.symm (false, f))
              then νG (sVec, t, ρ, j, eC.symm (false, f)) else 0) := by
          by_cases hb : b = optGuess μT Ψ M sVec (M sVec t) q0
          · have hWf : (zq, b) = W (sVec, t, ρ, j, eC.symm (false, f)) :=
              Prod.ext hZ (hb.trans hB_f.symm)
            calc ENNReal.ofReal η * base
                ≤ bernoulliPMF η hη0' hη1' false * base := by
                  refine mul_le_mul' ?_ le_rfl
                  have h1 : (bernoulliPMF η hη0' hη1' false).toReal = 1 - η := by
                    rw [bernoulliPMF_toReal]; simp
                  have hle : η ≤ (bernoulliPMF η hη0' hη1' false).toReal := by linarith
                  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                  exact ENNReal.ofReal_le_ofReal hle
              _ = νG (sVec, t, ρ, j, eC.symm (false, f)) := (hνG_split false).symm
              _ = (if (zq, b) = W (sVec, t, ρ, j, eC.symm (false, f))
                    then νG (sVec, t, ρ, j, eC.symm (false, f)) else 0) := (ite_eq_left hWf).symm
              _ ≤ _ := le_add_self
          · have hb' : b = !(optGuess μT Ψ M sVec (M sVec t) q0) := by
              cases hb1 : b <;> cases hb2 : optGuess μT Ψ M sVec (M sVec t) q0 <;>
                simp [hb1, hb2] at hb ⊢
            have hWt : (zq, b) = W (sVec, t, ρ, j, eC.symm (true, f)) :=
              Prod.ext hZt (hb'.trans hB_t.symm)
            calc ENNReal.ofReal η * base
                ≤ bernoulliPMF η hη0' hη1' true * base := by
                  refine mul_le_mul' ?_ le_rfl
                  have h1 : (bernoulliPMF η hη0' hη1' true).toReal = η := by
                    rw [bernoulliPMF_toReal]; simp
                  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), h1]
              _ = νG (sVec, t, ρ, j, eC.symm (true, f)) := (hνG_split true).symm
              _ = (if (zq, b) = W (sVec, t, ρ, j, eC.symm (true, f))
                    then νG (sVec, t, ρ, j, eC.symm (true, f)) else 0) := (ite_eq_left hWt).symm
              _ ≤ _ := le_self_add
        exact (by convert hlhs_eq : _ = ENNReal.ofReal η * base).le.trans
          (hbase_le.trans (by convert le_rfl))
      · have hZt : zq ≠ Zq (sVec, t, ρ, j, eC.symm (true, f)) :=
          fun h => hZ (hZq_indep true false h).symm
        rw [ite_eq_right hZt, ite_eq_right hZ, mul_zero, add_zero]
        exact bot_le
    have hto := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hη_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0'] at hto
  -- Step 5: Bound `termB ≤ 2 * (5 √((C + l)/|Q₁|) + 100 δ_err) + η⁻¹ * δ_hard`.
  have htermB :
      termB ≤ 2 * (5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 100 * δ_err) +
        η⁻¹ * δ_hard := by
    have hrect (zq : ZTuple m l C α × Fin m) (b : Bool) (hwb : (νG.map W) (zq, b) ≠ 0) :
        ((νG.map W) (zq, b)).toReal *
          (let νw := conditionalSnd (νG.map fun ω => (W ω, ω)) (zq, b)
           ∑ s, ((νw.map sVal) s).toReal *
             |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ zq.2 s t|) ≤
        ((νG.map Zq) zq).toReal *
          l1Dist ((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map sVal) μS +
        η⁻¹ * (((νG.map W) (zq, b)).toReal *
          ∑ s, (μS s).toReal *
            |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) (zq, b)).map
              fun ω => ω.2.1) t).toReal * Ψ zq.2 s t|) := by
      have hz : (νG.map Zq) zq ≠ 0 := by
        intro h0
        have hle : (νG.map W) (zq, b) ≤ (νG.map Zq) zq := by
          have : νG.map Zq = (νG.map W).map Prod.fst := by rw [PMF.map_comp]; rfl
          rw [this]; exact le_map_apply _ Prod.fst (zq, b)
        exact hwb (le_antisymm (h0 ▸ hle) bot_le)
      have hcl := cl_one_way_to_rectangle νG Zq Bcur sVal (fun ω => ω.2.1) μS (Ψ zq.2) (hΨ zq.2)
        hwb (le_refl _) (le_refl _)
      have hpB_eq : ((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b =
          (νG.map W) (zq, b) / (νG.map Zq) zq := by
        rw [PMF.map_apply, PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun ω => ?_
        rw [conditionalSnd_map_prodMk_apply νG Zq hz ω, div_eq_mul_inv]
        by_cases h1 : zq = Zq ω <;> by_cases h2 : b = Bcur ω <;> simp [W, h1, h2, eq_comm]
      have hpB_ge := hBcur_ge_eta zq hz b
      have hpB_pos : 0 < (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal :=
        lt_of_lt_of_le hη0 hpB_ge
      have hratio_eq : ((νG.map W) (zq, b)).toReal /
            (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal =
          ((νG.map Zq) zq).toReal := by
        rw [hpB_eq, ENNReal.toReal_div]
        have hw_pos : 0 < ((νG.map W) (zq, b)).toReal :=
          ENNReal.toReal_pos hwb (PMF.apply_ne_top _ _)
        have hz_pos : 0 < ((νG.map Zq) zq).toReal :=
          ENNReal.toReal_pos hz (PMF.apply_ne_top _ _)
        field_simp
      set D1 := l1Dist ((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map sVal) μS
      set D2 := ∑ s, (μS s).toReal *
        |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) (zq, b)).map
          fun ω => ω.2.1) t).toReal * Ψ zq.2 s t|
      have hD2_nn : 0 ≤ D2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
      have hinv_le : (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal⁻¹ ≤
          η⁻¹ := inv_anti₀ hη0 hpB_ge
      calc ((νG.map W) (zq, b)).toReal * _
          ≤ ((νG.map W) (zq, b)).toReal *
              ((D2 + D1) /
                (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal) :=
            mul_le_mul_of_nonneg_left hcl ENNReal.toReal_nonneg
        _ = (((νG.map W) (zq, b)).toReal /
              (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal) * D1 +
            (((conditionalSnd (νG.map fun ω => (Zq ω, ω)) zq).map Bcur) b).toReal⁻¹ *
              (((νG.map W) (zq, b)).toReal * D2) := by ring
        _ ≤ ((νG.map Zq) zq).toReal * D1 + η⁻¹ * (((νG.map W) (zq, b)).toReal * D2) := by
            rw [hratio_eq]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv_le
              (mul_nonneg ENNReal.toReal_nonneg hD2_nn))
    have hB_split : termB ≤
        (2 * ∑ zq, ((νG.map Zq) zq).toReal *
          l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS) +
        η⁻¹ * ∑ w, ((νG.map W) w).toReal *
          ∑ s, (μS s).toReal *
            |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
              fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| := by
      dsimp only [termB]
      rw [Fintype.sum_prod_type]
      have h1 : ∑ zq, ∑ b : Bool, ((νG.map W) (zq, b)).toReal *
            (let νw := conditionalSnd (νG.map fun ω => (W ω, ω)) (zq, b)
             ∑ s, ((νw.map sVal) s).toReal *
               |∑ t, ((νw.map fun ω => ω.2.1) t).toReal * Ψ zq.2 s t|) ≤
          ∑ zq, ∑ b : Bool,
            (((νG.map Zq) zq).toReal *
              l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS +
            η⁻¹ * (((νG.map W) (zq, b)).toReal *
              ∑ s, (μS s).toReal *
                |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) (zq, b)).map
                  fun ω => ω.2.1) t).toReal * Ψ zq.2 s t|)) := by
        refine Finset.sum_le_sum fun zq _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hwb : (νG.map W) (zq, b) = 0
        · simp only [hwb, ENNReal.toReal_zero, zero_mul, mul_zero, add_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (l1Dist_nonneg _ _)
        · have hz : (νG.map Zq) zq ≠ 0 := by
            intro h0
            have hle : (νG.map W) (zq, b) ≤ (νG.map Zq) zq := by
              have : νG.map Zq = (νG.map W).map Prod.fst := by rw [PMF.map_comp]; rfl
              rw [this]; exact le_map_apply _ Prod.fst (zq, b)
            exact hwb (le_antisymm (h0 ▸ hle) bot_le)
          have hcm := conditionalSnd_map_prodMk_map νG Zq sVal hz
          rw [← hcm]
          exact hrect zq b hwb
      refine h1.trans_eq ?_
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun zq _ => by rw [Fintype.sum_bool]; ring
      · congr 1
        symm
        rw [Fintype.sum_prod_type]
    have hB1 : ∑ zq, ((νG.map Zq) zq).toReal *
        l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS ≤
        5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 100 * δ_err :=
      cl_s_l_1 hl1 hl4 μS μT Ψ M E₂ Q₂ hη0' hη1' hδ90 hE₂ hQ₂_sub hQ₂_card
    -- Bound the second sum by `δ_hard` via Jensen revealing `K = (sVec, ρ, j, coin, M sVec t)`.
    have hB2 : ∑ w, ((νG.map W) w).toReal *
        ∑ s, (μS s).toReal *
          |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
            fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| ≤ δ_hard := by
      let K (ω : CombOmega m Q₁ l α τ) :
          ((Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool)) × Fin (2 ^ C) :=
        ((ω.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2), M ω.1 ω.2.1)
      let detW : (((Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool)) × Fin (2 ^ C)) →
          (ZTuple m l C α × Fin m) × Bool :=
        fun ⟨⟨sVec, ρ, j, coin⟩, msg⟩ =>
          (((msg, j,
              fun a => if a.1 < j.1 then some (ρ.1 a) else none,
              fun a => if a.1 < j.1 then some (decide (ρ.1 a ∈ Q₂ sVec)) else none,
              fun a => if a.1 < j.1 then
                some (xor (optGuess μT Ψ M sVec msg (ρ.1 a)) (coin (ρ.1 a))) else none,
              fun a => if a.1 < j.1 then some (sVec (ρ.1 a)) else none),
            ρ.1 j),
           xor (optGuess μT Ψ M sVec msg (ρ.1 j)) (coin (ρ.1 j)))
      have hW_eq (ω : CombOmega m Q₁ l α τ) : W ω = detW (K ω) := rfl
      have hswap : ∑ w, ((νG.map W) w).toReal *
            ∑ s, (μS s).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
                fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| =
          ∑ s, (μS s).toReal *
            ∑ w, ((νG.map W) w).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
                fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring
      have hjens : ∑ s, (μS s).toReal *
            ∑ w, ((νG.map W) w).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
                fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| ≤
          ∑ s, (μS s).toReal *
            ∑ k, ((νG.map K) k).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (K ω, ω)) k).map
                fun ω => ω.2.1) t).toReal * Ψ (detW k).1.2 s t| :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (expect_abs_cond_le_of_factor νG K W detW hW_eq (fun ω => ω.2.1)
            (fun w t => Ψ w.1.2 s t)) ENNReal.toReal_nonneg
      rw [hswap]
      refine hjens.trans ?_
      -- Collapse the outer sum over `u = (sVec, ρ, j, coin)` and match `oneWayProtocolAdv`.
      let U (ω : CombOmega m Q₁ l α τ) :
          (Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool) :=
        (ω.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
      have hK_eval (u : (Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool))
          (msg : Fin (2 ^ C)) (s : α) :
          ((νG.map K) (u, msg)).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (K ω, ω)) (u, msg)).map
                fun ω => ω.2.1) t).toReal * Ψ (detW (u, msg)).1.2 s t| =
            ((νG.map U) u).toReal * ((μT.map (M u.1)) msg).toReal *
              |∑ t, ((conditionalSnd (μT.map fun t => (M u.1 t, t)) msg) t).toReal *
                Ψ (u.2.1.1 u.2.2.1) s t| := by
        rcases u with ⟨sVec, ρ, j, coin⟩
        have hLHS := prob_mul_expect_cond νG K (fun ω => ω.2.1) ((sVec, ρ, j, coin), msg)
          (Ψ (ρ.1 j) s)
        have hRHS := prob_mul_expect_cond μT (M sVec) id msg (Ψ (ρ.1 j) s)
        have hid : (conditionalSnd (μT.map fun t => (M sVec t, t)) msg).map id =
            conditionalSnd (μT.map fun t => (M sVec t, t)) msg := PMF.map_id _
        rw [hid] at hRHS
        rw [← abs_of_nonneg (ENNReal.toReal_nonneg :
              0 ≤ ((νG.map K) ((sVec, ρ, j, coin), msg)).toReal), ← abs_mul]
        change |((νG.map K) ((sVec, ρ, j, coin), msg)).toReal * _| = _
        rw [hLHS, mul_assoc,
          ← abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ ((μT.map (M sVec)) msg).toReal), ← abs_mul,
          hRHS, ← abs_of_nonneg (ENNReal.toReal_nonneg :
            0 ≤ ((νG.map U) (sVec, ρ, j, coin)).toReal), ← abs_mul]
        congr 1
        have hU_eq : ((νG.map U) (sVec, ρ, j, coin)).toReal =
            if sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec then
              ((μSE sVec).toReal / (probE₂ * probG)) *
                (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                (iidBernoulli m η hη0' hη1' coin).toReal
            else 0 := by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single sVec]
          · have hinner : ∀ t : τ,
                ∑ ρ', ∑ j', ∑ coin', (if (sVec, ρ, j, coin) = U (sVec, t, ρ', j', coin')
                  then νG (sVec, t, ρ', j', coin') else 0).toReal =
                (νG (sVec, t, ρ, j, coin)).toReal := fun t => by
              rw [Finset.sum_eq_single ρ]
              · rw [Finset.sum_eq_single j]
                · rw [Finset.sum_eq_single coin]
                  · simp [U]
                  · intro c' _ hne
                    have : (sVec, ρ, j, coin) ≠ U (sVec, t, ρ, j, c') := fun h =>
                      hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2.symm
                    simp [this]
                  · intro h; exact absurd (Finset.mem_univ coin) h
                · intro j' _ hne
                  exact Finset.sum_eq_zero fun c' _ => by
                    have : (sVec, ρ, j, coin) ≠ U (sVec, t, ρ, j', c') := fun h =>
                      hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
                    simp [this]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro ρ' _ hne
                exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun c' _ => by
                  have : (sVec, ρ, j, coin) ≠ U (sVec, t, ρ', j', c') := fun h =>
                    hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
                  simp [this]
              · intro h; exact absurd (Finset.mem_univ ρ) h
            rw [Finset.sum_congr rfl fun t _ => by convert hinner t]
            by_cases hcond : sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec
            · rw [ite_eq_left hcond]
              have ht (t : τ) : (νG (sVec, t, ρ, j, coin)).toReal =
                  (((μSE sVec).toReal / (probE₂ * probG)) *
                    (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                    (iidBernoulli m η hη0' hη1' coin).toReal) * (μT t).toReal := by
                have hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true} := by
                  simp [gCurVal_eq_true_iff, qVal_apply, hcond.2]
                have hEmem : (sVec, t, ρ, j, coin) ∈ {ω | ω.1 ∈ E₂} := hcond.1
                dsimp only [νG, νE]
                rw [pmf_filter_apply_of_mem _ hG_supp hGmem,
                  pmf_filter_apply_of_mem _ hE₂_supp hEmem,
                  ENNReal.toReal_div, ENNReal.toReal_div, hprobE₂_eq]
                rw [combBasePMF_apply]
                simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
                change (((μSE sVec).toReal * (μT t).toReal *
                  (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                  (iidBernoulli m η hη0' hη1' coin).toReal) / probE₂) / probG = _
                ring
              simp_rw [ht, ← Finset.mul_sum, sum_toReal, mul_one]
            · rw [ite_eq_right hcond]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases h2 : ρ.1 j ∈ Q₂ sVec
              · have h1 : sVec ∉ E₂ := fun h => hcond ⟨h, h2⟩
                have hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true} := by
                  simp [gCurVal_eq_true_iff, qVal_apply, h2]
                dsimp only [νG, νE]
                rw [pmf_filter_apply_of_mem _ hG_supp hGmem,
                  pmf_filter_apply_of_notMem _ hE₂_supp h1, ENNReal.zero_div, ENNReal.toReal_zero]
              · have hGnot : (sVec, t, ρ, j, coin) ∉ {ω | gCurVal Q₂ ω = true} := by
                  simp [gCurVal_eq_true_iff, qVal_apply, h2]
                dsimp only [νG]
                rw [pmf_filter_apply_of_notMem _ hG_supp hGnot, ENNReal.toReal_zero]
          · intro s' _ hne
            exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ρ' _ =>
              Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun c' _ => by
                have : (sVec, ρ, j, coin) ≠ U (s', t, ρ', j', c') := fun h =>
                  hne (Prod.mk.inj h).1.symm
                simp [this]
          · intro h; exact absurd (Finset.mem_univ sVec) h
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single sVec]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single ρ]
          · rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single coin]
              · rw [hU_eq]
                by_cases hm : M sVec t = msg
                · have hK : K (sVec, t, ρ, j, coin) = ((sVec, ρ, j, coin), msg) :=
                    Prod.ext rfl hm
                  rw [ite_eq_left hK, ite_eq_left hm]
                  by_cases hcond : sVec ∈ E₂ ∧ ρ.1 j ∈ Q₂ sVec
                  · rw [ite_eq_left hcond]
                    have hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true} := by
                      simp [gCurVal_eq_true_iff, qVal_apply, hcond.2]
                    have hEmem : (sVec, t, ρ, j, coin) ∈ {ω | ω.1 ∈ E₂} := hcond.1
                    dsimp only [νG, νE]
                    rw [pmf_filter_apply_of_mem _ hG_supp hGmem,
                      pmf_filter_apply_of_mem _ hE₂_supp hEmem,
                      ENNReal.toReal_div, ENNReal.toReal_div, hprobE₂_eq]
                    rw [combBasePMF_apply]
                    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
                    change ((((μSE sVec).toReal * (μT t).toReal *
                      (Fintype.card (SeqEmb m Q₁ l) : ℝ)⁻¹ * (l : ℝ)⁻¹ *
                      (iidBernoulli m η hη0' hη1' coin).toReal) / probE₂) / probG) *
                      Ψ (ρ.1 j) s t = _
                    dsimp only [id]
                    ring
                  · rw [ite_eq_right hcond, zero_mul]
                    by_cases h2 : ρ.1 j ∈ Q₂ sVec
                    · have h1 : sVec ∉ E₂ := fun h => hcond ⟨h, h2⟩
                      have hGmem : (sVec, t, ρ, j, coin) ∈ {ω | gCurVal Q₂ ω = true} := by
                        simp [gCurVal_eq_true_iff, qVal_apply, h2]
                      dsimp only [νG, νE]
                      rw [pmf_filter_apply_of_mem _ hG_supp hGmem,
                        pmf_filter_apply_of_notMem _ hE₂_supp h1, ENNReal.zero_div,
                        ENNReal.toReal_zero, zero_mul]
                    · have hGnot : (sVec, t, ρ, j, coin) ∉ {ω | gCurVal Q₂ ω = true} := by
                        simp [gCurVal_eq_true_iff, qVal_apply, h2]
                      dsimp only [νG]
                      rw [pmf_filter_apply_of_notMem _ hG_supp hGnot, ENNReal.toReal_zero,
                        zero_mul]
                · rw [ite_eq_right (fun h => hm (Prod.mk.inj h).2), ite_eq_right hm, mul_zero]
              · intro c' _ hne
                have : K (sVec, t, ρ, j, c') ≠ ((sVec, ρ, j, coin), msg) := fun h =>
                  hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2).2
                simp [this]
              · intro h; exact absurd (Finset.mem_univ coin) h
            · intro j' _ hne
              exact Finset.sum_eq_zero fun c' _ => by
                have : K (sVec, t, ρ, j', c') ≠ ((sVec, ρ, j, coin), msg) := fun h =>
                  hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2).1
                simp [this]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro ρ' _ hne
            exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun c' _ => by
              have : K (sVec, t, ρ', j', c') ≠ ((sVec, ρ, j, coin), msg) := fun h =>
                hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1
              simp [this]
          · intro h; exact absurd (Finset.mem_univ ρ) h
        · intro s' _ hne
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun ρ' _ =>
            Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun c' _ => by
              have : K (s', t, ρ', j', c') ≠ ((sVec, ρ, j, coin), msg) := fun h =>
                hne (Prod.mk.inj (Prod.mk.inj h).1).1
              simp [this]
        · intro h; exact absurd (Finset.mem_univ sVec) h
      have hreorg :
          ∑ s, (μS s).toReal *
              ∑ k, ((νG.map K) k).toReal *
                |∑ t, (((conditionalSnd (νG.map fun ω => (K ω, ω)) k).map
                  fun ω => ω.2.1) t).toReal * Ψ (detW k).1.2 s t| =
            ∑ u : (Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool),
              ((νG.map U) u).toReal * oneWayProtocolAdv (Ψ (u.2.1.1 u.2.2.1)) μS μT (M u.1) := by
        simp_rw [Fintype.sum_prod_type (f := fun k => ((νG.map K) k).toReal * _), hK_eval]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [oneWayProtocolAdv_eq_sum_disc]
        simp only [oneWayDiscDist_eq_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun msg _ => by ring
      rw [hreorg]
      calc ∑ u : (Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool),
              ((νG.map U) u).toReal * oneWayProtocolAdv (Ψ (u.2.1.1 u.2.2.1)) μS μT (M u.1)
          ≤ ∑ u : (Fin m → α) × SeqEmb m Q₁ l × Fin l × (Fin m → Bool),
              ((νG.map U) u).toReal * δ_hard :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
              ((oneWayProtocolAdv_le_oneWayDiscBound _ _ _ _ (by simp)).trans
                (hhard (u.2.1.1 u.2.2.1) (u.2.1.2.2 u.2.2.1))) ENNReal.toReal_nonneg
        _ = δ_hard := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    have hη_inv_nn : 0 ≤ η⁻¹ := inv_nonneg.mpr hη0.le
    calc termB
        ≤ (2 * ∑ zq, ((νG.map Zq) zq).toReal *
            l1Dist (conditionalSnd (νG.map fun ω => (Zq ω, sVal ω)) zq) μS) +
          η⁻¹ * ∑ w, ((νG.map W) w).toReal *
            ∑ s, (μS s).toReal *
              |∑ t, (((conditionalSnd (νG.map fun ω => (W ω, ω)) w).map
                fun ω => ω.2.1) t).toReal * Ψ w.1.2 s t| := hB_split
      _ ≤ 2 * (5 * Real.sqrt (((C : ℝ) + (l : ℝ)) / (Q₁.card : ℝ)) + 100 * δ_err) +
          η⁻¹ * δ_hard :=
          add_le_add (mul_le_mul_of_nonneg_left hB1 (by norm_num))
            (mul_le_mul_of_nonneg_left hB2 hη_inv_nn)
  linarith

end Papers.arxiv_2510_17717
