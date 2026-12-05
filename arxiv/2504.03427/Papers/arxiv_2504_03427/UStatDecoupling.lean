module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic

import PaperLib.Probability.Concentration.MomentEfronStein
import PaperLib.Statistics.Asymptotic.UStatisticMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Permutation Decoupling and Moment Bounds for Nonnegative Independent Sums

This module proves Hoeffding permutation-averaging decoupling for squared $U$-statistics and the
$L^p$ moment inequality for sums of independent nonnegative bounded random variables via the moment
Efron--Stein inequality.

## Main declarations

- `uStat_sq_decoupling`: permutation-averaging decoupling of squared $U$-statistics into
  independent block sums ($p \ge 2$).
- `nonneg_sum_rpow_moment_bound`: moment inequality for sums of independent nonnegative bounded
  random variables ($p \ge 2$).

## Source correspondence

Formalizes the decoupling and nonnegative-sum moment steps in the proof of Proposition
`\ref{Prop:conc:U:statistic}` in Section `\label{section:variance}` of `arXiv:2504.03427v1`.

-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_03427

private lemma integral_comp_mp {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {ν₁ : Measure Ω₁} {ν₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f ν₁ ν₂)
    {G : Ω₂ → ℝ} (hG : Measurable G) :
    ∫ x, G (f x) ∂ν₁ = ∫ y, G y ∂ν₂ := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hG.aestronglyMeasurable)]

/-! ### 4. Hoeffding Permutation Decoupling for Squared $U$-Statistics -/

section Decoupling

private def blockIndexEmb {d m n : ℕ} (hmd : m * d ≤ n) : Fin m × Fin d ↪ Fin n where
  toFun q := ⟨q.1.1 * d + q.2.1, by
    calc q.1.1 * d + q.2.1 < q.1.1 * d + d := Nat.add_lt_add_left q.2.2 _
      _ = (q.1.1 + 1) * d := (Nat.succ_mul q.1.1 d).symm
      _ ≤ m * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt q.1.2)
      _ ≤ n := hmd⟩
  inj' q₁ q₂ hEq := by
    have hv : q₁.1.1 * d + q₁.2.1 = q₂.1.1 * d + q₂.2.1 := congrArg Fin.val hEq
    have hd_pos : 0 < d := Nat.zero_lt_of_lt q₁.2.2
    have hdiv1 : (q₁.1.1 * d + q₁.2.1) / d = q₁.1.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt q₁.2.2, add_zero]
    have hdiv2 : (q₂.1.1 * d + q₂.2.1) / d = q₂.1.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt q₂.2.2, add_zero]
    have hk : q₁.1.1 = q₂.1.1 := by rw [← hdiv1, hv, hdiv2]
    exact Prod.ext (Fin.ext hk) (Fin.ext (by rw [hk] at hv; exact Nat.add_left_cancel hv))

private lemma perm_average_eq_orderedUStatistic {α : Type*} {d n : ℕ} (hdn : d ≤ n)
    (F : (Fin d → α) → ℝ) (x : Fin n → α) (e₀ : Fin d ↪ Fin n) :
    ((n.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin n), F (x ∘ π ∘ e₀) =
      ProbabilityTheory.orderedUStatistic F x := by
  classical
  let act : Equiv.Perm (Fin n) → (Fin d ↪ Fin n) := fun π ↦ e₀.trans π.toEmbedding
  let P : Fin n → Prop := fun j ↦ j ∉ Set.range e₀
  have hcard_compl : Fintype.card (Subtype P) = n - d := by
    dsimp only [P]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective e₀.injective,
      Fintype.card_fin]
  have hstab : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ i, τ (e₀ i) = e₀ i).card =
      (n - d).factorial := by
    rw [← Fintype.card_coe, ← hcard_compl, ← Fintype.card_perm]
    refine Fintype.card_congr
      { toFun := fun τ ↦ τ.1.subtypePerm fun j ↦ by
          have hτ := (Finset.mem_filter.mp τ.2).2
          exact ⟨fun hj ⟨i, hi⟩ ↦ hj ⟨i, by rw [← hi, hτ i]⟩,
            fun hj ⟨i, hi⟩ ↦ hj ⟨i, τ.1.injective (by rw [hτ i, hi])⟩⟩
        invFun := fun γ ↦ ⟨Equiv.Perm.ofSubtype γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ Equiv.Perm.ofSubtype_apply_of_not_mem γ (by simp [P])⟩⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by
          by_cases hj : P j
          · exact Equiv.Perm.ofSubtype_apply_of_mem _ hj
          · dsimp only [P] at hj; push Not at hj; obtain ⟨i, rfl⟩ := hj
            exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [P])).trans
              ((Finset.mem_filter.mp hτ).2 i).symm)
        right_inv := fun γ ↦ by ext ⟨j, hj⟩; simp }
  have hfib : ∀ e : Fin d ↪ Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ act π = e).card = (n - d).factorial := by
    intro e
    obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    rw [← hstab]
    refine Finset.card_bij (fun π _ ↦ σ₀⁻¹ * π) (fun π hπ ↦ ?_) (fun _ _ _ _ ↦ mul_left_cancel)
      (fun τ hτ ↦ ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun i ↦ by
        change (σ₀ * τ) (e₀ i) = e i
        rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2 i, hσ₀ i]⟩, by simp⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    have h1 : π (e₀ i) = e i := DFunLike.congr_fun (Finset.mem_filter.mp hπ).2 i
    rw [Equiv.Perm.mul_apply, h1, ← hσ₀ i]
    exact σ₀.symm_apply_apply (e₀ i)
  have hsum_act : ∑ π : Equiv.Perm (Fin n), F (x ∘ π ∘ e₀) =
      ((n - d).factorial : ℝ) * ∑ e : Fin d ↪ Fin n, F (x ∘ e) := by
    change ∑ π : Equiv.Perm (Fin n), F (x ∘ act π) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := act) (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2], Finset.sum_const,
      hfib e, nsmul_eq_mul]
  have hcard_emb : Fintype.card (Fin d ↪ Fin n) * (n - d).factorial = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_div hdn]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n d))
  have hsub_ne : ((n - d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hemb_ne : ((Fintype.card (Fin d ↪ Fin n) : ℕ) : ℝ) ≠ 0 := fun h0 ↦ hn_ne <| by
    have : ((Fintype.card (Fin d ↪ Fin n) * (n - d).factorial : ℕ) : ℝ) = 0 := by
      push_cast; rw [h0, zero_mul]
    rwa [hcard_emb] at this
  rw [ProbabilityTheory.orderedUStatistic_def, smul_eq_mul, hsum_act, ← mul_assoc]
  congr 1
  have hcast : ((Fintype.card (Fin d ↪ Fin n) : ℕ) : ℝ) * ((n - d).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hcard_emb
  rw [← hcast]; field_simp [hemb_ne, hsub_ne]

private lemma perm_avg_block_eq_uStat {α : Type*} {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {F : (Fin d → α) → ℝ} (hF_sym : ProbabilityTheory.IsSymmetricKernel F) (x : Fin n → α) :
    ((n.choose d : ℝ)⁻¹) * (∑ e : Fin d ↪o Fin n, F (x ∘ e)) =
      ((n.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin n),
          (((n / d : ℕ) : ℝ)⁻¹) *
            ∑ k : Fin (n / d),
              F (fun r : Fin d ↦
                x (σ (blockIndexEmb (Nat.div_mul_le_self n d) (k, r)))) := by
  let m : ℕ := n / d
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hdn hd).ne'
  let B : Fin m → (Fin d ↪ Fin n) := fun k ↦
    ⟨fun r ↦ blockIndexEmb (Nat.div_mul_le_self n d) (k, r), fun _ _ hEq ↦
      congrArg Prod.snd ((blockIndexEmb (Nat.div_mul_le_self n d)).injective hEq)⟩
  change ProbabilityTheory.empiricalUStat d F x = _
  rw [ProbabilityTheory.empiricalUStat_eq_orderedUStatistic hF_sym x]
  have hblk : ∀ k : Fin m,
      ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), F (fun r ↦ x (σ (B k r))) =
        ProbabilityTheory.orderedUStatistic F x :=
    fun k ↦ perm_average_eq_orderedUStatistic hdn F x (B k)
  have hswap : ((n.factorial : ℝ)⁻¹) *
      (∑ σ : Equiv.Perm (Fin n), ((m : ℝ)⁻¹) * ∑ k : Fin m, F (fun r ↦ x (σ (B k r)))) =
      ((m : ℝ)⁻¹) * ∑ k : Fin m,
        (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), F (fun r ↦ x (σ (B k r)))) := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]; ring
  change ProbabilityTheory.orderedUStatistic F x =
    ((n.factorial : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin n), ((m : ℝ)⁻¹) * ∑ k : Fin m, F (fun r ↦ x (σ (B k r)))
  rw [hswap]
  simp_rw [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne]

/-- **Hoeffding Permutation Decoupling for Squared $U$-Statistics**: for $1 \le d \le n$,
block count $m = n / d$, a bounded measurable symmetric kernel $g : (\mathrm{Fin}\,d \to \alpha)
\to \mathbb{R}$, and $p \ge 2$, the $L^{p/2}$-norm root of the averaged squared $U$-statistic is at
most $m^{-1/2}$ times the corresponding block-sum moment over $m$ independent $\mu^{\otimes d}$
blocks. -/
theorem uStat_sq_decoupling {α : Type*} [MeasurableSpace α] {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ n) {μ : Measure α} [IsProbabilityMeasure μ] {g : (Fin d → α) → ℝ}
    (hg_sym : ProbabilityTheory.IsSymmetricKernel g)
    (hg_meas : Measurable g) (hbdd : ∃ M, ∀ z, |g z| ≤ M)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫ x : Fin n → α,
        (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2)
        ∂(Measure.pi fun _ ↦ μ)) ^ (1 / p) ≤
      ((n / d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (∫ y : Fin (n / d) → (Fin d → α),
          (∑ k : Fin (n / d), (g (y k)) ^ 2) ^ (p / 2)
          ∂(Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ)) ^ (1 / p) := by
  classical
  obtain ⟨M, hM⟩ := hbdd
  let m : ℕ := n / d
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hdn hd)
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ p / 2 := by linarith
  let Pn : Measure (Fin n → α) := Measure.pi fun _ ↦ μ
  let Pm : Measure (Fin m → (Fin d → α)) := Measure.pi fun _ ↦ Measure.pi fun _ ↦ μ
  have hgsq_sym : ProbabilityTheory.IsSymmetricKernel (fun z : Fin d → α ↦ (g z) ^ 2) :=
    fun σ z ↦ by dsimp only; rw [hg_sym σ z]
  let blockSum : (Fin n → α) → ℝ := fun z ↦
    ∑ k : Fin m, (g (fun r : Fin d ↦ z (blockIndexEmb (Nat.div_mul_le_self n d) (k, r)))) ^ 2
  have hblockSum_nn : ∀ z, 0 ≤ blockSum z := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hblockSum_meas : Measurable blockSum := Finset.measurable_sum _ fun k _ ↦
    (hg_meas.comp (measurable_pi_iff.mpr fun r ↦
      measurable_pi_apply (blockIndexEmb (Nat.div_mul_le_self n d) (k, r)))).pow_const 2
  have hblockSum_le : ∀ z, blockSum z ≤ (m : ℝ) * M ^ 2 := fun z ↦
    (Finset.sum_le_sum (g := fun _ ↦ M ^ 2) fun _ _ ↦ by
      rw [← sq_abs (g _), ← sq_abs M]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM _).trans (le_abs_self M)) 2).trans_eq
      (by simp [Finset.sum_const])
  have hpt : ∀ x : Fin n → α,
      (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ≤
        ((m : ℝ)⁻¹) ^ (p / 2) *
          (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), (blockSum (x ∘ σ)) ^ (p / 2)) :=
    fun x ↦ by
      rw [perm_avg_block_eq_uStat hd hdn hgsq_sym x]
      have hw : ∑ _ : Equiv.Perm (Fin n), ((n.factorial : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
        (fun _ : Equiv.Perm (Fin n) ↦ ((n.factorial : ℝ)⁻¹))
        (fun σ : Equiv.Perm (Fin n) ↦ ((m : ℝ)⁻¹) * blockSum (x ∘ σ))
        (fun _ _ ↦ by positivity) hw
        (fun _ _ ↦ mul_nonneg (by positivity) (hblockSum_nn _)) hq1
      rw [← Finset.mul_sum] at hj
      refine hj.trans_eq ?_
      simp_rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹) (hblockSum_nn _)]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hLHS_meas : Measurable (fun x : Fin n → α ↦
      (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2)) :=
    (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦
      (hg_meas.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r))).pow_const 2)
      ).pow_const (p / 2)
  have hLHS_int : Integrable (fun x : Fin n → α ↦
      (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2)) Pn := by
    refine Integrable.of_bound hLHS_meas.aestronglyMeasurable ((M ^ 2) ^ (p / 2))
      (ae_of_all _ fun x ↦ ?_)
    have hnn : 0 ≤ ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
    refine Real.rpow_le_rpow hnn ?_ (by positivity)
    have hsum_le : (∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ≤ (n.choose d : ℝ) * M ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ M ^ 2) fun _ _ ↦ by
        rw [← sq_abs (g _), ← sq_abs M]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hM _).trans (le_abs_self M)) 2).trans_eq
        (by simp [Finset.sum_const])
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne') _)
  have hσ_int : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → α ↦ (blockSum (x ∘ σ)) ^ (p / 2)) Pn := fun σ ↦
    Integrable.of_bound
      ((hblockSum_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))).pow_const _
        ).aestronglyMeasurable (((m : ℝ) * M ^ 2) ^ (p / 2)) (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hblockSum_nn _) _)]
          exact Real.rpow_le_rpow (hblockSum_nn _) (hblockSum_le _) (by positivity))
  have hσ_eq_id : ∀ σ : Equiv.Perm (Fin n),
      ∫ x : Fin n → α, (blockSum (x ∘ σ)) ^ (p / 2) ∂Pn =
        ∫ x : Fin n → α, (blockSum x) ^ (p / 2) ∂Pn := fun σ ↦ by
    let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ.symm
    have hmp : MeasurePreserving Φ Pn Pn := by
      simpa [Pn] using measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm
    have hcoe : (fun x : Fin n → α ↦ (blockSum (x ∘ σ)) ^ (p / 2)) =
        fun x ↦ (blockSum (Φ x)) ^ (p / 2) := funext fun x ↦ by
      congr 2; funext i; simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hcoe]
    exact integral_comp_mp hmp (hblockSum_meas.pow_const (p / 2))
  have hblock_eq_curry :
      ∫ x : Fin n → α, (blockSum x) ^ (p / 2) ∂Pn =
        ∫ y : Fin m → (Fin d → α), (∑ k : Fin m, (g (y k)) ^ 2) ^ (p / 2) ∂Pm := by
    let E := blockIndexEmb (Nat.div_mul_le_self n d)
    have hmp1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) E
    let equivSigma : (Fin m × Fin d → α) ≃ᵐ ((_ : (_ : Fin m) × Fin d) → α) :=
      { toFun := fun f p ↦ f (p.1, p.2)
        invFun := fun f q ↦ f ⟨q.1, q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun q ↦ by cases q; rfl
        measurable_toFun := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, p.2)
        measurable_invFun := measurable_pi_iff.mpr fun q ↦
          measurable_pi_apply (⟨q.1, q.2⟩ : (_ : Fin m) × Fin d) }
    have hmp2 : MeasurePreserving equivSigma
        (Measure.pi fun _ : Fin m × Fin d ↦ μ)
        (Measure.pi fun _ : (_ : Fin m) × Fin d ↦ μ) := by
      refine ⟨equivSigma.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      rw [Measure.map_apply equivSigma.measurable (MeasurableSet.univ_pi hs)]
      have hpre : equivSigma ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun q : Fin m × Fin d ↦ s ⟨q.1, q.2⟩) := by
        ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, equivSigma]
        exact ⟨fun h ⟨a, b⟩ ↦ h ⟨a, b⟩, fun h ⟨a, b⟩ ↦ h (a, b)⟩
      rw [hpre, Measure.pi_pi, ← Finset.univ_sigma_univ, Finset.prod_sigma, Fintype.prod_prod_type]
    have hmp_tot : MeasurePreserving
        ((MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin d) ↦ α) ∘ equivSigma ∘
          (fun x : Fin n → α ↦ fun q : Fin m × Fin d ↦ x (E q))) Pn Pm :=
      (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin d) ↦ μ)).comp (hmp2.comp hmp1)
    let G : (Fin m → (Fin d → α)) → ℝ := fun y ↦ (∑ k : Fin m, (g (y k)) ^ 2) ^ (p / 2)
    have hG_meas : Measurable G :=
      (Finset.measurable_sum _ fun k _ ↦ (hg_meas.comp (measurable_pi_apply k)).pow_const 2
        ).pow_const (p / 2)
    exact integral_comp_mp hmp_tot hG_meas
  have hint_le :
      ∫ x : Fin n → α,
          (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn ≤
        ((m : ℝ)⁻¹) ^ (p / 2) *
          ∫ y : Fin m → (Fin d → α), (∑ k : Fin m, (g (y k)) ^ 2) ^ (p / 2) ∂Pm := by
    have hRHS_int : Integrable (fun x : Fin n → α ↦
        ((m : ℝ)⁻¹) ^ (p / 2) *
          (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), (blockSum (x ∘ σ)) ^ (p / 2))) Pn :=
      ((integrable_finsetSum Finset.univ fun σ _ ↦ hσ_int σ).const_mul _).const_mul _
    calc ∫ x : Fin n → α,
            (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn
        ≤ ∫ x : Fin n → α,
            ((m : ℝ)⁻¹) ^ (p / 2) *
              (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), (blockSum (x ∘ σ)) ^ (p / 2))
            ∂Pn := integral_mono hLHS_int hRHS_int hpt
      _ = ((m : ℝ)⁻¹) ^ (p / 2) * ∫ x : Fin n → α, (blockSum x) ^ (p / 2) ∂Pn := by
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun σ _ ↦ hσ_int σ]
          simp_rw [hσ_eq_id]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      _ = ((m : ℝ)⁻¹) ^ (p / 2) *
            ∫ y : Fin m → (Fin d → α), (∑ k : Fin m, (g (y k)) ^ 2) ^ (p / 2) ∂Pm := by
          rw [hblock_eq_curry]
  have hLHS_nn : 0 ≤ ∫ x : Fin n → α,
      (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (g (x ∘ e)) ^ 2) ^ (p / 2) ∂Pn :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _
  have hRHS_nn : 0 ≤ ∫ y : Fin m → (Fin d → α), (∑ k : Fin m, (g (y k)) ^ 2) ^ (p / 2) ∂Pm :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hrpow := Real.rpow_le_rpow hLHS_nn hint_le (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hRHS_nn,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹),
    show (p / 2) * (1 / p) = (1 / 2 : ℝ) by field_simp [hp0.ne'],
    Real.inv_rpow hm_pos_r.le, ← Real.rpow_neg hm_pos_r.le] at hrpow
  exact hrpow

end Decoupling

/-! ### 5. Moment Inequality for Sums of Independent Nonnegative Bounded Random Variables -/

section NonnegBoundedSumMoment

private lemma sq_le_add_mul_imp_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ^ 2 ≤ a + b * x) : x ≤ Real.sqrt (2 * a) + b := by
  by_contra hlt
  push Not at hlt
  have h0_sqrt : 0 ≤ Real.sqrt (2 * a) := Real.sqrt_nonneg _
  have hsub : Real.sqrt (2 * a) < x - b := by linarith
  have hsq : 2 * a < (x - b) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hsub h0_sqrt two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hprod : (x - b) ^ 2 ≤ x * (x - b) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

private lemma lpNorm_rpow_eq_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} (hq0 : 0 < q) {u : Ω → ℝ} (hu0 : ∀ y, 0 ≤ u y) (hu_meas : Measurable u) :
    (eLpNorm u (ENNReal.ofReal q) P).toReal = (∫ y, (u y) ^ q ∂P) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq0)
      ENNReal.ofReal_ne_top hu_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ Real.rpow_nonneg (hu0 y) q)
      (hu_meas.pow_const q).aestronglyMeasurable]
  congr 2; refine lintegral_congr fun y ↦ ?_
  rw [Real.eNorm_eq_ofReal (hu0 y), ENNReal.ofReal_rpow_of_nonneg (hu0 y) hq0.le]

/-- **Moment Bound for Sums of Independent Nonnegative Bounded Random Variables**
for a probability measure $\nu$ on $\beta$,
measurable functions $Z_k : \beta \to \mathbb{R}$ satisfying $0 \le Z_k(y) \le B$, and any
exponent $p \ge 2$,
$\bigl(\mathbb{E}[(\sum_{k=1}^m Z_k(Y_k))^{p/2}]\bigr)^{1/p} \le
\sqrt{2 \sum_{k=1}^m \mathbb{E}[Z_k]} + 2 \sqrt{p B}$. -/
theorem nonneg_sum_rpow_moment_bound {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {m : ℕ}
    {Z : Fin m → β → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    {B : ℝ} (hB0 : 0 ≤ B) (hZ_nn : ∀ k z, 0 ≤ Z k z) (hZ_le : ∀ k z, Z k z ≤ B)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫ y : Fin m → β, (∑ k : Fin m, Z k (y k)) ^ (p / 2) ∂(Measure.pi fun _ ↦ ν)) ^ (1 / p) ≤
      Real.sqrt (2 * ∑ k : Fin m, ∫ z, Z k z ∂ν) + 2 * Real.sqrt (p * B) := by
  let P : Measure (Fin m → β) := Measure.pi fun _ ↦ ν
  let W : (Fin m → β) → ℝ := fun y ↦ ∑ k : Fin m, Z k (y k)
  have hW_meas : Measurable W := Finset.measurable_sum _ fun k _ ↦
    (hZ_meas k).comp (measurable_pi_apply k)
  have hW_nn : ∀ y, 0 ≤ W y := fun y ↦ Finset.sum_nonneg fun k _ ↦ hZ_nn k (y k)
  have hW_le : ∀ y, W y ≤ (m : ℝ) * B := fun y ↦
    (Finset.sum_le_sum (g := fun _ ↦ B) fun k _ ↦ hZ_le k (y k)).trans_eq
      (by simp [Finset.sum_const])
  have hZ_int : ∀ k, Integrable (Z k) ν := fun k ↦
    Integrable.of_bound (hZ_meas k).aestronglyMeasurable B
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hZ_nn k z)]; exact hZ_le k z)
  have hEW_eq : ∫ y, W y ∂P = ∑ k : Fin m, ∫ z, Z k z ∂ν := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_comp_eval (hZ_int k)]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_comp_eval (μ := fun _ : Fin m ↦ ν) (hZ_int k).aestronglyMeasurable
  have hEW_nn : 0 ≤ ∫ y, W y ∂P := integral_nonneg hW_nn
  have hp0 : 0 < p := by linarith
  let q : ℝ := p / 2
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hWq_int : Integrable (fun y ↦ (W y) ^ q) P := Integrable.of_bound
    (hW_meas.pow_const q).aestronglyMeasurable (((m : ℝ) * B) ^ q) (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn y) q)]
      exact Real.rpow_le_rpow (hW_nn y) (hW_le y) hq0.le)
  rcases le_or_gt 4 p with hp4 | hp4
  · have hq2 : 2 ≤ q := by dsimp [q]; linarith
    have hWq_mem : MemLp W (ENNReal.ofReal q) P :=
      MemLp.of_bound hW_meas.aestronglyMeasurable ((m : ℝ) * B)
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hW_nn y)]; exact hW_le y)
    have hV_le : ∀ y : Fin m → β,
        ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y ≤ B * W y := fun y ↦ by
      rw [ProbabilityTheory.efronSteinVPlus_apply]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum])
      have hdiff : ∀ z : β, W y - W (Function.update y k z) = Z k (y k) - Z k z := fun z ↦ by
        dsimp only [W]
        have hrest : ∑ j ∈ Finset.univ.erase k, Z j (Function.update y k z j) =
            ∑ j ∈ Finset.univ.erase k, Z j (y j) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ Z j (Function.update y k z j))
            (Finset.mem_univ k), Function.update_self, hrest]
        ring
      have hpt_z : ∀ z : β, (max (W y - W (Function.update y k z)) 0) ^ 2 ≤ B * Z k (y k) :=
        fun z ↦ by
          rw [hdiff z]
          exact (pow_le_pow_left₀ (le_max_right _ _)
            (max_le (sub_le_self _ (hZ_nn k z)) (hZ_nn k (y k))) 2).trans
            (by rw [sq]; exact mul_le_mul_of_nonneg_right (hZ_le k (y k)) (hZ_nn k (y k)))
      have hint_z : Integrable (fun z ↦ (max (W y - W (Function.update y k z)) 0) ^ 2) ν := by
        simp_rw [hdiff]
        exact Integrable.of_bound
          ((((measurable_const.sub (hZ_meas k)).max measurable_const).pow_const 2
            ).aestronglyMeasurable) (B * Z k (y k))
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; simpa only [hdiff z] using hpt_z z)
      exact (integral_mono hint_z (integrable_const _) hpt_z).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    have hV_meas : Measurable
        (fun y ↦ Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y)) :=
      (ProbabilityTheory.measurable_efronSteinVPlus (fun _ : Fin m ↦ ν) hW_meas).sqrt
    have hV_mem : MemLp
        (fun y ↦ Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y))
        (ENNReal.ofReal q) P :=
      MemLp.of_bound hV_meas.aestronglyMeasurable (Real.sqrt (B * ((m : ℝ) * B)))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt ((hV_le y).trans (mul_le_mul_of_nonneg_left (hW_le y) hB0)))
    have hes := ProbabilityTheory.moment_efronStein_posPart_pi (fun _ : Fin m ↦ ν) hq2
      hW_meas hWq_mem hV_mem
    let normWq : ℝ := (∫ y, (W y) ^ q ∂P) ^ (1 / q)
    have hnormWq_nn : 0 ≤ normWq :=
      Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q) _
    have hV_norm_le :
        (∫ y, (Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y)) ^ q ∂P) ^
            (1 / q) ≤ Real.sqrt B * Real.sqrt normWq := by
      have hV_int : Integrable
          (fun y ↦ (Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y)) ^ q)
          P := Integrable.of_bound (hV_meas.pow_const q).aestronglyMeasurable
        ((Real.sqrt (B * ((m : ℝ) * B))) ^ q) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) q)]
          exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt ((hV_le y).trans (mul_le_mul_of_nonneg_left (hW_le y) hB0))) hq0.le)
      have hhalf_int : Integrable (fun y ↦ (W y) ^ (q / 2)) P := Integrable.of_bound
        (hW_meas.pow_const (q / 2)).aestronglyMeasurable (((m : ℝ) * B) ^ (q / 2))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn y) _)]
          exact Real.rpow_le_rpow (hW_nn y) (hW_le y) (by positivity))
      have hsq_half : ∀ y, ((W y) ^ (q / 2)) ^ (2 : ℝ) = (W y) ^ q := fun y ↦ by
        rw [← Real.rpow_mul (hW_nn y), div_mul_cancel₀ _ two_ne_zero]
      have hint1 : ∫ y,
          (Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y)) ^ q ∂P ≤
            (Real.sqrt B) ^ q * (∫ y, (W y) ^ q ∂P) ^ (1 / 2 : ℝ) := by
        refine (integral_mono hV_int (hhalf_int.const_mul ((Real.sqrt B) ^ q)) fun y ↦ ?_).trans ?_
        · calc (Real.sqrt (ProbabilityTheory.efronSteinVPlus (fun _ : Fin m ↦ ν) W y)) ^ q
              ≤ (Real.sqrt (B * W y)) ^ q :=
                Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hV_le y)) hq0.le
            _ = (Real.sqrt B) ^ q * (W y) ^ (q / 2) := by
                rw [Real.sqrt_mul hB0, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
                congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hW_nn y), one_div_mul_eq_div]
        · rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) q)
          have hj := (convexOn_rpow (p := 2) (by norm_num)).map_integral_le
            (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (hW_nn y) (q / 2)) hhalf_int
            (hWq_int.congr (ae_of_all _ fun y ↦ (hsq_half y).symm))
          have hr := Real.rpow_le_rpow
            (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) (q / 2)) 2)
            hj (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) (q / 2)),
            mul_one_div_cancel two_ne_zero, Real.rpow_one] at hr
          exact hr.trans_eq (congrArg (· ^ (1 / 2 : ℝ)) (integral_congr_ae (ae_of_all _ hsq_half)))
      have hr := Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
        hint1 (by positivity : 0 ≤ 1 / q)
      rw [Real.mul_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) q)
          (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q) _),
        ← Real.rpow_mul (Real.sqrt_nonneg B), mul_one_div_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q),
        show (1 / 2 : ℝ) * (1 / q) = (1 / q) * (1 / 2) by ring,
        Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q),
        ← Real.sqrt_eq_rpow] at hr
      exact hr
    let mW : ℝ := ∫ y, W y ∂P
    let Ypos : (Fin m → β) → ℝ := fun y ↦ max (W y - mW) 0
    have hYpos_meas : Measurable Ypos := (hW_meas.sub measurable_const).max measurable_const
    have hYpos_mem : MemLp Ypos (ENNReal.ofReal q) P :=
      MemLp.of_bound hYpos_meas.aestronglyMeasurable ((m : ℝ) * B) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le ((sub_le_self _ hEW_nn).trans (hW_le y)) (mul_nonneg (Nat.cast_nonneg m) hB0))
    have hmink : normWq ≤ mW + (∫ y, (Ypos y) ^ q ∂P) ^ (1 / q) := by
      have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
      have hmono : eLpNorm W (ENNReal.ofReal q) P ≤
          eLpNorm ((fun _ : Fin m → β ↦ mW) + Ypos) (ENNReal.ofReal q) P := by
        refine eLpNorm_mono_ae hW_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Pi.add_apply, Real.norm_of_nonneg (hW_nn y),
          Real.norm_of_nonneg (add_nonneg hEW_nn (le_max_right _ _))]
        linarith [le_max_left (W y - mW) 0]
      have h1 : eLpNorm W (ENNReal.ofReal q) P ≤
          eLpNorm (fun _ : Fin m → β ↦ mW) (ENNReal.ofReal q) P +
            eLpNorm Ypos (ENNReal.ofReal q) P :=
        hmono.trans (eLpNorm_add_le h1_le_q)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(memLp_const mW).eLpNorm_lt_top.ne, hYpos_mem.eLpNorm_lt_top.ne⟩)
        h1
      rw [ENNReal.toReal_add (memLp_const mW).eLpNorm_lt_top.ne hYpos_mem.eLpNorm_lt_top.ne,
        lpNorm_rpow_eq_toReal hq0 hW_nn hW_meas,
        lpNorm_rpow_eq_toReal hq0 (fun _ ↦ hEW_nn) measurable_const,
        lpNorm_rpow_eq_toReal hq0 (fun _ ↦ le_max_right _ _) hYpos_meas,
        integral_const, probReal_univ, one_smul,
        ← Real.rpow_mul hEW_nn, mul_one_div_cancel hq0.ne', Real.rpow_one] at htr
      exact htr
    have hkappa_bound : Real.sqrt (2 * ProbabilityTheory.bblmKappa * q) * Real.sqrt B ≤
        2 * Real.sqrt (p * B) := by
      have hk2 := ProbabilityTheory.bblmKappa_le_two
      have hkp := ProbabilityTheory.bblmKappa_pos
      rw [← Real.sqrt_mul (by positivity)]
      have h2q : 2 * ProbabilityTheory.bblmKappa * q ≤ 4 * p := by dsimp only [q]; nlinarith
      have h4 : 2 * ProbabilityTheory.bblmKappa * q * B ≤ 4 * (p * B) := by
        calc 2 * ProbabilityTheory.bblmKappa * q * B ≤ (4 * p) * B :=
              mul_le_mul_of_nonneg_right h2q hB0
          _ = 4 * (p * B) := by ring
      refine (Real.sqrt_le_sqrt h4).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have hquad : (Real.sqrt normWq) ^ 2 ≤
        mW + (2 * Real.sqrt (p * B)) * Real.sqrt normWq := by
      rw [Real.sq_sqrt hnormWq_nn]
      calc normWq ≤ mW + (∫ y, (Ypos y) ^ q ∂P) ^ (1 / q) := hmink
        _ ≤ mW + Real.sqrt (2 * ProbabilityTheory.bblmKappa * q) *
              (Real.sqrt B * Real.sqrt normWq) :=
            (add_le_add_right
              (hes.trans (mul_le_mul_of_nonneg_left hV_norm_le (Real.sqrt_nonneg _))) mW).trans_eq
              (by ring)
        _ = mW + (Real.sqrt (2 * ProbabilityTheory.bblmKappa * q) * Real.sqrt B) *
              Real.sqrt normWq := by ring
        _ ≤ mW + (2 * Real.sqrt (p * B)) * Real.sqrt normWq :=
            (add_le_add_right
              (mul_le_mul_of_nonneg_right hkappa_bound (Real.sqrt_nonneg _)) mW).trans_eq (by ring)
    have hroot := sq_le_add_mul_imp_le hEW_nn (by positivity) hquad
    have hlhs_eq : (∫ y, (W y) ^ (p / 2) ∂P) ^ (1 / p) = Real.sqrt normWq := by
      dsimp only [normWq, q]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul
        (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) (p / 2))]
      congr 1; field_simp [hp0.ne']
    rw [← hEW_eq]
    exact hlhs_eq.trans_le hroot
  · have hq_le2 : q ≤ 2 := by dsimp [q]; linarith
    have hW2_mem : MemLp W 2 P :=
      MemLp.of_bound hW_meas.aestronglyMeasurable ((m : ℝ) * B)
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hW_nn y)]; exact hW_le y)
    have hW2_int : Integrable (fun y ↦ (W y) ^ (2 : ℝ)) P := Integrable.of_bound
      (hW_meas.pow_const 2).aestronglyMeasurable (((m : ℝ) * B) ^ (2 : ℝ)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn y) 2)]
        exact Real.rpow_le_rpow (hW_nn y) (hW_le y) zero_le_two)
    have h2_div_q : ∀ y, ((W y) ^ q) ^ (2 / q) = (W y) ^ (2 : ℝ) := fun y ↦ by
      rw [← Real.rpow_mul (hW_nn y), mul_div_cancel₀ _ hq0.ne']
    have hjen : (∫ y, (W y) ^ q ∂P) ^ (1 / p) ≤ (∫ y, (W y) ^ 2 ∂P) ^ (1 / 4 : ℝ) := by
      have hj := (convexOn_rpow (p := 2 / q) ((one_le_div hq0).mpr hq_le2)).map_integral_le
        (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
        (ae_of_all _ fun y ↦ Real.rpow_nonneg (hW_nn y) q) hWq_int
        (hW2_int.congr (ae_of_all _ fun y ↦ (h2_div_q y).symm))
      have hr := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q) _)
        hj (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hexp : (2 / q) * (1 / 4 : ℝ) = 1 / p := by dsimp only [q]; field_simp [hp0.ne']; ring
      rw [← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nn y) q), hexp] at hr
      refine hr.trans_eq (congrArg (· ^ (1 / 4 : ℝ)) (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
      exact (h2_div_q y).trans (Real.rpow_two _)
    have hZ2_mem : ∀ k : Fin m, MemLp (Z k) 2 ν := fun k ↦
      MemLp.of_bound (hZ_meas k).aestronglyMeasurable B
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hZ_nn k z)]; exact hZ_le k z)
    have hvar_W : ProbabilityTheory.variance W P ≤ B * ∫ y, W y ∂P := by
      have hW_sum : W = ∑ k : Fin m, fun y : Fin m → β ↦ Z k (y k) := funext fun y ↦ by simp [W]
      have hvar_eq : ProbabilityTheory.variance W P =
          ∑ k : Fin m, ProbabilityTheory.variance (Z k) ν := by
        rw [hW_sum, ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin m ↦ ν) hZ2_mem]
      rw [hvar_eq, hEW_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hv_sub := ProbabilityTheory.variance_eq_sub (hZ2_mem k)
      simp only [Pi.pow_apply] at hv_sub
      rw [hv_sub]
      have hsq_le : ∫ z, (Z k z) ^ 2 ∂ν ≤ B * ∫ z, Z k z ∂ν := by
        rw [← integral_const_mul]
        exact integral_mono (hZ2_mem k).integrable_sq ((hZ_int k).const_mul B) fun z ↦ by
          change (Z k z) ^ 2 ≤ B * Z k z
          rw [sq]; exact mul_le_mul_of_nonneg_right (hZ_le k z) (hZ_nn k z)
      linarith [sq_nonneg (∫ z, Z k z ∂ν)]
    have hEW2_le : ∫ y, (W y) ^ 2 ∂P ≤
        (Real.sqrt (2 * ∫ y, W y ∂P) + 2 * Real.sqrt (p * B)) ^ 4 := by
      have hvar_sub := ProbabilityTheory.variance_eq_sub hW2_mem
      simp only [Pi.pow_apply] at hvar_sub
      let u : ℝ := Real.sqrt (2 * ∫ y, W y ∂P)
      let v : ℝ := 2 * Real.sqrt (p * B)
      have hu0 : 0 ≤ u := Real.sqrt_nonneg _
      have hv0 : 0 ≤ v := by positivity
      have hu2 : u ^ 2 = 2 * ∫ y, W y ∂P := Real.sq_sqrt (mul_nonneg zero_le_two hEW_nn)
      have hv2 : v ^ 2 = 4 * p * B := by dsimp [v]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h8B : B ≤ v ^ 2 / 8 := by rw [hv2]; nlinarith
      calc ∫ y, (W y) ^ 2 ∂P
          ≤ (∫ y, W y ∂P) ^ 2 + B * ∫ y, W y ∂P := by linarith
        _ = u ^ 4 / 4 + B * (u ^ 2 / 2) := by
            have : ∫ y, W y ∂P = u ^ 2 / 2 := by linarith
            rw [this]; ring
        _ ≤ u ^ 4 + (v ^ 2 / 8) * (u ^ 2 / 2) := by
            nlinarith [pow_nonneg hu0 4, sq_nonneg u]
        _ ≤ (u + v) ^ 4 := by
            nlinarith [mul_nonneg hu0 hv0, mul_nonneg (sq_nonneg u) (sq_nonneg v),
              pow_nonneg hv0 4, mul_nonneg (pow_nonneg hu0 3) hv0,
              mul_nonneg hu0 (pow_nonneg hv0 3)]
    have hrhs_nn : 0 ≤ Real.sqrt (2 * ∫ y, W y ∂P) + 2 * Real.sqrt (p * B) :=
      add_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hrpow4 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hEW2_le
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hrhs_nn,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one, hEW_eq] at hrpow4
    exact hjen.trans hrpow4

end NonnegBoundedSumMoment

end Papers.arxiv_2504_03427
