module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José J. Oliveira, Ana Sofia Teixeira,
   "Global attractivity criteria for a discrete-time Hopfield neural network model with
   unbounded delays via singular M-matrices", arXiv:2502.11016 (v1),
   https://arxiv.org/abs/2502.11016v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11016.Boundedness

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Envelope Fixed-Point Systems

Existence of nonnegative fixed points of the monotone activation-envelope operator majorizing all
coordinate superior limits `Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop`
corresponding to Lemma 3.3 of `arXiv:2502.11016v1`:

1. Asymptotic `mHat` envelope fixed-point system under `(H1)`–`(H5)` and `SatisfiesBoundedH6Star`
   or `(H6)` (`exists_limsup_le_fixedPt_of_boundedH6Star`, `exists_limsup_le_fixedPt_of_h6`).
2. Worst-case `mPlus` envelope fixed-point system under `(H1)`–`(H5)`, `(H6*)`, and singular
   permutation-irreducible M-matrix structure of `mPlus`
   (`exists_limsup_le_fixedPt_of_h6Star_singular_irreducible`).

## Main declarations

* `DiscreteHopfieldSystem.exists_limsup_le_fixedPt_of_boundedH6Star`
* `DiscreteHopfieldSystem.exists_limsup_le_fixedPt_of_h6`
* `DiscreteHopfieldSystem.exists_limsup_le_fixedPt_of_h6Star_singular_irreducible`

## Source correspondence

Corresponds to `document-principal2.tex` (`arXiv:2502.11016v1`),
Section 3, Lemma 3.3 (`\label{lem-sistema-equacoes}`, equations
`\label{equ-aplicar-m-matriz}` and `\label{equ-aplicar-m-matriz-irredutivel}`, lines 419–537).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11016

open Filter
open scoped Matrix Topology

namespace DiscreteHopfieldSystem

section LimsupFixedPoint

variable {n P : ℕ}

private noncomputable def envelopeOp (sys : DiscreteHopfieldSystem n P) (α : Fin n → ℝ)
    (wb : Fin n → Fin n → Fin P → ℝ) (wc : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (1 / (1 - α i)) * ∑ j : Fin n,
    (wc i j * activationEnvelope (sys.g i j) (v j) +
      ∑ p : Fin P, wb i j p * activationEnvelope (sys.f i j p) (v j))

private lemma envelopeOp_mono (sys : DiscreteHopfieldSystem n P) {α : Fin n → ℝ}
    (hα : ∀ i, α i < 1) {wb : Fin n → Fin n → Fin P → ℝ} (hwb : ∀ i j p, 0 ≤ wb i j p)
    {wc : Fin n → Fin n → ℝ} (hwc : ∀ i j, 0 ≤ wc i j)
    (hf : ∀ i j p, Continuous (sys.f i j p)) (hg : ∀ i j, Continuous (sys.g i j))
    {u v : Fin n → ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    envelopeOp sys α wb wc u ≤ envelopeOp sys α wb wc v := fun i ↦ by
  have hv : 0 ≤ v := hu.trans huv
  dsimp only [envelopeOp]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_)
    (one_div_nonneg.mpr (sub_pos.mpr (hα i)).le)
  · exact mul_le_mul_of_nonneg_left
      (monotoneOn_activationEnvelope (hg i j) (hu j) (hv j) (huv j)) (hwc i j)
  · exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (monotoneOn_activationEnvelope (hf i j p) (hu j) (hv j) (huv j)) (hwb i j p)

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_fixedPt_of_sub_and_super (sys : DiscreteHopfieldSystem n P) {α : Fin n → ℝ}
    (hα : ∀ i, α i < 1) {wb : Fin n → Fin n → Fin P → ℝ} (hwb : ∀ i j p, 0 ≤ wb i j p)
    {wc : Fin n → Fin n → ℝ} (hwc : ∀ i j, 0 ≤ wc i j)
    (hf : ∀ i j p, Continuous (sys.f i j p)) (hg : ∀ i j, Continuous (sys.g i j))
    {M S₀ : Fin n → ℝ} (hM0 : 0 ≤ M) (hM_sub : M ≤ envelopeOp sys α wb wc M)
    (hMS₀ : M ≤ S₀) (hS₀_super : envelopeOp sys α wb wc S₀ ≤ S₀) :
    ∃ S : Fin n → ℝ, 0 ≤ S ∧ M ≤ S ∧ ∀ i : Fin n, S i = envelopeOp sys α wb wc S i := by
  let seq : ℕ → Fin n → ℝ := fun q ↦ (envelopeOp sys α wb wc)^[q] S₀
  have hseq_step (q : ℕ) : seq (q + 1) = envelopeOp sys α wb wc (seq q) :=
    Function.iterate_succ_apply' (envelopeOp sys α wb wc) q S₀
  have hM_le : ∀ q : ℕ, M ≤ seq q := by
    intro q
    induction q with
    | zero => exact hMS₀
    | succ q ih =>
      rw [hseq_step]
      exact hM_sub.trans (envelopeOp_mono sys hα hwb hwc hf hg hM0 ih)
  have hseq0 (q : ℕ) : 0 ≤ seq q := hM0.trans (hM_le q)
  have hanti_step : ∀ q : ℕ, seq (q + 1) ≤ seq q := by
    intro q
    induction q with
    | zero => simpa [seq, hseq_step] using hS₀_super
    | succ q ih =>
      have h0_succ : 0 ≤ envelopeOp sys α wb wc (seq q) := hseq_step q ▸ hseq0 (q + 1)
      rw [hseq_step (q + 1), hseq_step q]
      exact envelopeOp_mono sys hα hwb hwc hf hg h0_succ (hseq_step q ▸ ih)
  have hanti (i : Fin n) : Antitone (fun q : ℕ ↦ seq q i) :=
    antitone_nat_of_succ_le fun q ↦ hanti_step q i
  let S : Fin n → ℝ := fun i ↦ ⨅ q : ℕ, seq q i
  have hbdd (i : Fin n) : BddBelow (Set.range fun q : ℕ ↦ seq q i) :=
    ⟨M i, by rintro _ ⟨q, rfl⟩; exact hM_le q i⟩
  have hMS : M ≤ S := fun i ↦ le_ciInf fun q ↦ hM_le q i
  have hS0 : 0 ≤ S := hM0.trans hMS
  have htendsto (i : Fin n) : Tendsto (fun q : ℕ ↦ seq q i) atTop (𝓝 (S i)) :=
    tendsto_atTop_ciInf (hanti i) (hbdd i)
  refine ⟨S, hS0, hMS, fun i ↦ ?_⟩
  have hlhs : Tendsto (fun q : ℕ ↦ seq (q + 1) i) atTop (𝓝 (S i)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (htendsto i)
  have hrhs : Tendsto (fun q : ℕ ↦ envelopeOp sys α wb wc (seq q) i) atTop
      (𝓝 (envelopeOp sys α wb wc S i)) := by
    dsimp only [envelopeOp]
    refine tendsto_const_nhds.mul (tendsto_sum_finset fun j _ ↦ Tendsto.add ?_ ?_)
    · have hj_nhdsW : Tendsto (fun q : ℕ ↦ seq q j) atTop (𝓝[Set.Ici 0] (S j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htendsto j, Eventually.of_forall fun q ↦ hseq0 q j⟩
      exact tendsto_const_nhds.mul
        (((continuousOn_activationEnvelope (hg i j)).continuousWithinAt (hS0 j)).tendsto.comp
          hj_nhdsW)
    · refine tendsto_sum_finset fun p _ ↦ ?_
      have hj_nhdsW : Tendsto (fun q : ℕ ↦ seq q j) atTop (𝓝[Set.Ici 0] (S j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htendsto j, Eventually.of_forall fun q ↦ hseq0 q j⟩
      exact tendsto_const_nhds.mul
        (((continuousOn_activationEnvelope (hf i j p)).continuousWithinAt (hS0 j)).tendsto.comp
          hj_nhdsW)
  have heq_seq : (fun q : ℕ ↦ seq (q + 1) i) = fun q : ℕ ↦ envelopeOp sys α wb wc (seq q) i :=
    funext fun q ↦ congrFun (hseq_step q) i
  exact tendsto_nhds_unique hlhs (heq_seq ▸ hrhs)

private lemma limsup_abs_solution_nonneg_and_le_envelopeOp_mHat
    {sys : DiscreteHopfieldSystem n P}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3)
    (h4 : sys.SatisfiesH4) (h5 : sys.SatisfiesH5)
    (hf : ∀ i j p, Continuous (sys.f i j p)) (hg : ∀ i j, Continuous (sys.g i j))
    {σ : ℕ} {ψ : PastHistory n}
    (hbdd : Bornology.IsBounded (Set.range (sys.solution σ ψ))) :
    let M : Fin n → ℝ :=
      fun i ↦ Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop
    0 ≤ M ∧ M ≤ envelopeOp sys sys.aLimsup sys.bLimsup sys.cLimsup M := by
  let x := sys.solution σ ψ
  let M : Fin n → ℝ := fun i ↦ Filter.limsup (fun m : ℕ ↦ |x (m : ℤ) i|) Filter.atTop
  obtain ⟨R, hR0, hR⟩ := exists_norm_solution_le_of_isBounded_range hbdd
  have hx_abs_le (t : ℤ) (j : Fin n) : |x t j| ≤ R :=
    (Real.norm_eq_abs (x t j) ▸ norm_le_pi_norm (x t) j).trans (hR t)
  have hbu (j : Fin n) : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ |x (m : ℤ) j|) :=
    isBoundedUnder_abs_solution_of_isBounded_range hbdd j
  have hcu (j : Fin n) : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ ↦ |x (m : ℤ) j|) :=
    sys.isCoboundedUnder_abs_solution σ ψ j
  have hM0 : 0 ≤ M := fun j ↦ by
    refine Filter.le_limsup_of_le (hbu j) fun b hb ↦ ?_
    obtain ⟨m, hm⟩ := hb.exists
    exact (abs_nonneg (x (m : ℤ) j)).trans hm
  refine ⟨hM0, fun i ↦ ?_⟩
  let target : ℝ := sys.aLimsup i * M i + ∑ j : Fin n,
    (sys.cLimsup i j * activationEnvelope (sys.g i j) (M j) +
      ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (M j))
  suffices hM_target : M i ≤ target by
    have h1a : 0 < 1 - sys.aLimsup i := sub_pos.mpr (h1.aLimsup_lt_one i)
    have hsub : (1 - sys.aLimsup i) * M i ≤ ∑ j : Fin n,
        (sys.cLimsup i j * activationEnvelope (sys.g i j) (M j) +
          ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (M j)) := by
      dsimp only [target] at hM_target
      linarith
    dsimp only [envelopeOp]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h1a, mul_comm]
    exact hsub
  let K : ℝ → ℝ := fun ε ↦
    (sys.aLimsup i + ε) * (M i + ε) +
      (∑ j : Fin n, ∑ p : Fin P,
        (sys.bLimsup i j p + ε) * activationEnvelope (sys.f i j p) (M j + ε)) +
      (∑ j : Fin n, (sys.cLimsup i j + ε) *
        (activationEnvelope (sys.g i j) (M j + ε) +
          ε * activationEnvelope (sys.g i j) R)) + ε
  have hM_le_K : ∀ ε : ℝ, 0 < ε → M i ≤ K ε := by
    intro ε hε
    have hev_x : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, |x (m : ℤ) j| ≤ M j + ε := by
      rw [Filter.eventually_all]
      intro j
      exact (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right (M j) hε) (hbu j)).mono
        fun m hm ↦ hm.le
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp hev_x
    let m₀ : ℕ := max σ m₁
    have hm₀_bound : ∀ t : ℤ, (m₀ : ℤ) ≤ t → ∀ j : Fin n, |x t j| ≤ M j + ε := by
      intro t ht j
      have ht_nat : m₁ ≤ t.toNat := by omega
      have ht_eq : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
      rw [← ht_eq]
      exact hm₁ t.toNat ht_nat j
    rw [satisfiesH2_iff] at h2
    have hev_ν : ∀ᶠ m : ℕ in atTop, (m₀ : ℤ) ≤ (m : ℤ) - (sys.ν i m : ℤ) :=
      (h2.1 i).eventually_ge_atTop (m₀ : ℤ)
    have hev_τ : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, ∀ p : Fin P,
        (m₀ : ℤ) ≤ (m : ℤ) - (sys.τ i j p m : ℤ) := by
      rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro p
      exact (h2.2 i j p).eventually_ge_atTop (m₀ : ℤ)
    have hev_tail_ζ : ∀ᶠ N : ℕ in atTop, ∀ j : Fin n,
        (∑' k : ℕ, |sys.ζ i j (k + N)|) < ε := by
      rw [Filter.eventually_all]; intro j
      exact (tendsto_sum_nat_add fun l ↦ |sys.ζ i j l|).eventually (gt_mem_nhds hε)
    obtain ⟨lStar, hlStar⟩ := Filter.eventually_atTop.mp hev_tail_ζ
    have hbu_a : Filter.IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ |sys.a i m|) :=
      ⟨1, Filter.eventually_map.mpr
        (Filter.Eventually.of_forall fun m ↦ (sys.abs_a_lt_one i m).le)⟩
    have hev_a : ∀ᶠ m : ℕ in atTop, |sys.a i m| ≤ sys.aLimsup i + ε := by
      rw [sys.aLimsup_def i]
      exact (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hbu_a).mono
        fun _ h ↦ h.le
    obtain ⟨hb_bdd, hc_bdd⟩ := satisfiesH3_iff.mp h3
    have hev_b : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, ∀ p : Fin P,
        |sys.b i j p m| ≤ sys.bLimsup i j p + ε := by
      rw [Filter.eventually_all]; intro j; rw [Filter.eventually_all]; intro p
      obtain ⟨B, hB⟩ := hb_bdd i j p
      have hbu_b : Filter.IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ |sys.b i j p m|) :=
        ⟨B, Filter.eventually_map.mpr (Filter.Eventually.of_forall hB)⟩
      rw [sys.bLimsup_def i j p]
      exact (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hbu_b).mono
        fun _ h ↦ h.le
    have hev_c : ∀ᶠ m : ℕ in atTop, ∀ j : Fin n, |sys.c i j m| ≤ sys.cLimsup i j + ε := by
      rw [Filter.eventually_all]; intro j
      obtain ⟨C, hC⟩ := hc_bdd i j
      have hbu_c : Filter.IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ ↦ |sys.c i j m|) :=
        ⟨C, Filter.eventually_map.mpr (Filter.Eventually.of_forall hC)⟩
      rw [sys.cLimsup_def i j]
      exact (Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hbu_c).mono
        fun _ h ↦ h.le
    have hev_I : ∀ᶠ m : ℕ in atTop, |sys.extInput i m| ≤ ε :=
      ((h5.tendsto_zero i).eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
    have hev_step : ∀ᶠ m : ℕ in atTop, |x ((m : ℤ) + 1) i| ≤ K ε := by
      filter_upwards [Filter.eventually_ge_atTop (m₀ + lStar), hev_ν, hev_τ, hev_a, hev_b, hev_c,
        hev_I] with m hm_ge hν_ge hτ_ge ha_le hb_le hc_le hI_le
      have hmσ : σ ≤ m := (le_max_left σ m₁).trans ((Nat.le_add_right m₀ lStar).trans hm_ge)
      have hMε0 (j : Fin n) : 0 ≤ M j + ε := add_nonneg (hM0 j) hε.le
      have hleak : |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| ≤
          (sys.aLimsup i + ε) * (M i + ε) := by
        rw [abs_mul]
        exact mul_le_mul ha_le (hm₀_bound _ hν_ge i) (abs_nonneg _)
          (add_nonneg (sys.aLimsup_nonneg i) hε.le)
      have hdisc : |∑ j : Fin n, ∑ p : Fin P,
            sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤
          ∑ j : Fin n, ∑ p : Fin P,
            (sys.bLimsup i j p + ε) * activationEnvelope (sys.f i j p) (M j + ε) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [abs_mul]
        have hf_val : |sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| ≤
            activationEnvelope (sys.f i j p) (M j + ε) :=
          (abs_le_activationEnvelope_abs (hf i j p) _).trans <|
            monotoneOn_activationEnvelope (hf i j p) (abs_nonneg _) (hMε0 j)
              (hm₀_bound _ (hτ_ge j p) j)
        exact mul_le_mul (hb_le j p) hf_val (abs_nonneg _)
          (add_nonneg (h3.bLimsup_nonneg i j p) hε.le)
      have hdist : |∑ j : Fin n, sys.c i j m *
            ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
          ∑ j : Fin n, (sys.cLimsup i j + ε) *
            (activationEnvelope (sys.g i j) (M j + ε) +
              ε * activationEnvelope (sys.g i j) R) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul (hc_le j) ?_ (abs_nonneg _) (add_nonneg (h3.cLimsup_nonneg i j) hε.le)
        have hsum_term : Summable fun l : ℕ ↦
            sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j) :=
          sys.summable_distributedTerm_solution σ ψ h4.summable hg m i j
        rw [← hsum_term.sum_add_tsum_nat_add lStar]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · have hhead : |∑ l ∈ Finset.range lStar,
              sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
              ∑ l ∈ Finset.range lStar,
                |sys.ζ i j l| * activationEnvelope (sys.g i j) (M j + ε) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
            rw [abs_mul]
            have hl_lt : l < lStar := Finset.mem_range.mp hl
            have hml_ge : (m₀ : ℤ) ≤ (m : ℤ) - (l : ℤ) := by omega
            have hg_val : |sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| ≤
                activationEnvelope (sys.g i j) (M j + ε) :=
              (abs_le_activationEnvelope_abs (hg i j) _).trans <|
                monotoneOn_activationEnvelope (hg i j) (abs_nonneg _) (hMε0 j)
                  (hm₀_bound _ hml_ge j)
            exact mul_le_mul_of_nonneg_left hg_val (abs_nonneg _)
          have hsum_ζ_le : (∑ l ∈ Finset.range lStar, |sys.ζ i j l|) ≤ 1 :=
            ((h4.summable i j).sum_le_tsum (Finset.range lStar) fun _ _ ↦ abs_nonneg _).trans_eq
              (h4.tsum_eq_one i j)
          rw [← Finset.sum_mul] at hhead
          exact hhead.trans (mul_le_of_le_one_left
            (activationEnvelope_nonneg (hg i j) (hMε0 j)) hsum_ζ_le)
        · have hgR0 : 0 ≤ activationEnvelope (sys.g i j) R :=
            activationEnvelope_nonneg (hg i j) hR0
          have htail_ζ_sum : Summable fun k : ℕ ↦ |sys.ζ i j (k + lStar)| :=
            (summable_nat_add_iff lStar).mpr (h4.summable i j)
          have hdom_tail : Summable fun k : ℕ ↦
              |sys.ζ i j (k + lStar)| * activationEnvelope (sys.g i j) R :=
            htail_ζ_sum.mul_right _
          have hterm_tail_bound (k : ℕ) :
              ‖sys.ζ i j (k + lStar) * sys.g i j (x ((m : ℤ) - ((k + lStar : ℕ) : ℤ)) j)‖ ≤
                |sys.ζ i j (k + lStar)| * activationEnvelope (sys.g i j) R := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (abs_le_activationEnvelope_abs (hg i j) _).trans <|
              monotoneOn_activationEnvelope (hg i j) (abs_nonneg _) hR0 (hx_abs_le _ j)
          have hnorm_tail_sum : Summable fun k : ℕ ↦
              ‖sys.ζ i j (k + lStar) * sys.g i j (x ((m : ℤ) - ((k + lStar : ℕ) : ℤ)) j)‖ :=
            Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail_bound hdom_tail
          rw [← Real.norm_eq_abs]
          have htsum_tail :
              ‖∑' k : ℕ, sys.ζ i j (k + lStar) *
                sys.g i j (x ((m : ℤ) - ((k + lStar : ℕ) : ℤ)) j)‖ ≤
              (∑' k : ℕ, |sys.ζ i j (k + lStar)|) * activationEnvelope (sys.g i j) R := by
            refine (norm_tsum_le_tsum_norm hnorm_tail_sum).trans ?_
            exact (hnorm_tail_sum.tsum_le_tsum hterm_tail_bound hdom_tail).trans_eq tsum_mul_right
          exact htsum_tail.trans (mul_le_mul_of_nonneg_right (hlStar lStar le_rfl j).le hgR0)
      have htri : |x ((m : ℤ) + 1) i| ≤
          |sys.a i m * x ((m : ℤ) - (sys.ν i m : ℤ)) i| +
            |∑ j : Fin n, ∑ p : Fin P,
              sys.b i j p m * sys.f i j p (x ((m : ℤ) - (sys.τ i j p m : ℤ)) j)| +
            |∑ j : Fin n, sys.c i j m *
              ∑' l : ℕ, sys.ζ i j l * sys.g i j (x ((m : ℤ) - (l : ℤ)) j)| +
            |sys.extInput i m| :=
        sys.abs_solution_step_le σ ψ hmσ i
      dsimp only [K]
      linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_step
    refine Filter.limsup_le_of_le (hcu i) (Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩)
    have hsub : N ≤ k - 1 := by omega
    have hk_eq : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
    rw [hk_eq]
    exact hN (k - 1) hsub
  have htendsto_K : Tendsto K (𝓝[>] (0 : ℝ)) (𝓝 target) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hshift (j : Fin n) : Tendsto (fun ε : ℝ ↦ M j + ε) (𝓝[>] (0 : ℝ))
        (𝓝[Set.Ici 0] (M j)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [add_zero] using tendsto_const_nhds.add hid
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact add_nonneg (hM0 j) (Set.mem_Ioi.mp hε).le
    have ht1 : Tendsto (fun ε : ℝ ↦ (sys.aLimsup i + ε) * (M i + ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (sys.aLimsup i * M i)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hid).mul (tendsto_const_nhds.add hid)
    have ht2 : Tendsto (fun ε : ℝ ↦ ∑ j : Fin n, ∑ p : Fin P,
          (sys.bLimsup i j p + ε) * activationEnvelope (sys.f i j p) (M j + ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j : Fin n, ∑ p : Fin P,
          sys.bLimsup i j p * activationEnvelope (sys.f i j p) (M j))) := by
      refine tendsto_sum_finset fun j _ ↦ tendsto_sum_finset fun p _ ↦ ?_
      have hf_lim :=
        ((continuousOn_activationEnvelope (hf i j p)).continuousWithinAt (hM0 j)).tendsto.comp
          (hshift j)
      simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds.add hid).mul hf_lim
    have ht3 : Tendsto (fun ε : ℝ ↦ ∑ j : Fin n, (sys.cLimsup i j + ε) *
          (activationEnvelope (sys.g i j) (M j + ε) + ε * activationEnvelope (sys.g i j) R))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ j : Fin n, sys.cLimsup i j * activationEnvelope (sys.g i j) (M j))) := by
      refine tendsto_sum_finset fun j _ ↦ ?_
      have hg_lim :=
        ((continuousOn_activationEnvelope (hg i j)).continuousWithinAt (hM0 j)).tendsto.comp
          (hshift j)
      have hinner : Tendsto (fun ε : ℝ ↦
            activationEnvelope (sys.g i j) (M j + ε) + ε * activationEnvelope (sys.g i j) R)
          (𝓝[>] (0 : ℝ)) (𝓝 (activationEnvelope (sys.g i j) (M j))) := by
        simpa only [Function.comp_def, zero_mul, add_zero] using
          hg_lim.add (hid.mul tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds.add hid).mul hinner
    have hall := ((ht1.add ht2).add ht3).add hid
    have htarget_eq : sys.aLimsup i * M i +
        (∑ j : Fin n, ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (M j)) +
        (∑ j : Fin n, sys.cLimsup i j * activationEnvelope (sys.g i j) (M j)) + 0 = target := by
      dsimp only [target]
      rw [add_zero, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ add_comm _ _
    exact htarget_eq ▸ hall
  refine ge_of_tendsto htendsto_K ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hM_le_K ε (Set.mem_Ioi.mp hε)

/-- Under hypotheses `(H1)`–`(H5)` and `SatisfiesBoundedH6Star sys F G`, there exists a
nonnegative vector `S : Fin n → ℝ` majorizing every coordinate superior limit
`Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop` and satisfying the
asymptotic envelope fixed-point system with coefficients `aLimsup`, `bLimsup`, and `cLimsup`. -/
theorem exists_limsup_le_fixedPt_of_boundedH6Star {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (hb6 : sys.SatisfiesBoundedH6Star F G) (σ : ℕ) (ψ : PastHistory n) :
    ∃ S : Fin n → ℝ, 0 ≤ S ∧
      (∀ i : Fin n, Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop ≤ S i) ∧
      ∀ i : Fin n, S i = (1 / (1 - sys.aLimsup i)) * ∑ j : Fin n,
        (sys.cLimsup i j * activationEnvelope (sys.g i j) (S j) +
          ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (S j)) := by
  have hbdd := sys.isBounded_range_solution_of_boundedH6Star h1 h3 h4 h5 hb6 σ ψ
  obtain ⟨h6s, hBf_ex, hBg_ex⟩ := satisfiesBoundedH6Star_iff.mp hb6
  obtain ⟨hf_h6s, hg_h6s⟩ := satisfiesH6Star_iff.mp h6s
  have hf (i j : Fin n) (p : Fin P) : Continuous (sys.f i j p) := (hf_h6s i j p).continuous
  have hg (i j : Fin n) : Continuous (sys.g i j) := (hg_h6s i j).continuous
  obtain ⟨hM0, hM_sub⟩ :=
    limsup_abs_solution_nonneg_and_le_envelopeOp_mHat h1 h2 h3 h4 h5 hf hg hbdd
  let Bf : Fin n → Fin n → Fin P → ℝ := fun i j p ↦ max 0 (hBf_ex i j p).choose
  let Bg : Fin n → Fin n → ℝ := fun i j ↦ max 0 (hBg_ex i j).choose
  have hBf (i j : Fin n) (p : Fin P) (u : ℝ) : |sys.f i j p u| ≤ Bf i j p :=
    ((hBf_ex i j p).choose_spec u).trans (le_max_right _ _)
  have hBg (i j : Fin n) (u : ℝ) : |sys.g i j u| ≤ Bg i j :=
    ((hBg_ex i j).choose_spec u).trans (le_max_right _ _)
  let S₀ : Fin n → ℝ := fun i ↦ (1 / (1 - sys.aLimsup i)) * ∑ j : Fin n,
    (sys.cLimsup i j * Bg i j + ∑ p : Fin P, sys.bLimsup i j p * Bf i j p)
  have h_env_le_S₀ : ∀ {v : Fin n → ℝ}, 0 ≤ v →
      envelopeOp sys sys.aLimsup sys.bLimsup sys.cLimsup v ≤ S₀ := fun {v} hv i ↦ by
    dsimp only [envelopeOp, S₀]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_)
      (one_div_nonneg.mpr (sub_pos.mpr (h1.aLimsup_lt_one i)).le)
    · exact mul_le_mul_of_nonneg_left
        (activationEnvelope_le_of_abs_le (hg i j) (hBg i j) (hv j)) (h3.cLimsup_nonneg i j)
    · exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        (activationEnvelope_le_of_abs_le (hf i j p) (hBf i j p) (hv j)) (h3.bLimsup_nonneg i j p)
  have hMS₀ := hM_sub.trans (h_env_le_S₀ hM0)
  have hS₀_super := h_env_le_S₀ (hM0.trans hMS₀)
  obtain ⟨S, hS0, hMS, hS_eq⟩ := exists_fixedPt_of_sub_and_super sys
    (fun i ↦ h1.aLimsup_lt_one i) h3.bLimsup_nonneg h3.cLimsup_nonneg hf hg hM0 hM_sub hMS₀
    hS₀_super
  exact ⟨S, hS0, hMS, hS_eq⟩

/-- Under hypotheses `(H1)`–`(H6)`, there exists a nonnegative vector `S : Fin n → ℝ` majorizing
every coordinate superior limit
`Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop` and satisfying the
asymptotic envelope fixed-point system with coefficients `aLimsup`, `bLimsup`, and `cLimsup`. -/
theorem exists_limsup_le_fixedPt_of_h6 {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6 : sys.SatisfiesH6 F G) (σ : ℕ) (ψ : PastHistory n) :
    ∃ S : Fin n → ℝ, 0 ≤ S ∧
      (∀ i : Fin n, Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop ≤ S i) ∧
      ∀ i : Fin n, S i = (1 / (1 - sys.aLimsup i)) * ∑ j : Fin n,
        (sys.cLimsup i j * activationEnvelope (sys.g i j) (S j) +
          ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (S j)) :=
  sys.exists_limsup_le_fixedPt_of_boundedH6Star h1 h2 h3 h4 h5 h6.satisfiesBoundedH6Star σ ψ

/-- Under hypotheses `(H1)`–`(H5)`, `(H6*)`, and singular permutation-irreducible M-matrix
structure of `sys.mPlus F G`, there exists a nonnegative vector `S : Fin n → ℝ` majorizing every
coordinate superior limit `Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop`
and satisfying the envelope fixed-point system with coefficients `aSup`, `bSup`, and `cSup`. -/
theorem exists_limsup_le_fixedPt_of_h6Star_singular_irreducible {sys : DiscreteHopfieldSystem n P}
    {F : Fin n → Fin n → Fin P → ℝ} {G : Fin n → Fin n → ℝ}
    (h1 : sys.SatisfiesH1) (h2 : sys.SatisfiesH2) (h3 : sys.SatisfiesH3) (h4 : sys.SatisfiesH4)
    (h5 : sys.SatisfiesH5) (h6s : sys.SatisfiesH6Star F G)
    (hsing : (sys.mPlus F G).IsSingularMMatrix) (hirr : IsPermIrreducible (sys.mPlus F G))
    (σ : ℕ) (ψ : PastHistory n) :
    ∃ S : Fin n → ℝ, 0 ≤ S ∧
      (∀ i : Fin n, Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop ≤ S i) ∧
      ∀ i : Fin n, S i = (1 / (1 - sys.aSup i)) * ∑ j : Fin n,
        (sys.cSup i j * activationEnvelope (sys.g i j) (S j) +
          ∑ p : Fin P, sys.bSup i j p * activationEnvelope (sys.f i j p) (S j)) := by
  obtain ⟨hf_h6s, hg_h6s⟩ := satisfiesH6Star_iff.mp h6s
  have hbdd := sys.isBounded_range_solution_of_h6Star_singular_irreducible h3 h4 h5 h6s hsing hirr
    σ ψ
  have hf (i j : Fin n) (p : Fin P) : Continuous (sys.f i j p) := (hf_h6s i j p).continuous
  have hg (i j : Fin n) : Continuous (sys.g i j) := (hg_h6s i j).continuous
  obtain ⟨hM0, hM_hat⟩ :=
    limsup_abs_solution_nonneg_and_le_envelopeOp_mHat h1 h2 h3 h4 h5 hf hg hbdd
  let M : Fin n → ℝ :=
    fun i ↦ Filter.limsup (fun m : ℕ ↦ |sys.solution σ ψ (m : ℤ) i|) Filter.atTop
  have h1_lt : ∀ i : Fin n, sys.aSup i < 1 := satisfiesH1_iff.mp h1
  have hM_sub : M ≤ envelopeOp sys sys.aSup sys.bSup sys.cSup M := fun i ↦ by
    refine (hM_hat i).trans ?_
    dsimp only [envelopeOp]
    have h1a_sup : 0 < 1 - sys.aSup i := sub_pos.mpr (h1_lt i)
    have hdiv_le : 1 / (1 - sys.aLimsup i) ≤ 1 / (1 - sys.aSup i) :=
      one_div_le_one_div_of_le h1a_sup (sub_le_sub_left (sys.aLimsup_le_aSup i) 1)
    have hsum_nonneg : 0 ≤ ∑ j : Fin n,
        (sys.cLimsup i j * activationEnvelope (sys.g i j) (M j) +
          ∑ p : Fin P, sys.bLimsup i j p * activationEnvelope (sys.f i j p) (M j)) := by
      refine Finset.sum_nonneg fun j _ ↦ add_nonneg ?_ ?_
      · exact mul_nonneg (h3.cLimsup_nonneg i j) (activationEnvelope_nonneg (hg i j) (hM0 j))
      · exact Finset.sum_nonneg fun p _ ↦
          mul_nonneg (h3.bLimsup_nonneg i j p) (activationEnvelope_nonneg (hf i j p) (hM0 j))
    refine mul_le_mul hdiv_le (Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_) hsum_nonneg
      (one_div_nonneg.mpr h1a_sup.le)
    · exact mul_le_mul_of_nonneg_right (h3.cLimsup_le_cSup i j)
        (activationEnvelope_nonneg (hg i j) (hM0 j))
    · exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (h3.bLimsup_le_bSup i j p)
        (activationEnvelope_nonneg (hf i j p) (hM0 j))
  obtain ⟨d, hd_pos, hd_ker⟩ := exists_pos_mulVec_eq_zero_of_isPermIrreducible hsing hirr
  have _ : NeZero n := ⟨hirr.pos.ne'⟩
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ M i / d i)
  have hc0 : 0 ≤ c :=
    (div_nonneg (hM0 0) (hd_pos 0).le).trans
      (Finset.le_sup' (fun i : Fin n ↦ M i / d i) (Finset.mem_univ 0))
  let S₀ : Fin n → ℝ := fun i ↦ c * d i
  have hMS₀ : M ≤ S₀ := fun i ↦ by
    have hle : M i / d i ≤ c := Finset.le_sup' (fun k : Fin n ↦ M k / d k) (Finset.mem_univ i)
    exact (div_le_iff₀ (hd_pos i)).mp hle
  have hS₀_nonneg (j : Fin n) : 0 ≤ S₀ j := mul_nonneg hc0 (hd_pos j).le
  have hS₀_super : envelopeOp sys sys.aSup sys.bSup sys.cSup S₀ ≤ S₀ := fun i ↦ by
    dsimp only [envelopeOp]
    have hsum_le : (∑ j : Fin n,
          (sys.cSup i j * activationEnvelope (sys.g i j) (S₀ j) +
            ∑ p : Fin P, sys.bSup i j p * activationEnvelope (sys.f i j p) (S₀ j))) ≤
        c * ∑ j : Fin n,
          (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hg_le : sys.cSup i j * activationEnvelope (sys.g i j) (S₀ j) ≤
          sys.cSup i j * (G i j * (c * d j)) :=
        mul_le_mul_of_nonneg_left ((hg_h6s i j).activationEnvelope_le_mul (hS₀_nonneg j))
          (sys.cSup_nonneg i j)
      have hf_le : (∑ p : Fin P, sys.bSup i j p * activationEnvelope (sys.f i j p) (S₀ j)) ≤
          ∑ p : Fin P, sys.bSup i j p * (F i j p * (c * d j)) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          ((hf_h6s i j p).activationEnvelope_le_mul (hS₀_nonneg j)) (sys.bSup_nonneg i j p)
      have hrew : sys.cSup i j * (G i j * (c * d j)) +
          (∑ p : Fin P, sys.bSup i j p * (F i j p * (c * d j))) =
          c * ((sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j) := by
        have hsum_rew : (∑ p : Fin P, sys.bSup i j p * (F i j p * (c * d j))) =
            (∑ p : Fin P, sys.bSup i j p * F i j p) * (c * d j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by ring
        rw [hsum_rew]
        ring
      exact (add_le_add hg_le hf_le).trans_eq hrew
    have hd_row : ∑ j : Fin n,
        (sys.cSup i j * G i j + ∑ p : Fin P, sys.bSup i j p * F i j p) * d j =
        (1 - sys.aSup i) * d i := by
      have hrow : ((sys.mPlus F G) *ᵥ d) i = 0 := congrFun hd_ker i
      rw [mPlus_def, dPlus_def, diag_sub_of_mulVec_apply] at hrow
      linarith
    have h1a : 0 < 1 - sys.aSup i := sub_pos.mpr (h1_lt i)
    calc (1 / (1 - sys.aSup i)) * ∑ j : Fin n,
          (sys.cSup i j * activationEnvelope (sys.g i j) (S₀ j) +
            ∑ p : Fin P, sys.bSup i j p * activationEnvelope (sys.f i j p) (S₀ j))
        ≤ (1 / (1 - sys.aSup i)) * (c * ((1 - sys.aSup i) * d i)) := by
          rw [← hd_row]
          exact mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr h1a.le)
      _ = S₀ i := by
          dsimp only [S₀]
          field_simp [h1a.ne']
  obtain ⟨S, hS0, hMS, hS_eq⟩ := exists_fixedPt_of_sub_and_super sys h1_lt sys.bSup_nonneg
    sys.cSup_nonneg hf hg hM0 hM_sub hMS₀ hS₀_super
  exact ⟨S, hS0, hMS, hS_eq⟩

end LimsupFixedPoint

end DiscreteHopfieldSystem

end Papers.arxiv_2502_11016
