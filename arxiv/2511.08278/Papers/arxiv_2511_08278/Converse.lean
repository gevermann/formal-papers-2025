module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Haobo Jia, Zhuqing Jia, "Robust
   Dynamic Coded Distributed Storage with Partially Storage Constrained Servers",
   arXiv:2511.08278 (v1), https://arxiv.org/abs/2511.08278v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_08278/README.md.
-/

public import Papers.arxiv_2511_08278.Model
import Papers.arxiv_2511_08278.EntropyTools

/-!
# Information-Theoretic Converse Bounds for Partially Storage-Constrained RDCDS

Information-theoretic converse proofs for Robust Dynamic Coded Distributed Storage (RDCDS) with
partially storage-constrained servers, establishing parameter feasibility, deterministic-recovery
and secrecy propagation lemmas, and operational lower bounds on the update threshold, download cost,
and upload cost under standard Lean axioms.

## Main declarations

- Parameter feasibility: `lt_Rr_of_lt_Kc`, `Kc_le_Rr_of_ge`, `recover_lt_or_le_of_storageState`.
- Core information-theoretic lemmas: `sum_stor_entropy_ge_L_of_update`,
  `mutualInfo_storage_union_eq_zero_of_update`, `sum_ul_entropy_ge_L_of_update`.
- Operational converse bounds: `X_le_omega_of_hasUpdateThreshold`, `updateThreshold_ge`,
  `steadyState_security`, `downloadCost_ge_minDownloadLP_of_security`,
  `downloadCost_ge_minDownloadLP`, `uploadCost_ge_minUploadLP`.

## Source correspondence

In `rdcds.tex` (`arXiv:2511.08278v1`):
- Section II (`Problem Statement`, `S < R_r` remark): `lt_Rr_of_lt_Kc`, `Kc_le_Rr_of_ge`,
  `recover_lt_or_le_of_storageState`.
- Section IV (`Converse Proof of Theorem 1`): `sum_stor_entropy_ge_L_of_update`,
  `mutualInfo_storage_union_eq_zero_of_update`, `sum_ul_entropy_ge_L_of_update`,
  `X_le_omega_of_hasUpdateThreshold`, `updateThreshold_ge`, `steadyState_security`,
  `downloadCost_ge_minDownloadLP_of_security`, `downloadCost_ge_minDownloadLP`,
  `uploadCost_ge_minUploadLP`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_08278

universe u v s w

/-! ### Private information-theoretic helpers -/

section Helpers

private lemma two_le_card_field (F : Type u) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma L_pos_real (p : RDCDSParams) : (0 : ℝ) < p.L := by exact_mod_cast p.L_pos

private lemma Kc_pos_real (p : RDCDSParams) : (0 : ℝ) < p.K_c := by exact_mod_cast p.Kc_pos

private lemma aemeasurable_pi_sub {Ω I : Type*} [MeasurableSpace Ω]
    {α : I → Type*} [∀ i, MeasurableSpace (α i)] (P : Measure Ω)
    {f : ∀ i : I, Ω → α i} (hf : ∀ i, Measurable (f i)) (S : Finset I) :
    AEMeasurable (fun ω (i : S) ↦ f i.1 ω) P :=
  (Measurable.of_eval fun i ↦ hf i.1).aemeasurable

private lemma measurable_pi_sub_apply {I : Type*} {α : I → Type*}
    [∀ i, MeasurableSpace (α i)] (S : Finset I) (i : I) (hi : i ∈ S) :
    Measurable (fun f : ∀ j : S, α j.1 ↦ f ⟨i, hi⟩) :=
  measurable_pi_apply (⟨i, hi⟩ : ↥S)

private lemma condEntropyRVReal_eval {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) (g : Y → X) (hg : Measurable g) :
    condEntropyRVReal (fun ω ↦ g (V ω)) V P = 0 :=
  condEntropyRVReal_comp_self hg hV

private lemma condEntropyRVReal_fst {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U (fun ω ↦ (U ω, V ω)) P = 0 :=
  condEntropyRVReal_eval (hU.prodMk hV) Prod.fst measurable_fst

private lemma condEntropyRVReal_self {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {U : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVReal U U P = 0 :=
  condEntropyRVReal_eval hU id measurable_id

private lemma mutualInfoRV_prod_right_eq_zero_of_indep {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [Finite Y] [Finite Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {A : Ω → X} {B : Ω → Y} {C : Ω → Z} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) (hAB_C : mutualInfoRV (fun ω ↦ (A ω, B ω)) C P = 0)
    (hAB : mutualInfoRV A B P = 0) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P = 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype Z := Fintype.ofFinite Z
  have h1 := toReal_mutualInfoRV_eq_add_sub_joint (hA.prodMk hB) hC
  rw [hAB_C, ENNReal.toReal_zero] at h1
  have h2 := toReal_mutualInfoRV_eq_add_sub_joint hA hB
  rw [hAB, ENNReal.toReal_zero] at h2
  have h3 := shannonEntropyRVReal_prod_le_add hB hC
  have h4 : shannonEntropyRVReal (fun ω ↦ ((A ω, B ω), C ω)) P =
      shannonEntropyRVReal (fun ω ↦ (A ω, (B ω, C ω))) P :=
    (shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc ((hA.prodMk hB).prodMk hC)).symm
  have h5 := toReal_mutualInfoRV_eq_add_sub_joint hA (hB.prodMk hC)
  have hle : (mutualInfoRV A (fun ω ↦ (B ω, C ω)) P).toReal ≤ 0 := by linarith
  exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right
    (mutualInfoRV_ne_top_of_fintype A (fun ω ↦ (B ω, C ω)) P)

private lemma qaryEntropyRV_le_of_condEntropy_eq_zero_indep (F : Type*) [Fintype F]
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {A : Ω → X} {B : Ω → Y} {C : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hdet : condEntropyRVReal A (fun ω ↦ (B ω, C ω)) P = 0)
    (hindep : mutualInfoRV A C P = 0) :
    qaryEntropyRV F A P ≤ qaryEntropyRV F B P := by
  have hI : qaryMutualInfoRV F A C P = 0 := by
    rw [qaryMutualInfoRV_def, hindep, ENNReal.toReal_zero, zero_div]
  have hH0 : qaryCondEntropyRV F A (fun ω ↦ (B ω, C ω)) P = 0 := by
    rw [qaryCondEntropyRV_def, hdet, zero_div]
  have h1 := qaryMutualInfoRV_eq_sub_qaryCondEntropyRV F hA hC
  rw [hI] at h1
  have h2 := qaryCondMutualInfoRV_eq_sub F hA hB hC
  rw [hH0, sub_zero] at h2
  have h3 := qaryCondMutualInfoRV_le_qaryCondEntropyRV F hB hA hC
  rw [qaryCondMutualInfoRV_comm F hB hA hC] at h3
  have h4 := qaryCondEntropyRV_le_qaryEntropyRV F hB hC
  linarith

private lemma constrainedSet_card (p : RDCDSParams) :
    (Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)).card = p.S := by
  let e : { n : Fin p.N // n.val < p.S } ≃ Fin p.S :=
    { toFun := fun n ↦ ⟨n.1.val, n.2⟩
      invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt p.hS_le⟩, k.isLt⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← Fintype.card_subtype]
  simpa [Fintype.card_fin] using Fintype.card_congr e

end Helpers

section StorageHelpers

variable {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]

private lemma qaryEntropyRV_msg_eq (st : StorageState p F Ω P Storage) :
    qaryEntropyRV F st.msg P = p.L :=
  qaryEntropyRV_uniform_pi (two_le_card_field F) st.unif_msg

private lemma aemeasurable_stor (st : StorageState p F Ω P Storage) :
    AEMeasurable (fun ω n ↦ st.stor n ω) P :=
  (Measurable.of_eval st.measurable_stor).aemeasurable

private lemma stor_recover_zero_cond (st : StorageState p F Ω P Storage) :
    condEntropyRVReal st.msg (fun ω n ↦ st.stor n ω) P = 0 := by
  obtain ⟨R, _, hR⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin p.N)))
    (by simpa [Finset.card_univ, Fintype.card_fin] using p.hRr_le)
  have hstor := aemeasurable_stor st
  have hsub := condEntropyRVReal_eval hstor (fun f (n : R) ↦ f n.1)
    (Measurable.of_eval fun n : R ↦ measurable_pi_apply n.1)
  exact condEntropyRVReal_eq_zero_trans (st.measurable_msg.aemeasurable (μ := P))
    (aemeasurable_pi_sub P st.measurable_stor R) hstor (st.recover R hR) hsub

variable {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]

private lemma qaryEntropyRV_incr_eq (u : UpdateStep st₀ st₁ Upload) :
    qaryEntropyRV F u.incr P = p.L :=
  qaryEntropyRV_uniform_pi (two_le_card_field F) u.unif_incr

private lemma mutualInfoRV_incr_stor_ul_eq_zero (u : UpdateStep st₀ st₁ Upload)
    {𝒳 : Finset (Fin p.N)} (hdisj : Disjoint 𝒳 u.drop) (hcard : 𝒳.card = u.X) :
    mutualInfoRV u.incr (fun ω ↦ (fun n ↦ st₀.stor n ω, fun n : 𝒳 ↦ u.ul n.1 ω)) P = 0 := by
  have hsub : 𝒳 ⊆ Finset.univ \ u.drop := Finset.subset_sdiff.2 ⟨Finset.subset_univ 𝒳, hdisj⟩
  have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
  have hstor := aemeasurable_stor st₀
  have hul_all := aemeasurable_pi_sub P u.measurable_ul (Finset.univ \ u.drop)
  have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
  have hdet_X := condEntropyRVReal_eval (hincr.prodMk hul_all)
    (fun q ↦ (q.1, Finset.restrict₂ (π := Upload) hsub q.2))
    (measurable_fst.prodMk
      (Measurable.of_eval fun n ↦ (measurable_pi_sub_apply _ n.1 (hsub n.2)).comp measurable_snd))
  have hIX_stor : mutualInfoRV (fun ω ↦ (u.incr ω, fun n : 𝒳 ↦ u.ul n.1 ω))
      (fun ω n ↦ st₀.stor n ω) P = 0 :=
    mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hincr.prodMk hul_X) (hincr.prodMk hul_all)
      hstor u.indep hdet_X
  have hI_swap := mutualInfoRV_prod_right_eq_zero_of_indep hincr hul_X hstor hIX_stor
    (u.xSecure 𝒳 hdisj hcard)
  rw [mutualInfoRV_comm hincr (hul_X.prodMk hstor)] at hI_swap
  have hswap := condEntropyRVReal_eval (hul_X.prodMk hstor) Prod.swap measurable_swap
  have hres := mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hstor.prodMk hul_X)
    (hul_X.prodMk hstor) hincr hI_swap hswap
  rwa [mutualInfoRV_comm (hstor.prodMk hul_X) hincr] at hres

private lemma L_le_qaryEntropyRV_of_update_recover (u : UpdateStep st₀ st₁ Upload)
    {Y Z : Type*} [Fintype Y] [Fintype Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {B : Ω → Y} {C : Ω → Z}
    (hB : AEMeasurable B P) (hC : AEMeasurable C P) {R : Finset (Fin p.N)}
    (hRcard : R.card = p.R_r)
    (hR_det : condEntropyRVReal (fun ω (n : R) ↦ st₁.stor n.1 ω) (fun ω ↦ (B ω, C ω)) P = 0)
    (hmsg0_det : condEntropyRVReal st₀.msg (fun ω ↦ (B ω, C ω)) P = 0)
    (hI0 : mutualInfoRV u.incr C P = 0) :
    (p.L : ℝ) ≤ qaryEntropyRV F B P := by
  have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hmsg1 : AEMeasurable st₁.msg P := st₁.measurable_msg.aemeasurable
  have hBC := hB.prodMk hC
  have hmsg1_det := condEntropyRVReal_eq_zero_trans hmsg1
    (aemeasurable_pi_sub P st₁.measurable_stor R) hBC (st₁.recover R hRcard) hR_det
  have hpair_det := condEntropyRVReal_prod_left_eq_zero hmsg1 hmsg0 hBC hmsg1_det hmsg0_det
  have hincr_pair : condEntropyRVReal u.incr (fun ω ↦ (st₁.msg ω, st₀.msg ω)) P = 0 := by
    have hcorr : st₁.msg = fun ω ↦ st₀.msg ω + u.incr ω := funext u.correct
    rw [hcorr]
    exact condEntropyRVReal_add_sub_eq_zero hmsg0 hincr
  have hincr_det := condEntropyRVReal_eq_zero_trans hincr (hmsg1.prodMk hmsg0) hBC
    hincr_pair hpair_det
  have hle := qaryEntropyRV_le_of_condEntropy_eq_zero_indep F hincr hB hC hincr_det hI0
  rwa [qaryEntropyRV_incr_eq u] at hle

private lemma condEntropy_stor1_of_ul_stor0 (u : UpdateStep st₀ st₁ Upload)
    {n : Fin p.N} (hn : n ∉ u.drop) {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {V : Ω → Y} (hV : AEMeasurable V P)
    (h0 : condEntropyRVReal (st₀.stor n) V P = 0)
    (hul : condEntropyRVReal (u.ul n) V P = 0) :
    condEntropyRVReal (st₁.stor n) V P = 0 :=
  condEntropyRVReal_eq_zero_trans (st₁.measurable_stor n).aemeasurable
    ((st₀.measurable_stor n).aemeasurable.prodMk (u.measurable_ul n).aemeasurable)
    hV (u.stor_trans n hn)
    (condEntropyRVReal_prod_left_eq_zero (st₀.measurable_stor n).aemeasurable
      (u.measurable_ul n).aemeasurable hV h0 hul)

private lemma updateStep_drop_card_lt (u : UpdateStep st₀ st₁ Upload) :
    u.drop.card < p.R_r := by
  by_contra hge
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq (le_of_not_gt hge)
  have hstor0 := aemeasurable_stor st₀
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hmsg1 : AEMeasurable st₁.msg P := st₁.measurable_msg.aemeasurable
  have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
  have heq : (fun ω (n : R) ↦ st₁.stor n.1 ω) = fun ω (n : R) ↦ st₀.stor n.1 ω := by
    funext ω ⟨n, hn⟩; exact congrArg (fun f ↦ f ω) (u.stor_drop n (hRsub hn))
  have hrec1 : condEntropyRVReal st₁.msg (fun ω (n : R) ↦ st₀.stor n.1 ω) P = 0 := by
    rw [← heq]; exact st₁.recover R hRcard
  have hsub := condEntropyRVReal_eval hstor0 (fun f (n : R) ↦ f n.1)
    (Measurable.of_eval fun n : R ↦ measurable_pi_apply n.1)
  have hmsg1_0 := condEntropyRVReal_eq_zero_trans hmsg1
    (aemeasurable_pi_sub P st₀.measurable_stor R) hstor0 hrec1 hsub
  have hpair := condEntropyRVReal_prod_left_eq_zero hmsg1 hmsg0 hstor0 hmsg1_0
    (stor_recover_zero_cond st₀)
  have hincr_pair : condEntropyRVReal u.incr (fun ω ↦ (st₁.msg ω, st₀.msg ω)) P = 0 := by
    have hcorr : st₁.msg = fun ω ↦ st₀.msg ω + u.incr ω := funext u.correct
    rw [hcorr]
    exact condEntropyRVReal_add_sub_eq_zero hmsg0 hincr
  have hincr_stor := condEntropyRVReal_eq_zero_trans hincr (hmsg1.prodMk hmsg0) hstor0
    hincr_pair hpair
  have hul_all := aemeasurable_pi_sub P u.measurable_ul (Finset.univ \ u.drop)
  have hindep_incr := mutualInfoRV_eq_zero_of_condEntropy_eq_zero hincr (hincr.prodMk hul_all)
    hstor0 u.indep (condEntropyRVReal_fst hincr hul_all)
  have hsub_eq := qaryMutualInfoRV_eq_sub_qaryCondEntropyRV F hincr hstor0
  have hzero1 : qaryMutualInfoRV F u.incr (fun ω n ↦ st₀.stor n ω) P = 0 := by
    rw [qaryMutualInfoRV_def, hindep_incr, ENNReal.toReal_zero, zero_div]
  have hzero2 : qaryCondEntropyRV F u.incr (fun ω n ↦ st₀.stor n ω) P = 0 := by
    rw [qaryCondEntropyRV_def, hincr_stor, zero_div]
  rw [hzero1, hzero2, sub_zero] at hsub_eq
  rw [qaryEntropyRV_incr_eq] at hsub_eq
  linarith [L_pos_real p]

end StorageHelpers

/-! ### Parameter feasibility from `StorageState` -/

section ParameterFeasibility

variable {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]

private lemma Kc_le_Rr_of_Rr_le_S (st : StorageState p F Ω P Storage) (hRrS : p.R_r ≤ p.S) :
    p.K_c ≤ p.R_r := by
  let C := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)
  have hCcard : C.card = p.S := constrainedSet_card p
  obtain ⟨R, hRC, hRcard⟩ := Finset.exists_subset_card_eq (hCcard ▸ hRrS : p.R_r ≤ C.card)
  have hmsg : AEMeasurable st.msg P := st.measurable_msg.aemeasurable
  have hstorR := aemeasurable_pi_sub P st.measurable_stor R
  have hsum : (p.L : ℝ) ≤ (p.R_r : ℝ) * ((p.L : ℝ) / p.K_c) := by
    calc (p.L : ℝ) = qaryEntropyRV F st.msg P := (qaryEntropyRV_msg_eq st).symm
      _ ≤ qaryEntropyRV F (fun ω (n : R) ↦ st.stor n.1 ω) P :=
          qaryEntropyRV_le_of_condEntropy_eq_zero F hmsg hstorR (st.recover R hRcard)
      _ ≤ ∑ n ∈ R, qaryEntropyRV F (st.stor n) P :=
          qaryEntropyRV_pi_finset_le_sum F R st.stor
            (fun n ↦ (st.measurable_stor n).aemeasurable : ∀ n, AEMeasurable (st.stor n) P)
      _ ≤ ∑ _n ∈ R, ((p.L : ℝ) / p.K_c) :=
          Finset.sum_le_sum fun n hn ↦ st.storageBound n (Finset.mem_filter.1 (hRC hn)).2
      _ = (p.R_r : ℝ) * ((p.L : ℝ) / p.K_c) := by rw [Finset.sum_const, nsmul_eq_mul, hRcard]
  have hL := L_pos_real p
  have hKc := Kc_pos_real p
  have hmul : (p.L : ℝ) * p.K_c ≤ (p.L : ℝ) * p.R_r := by
    calc (p.L : ℝ) * p.K_c ≤ ((p.R_r : ℝ) * ((p.L : ℝ) / p.K_c)) * p.K_c :=
          mul_le_mul_of_nonneg_right hsum hKc.le
      _ = (p.L : ℝ) * p.R_r := by field_simp
  exact_mod_cast le_of_mul_le_mul_left hmul hL

/-- When `S < K_c`, any valid `StorageState` forces `S < R_r` (`R_r`-recoverability cannot hold
from constrained servers alone). -/
theorem lt_Rr_of_lt_Kc (hSKc : p.S < p.K_c) (st : StorageState p F Ω P Storage) :
    p.S < p.R_r := by
  by_contra hle
  have hKcRr := Kc_le_Rr_of_Rr_le_S st (le_of_not_gt hle)
  omega

/-- When `K_c ≤ S`, any valid `StorageState` forces `K_c ≤ R_r`. -/
theorem Kc_le_Rr_of_ge (hKcS : p.K_c ≤ p.S) (st : StorageState p F Ω P Storage) :
    p.K_c ≤ p.R_r := by
  by_contra hlt
  exact hlt (Kc_le_Rr_of_Rr_le_S st ((lt_of_not_ge hlt).le.trans hKcS))

/-- Any valid `StorageState` guarantees parameter feasibility `p.S < p.R_r ∨ p.K_c ≤ p.R_r`. -/
theorem recover_lt_or_le_of_storageState (st : StorageState p F Ω P Storage) :
    p.S < p.R_r ∨ p.K_c ≤ p.R_r := by
  rcases lt_or_ge p.S p.K_c with hlt | hge
  · exact Or.inl (lt_Rr_of_lt_Kc hlt st)
  · exact Or.inr (Kc_le_Rr_of_ge hge st)

end ParameterFeasibility

/-! ### Core information-theoretic converse lemmas -/

section CoreLemmas

variable {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)]

private lemma condEntropy_stor_union_and_msg_given_stor_ul {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) {𝒳 : Finset (Fin p.N)} :
    condEntropyRVReal
      (fun ω ↦ (fun (n : ↥(𝒳 ∪ u.drop)) ↦ st₁.stor n.1 ω, st₀.msg ω))
      (fun ω ↦ (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω)) P = 0 := by
  have hstor0 := aemeasurable_stor st₀
  have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
  have hpair := hstor0.prodMk hul_X
  have hstor1_union := aemeasurable_pi_sub P st₁.measurable_stor (𝒳 ∪ u.drop)
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hmsg0_det := condEntropyRVReal_eq_zero_trans hmsg0 hstor0 hpair (stor_recover_zero_cond st₀)
    (condEntropyRVReal_fst hstor0 hul_X)
  have hstor1_det : condEntropyRVReal (fun ω (n : ↥(𝒳 ∪ u.drop)) ↦ st₁.stor n.1 ω)
      (fun ω ↦ (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω)) P = 0 := by
    refine condEntropyRVReal_pi_eq_zero_of_forall
      (fun n ↦ (st₁.measurable_stor n).aemeasurable) hpair fun ⟨n, hn⟩ ↦ ?_
    have h0 := condEntropyRVReal_eval hpair (fun q ↦ q.1 n)
      ((measurable_pi_apply n).comp measurable_fst)
    by_cases hdrop : n ∈ u.drop
    · rw [u.stor_drop n hdrop]; exact h0
    · have hnX : n ∈ 𝒳 := (Finset.mem_union.1 hn).resolve_right hdrop
      exact condEntropy_stor1_of_ul_stor0 u hdrop hpair h0
        (condEntropyRVReal_eval hpair (fun q ↦ q.2 ⟨n, hnX⟩)
          ((measurable_pi_sub_apply _ n hnX).comp measurable_snd))
  exact condEntropyRVReal_prod_left_eq_zero hstor1_union hmsg0 hpair hstor1_det hmsg0_det

/-- **Post-update storage entropy lower bound**: for any update step and subsets `R, 𝒳` with
`R.card = p.R_r`, `𝒳 ⊆ R \ u.drop`, and `𝒳.card = u.X`, the sum of post-update `q`-ary storage
entropies on `(R \ 𝒳) \ u.drop` is at least `p.L`. -/
theorem sum_stor_entropy_ge_L_of_update {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) {R 𝒳 : Finset (Fin p.N)}
    (hRcard : R.card = p.R_r) (h𝒳sub : 𝒳 ⊆ R \ u.drop) (h𝒳card : 𝒳.card = u.X) :
    (p.L : ℝ) ≤ ∑ n ∈ (R \ 𝒳) \ u.drop,
      shannonEntropyRVReal (st₁.stor n) P / Real.log (Fintype.card F) := by
  classical
  have hdisj : Disjoint 𝒳 u.drop := (Finset.subset_sdiff.1 h𝒳sub).2
  have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
  have hstor0 := aemeasurable_stor st₀
  have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
  have hstor1_rem := aemeasurable_pi_sub P st₁.measurable_stor ((R \ 𝒳) \ u.drop)
  have hstor1_cov := aemeasurable_pi_sub P st₁.measurable_stor (𝒳 ∪ u.drop)
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hI0 : mutualInfoRV u.incr
      (fun ω ↦ (fun (n : ↥(𝒳 ∪ u.drop)) ↦ st₁.stor n.1 ω, st₀.msg ω)) P = 0 := by
    have hI := mutualInfoRV_incr_stor_ul_eq_zero u hdisj h𝒳card
    rw [mutualInfoRV_comm hincr (hstor0.prodMk hul_X)] at hI
    have hres := mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hstor1_cov.prodMk hmsg0)
      (hstor0.prodMk hul_X) hincr hI (condEntropy_stor_union_and_msg_given_stor_ul u)
    rwa [mutualInfoRV_comm (hstor1_cov.prodMk hmsg0) hincr] at hres
  have hRsub : R ⊆ ((R \ 𝒳) \ u.drop) ∪ (𝒳 ∪ u.drop) := fun n hn ↦ by
    by_cases hnX : n ∈ 𝒳
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hnX)
    · by_cases hnD : n ∈ u.drop
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hnD)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hn, hnX⟩, hnD⟩)
  have hC := hstor1_cov.prodMk hmsg0
  have hBC := hstor1_rem.prodMk hC
  have hR_det : condEntropyRVReal (fun ω (n : R) ↦ st₁.stor n.1 ω)
      (fun ω ↦ (fun (n : ↥((R \ 𝒳) \ u.drop)) ↦ st₁.stor n.1 ω,
        (fun (n : ↥(𝒳 ∪ u.drop)) ↦ st₁.stor n.1 ω, st₀.msg ω))) P = 0 := by
    refine condEntropyRVReal_pi_eq_zero_of_forall
      (fun n ↦ (st₁.measurable_stor n).aemeasurable) hBC fun ⟨n, hn⟩ ↦ ?_
    rcases Finset.mem_union.1 (hRsub hn) with hrem | hcov
    · exact condEntropyRVReal_eval hBC (fun q ↦ q.1 ⟨n, hrem⟩)
        ((measurable_pi_sub_apply _ n hrem).comp measurable_fst)
    · exact condEntropyRVReal_eval hBC (fun q ↦ q.2.1 ⟨n, hcov⟩)
        ((measurable_pi_sub_apply _ n hcov).comp (measurable_fst.comp measurable_snd))
  have hmsg0_det := condEntropyRVReal_eval hBC (fun q ↦ q.2.2)
    (measurable_snd.comp measurable_snd)
  have hle := L_le_qaryEntropyRV_of_update_recover u hstor1_rem hC hRcard hR_det hmsg0_det hI0
  have hsum := qaryEntropyRV_pi_finset_le_sum F ((R \ 𝒳) \ u.drop) st₁.stor
    (fun n ↦ (st₁.measurable_stor n).aemeasurable : ∀ n, AEMeasurable (st₁.stor n) P)
  simp_rw [← qaryEntropyRV_def]
  exact hle.trans hsum

private lemma mutualInfo_storage_union_eq_zero_succ {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) {A : Finset (Fin p.N)}
    (hIH : mutualInfoRV (fun ω (n : A) ↦ st₀.stor n.1 ω) st₀.msg P = 0) :
    mutualInfoRV (fun ω (n : A) ↦ st₁.stor n.1 ω) st₁.msg P = 0 := by
  have hstor0 := aemeasurable_stor st₀
  have hstor0_A := aemeasurable_pi_sub P st₀.measurable_stor A
  have hstor1_A := aemeasurable_pi_sub P st₁.measurable_stor A
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hmsg1 : AEMeasurable st₁.msg P := st₁.measurable_msg.aemeasurable
  have hul := aemeasurable_pi_sub P u.measurable_ul (Finset.univ \ u.drop)
  have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
  have hC := hul.prodMk hincr
  have hC_indep : mutualInfoRV (fun ω ↦ (st₀.msg ω, fun (n : A) ↦ st₀.stor n.1 ω))
      (fun ω ↦ (fun (n : ↥(Finset.univ \ u.drop)) ↦ u.ul n.1 ω, u.incr ω)) P = 0 := by
    have hC_stor0 : mutualInfoRV
        (fun ω ↦ (fun (n : ↥(Finset.univ \ u.drop)) ↦ u.ul n.1 ω, u.incr ω))
        (fun ω n ↦ st₀.stor n ω) P = 0 :=
      mutualInfoRV_eq_zero_of_condEntropy_eq_zero hC (hincr.prodMk hul) hstor0 u.indep
        (condEntropyRVReal_eval (hincr.prodMk hul) Prod.swap measurable_swap)
    rw [mutualInfoRV_comm hC hstor0] at hC_stor0
    have hdetA := condEntropyRVReal_eval hstor0 (fun f (n : A) ↦ f n.1)
      (Measurable.of_eval fun n : A ↦ measurable_pi_apply n.1)
    have hdet_pair := condEntropyRVReal_prod_left_eq_zero hmsg0 hstor0_A hstor0
      (stor_recover_zero_cond st₀) hdetA
    exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hmsg0.prodMk hstor0_A) hstor0 hC
      hC_stor0 hdet_pair
  have hIH_comm : mutualInfoRV st₀.msg (fun ω (n : A) ↦ st₀.stor n.1 ω) P = 0 := by
    rwa [mutualInfoRV_comm hmsg0 hstor0_A]
  have hI_triple := mutualInfoRV_prod_right_eq_zero_of_indep hmsg0 hstor0_A hC hC_indep hIH_comm
  have hU := hstor0_A.prodMk hul
  have hind_triple : (fun ω ↦
      ((fun (n : A) ↦ st₀.stor n.1 ω, fun (n : ↥(Finset.univ \ u.drop)) ↦ u.ul n.1 ω),
        u.incr ω)) ⟂ᵢ[P] st₀.msg := by
    have hdet := condEntropyRVReal_eval (hstor0_A.prodMk hC) (fun q ↦ ((q.1, q.2.1), q.2.2))
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    have hI0 := mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hU.prodMk hincr)
      (hstor0_A.prodMk hC) hmsg0
      (by rwa [mutualInfoRV_comm hmsg0 (hstor0_A.prodMk hC)] at hI_triple) hdet
    exact (mutualInfoRV_eq_zero_iff_indepFun (hU.prodMk hincr) hmsg0).1 hI0
  have hotp := map_add_and_indepFun_of_uniform_indepFun hU hincr hmsg0 st₀.unif_msg hind_triple
  have hmsg1_eq : (fun ω ↦ u.incr ω + st₀.msg ω) = st₁.msg := by
    funext ω; rw [add_comm, u.correct]
  have hIU_msg1 : mutualInfoRV (fun ω ↦
      (fun (n : A) ↦ st₀.stor n.1 ω, fun (n : ↥(Finset.univ \ u.drop)) ↦ u.ul n.1 ω))
      st₁.msg P = 0 := by
    rw [← hmsg1_eq]; exact hotp.2.2
  have hstor1_det_U : condEntropyRVReal (fun ω (n : A) ↦ st₁.stor n.1 ω)
      (fun ω ↦ (fun (n : A) ↦ st₀.stor n.1 ω,
        fun (n : ↥(Finset.univ \ u.drop)) ↦ u.ul n.1 ω)) P = 0 := by
    refine condEntropyRVReal_pi_eq_zero_of_forall
      (fun n ↦ (st₁.measurable_stor n).aemeasurable) hU fun ⟨n, hnA⟩ ↦ ?_
    have h0 := condEntropyRVReal_eval hU (fun q ↦ q.1 ⟨n, hnA⟩)
      ((measurable_pi_sub_apply _ n hnA).comp measurable_fst)
    by_cases hdrop : n ∈ u.drop
    · rw [u.stor_drop n hdrop]; exact h0
    · have hmem : n ∈ Finset.univ \ u.drop := Finset.mem_sdiff.2 ⟨Finset.mem_univ n, hdrop⟩
      exact condEntropy_stor1_of_ul_stor0 u hdrop hU h0
        (condEntropyRVReal_eval hU (fun q ↦ q.2 ⟨n, hmem⟩)
          ((measurable_pi_sub_apply _ n hmem).comp measurable_snd))
  exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero hstor1_A hU hmsg1 hIU_msg1 hstor1_det_U

/-- **Persistence of independence after an update**: if an update step `u` occurs at time `t` in
`traj` and `𝒳` is disjoint from `u.drop` with `𝒳.card = u.X`, then `(traj.state (t + τ)).stor`
restricted to `𝒳 ∪ u.drop` remains independent of `(traj.state (t + τ)).msg` for all `τ ≥ 1`. -/
theorem mutualInfo_storage_union_eq_zero_of_update
    (traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage) {t : ℕ}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep (traj.state t) (traj.state (t + 1)) Upload)
    {𝒳 : Finset (Fin p.N)}
    (hdisj : Disjoint 𝒳 u.drop) (hcard : 𝒳.card = u.X) :
    ∀ τ : ℕ, 1 ≤ τ →
      mutualInfoRV (fun ω (n : ↥(𝒳 ∪ u.drop)) ↦ (traj.state (t + τ)).stor n.1 ω)
        (traj.state (t + τ)).msg P = 0 := by
  have hbase : ∀ k : ℕ,
      mutualInfoRV (fun ω (n : ↥(𝒳 ∪ u.drop)) ↦ (traj.state (t + (k + 1))).stor n.1 ω)
        (traj.state (t + (k + 1))).msg P = 0 := by
    intro k
    induction k with
    | zero =>
      let st₀ := traj.state t
      let st₁ := traj.state (t + 1)
      have hstor0 := aemeasurable_stor st₀
      have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
      have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
      have hmsg1 : AEMeasurable st₁.msg P := st₁.measurable_msg.aemeasurable
      have hincr : AEMeasurable u.incr P := u.measurable_incr.aemeasurable
      have hstor1_union := aemeasurable_pi_sub P st₁.measurable_stor (𝒳 ∪ u.drop)
      have hU := hstor0.prodMk hul_X
      have hIU_incr : mutualInfoRV
          (fun ω ↦ (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω)) u.incr P = 0 := by
        rw [mutualInfoRV_comm hU hincr]
        exact mutualInfoRV_incr_stor_ul_eq_zero u hdisj hcard
      have hdet_msg0 := condEntropyRVReal_prod_left_eq_zero hU hmsg0 hU
        (condEntropyRVReal_self hU)
        (condEntropyRVReal_eq_zero_trans hmsg0 hstor0 hU (stor_recover_zero_cond st₀)
          (condEntropyRVReal_fst hstor0 hul_X))
      have hind_U_msg0 : (fun ω ↦
          ((fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω), st₀.msg ω)) ⟂ᵢ[P] u.incr :=
        (mutualInfoRV_eq_zero_iff_indepFun (hU.prodMk hmsg0) hincr).1
          (mutualInfoRV_eq_zero_of_condEntropy_eq_zero (hU.prodMk hmsg0) hU hincr
            hIU_incr hdet_msg0)
      have hotp := map_add_and_indepFun_of_uniform_indepFun hU hmsg0 hincr u.unif_incr hind_U_msg0
      have hmsg1_eq : (fun ω ↦ st₀.msg ω + u.incr ω) = st₁.msg := (funext u.correct).symm
      have hIU_msg1 : mutualInfoRV
          (fun ω ↦ (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω)) st₁.msg P = 0 := by
        rw [← hmsg1_eq]; exact hotp.2.2
      have hdet_stor1 := condEntropyRVReal_eq_zero_trans hstor1_union (hstor1_union.prodMk hmsg0)
        hU (condEntropyRVReal_fst hstor1_union hmsg0)
        (condEntropy_stor_union_and_msg_given_stor_ul u)
      exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero hstor1_union hU hmsg1 hIU_msg1 hdet_stor1
    | succ k ih =>
      rw [show t + (k + 1 + 1) = t + (k + 1) + 1 by omega]
      cases hstep : traj.step (t + (k + 1)) with
      | read r =>
        have hstor : (fun ω (n : ↥(𝒳 ∪ u.drop)) ↦ (traj.state (t + (k + 1) + 1)).stor n.1 ω) =
            fun ω (n : ↥(𝒳 ∪ u.drop)) ↦ (traj.state (t + (k + 1))).stor n.1 ω := by
          funext ω ⟨n, _⟩; exact congrArg (fun f ↦ f ω) (r.stor_eq n)
        rw [hstor, r.msg_eq]; exact ih
      | update u' => exact mutualInfo_storage_union_eq_zero_succ u' ih
  intro τ hτ
  rw [← Nat.sub_add_cancel hτ]
  exact hbase (τ - 1)

/-- **Upload entropy lower bound**: for any update step `u` and subsets `𝒳 ⊆ ℛ` disjoint from
`u.drop` with `ℛ.card = p.R_r - u.drop.card` and `𝒳.card = u.X`, the sum of `q`-ary upload
entropies on `ℛ \ 𝒳` is at least `p.L`. -/
theorem sum_ul_entropy_ge_L_of_update {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) {𝒳 ℛ : Finset (Fin p.N)} (hdisj : Disjoint ℛ u.drop)
    (hℛcard : ℛ.card = p.R_r - u.drop.card) (h𝒳sub : 𝒳 ⊆ ℛ) (h𝒳card : 𝒳.card = u.X) :
    (p.L : ℝ) ≤ ∑ n ∈ ℛ \ 𝒳,
      shannonEntropyRVReal (u.ul n) P / Real.log (Fintype.card F) := by
  classical
  have hdrop_lt := updateStep_drop_card_lt u
  have hRcard : (ℛ ∪ u.drop).card = p.R_r := by
    rw [Finset.card_union_of_disjoint hdisj, hℛcard]; omega
  have hdisjX : Disjoint 𝒳 u.drop := Finset.disjoint_of_subset_left h𝒳sub hdisj
  have hI0 := mutualInfoRV_incr_stor_ul_eq_zero u hdisjX h𝒳card
  have hstor0 := aemeasurable_stor st₀
  have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
  have hul_rem := aemeasurable_pi_sub P u.measurable_ul (ℛ \ 𝒳)
  have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
  have hC := hstor0.prodMk hul_X
  have hBC := hul_rem.prodMk hC
  have hstor1_R : condEntropyRVReal (fun ω (n : ↥(ℛ ∪ u.drop)) ↦ st₁.stor n.1 ω)
      (fun ω ↦ (fun (n : ↥(ℛ \ 𝒳)) ↦ u.ul n.1 ω,
        (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω))) P = 0 := by
    refine condEntropyRVReal_pi_eq_zero_of_forall
      (fun n ↦ (st₁.measurable_stor n).aemeasurable) hBC fun ⟨n, hn⟩ ↦ ?_
    have h0 := condEntropyRVReal_eval hBC (fun q ↦ q.2.1 n)
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
    by_cases hdrop : n ∈ u.drop
    · rw [u.stor_drop n hdrop]; exact h0
    · have hnℛ : n ∈ ℛ := (Finset.mem_union.1 hn).resolve_right hdrop
      by_cases hnX : n ∈ 𝒳
      · exact condEntropy_stor1_of_ul_stor0 u hdrop hBC h0
          (condEntropyRVReal_eval hBC (fun q ↦ q.2.2 ⟨n, hnX⟩)
            ((measurable_pi_sub_apply _ n hnX).comp (measurable_snd.comp measurable_snd)))
      · have hn_rem : n ∈ ℛ \ 𝒳 := Finset.mem_sdiff.2 ⟨hnℛ, hnX⟩
        exact condEntropy_stor1_of_ul_stor0 u hdrop hBC h0
          (condEntropyRVReal_eval hBC (fun q ↦ q.1 ⟨n, hn_rem⟩)
            ((measurable_pi_sub_apply _ n hn_rem).comp measurable_fst))
  have hmsg0_det := condEntropyRVReal_eq_zero_trans hmsg0 hstor0 hBC (stor_recover_zero_cond st₀)
    (condEntropyRVReal_eval hBC (fun q ↦ q.2.1) (measurable_fst.comp measurable_snd))
  have hle := L_le_qaryEntropyRV_of_update_recover u hul_rem hC hRcard hstor1_R hmsg0_det hI0
  have hsum := qaryEntropyRV_pi_finset_le_sum F (ℛ \ 𝒳) u.ul
    (fun n ↦ (u.measurable_ul n).aemeasurable : ∀ n, AEMeasurable (u.ul n) P)
  simp_rw [← qaryEntropyRV_def]
  exact hle.trans hsum

end CoreLemmas

/-! ### Operational converse bounds -/

section OperationalBounds

variable {p : RDCDSParams} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]

private lemma update_constrained_contradiction {Ω : Type v} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Storage : Fin p.N → Type s}
    [∀ n, Fintype (Storage n)] [∀ n, MeasurableSpace (Storage n)]
    [∀ n, MeasurableSingletonClass (Storage n)] {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) {R 𝒳 S' : Finset (Fin p.N)}
    (hRcard : R.card = p.R_r) (h𝒳sub : 𝒳 ⊆ R \ u.drop) (h𝒳card : 𝒳.card = u.X)
    (hrem : (R \ 𝒳) \ u.drop ⊆ S') (hS'C : ∀ n ∈ S', n.val < p.S)
    (hS'lt : S'.card < p.K_c) :
    False := by
  have hL := sum_stor_entropy_ge_L_of_update u hRcard h𝒳sub h𝒳card
  have hle : ∑ n ∈ (R \ 𝒳) \ u.drop,
      shannonEntropyRVReal (st₁.stor n) P / Real.log (Fintype.card F) ≤
        (S'.card : ℝ) * ((p.L : ℝ) / p.K_c) := by
    calc ∑ n ∈ (R \ 𝒳) \ u.drop,
          shannonEntropyRVReal (st₁.stor n) P / Real.log (Fintype.card F)
        ≤ ∑ _n ∈ (R \ 𝒳) \ u.drop, ((p.L : ℝ) / p.K_c) :=
          Finset.sum_le_sum fun n hn ↦ st₁.storageBound n (hS'C n (hrem hn))
      _ = (((R \ 𝒳) \ u.drop).card : ℝ) * ((p.L : ℝ) / p.K_c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S'.card : ℝ) * ((p.L : ℝ) / p.K_c) := by
          have hc : ((R \ 𝒳) \ u.drop).card ≤ S'.card := Finset.card_le_card hrem
          have hnonneg : (0 : ℝ) ≤ (p.L : ℝ) / p.K_c :=
            div_nonneg (L_pos_real p).le (Kc_pos_real p).le
          gcongr
  have hL_lt : (S'.card : ℝ) * ((p.L : ℝ) / p.K_c) < (p.L : ℝ) := by
    have hS'Kc_real : (S'.card : ℝ) < p.K_c := by exact_mod_cast hS'lt
    have hL_pos := L_pos_real p
    have hKc_pos := Kc_pos_real p
    calc (S'.card : ℝ) * ((p.L : ℝ) / p.K_c) < (p.K_c : ℝ) * ((p.L : ℝ) / p.K_c) :=
          mul_lt_mul_of_pos_right hS'Kc_real (div_pos hL_pos hKc_pos)
      _ = p.L := by field_simp
  linarith

/-- Feasibility of update threshold `R_u` at security level `X` requires `X ≤ p.omega`. -/
theorem X_le_omega_of_hasUpdateThreshold {X R_u : ℕ} (h : HasUpdateThreshold p F X R_u) :
    X ≤ p.omega := by
  obtain ⟨hXLt, hRu_le, hstep⟩ := (hasUpdateThreshold_def p F X R_u).1 h
  obtain ⟨Ω, _, P, _, Storage, _, _, _, st₀, st₁, Upload, _, _, _, u, hdrop, hXeq⟩ :=
    hstep ∅ (by simpa using hRu_le)
  let C := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)
  have hCcard : C.card = p.S := constrainedSet_card p
  by_contra hgt
  have hω_lt : p.omega < X := lt_of_not_ge hgt
  rcases lt_or_ge p.S p.K_c with hSKc | hKcS
  · have hSRr := lt_Rr_of_lt_Kc hSKc st₁
    have hω := p.omega_eq_of_lt hSKc
    have hUC : (Finset.univ \ C).card = p.N - p.S := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin,
        hCcard]
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
      (show p.R_r - p.S ≤ (Finset.univ \ C).card by
        rw [hUC]; exact Nat.sub_le_sub_right p.hRr_le p.S)
    have hdisjCT : Disjoint C T := Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
    let R := C ∪ T
    have hRcard : R.card = p.R_r := by
      rw [Finset.card_union_of_disjoint hdisjCT, hCcard, hTcard]; omega
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq
      (show X - (p.R_r - p.S) ≤ C.card by rw [hCcard]; omega)
    have hdisjTY : Disjoint T Y := Finset.disjoint_of_subset_right hYsub hdisjCT.symm
    let 𝒳 := T ∪ Y
    have h𝒳sub : 𝒳 ⊆ R \ u.drop := by
      rw [hdrop, Finset.sdiff_empty]
      exact Finset.union_subset Finset.subset_union_right (hYsub.trans Finset.subset_union_left)
    have h𝒳card : 𝒳.card = u.X := by
      rw [Finset.card_union_of_disjoint hdisjTY, hTcard, hYcard, hXeq]; omega
    have hrem : (R \ 𝒳) \ u.drop ⊆ C := fun n hn ↦ by
      have hnR := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hn).1).1
      have hn𝒳 := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hn).1).2
      exact (Finset.mem_union.1 hnR).resolve_right fun hnT ↦ hn𝒳 (Finset.mem_union_left _ hnT)
    exact update_constrained_contradiction u hRcard h𝒳sub h𝒳card hrem
      (fun n hn ↦ (Finset.mem_filter.1 hn).2) (by omega)
  · have hKcRr := Kc_le_Rr_of_ge hKcS st₁
    have hω := p.omega_eq_of_ge hKcS
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq
      (show p.R_r - X ≤ C.card by rw [hCcard]; omega)
    have hUS' : (Finset.univ \ S').card = p.N - (p.R_r - X) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ, Fintype.card_fin,
        hS'card]
    obtain ⟨𝒳, h𝒳sub_univ, h𝒳card⟩ := Finset.exists_subset_card_eq
      (show X ≤ (Finset.univ \ S').card by rw [hUS']; have := p.hRr_le; omega)
    have hdisj : Disjoint S' 𝒳 :=
      Finset.disjoint_of_subset_right h𝒳sub_univ disjoint_sdiff_self_right
    let R := S' ∪ 𝒳
    have hRcard : R.card = p.R_r := by
      rw [Finset.card_union_of_disjoint hdisj, hS'card, h𝒳card]; omega
    have h𝒳sub : 𝒳 ⊆ R \ u.drop := by
      rw [hdrop, Finset.sdiff_empty]; exact Finset.subset_union_right
    have hrem : (R \ 𝒳) \ u.drop ⊆ S' := by
      rw [hdrop, Finset.sdiff_empty, Finset.union_sdiff_cancel_right hdisj]
    exact update_constrained_contradiction u hRcard h𝒳sub (h𝒳card.trans hXeq.symm) hrem
      (fun n hn ↦ (Finset.mem_filter.1 (hS'sub hn)).2) (by omega)

private lemma updateThreshold_contradiction_of_subset {X R_u : ℕ}
    (hstep : ∀ D : Finset (Fin p.N), R_u ≤ p.N - D.card →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Storage : Fin p.N → Type u) (_ : ∀ n, Fintype (Storage n))
        (_ : ∀ n, MeasurableSpace (Storage n)) (_ : ∀ n, MeasurableSingletonClass (Storage n))
        (st₀ st₁ : StorageState p F Ω P Storage) (Upload : Fin p.N → Type u)
        (_ : ∀ n, Fintype (Upload n)) (_ : ∀ n, MeasurableSpace (Upload n))
        (_ : ∀ n, MeasurableSingletonClass (Upload n)) (u : UpdateStep st₀ st₁ Upload),
        u.drop = D ∧ u.X = X)
    {S' : Finset (Fin p.N)} (hS'C : ∀ n ∈ S', n.val < p.S) (hS'lt : S'.card < p.K_c)
    (hdsize : p.omega - X + 1 ≤ p.N - S'.card) (hRu : R_u ≤ p.N - (p.omega - X + 1))
    (hR : S'.card + (p.omega - X + 1) + X = p.R_r) :
    False := by
  have hUS' : (Finset.univ \ S').card = p.N - S'.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ, Fintype.card_fin]
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq (hUS' ▸ hdsize)
  obtain ⟨Ω, _, P, _, Storage, _, _, _, st₀, st₁, Upload, _, _, _, u, hdrop, hXeq⟩ :=
    hstep D (hDcard ▸ hRu)
  have hdisjSD : Disjoint S' D := Finset.disjoint_of_subset_right hDsub disjoint_sdiff_self_right
  have hUSD : (Finset.univ \ (S' ∪ D)).card = p.N - (S'.card + (p.omega - X + 1)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisjSD, hDcard]
  obtain ⟨𝒳, h𝒳sub_univ, h𝒳card⟩ := Finset.exists_subset_card_eq
    (show X ≤ (Finset.univ \ (S' ∪ D)).card by rw [hUSD]; have := p.hRr_le; omega)
  have hdisjSDX : Disjoint (S' ∪ D) 𝒳 :=
    Finset.disjoint_of_subset_right h𝒳sub_univ disjoint_sdiff_self_right
  let R := S' ∪ D ∪ 𝒳
  have hRcard : R.card = p.R_r := by
    rw [Finset.card_union_of_disjoint hdisjSDX, Finset.card_union_of_disjoint hdisjSD,
      hDcard, h𝒳card, hR]
  have h𝒳sub : 𝒳 ⊆ R \ u.drop := by
    rw [hdrop]
    exact Finset.subset_sdiff.2 ⟨Finset.subset_union_right,
      (Finset.disjoint_union_left.1 hdisjSDX).2.symm⟩
  have hrem : (R \ 𝒳) \ u.drop ⊆ S' := by
    rw [hdrop, Finset.union_sdiff_cancel_right hdisjSDX, Finset.union_sdiff_cancel_right hdisjSD]
  exact update_constrained_contradiction u hRcard h𝒳sub (h𝒳card.trans hXeq.symm)
    hrem hS'C hS'lt

/-- **Update-threshold converse bound**: any feasible update threshold `R_u` at security level
`X` satisfies `p.N - p.omega + X ≤ R_u`. -/
theorem updateThreshold_ge {X R_u : ℕ} (h : HasUpdateThreshold p F X R_u) :
    p.N - p.omega + X ≤ R_u := by
  have hXle := X_le_omega_of_hasUpdateThreshold h
  obtain ⟨_, hRu_le, hstep⟩ := (hasUpdateThreshold_def p F X R_u).1 h
  obtain ⟨_, _, _, _, _, _, _, _, _, st₁₀, _, _, _, _, _, _, _⟩ :=
    hstep ∅ (by simpa using hRu_le)
  by_contra hlt
  have hRu_lt : R_u < p.N - p.omega + X := lt_of_not_ge hlt
  have hω_lt_N := p.omega_lt_N
  have hRu_sub : R_u ≤ p.N - (p.omega - X + 1) := by omega
  let C := Finset.univ.filter (fun n : Fin p.N ↦ n.val < p.S)
  have hCcard : C.card = p.S := constrainedSet_card p
  rcases lt_or_ge p.S p.K_c with hSKc | hKcS
  · have hSRr := lt_Rr_of_lt_Kc hSKc st₁₀
    have hω := p.omega_eq_of_lt hSKc
    exact updateThreshold_contradiction_of_subset hstep (fun n hn ↦ (Finset.mem_filter.1 hn).2)
      (by rw [hCcard]; omega) (by rw [hCcard, hω]; have := p.hRr_le; omega) hRu_sub
      (by rw [hCcard, hω]; omega)
  · have hKcRr := Kc_le_Rr_of_ge hKcS st₁₀
    have hω := p.omega_eq_of_ge hKcS
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq
      (show p.K_c - 1 ≤ C.card by rw [hCcard]; omega)
    exact updateThreshold_contradiction_of_subset hstep
      (fun n hn ↦ (Finset.mem_filter.1 (hS'sub hn)).2) (by have := p.hKc; omega)
      (by rw [hS'card, hω]; have := p.hRr_le; have := p.hKc; omega) hRu_sub
      (by rw [hS'card, hω]; have := p.hKc; omega)

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Storage : Fin p.N → Type s} [∀ n, Fintype (Storage n)]
    [∀ n, MeasurableSpace (Storage n)] [∀ n, MeasurableSingletonClass (Storage n)]

/-- **Steady-state storage security**: once `traj` reaches steady state at `t₀`, any `p.omega`
servers at time `t > t₀` carry zero mutual information with the current message. -/
theorem steadyState_security {traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage} {t₀ : ℕ}
    (h : SteadyStateAt traj t₀) :
    ∀ t : ℕ, t₀ < t → ∀ 𝒳 : Finset (Fin p.N), 𝒳.card = p.omega →
      mutualInfoRV (fun ω (n : ↥𝒳) ↦ (traj.state t).stor n.1 ω) (traj.state t).msg P = 0 := by
  intro t ht 𝒳 h𝒳
  refine SteadyStateAt.elim h h𝒳 ?_
  intro s hs Upload _ _ _ u _ 𝒳' hdisj hcard hsub
  have hτ : 1 ≤ t - s := by omega
  have hzero := mutualInfo_storage_union_eq_zero_of_update traj u hdisj hcard (t - s) hτ
  rw [show s + (t - s) = t by omega] at hzero
  have hdet := condEntropyRVReal_eq_zero_of_subset hsub (traj.state t).stor
    (fun n ↦ ((traj.state t).measurable_stor n).aemeasurable :
      ∀ n, AEMeasurable ((traj.state t).stor n) P)
  exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero
    (aemeasurable_pi_sub P (traj.state t).measurable_stor 𝒳)
    (aemeasurable_pi_sub P (traj.state t).measurable_stor (𝒳' ∪ u.drop))
    (traj.state t).measurable_msg.aemeasurable hzero hdet

/-- **Download LP converse for a single read step**: any `ReadStep` whose source state satisfies
the steady-state `p.omega`-security condition has download cost at least `minDownloadLP p r.drop`.
-/
theorem downloadCost_ge_minDownloadLP_of_security {st₀ st₁ : StorageState p F Ω P Storage}
    {Download : Fin p.N → Type w} [∀ n, Fintype (Download n)]
    [∀ n, MeasurableSpace (Download n)] [∀ n, MeasurableSingletonClass (Download n)]
    (r : ReadStep st₀ st₁ Download)
    (hsec : ∀ 𝒳 : Finset (Fin p.N), Disjoint 𝒳 r.drop → 𝒳.card = p.omega →
      mutualInfoRV (fun ω (n : ↥𝒳) ↦ st₀.stor n.1 ω) st₀.msg P = 0) :
    minDownloadLP p r.drop ≤ r.downloadCost := by
  let d : Fin p.N → ℝ := fun n ↦ qaryEntropyRV F (r.dl n) P / (p.L : ℝ)
  have hL_pos := L_pos_real p
  have hd_mem : d ∈ feasibleDSet p r.drop := by
    rw [mem_feasibleDSet_iff]
    refine ⟨fun n ↦ div_nonneg (qaryEntropyRV_nonneg F (r.dl n) P) hL_pos.le, ?_, ?_⟩
    · intro 𝒳 hdisj hcard
      have hmsg : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
      have hstor_X := aemeasurable_pi_sub P st₀.measurable_stor 𝒳
      have hdl_X := aemeasurable_pi_sub P r.measurable_dl 𝒳
      have hdl_rem := aemeasurable_pi_sub P r.measurable_dl ((Finset.univ \ r.drop) \ 𝒳)
      have hdl_avail := aemeasurable_pi_sub P r.measurable_dl (Finset.univ \ r.drop)
      have hI_stor : mutualInfoRV st₀.msg (fun ω (n : ↥𝒳) ↦ st₀.stor n.1 ω) P = 0 := by
        rw [mutualInfoRV_comm hmsg hstor_X]
        exact hsec 𝒳 hdisj hcard
      have hdet_X : condEntropyRVReal (fun ω (n : ↥𝒳) ↦ r.dl n.1 ω)
          (fun ω (n : ↥𝒳) ↦ st₀.stor n.1 ω) P = 0 :=
        condEntropyRVReal_pi_pi_eq_zero_of_forall
          (fun n ↦ (r.measurable_dl n).aemeasurable : ∀ n, AEMeasurable (r.dl n) P)
          (fun n ↦ (st₀.measurable_stor n).aemeasurable : ∀ n, AEMeasurable (st₀.stor n) P)
          fun ⟨n, hn⟩ ↦ r.det n (Finset.disjoint_left.1 hdisj hn)
      have hI_dl : mutualInfoRV st₀.msg (fun ω (n : ↥𝒳) ↦ r.dl n.1 ω) P = 0 := by
        rw [mutualInfoRV_comm hmsg hdl_X]
        rw [mutualInfoRV_comm hmsg hstor_X] at hI_stor
        exact mutualInfoRV_eq_zero_of_condEntropy_eq_zero hdl_X hstor_X hmsg hI_stor hdet_X
      have havail_det : condEntropyRVReal (fun ω (n : ↥(Finset.univ \ r.drop)) ↦ r.dl n.1 ω)
          (fun ω ↦ (fun (n : ↥((Finset.univ \ r.drop) \ 𝒳)) ↦ r.dl n.1 ω,
            fun (n : ↥𝒳) ↦ r.dl n.1 ω)) P = 0 := by
        refine condEntropyRVReal_pi_eq_zero_of_forall
          (fun n ↦ (r.measurable_dl n).aemeasurable) (hdl_rem.prodMk hdl_X) fun ⟨n, hn⟩ ↦ ?_
        by_cases hnX : n ∈ 𝒳
        · exact condEntropyRVReal_eval (hdl_rem.prodMk hdl_X) (fun q ↦ q.2 ⟨n, hnX⟩)
            ((measurable_pi_sub_apply _ n hnX).comp measurable_snd)
        · have hn_rem : n ∈ (Finset.univ \ r.drop) \ 𝒳 := Finset.mem_sdiff.2 ⟨hn, hnX⟩
          exact condEntropyRVReal_eval (hdl_rem.prodMk hdl_X) (fun q ↦ q.1 ⟨n, hn_rem⟩)
            ((measurable_pi_sub_apply _ n hn_rem).comp measurable_fst)
      have hmsg_det := condEntropyRVReal_eq_zero_trans hmsg hdl_avail (hdl_rem.prodMk hdl_X)
        r.correct havail_det
      have hL := qaryEntropyRV_le_of_condEntropy_eq_zero_indep F hmsg hdl_rem hdl_X hmsg_det hI_dl
      rw [qaryEntropyRV_msg_eq st₀] at hL
      have hsum := qaryEntropyRV_pi_finset_le_sum F ((Finset.univ \ r.drop) \ 𝒳) r.dl
        (fun n ↦ (r.measurable_dl n).aemeasurable : ∀ n, AEMeasurable (r.dl n) P)
      calc (1 : ℝ) = (p.L : ℝ) / p.L := (div_self hL_pos.ne').symm
        _ ≤ (∑ n ∈ (Finset.univ \ r.drop) \ 𝒳, qaryEntropyRV F (r.dl n) P) / p.L :=
            div_le_div_of_nonneg_right (hL.trans hsum) hL_pos.le
        _ = ∑ n ∈ (Finset.univ \ r.drop) \ 𝒳, d n := Finset.sum_div ..
    · intro n hnS hndrop
      have hle := qaryEntropyRV_le_of_condEntropy_eq_zero F (r.measurable_dl n).aemeasurable
        (st₀.measurable_stor n).aemeasurable (r.det n hndrop)
      calc d n = qaryEntropyRV F (r.dl n) P / p.L := rfl
        _ ≤ ((p.L : ℝ) / p.K_c) / p.L :=
            div_le_div_of_nonneg_right (hle.trans (st₀.storageBound n hnS)) hL_pos.le
        _ = 1 / (p.K_c : ℝ) := by field_simp
  calc minDownloadLP p r.drop ≤ ∑ n ∈ Finset.univ \ r.drop, d n := minDownloadLP_le_of_mem hd_mem
    _ = r.downloadCost := by
        rw [ReadStep.downloadCost_def, Finset.sum_div]
        exact Finset.sum_congr rfl fun n _ ↦ by simp [d, qaryEntropyRV_def]

/-- **Steady-state download cost converse bound**: for any read operation after steady state `t₀`,
the normalized download cost is at least `minDownloadLP p r.drop`. -/
theorem downloadCost_ge_minDownloadLP {traj : RDCDSTrajectory.{u, v, s, w} p F Ω P Storage}
    {t₀ : ℕ} (h : SteadyStateAt traj t₀) {t : ℕ} (ht : t₀ < t) {Download : Fin p.N → Type w}
    [∀ n, Fintype (Download n)] [∀ n, MeasurableSpace (Download n)]
    [∀ n, MeasurableSingletonClass (Download n)]
    (r : ReadStep (traj.state t) (traj.state (t + 1)) Download) :
    minDownloadLP p r.drop ≤ r.downloadCost :=
  downloadCost_ge_minDownloadLP_of_security r fun 𝒳 _ hcard ↦ steadyState_security h t ht 𝒳 hcard

/-- **Upload cost converse bound**: every valid `UpdateStep` has normalized upload cost at least
`minUploadLP p u.drop u.X`. -/
theorem uploadCost_ge_minUploadLP {st₀ st₁ : StorageState p F Ω P Storage}
    {Upload : Fin p.N → Type w} [∀ n, Fintype (Upload n)]
    [∀ n, MeasurableSpace (Upload n)] [∀ n, MeasurableSingletonClass (Upload n)]
    (u : UpdateStep st₀ st₁ Upload) :
    minUploadLP p u.drop u.X ≤ u.uploadCost := by
  classical
  let U : Fin p.N → ℝ := fun n ↦
    min (qaryEntropyRV F (u.ul n) P / (p.L : ℝ)) (qaryEntropyRV F (st₁.stor n) P / (p.L : ℝ))
  have hL_pos := L_pos_real p
  have hdrop_lt := updateStep_drop_card_lt u
  have hU_mem : U ∈ feasibleUSet p u.drop u.X := by
    rw [mem_feasibleUSet_iff]
    refine ⟨fun n ↦ le_min (div_nonneg (qaryEntropyRV_nonneg _ _ _) hL_pos.le)
      (div_nonneg (qaryEntropyRV_nonneg _ _ _) hL_pos.le), ?_, ?_⟩
    · intro ℛ 𝒳 hdisj hℛcard h𝒳sub h𝒳card
      let T := (ℛ \ 𝒳).filter
        (fun n ↦ qaryEntropyRV F (st₁.stor n) P ≤ qaryEntropyRV F (u.ul n) P)
      let T' := (ℛ \ 𝒳) \ T
      have hRcard : (ℛ ∪ u.drop).card = p.R_r := by
        rw [Finset.card_union_of_disjoint hdisj, hℛcard]; omega
      have hdisjX : Disjoint 𝒳 u.drop := Finset.disjoint_of_subset_left h𝒳sub hdisj
      have hI0 := mutualInfoRV_incr_stor_ul_eq_zero u hdisjX h𝒳card
      have hstor0 := aemeasurable_stor st₀
      have hul_X := aemeasurable_pi_sub P u.measurable_ul 𝒳
      have hstor1_T := aemeasurable_pi_sub P st₁.measurable_stor T
      have hul_T' := aemeasurable_pi_sub P u.measurable_ul T'
      have hmsg0 : AEMeasurable st₀.msg P := st₀.measurable_msg.aemeasurable
      have hC := hstor0.prodMk hul_X
      have hB := hstor1_T.prodMk hul_T'
      have hBC := hB.prodMk hC
      have hstor1_R : condEntropyRVReal (fun ω (n : ↥(ℛ ∪ u.drop)) ↦ st₁.stor n.1 ω)
          (fun ω ↦ ((fun (n : ↥T) ↦ st₁.stor n.1 ω, fun (n : ↥T') ↦ u.ul n.1 ω),
            (fun n ↦ st₀.stor n ω, fun (n : ↥𝒳) ↦ u.ul n.1 ω))) P = 0 := by
        refine condEntropyRVReal_pi_eq_zero_of_forall
          (fun n ↦ (st₁.measurable_stor n).aemeasurable) hBC fun ⟨n, hn⟩ ↦ ?_
        have h0 := condEntropyRVReal_eval hBC (fun q ↦ q.2.1 n)
          ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd))
        by_cases hdrop : n ∈ u.drop
        · rw [u.stor_drop n hdrop]; exact h0
        · have hnℛ : n ∈ ℛ := (Finset.mem_union.1 hn).resolve_right hdrop
          by_cases hnX : n ∈ 𝒳
          · exact condEntropy_stor1_of_ul_stor0 u hdrop hBC h0
              (condEntropyRVReal_eval hBC (fun q ↦ q.2.2 ⟨n, hnX⟩)
                ((measurable_pi_sub_apply _ n hnX).comp (measurable_snd.comp measurable_snd)))
          · have hn_rem : n ∈ ℛ \ 𝒳 := Finset.mem_sdiff.2 ⟨hnℛ, hnX⟩
            by_cases hnT : n ∈ T
            · exact condEntropyRVReal_eval hBC (fun q ↦ q.1.1 ⟨n, hnT⟩)
                ((measurable_pi_sub_apply _ n hnT).comp (measurable_fst.comp measurable_fst))
            · have hn_T' : n ∈ T' := Finset.mem_sdiff.2 ⟨hn_rem, hnT⟩
              exact condEntropy_stor1_of_ul_stor0 u hdrop hBC h0
                (condEntropyRVReal_eval hBC (fun q ↦ q.1.2 ⟨n, hn_T'⟩)
                  ((measurable_pi_sub_apply _ n hn_T').comp (measurable_snd.comp measurable_fst)))
      have hmsg0_det := condEntropyRVReal_eq_zero_trans hmsg0 hstor0 hBC
        (stor_recover_zero_cond st₀)
        (condEntropyRVReal_eval hBC (fun q ↦ q.2.1) (measurable_fst.comp measurable_snd))
      have hL := L_le_qaryEntropyRV_of_update_recover u hB hC hRcard hstor1_R hmsg0_det hI0
      have hprod := qaryEntropyRV_prod_le_add F hstor1_T hul_T'
      have hsumT := qaryEntropyRV_pi_finset_le_sum F T st₁.stor
        (fun n ↦ (st₁.measurable_stor n).aemeasurable : ∀ n, AEMeasurable (st₁.stor n) P)
      have hsumT' := qaryEntropyRV_pi_finset_le_sum F T' u.ul
        (fun n ↦ (u.measurable_ul n).aemeasurable : ∀ n, AEMeasurable (u.ul n) P)
      have htot : (p.L : ℝ) ≤ ∑ n ∈ T, qaryEntropyRV F (st₁.stor n) P +
          ∑ n ∈ T', qaryEntropyRV F (u.ul n) P := by linarith
      have hsplit : (∑ n ∈ ℛ \ 𝒳, U n) = (∑ n ∈ T, U n) + ∑ n ∈ T', U n := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
          (Finset.filter_subset _ _)]
      have hsum_T_eq : ∑ n ∈ T, U n = (∑ n ∈ T, qaryEntropyRV F (st₁.stor n) P) / p.L := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun n hn ↦
          min_eq_right (div_le_div_of_nonneg_right (Finset.mem_filter.1 hn).2 hL_pos.le)
      have hsum_T'_eq : ∑ n ∈ T', U n = (∑ n ∈ T', qaryEntropyRV F (u.ul n) P) / p.L := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnot : ¬ qaryEntropyRV F (st₁.stor n) P ≤ qaryEntropyRV F (u.ul n) P :=
          fun hmem ↦ (Finset.mem_sdiff.1 hn).2
            (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hn).1, hmem⟩)
        exact min_eq_left (div_le_div_of_nonneg_right (lt_of_not_ge hnot).le hL_pos.le)
      rw [hsplit, hsum_T_eq, hsum_T'_eq, ← add_div]
      calc (1 : ℝ) = (p.L : ℝ) / p.L := (div_self hL_pos.ne').symm
        _ ≤ (∑ n ∈ T, qaryEntropyRV F (st₁.stor n) P +
            ∑ n ∈ T', qaryEntropyRV F (u.ul n) P) / p.L :=
            div_le_div_of_nonneg_right htot hL_pos.le
    · intro n hnS _
      calc U n ≤ qaryEntropyRV F (st₁.stor n) P / p.L := min_le_right _ _
        _ ≤ ((p.L : ℝ) / p.K_c) / p.L :=
            div_le_div_of_nonneg_right (st₁.storageBound n hnS) hL_pos.le
        _ = 1 / (p.K_c : ℝ) := by field_simp
  calc minUploadLP p u.drop u.X ≤ ∑ n ∈ Finset.univ \ u.drop, U n := minUploadLP_le_of_mem hU_mem
    _ ≤ ∑ n ∈ Finset.univ \ u.drop, (qaryEntropyRV F (u.ul n) P / p.L) :=
        Finset.sum_le_sum fun n _ ↦ min_le_left _ _
    _ = u.uploadCost := by
        rw [UpdateStep.uploadCost_def, Finset.sum_div]
        exact Finset.sum_congr rfl fun n _ ↦ by simp [qaryEntropyRV_def]

end OperationalBounds

end Papers.arxiv_2511_08278

end
