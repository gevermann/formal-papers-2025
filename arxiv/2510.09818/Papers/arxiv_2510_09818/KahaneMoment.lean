module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import PaperLib.Probability.StochasticProcess.FractionalBrownian

import PaperLib.Probability.StochasticProcess.FractionalNondeterminism
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Kahane Moment Identity, Discrepancy Counterexample, and Vertical Bound

This module establishes the Kahane moment representation and vertical moment estimates for the
graph Fourier transform of fractional Brownian motion (`arXiv:2510.09818v1`):

1. `moment_graphFourier_eq`: the repaired `2 * q`-th moment formula for
   `‖graphFourier (B · ω) ξ₁ ξ₂‖` for `0 < H ≤ 1`, `1 ≤ q`, and `ξ₂ ≠ 0`, expressing the
   expectation over `P` as a sum over zero-sum Rademacher tuples `ε ∈ rademacherZeroSum q` of
   `simplexOscIntegral` with the repaired Gaussian factor `fbmGaussianExp`.
2. `literal_moment_formula_false`: counterexample witness showing that the literal factor
   `fbmGaussianExpLiteral` (`exp (π g_ε)`) fails at `H = 1 / 2`, `q = 1`, `ξ₁ = 1 / 8 ≠ 0`,
   `ξ₂ = 1 ≠ 0`.
3. `moment_graphFourier_vertical_le` and `moment_imageFourier_vertical_le`: uniform vertical moment
   bounds `E[‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q)] ≤ C * |ξ₂| ^ (-q / H)` and
   `E[‖imageFourier (B · ω) ξ₂‖ ^ (2 * q)] ≤ C * |ξ₂| ^ (-q / H)` for all `0 < H < 1`, derived
   unconditionally from strong local nondeterminism (`fbmCov_strongLocalNondeterminism`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology InnerProductSpace RealInnerProductSpace Pointwise

namespace Papers.arxiv_2510_09818

/-! ### 1. Measurability, Chamber Decomposition, and Moment Identity -/

section KahaneMomentIdentity

private def rademacherBase (q : ℕ) : Fin (2 * q) → ℤ :=
  fun j ↦ if j.1 < q then 1 else -1

private def finTwoEquiv (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (2 * q) where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨q + i.1, by omega⟩)
  invFun := fun j ↦ if h : j.1 < q then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - q, by omega⟩
  left_inv := fun x ↦ by
    rcases x with i | i
    · simp [i.2]
    · dsimp only
      split_ifs with h
      · exact False.elim (by dsimp at h; omega)
      · congr 1; ext; dsimp; omega
  right_inv := fun j ↦ by
    dsimp only; split_ifs with h
    · rfl
    · ext; dsimp; omega

private lemma rademacherBase_mem (q : ℕ) : rademacherBase q ∈ rademacherZeroSum q := by
  rw [mem_rademacherZeroSum_iff]
  refine ⟨fun i ↦ by dsimp only [rademacherBase]; split_ifs <;> simp, ?_⟩
  rw [← Equiv.sum_comp (finTwoEquiv q), Fintype.sum_sum_type]
  have h1 : ∑ i : Fin q, rademacherBase q (finTwoEquiv q (Sum.inl i)) = (q : ℤ) := by
    have : ∀ i : Fin q, rademacherBase q (finTwoEquiv q (Sum.inl i)) = 1 := fun i ↦ by
      simp [rademacherBase, finTwoEquiv, i.2]
    simp [this]
  have h2 : ∑ i : Fin q, rademacherBase q (finTwoEquiv q (Sum.inr i)) = -(q : ℤ) := by
    have : ∀ i : Fin q, rademacherBase q (finTwoEquiv q (Sum.inr i)) = -1 := fun i ↦ by
      simp [rademacherBase, finTwoEquiv]
    simp [this]
  rw [h1, h2, add_neg_cancel]

private lemma continuous_fbmVarKernel {n : ℕ} (H : ℝ) (hH : 0 ≤ H) (a : Fin n → ℝ) :
    Continuous (fbmVarKernel H a) := by
  simp_rw [fbmVarKernel_def, fbmCov_def]
  refine Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_)
  have hc : ∀ k : Fin n, Continuous fun u : Fin n → ℝ ↦ ((u k).toNNReal : ℝ) := fun k ↦
    NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_apply k))
  have h2H : 0 ≤ 2 * H := mul_nonneg zero_le_two hH
  exact continuous_const.mul ((Real.continuous_rpow_const h2H).comp (hc i) |>.add
    ((Real.continuous_rpow_const h2H).comp (hc j)) |>.sub
    ((Real.continuous_rpow_const h2H).comp ((hc j).sub (hc i)).abs))

private lemma aestronglyMeasurable_prod_fbm {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB_meas : ∀ t : ℝ≥0, AEMeasurable (B t) P)
    (hB_cont : ∀ ω, Continuous (B · ω)) (n : ℕ) (S : Set (Fin n → ℝ)) (j : Fin n) :
    AEStronglyMeasurable (fun p : (Fin n → ℝ) × Ω ↦ B (p.1 j).toNNReal p.2)
      ((volume.restrict S).prod P) := by
  have hca : Continuous fun u : Fin n → ℝ ↦ u j := continuous_apply j
  have hu : AEStronglyMeasurable (fun p : (Fin n → ℝ) × Ω ↦ (p.1 j).toNNReal)
      ((volume.restrict S).prod P) :=
    (continuous_real_toNNReal.measurable.comp
      (hca.measurable.comp measurable_fst)).aestronglyMeasurable
  exact AEStronglyMeasurable.apply_of_forall_of_continuousAt hu
    (fun t ↦ (hB_meas t).aestronglyMeasurable.comp_snd)
    (Filter.Eventually.of_forall fun p ↦ (hB_cont p.2).continuousAt)

private lemma strictMono_fin_eq_of_range_eq {n : ℕ} {f g : Fin n → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  funext k
  have hstrong : ∀ m : ℕ, ∀ hk : m < n, f ⟨m, hk⟩ = g ⟨m, hk⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hmem : f ⟨m, hm⟩ ∈ Set.range g := hr ▸ ⟨⟨m, hm⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      rcases lt_trichotomy j.1 m with hlt | heq | hgt
      · have hih := ih j.1 hlt (lt_trans hlt hm)
        have hflt : f ⟨j.1, lt_trans hlt hm⟩ < f ⟨m, hm⟩ := hf (Fin.mk_lt_mk.mpr hlt)
        rw [hih, show (⟨j.1, lt_trans hlt hm⟩ : Fin n) = j from Fin.ext rfl, hj] at hflt
        exact False.elim (lt_irrefl _ hflt)
      · rw [← hj, show j = ⟨m, hm⟩ from Fin.ext heq]
      · have hglt : g ⟨m, hm⟩ < g j := hg (Fin.mk_lt_mk.mpr hgt)
        rw [hj] at hglt
        have hmem2 : g ⟨m, hm⟩ ∈ Set.range f := hr.symm ▸ ⟨⟨m, hm⟩, rfl⟩
        obtain ⟨l, hl⟩ := hmem2
        rw [← hl] at hglt
        have hl_lt : l.1 < m := Fin.mk_lt_mk.mp (hf.lt_iff_lt.mp hglt)
        have hih := ih l.1 hl_lt (lt_trans hl_lt hm)
        rw [show (⟨l.1, lt_trans hl_lt hm⟩ : Fin n) = l from Fin.ext rfl, hl] at hih
        have hne : (⟨m, hm⟩ : Fin n) ≠ l := fun h ↦ by simp [Fin.ext_iff] at h; omega
        exact False.elim (hne (hg.injective hih))
  exact hstrong k.1 k.2

private def unitOpenCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1)

private def unitClosedCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)

private def unitOpenOffDiag (n : ℕ) : Set (Fin n → ℝ) :=
  {u ∈ unitOpenCube n | Function.Injective u}

private def simplexChamber (n : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹' simplexDelta n 1

private lemma mem_simplexChamber_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {u : Fin n → ℝ} :
    u ∈ simplexChamber n σ ↔ (u ∘ σ) ∈ simplexDelta n 1 := by
  simp only [simplexChamber, Set.mem_preimage]
  change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm u ∈ simplexDelta n 1 ↔ _
  have heq : (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm u = u ∘ σ := by
    ext i; exact Equiv.piCongrLeft_symm_apply _ _ _ _
  rw [heq]

private lemma measurableSet_simplexChamber (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (simplexChamber n σ) :=
  (measurableSet_simplexDelta n 1).preimage
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm.measurable

private lemma ae_injective_fin (n : ℕ) :
    ∀ᵐ u : Fin n → ℝ ∂volume, Function.Injective u := by
  have hsub : {u : Fin n → ℝ | ¬ Function.Injective u} ⊆
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {u : Fin n → ℝ | u p.1.1 = u p.1.2} := by
    intro u hu
    simp only [Function.Injective, not_forall] at hu
    obtain ⟨i, j, hij, hne⟩ := hu
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩
  have hnull : volume (⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2},
      {u : Fin n → ℝ | u p.1.1 = u p.1.2}) = 0 := by
    refine measure_iUnion_null fun p ↦ ?_
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u p.1.1 - u p.1.2
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker L
    have hK_eq : {u : Fin n → ℝ | u p.1.1 = u p.1.2} = (K : Set (Fin n → ℝ)) := by
      ext u; simp [K, L, sub_eq_zero]
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) ∈ K := htop ▸ Submodule.mem_top
      change (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) p.1.1 -
        (Pi.single p.1.1 (1 : ℝ) : Fin n → ℝ) p.1.2 = 0 at hmem
      simp [p.2.symm] at hmem
    rw [hK_eq]
    exact Measure.addHaar_submodule volume K hK_ne
  rw [ae_iff]
  exact measure_mono_null hsub hnull

private lemma unitOpenOffDiag_ae_eq_unitClosedCube (n : ℕ) :
    unitOpenOffDiag n =ᵐ[volume] unitClosedCube n := by
  have h1 : unitOpenOffDiag n =ᵐ[volume] unitOpenCube n := by
    filter_upwards [ae_injective_fin n] with u hu
    exact ⟨fun (h : u ∈ unitOpenOffDiag n) ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
  exact h1.trans (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin n ↦ (volume : Measure ℝ)))

private lemma unitOpenOffDiag_eq_iUnion_chamber (n : ℕ) :
    unitOpenOffDiag n = ⋃ σ : Equiv.Perm (Fin n), simplexChamber n σ := by
  ext u
  simp only [unitOpenOffDiag, unitOpenCube, Set.mem_univ_pi, Set.mem_Ioo,
    Set.mem_iUnion, mem_simplexChamber_iff, mem_simplexDelta_iff, Function.comp_apply]
  change (∀ i, 0 < u i ∧ u i < 1) ∧ Function.Injective u ↔ _
  constructor
  · rintro ⟨hu, hu_inj⟩
    let S : Finset ℝ := Finset.univ.image u
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
    let f : Fin n ↪o ℝ := S.orderEmbOfFin hcard
    let e₁ : Fin n ≃ S := Equiv.ofBijective
      (fun j ↦ ⟨u j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      ⟨fun i j h ↦ hu_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
    let e₂ : Fin n ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨f i, Finset.orderEmbOfFin_mem S hcard i⟩)
      ⟨fun i j h ↦ f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        have hy' : y ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hy
        obtain ⟨i, rfl⟩ := hy'; exact ⟨i, rfl⟩⟩
    let σ : Equiv.Perm (Fin n) := e₂.trans e₁.symm
    have hσ : ∀ i, u (σ i) = f i := fun i ↦ congrArg Subtype.val (by simp [σ] : e₁ (σ i) = e₂ i)
    refine ⟨σ, fun i ↦ (hu (σ i)).1, fun i ↦ (hu (σ i)).2, fun i j hij ↦ ?_⟩
    change u (σ i) < u (σ j)
    rw [hσ i, hσ j]; exact f.strictMono hij
  · rintro ⟨σ, h0, h1, hm⟩
    refine ⟨fun i ↦ by rw [← σ.apply_symm_apply i]; exact ⟨h0 _, h1 _⟩, fun i j hij ↦ ?_⟩
    have : u (σ (σ.symm i)) = u (σ (σ.symm j)) := by simpa using hij
    exact σ.symm.injective (hm.injective this)

private lemma pairwiseDisjoint_simplexChamber (n : ℕ) :
    (↑(Finset.univ : Finset (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
      (simplexChamber n) := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_simplexChamber_iff, mem_simplexDelta_iff] at hu₁ hu₂
  have hrange : Set.range (u ∘ σ₁) = Set.range (u ∘ σ₂) := by
    rw [σ₁.surjective.range_comp, σ₂.surjective.range_comp]
  have heq := strictMono_fin_eq_of_range_eq hu₁.2.2 hu₂.2.2 hrange
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have : u (σ₁ (σ₁.symm i)) = u (σ₁ (σ₁.symm j)) := by simpa using hij
    exact σ₁.symm.injective (hu₁.2.2.injective this)
  exact hne (Equiv.ext fun i ↦ hu_inj (congrFun heq i))

private lemma integral_unitClosedCube_eq_sum_simplexDelta {n : ℕ}
    (Φ : (Fin n → ℝ) → ℂ) (hΦ_int : IntegrableOn Φ (unitClosedCube n)) :
    ∫ u in unitClosedCube n, Φ u =
      ∑ σ : Equiv.Perm (Fin n),
        ∫ w in simplexDelta n 1, Φ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ w) := by
  rw [← setIntegral_congr_set (unitOpenOffDiag_ae_eq_unitClosedCube n)]
  have hbi : unitOpenOffDiag n =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), simplexChamber n σ := by
    simp [unitOpenOffDiag_eq_iUnion_chamber n]
  rw [hbi, integral_biUnion_finset Finset.univ (fun σ _ ↦ measurableSet_simplexChamber n σ)
    (pairwiseDisjoint_simplexChamber n)]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have hmp : MeasurePreserving e.symm volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm
    have hres : ∫ u in simplexChamber n σ, Φ u =
        ∫ u in e.symm ⁻¹' simplexDelta n 1, Φ (e (e.symm u)) :=
      setIntegral_congr_fun (measurableSet_simplexChamber n σ) fun u _ ↦ by simp [e]
    rw [hres, ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (fun w ↦ Φ (e w))
      (simplexDelta n 1)]
  · intro σ _
    refine hΦ_int.mono_set ?_
    have hsub : simplexChamber n σ ⊆ unitOpenOffDiag n :=
      unitOpenOffDiag_eq_iUnion_chamber n ▸ Set.subset_iUnion (simplexChamber n) σ
    exact hsub.trans fun u hu i _ ↦ Set.Ioo_subset_Icc_self (hu.1 i (Set.mem_univ i))

private lemma card_rademacher_perm_fiber (q : ℕ) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherZeroSum q) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) ↦
      (fun i ↦ rademacherBase q (σ i)) = ε)).card = q.factorial ^ 2 := by
  classical
  rw [mem_rademacherZeroSum_iff] at hε
  let P : Fin (2 * q) → Prop := fun i ↦ ε i = 1
  let Q : Fin (2 * q) → Prop := fun j ↦ j.1 < q
  have hcond : ∀ σ : Equiv.Perm (Fin (2 * q)),
      ((fun i ↦ rademacherBase q (σ i)) = ε) ↔ ∀ i, (P i ↔ Q (σ i)) := by
    intro σ
    refine ⟨fun heq i ↦ ?_, fun hiff ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun heq i
      dsimp only [P, Q, rademacherBase] at *; rw [← hi]; split_ifs with h <;> simp [h]
    · by_cases hpi : P i
      · simp only [P, Q, rademacherBase] at *
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hiff i).mp hpi) h, hpi]
      · have hnq : ¬ Q (σ i) := mt (hiff i).mpr hpi
        have hmi : ε i = -1 := by rcases hε.1 i with h | h <;> [exact h; exact absurd h hpi]
        simp only [Q, rademacherBase] at *
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnq, hmi]
  have hsumP : (Fintype.card {i : Fin (2 * q) // P i} : ℤ) -
      (Fintype.card {i : Fin (2 * q) // ¬ P i} : ℤ) = 0 := by
    have hsplit : ∑ i : Fin (2 * q), ε i =
        ∑ i : Fin (2 * q), (if P i then (1 : ℤ) else -1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rcases hε.1 i with h | h
        · rw [ite_eq_right_iff.mpr (by simp [P, h]), h]
        · rw [ite_eq_left_iff.mpr (by simp [P, h]), h]
    rw [hε.2, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_neg, mul_one, ← sub_eq_add_neg] at hsplit
    simp only [Fintype.card_subtype]
    exact hsplit.symm
  have hsumCard : Fintype.card {i : Fin (2 * q) // P i} +
      Fintype.card {i : Fin (2 * q) // ¬ P i} = 2 * q := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    exact Nat.add_sub_of_le (by simpa [Fintype.card_fin] using Fintype.card_subtype_le P)
  have hP_card : Fintype.card {i : Fin (2 * q) // P i} = q := by omega
  have hnP_card : Fintype.card {i : Fin (2 * q) // ¬ P i} = q := by omega
  let hQ_equiv : {j : Fin (2 * q) // Q j} ≃ Fin q :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩, invFun := fun k ↦ ⟨⟨k.1, by omega⟩, k.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let hnQ_equiv : {j : Fin (2 * q) // ¬ Q j} ≃ Fin q :=
    { toFun := fun j ↦ ⟨j.1.1 - q, by have := j.2; dsimp only [Q] at this; omega⟩,
      invFun := fun k ↦ ⟨⟨q + k.1, by omega⟩, by dsimp only [Q]; omega⟩,
      left_inv := fun ⟨j, hj⟩ ↦ by ext; dsimp; dsimp only [Q] at hj; omega,
      right_inv := fun ⟨k, hk⟩ ↦ by ext; dsimp; omega }
  let E : {σ : Equiv.Perm (Fin (2 * q)) // ∀ i, (P i ↔ Q (σ i))} ≃
      ({i : Fin (2 * q) // P i} ≃ {j : Fin (2 * q) // Q j}) ×
      ({i : Fin (2 * q) // ¬ P i} ≃ {j : Fin (2 * q) // ¬ Q j}) :=
    { toFun := fun ⟨σ, h⟩ ↦
        ( { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, (h i).mp hi⟩
            invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, (h (σ.symm j)).mpr (by simpa using hj)⟩
            left_inv := fun ⟨_, _⟩ ↦ by simp
            right_inv := fun ⟨_, _⟩ ↦ by simp },
          { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, mt (h i).mpr hi⟩
            invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, mt (h (σ.symm j)).mp (by simpa using hj)⟩
            left_inv := fun ⟨_, _⟩ ↦ by simp
            right_inv := fun ⟨_, _⟩ ↦ by simp } )
      invFun := fun ⟨f₁, f₂⟩ ↦
        ⟨ { toFun := fun i ↦ if hi : P i then (f₁ ⟨i, hi⟩).1 else (f₂ ⟨i, hi⟩).1
            invFun := fun j ↦ if hj : Q j then (f₁.symm ⟨j, hj⟩).1 else (f₂.symm ⟨j, hj⟩).1
            left_inv := fun i ↦ by
              by_cases hi : P i
              · simp [hi, (f₁ ⟨i, hi⟩).2]
              · simp [hi, (f₂ ⟨i, hi⟩).2]
            right_inv := fun j ↦ by
              by_cases hj : Q j
              · simp [hj, (f₁.symm ⟨j, hj⟩).2]
              · simp [hj, (f₂.symm ⟨j, hj⟩).2] },
          fun i ↦ by
            by_cases hi : P i
            · simp [hi, (f₁ ⟨i, hi⟩).2]
            · simp [hi, (f₂ ⟨i, hi⟩).2] ⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext ⟨i, hi⟩ <;> simp [hi] }
  have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) ↦
      (fun i ↦ rademacherBase q (σ i)) = ε)).card =
      Fintype.card {σ : Equiv.Perm (Fin (2 * q)) // ∀ i, (P i ↔ Q (σ i))} := by
    rw [Fintype.card_subtype]; congr 1; ext σ; simp [hcond]
  rw [hfilt, Fintype.card_congr E, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hP_card) hQ_equiv),
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivFinOfCardEq hnP_card) hnQ_equiv),
    Fintype.card_perm, Fintype.card_fin, sq]

private lemma simplexOscIntegral_some {n : ℕ} (T lam : ℝ) (β : Fin n → ℤ)
    (G : (Fin n → ℝ) → ℝ) :
    simplexOscIntegral T lam (fun i ↦ some (β i)) G =
      ∫ v in simplexDelta n T,
        Complex.exp (-((2 * Real.pi * lam * (∑ i, (β i : ℝ) * v i) : ℝ) : ℂ) * Complex.I) *
          (G v : ℂ) := by
  let α : Fin n → Option ℤ := fun i ↦ some (β i)
  have hact : activePositions α = Finset.univ := by ext i; simp [α]
  have hcard : (activePositions α).card = n := by rw [hact, Finset.card_univ, Fintype.card_fin]
  let c : Fin (activePositions α).card ≃ Fin n := finCongr hcard
  have hemb : ∀ k, activeEmb α k = c k := by
    let g : Fin n → Fin n := fun i ↦ activeEmb α (c.symm i)
    have hg_mono : StrictMono g := fun i j hij ↦
      activeEmb_strictMono α (by simpa [c] using hij)
    have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_mono.injective
    have hg_sum : ∑ i : Fin n, (g i).1 = ∑ i : Fin n, i.1 :=
      Equiv.sum_comp (Equiv.ofBijective g hg_bij) (fun i : Fin n ↦ i.1)
    have hg_eq : ∀ i : Fin n, g i = i := fun i ↦ by
      have hmem := (Finset.sum_eq_sum_iff_of_le
        (fun j _ ↦ Fin.le_def.mp (hg_mono.id_le j))).mp hg_sum.symm i (Finset.mem_univ i)
      exact Fin.ext hmem.symm
    intro k; simpa [g] using hg_eq (c k)
  let E : (Fin (activePositions α).card → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) c
  have hE_symm : ∀ v k, E.symm v k = v (c k) := fun v k ↦
    Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ ℝ) c v k
  have hmp : MeasurePreserving E.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) c).symm
  have hpre : E.symm ⁻¹' simplexDelta (activePositions α).card T = simplexDelta n T := by
    ext v
    simp only [Set.mem_preimage, mem_simplexDelta_iff, hE_symm]
    refine ⟨fun ⟨h0, hT, hm⟩ ↦ ⟨fun i ↦ by have h := h0 (c.symm i); rwa [c.apply_symm_apply] at h,
        fun i ↦ by have h := hT (c.symm i); rwa [c.apply_symm_apply] at h, fun i j hij ↦ ?_⟩,
      fun ⟨h0, hT, hm⟩ ↦ ⟨fun k ↦ h0 (c k), fun k ↦ hT (c k),
        fun k₁ k₂ hk ↦ hm (by simpa [c] using hk)⟩⟩
    have hlt := hm (show c.symm i < c.symm j by simpa [c] using hij)
    rw [hE_symm, hE_symm, c.apply_symm_apply, c.apply_symm_apply] at hlt
    exact hlt
  rw [simplexOscIntegral_def]
  have hrew := hmp.setIntegral_preimage_emb E.symm.measurableEmbedding
    (fun u ↦ Complex.exp (-((2 * Real.pi * lam * (∑ k, (activeCoeffs α k : ℝ) * u k) : ℝ) : ℂ) *
      Complex.I) * (G (extendVar α u) : ℂ)) (simplexDelta (activePositions α).card T)
  rw [← hrew, hpre]
  refine setIntegral_congr_fun (measurableSet_simplexDelta n T) fun v _ ↦ ?_
  have hsum : ∑ k, (activeCoeffs α k : ℝ) * (E.symm v) k = ∑ i, (β i : ℝ) * v i := by
    have hterm : ∀ k, (activeCoeffs α k : ℝ) * (E.symm v) k = (β (c k) : ℝ) * v (c k) := fun k ↦ by
      rw [activeCoeffs_apply, hemb k, hE_symm]; rfl
    simp_rw [hterm]
    exact Equiv.sum_comp c (fun i ↦ (β i : ℝ) * v i)
  have hext : extendVar α (E.symm v) = v := by
    funext i
    have hi : i = activeEmb α (c.symm i) := by rw [hemb]; simp [c]
    conv_lhs => rw [hi]
    rw [extendVar_activeEmb, hE_symm, c.apply_symm_apply]
  rw [hsum, hext]

private lemma fbmVarKernel_inv_smul {I : ℕ} {H T : ℝ} (hT : 0 < T)
    (a : Fin I → ℝ) {v : Fin I → ℝ} (hv : ∀ i, 0 ≤ v i) :
    fbmVarKernel H a (T⁻¹ • v) = (T ^ (2 * H))⁻¹ * fbmVarKernel H a v := by
  rw [fbmVarKernel_apply, fbmVarKernel_apply, mul_neg, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ∀ k, ((T⁻¹ • v) k).toNNReal = T.toNNReal⁻¹ * (v k).toNNReal := fun k ↦ by
    ext; simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv]
    rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hT.le) (hv k)),
      Real.coe_toNNReal _ hT.le, Real.coe_toNNReal _ (hv k)]
  rw [hc i, hc j, fbmCov_apply, fbmCov_apply]
  simp only [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hT.le,
    Real.coe_toNNReal _ (hv i), Real.coe_toNNReal _ (hv j)]
  rw [Real.mul_rpow (inv_nonneg.mpr hT.le) (hv i),
    Real.mul_rpow (inv_nonneg.mpr hT.le) (hv j),
    show T⁻¹ * v j - T⁻¹ * v i = T⁻¹ * (v j - v i) by ring,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le),
    Real.mul_rpow (inv_nonneg.mpr hT.le) (abs_nonneg _), Real.inv_rpow hT.le]
  ring

/-- **Kahane moment representation** for the `2 * q`-th moment of the graph Fourier transform
of a continuous fractional Brownian motion (`0 < H ≤ 1`, `1 ≤ q`, `ξ₂ ≠ 0`). -/
theorem moment_graphFourier_eq
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) {q : ℕ} (_hq : 1 ≤ q) (ξ₁ : ℝ)
    {ξ₂ : ℝ} (hξ₂ : ξ₂ ≠ 0) :
    (∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P : ℂ) =
      (((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H) : ℝ) : ℂ) *
        ∑ ε ∈ rademacherZeroSum q,
          simplexOscIntegral (|ξ₂| ^ (1 / H)) (ξ₁ / |ξ₂| ^ (1 / H))
            (fun i ↦ some (ε i)) (fbmGaussianExp H (fun i ↦ some (ε i))) := by
  have hprob : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let ε₀ : Fin (2 * q) → ℤ := rademacherBase q
  let S : Set (Fin (2 * q) → ℝ) := unitClosedCube (2 * q)
  let F : (Fin (2 * q) → ℝ) → Ω → ℂ := fun u ω ↦
    Complex.exp (-((2 * Real.pi * ∑ j : Fin (2 * q),
      (ε₀ j : ℝ) * (ξ₁ * u j + ξ₂ * B (u j).toNNReal ω) : ℝ) : ℂ) * Complex.I)
  have hF_repr : ∀ ω : Ω,
      ((‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) : ℝ) : ℂ) = ∫ u in S, F u ω := by
    intro ω
    have hB_ae : AEMeasurable (fun t : ℝ ↦ B t.toNNReal ω) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ((hB_cont ω).comp continuous_real_toNNReal).aemeasurable
    set z : ℂ := graphFourier (B · ω) ξ₁ ξ₂
    have hz_eq : z = ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * (ξ₁ * t + ξ₂ * B t.toNNReal ω) : ℝ) : ℂ) * Complex.I) :=
      graphFourier_eq_integral hB_ae ξ₁ ξ₂
    have hz_conj : starRingEnd ℂ z = ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (-((2 * Real.pi * (-1 : ℝ) * (ξ₁ * t + ξ₂ * B t.toNNReal ω) : ℝ) : ℂ) *
          Complex.I) := by
      rw [hz_eq, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change starRingEnd ℂ (Complex.exp _) = _
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    let g : Fin (2 * q) → ℝ → ℂ := fun j t ↦
      Complex.exp (-((2 * Real.pi * (ε₀ j : ℝ) * (ξ₁ * t + ξ₂ * B t.toNNReal ω) : ℝ) : ℂ) *
        Complex.I)
    have hnorm_pow : ((‖z‖ ^ (2 * q) : ℝ) : ℂ) = z ^ q * (starRingEnd ℂ z) ^ q := by
      rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow]
    have hprod_eq : ∏ j : Fin (2 * q), (∫ t in Set.Icc (0 : ℝ) 1, g j t) =
        z ^ q * (starRingEnd ℂ z) ^ q := by
      rw [← Equiv.prod_comp (finTwoEquiv q), Fintype.prod_sum_type]
      have h1 : ∏ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (finTwoEquiv q (Sum.inl i)) t) =
          z ^ q := by
        have ht : ∀ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (finTwoEquiv q (Sum.inl i)) t) =
            z := fun i ↦ by
          rw [hz_eq]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            simp [g, ε₀, rademacherBase, finTwoEquiv, i.2])
        simp [ht]
      have h2 : ∏ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (finTwoEquiv q (Sum.inr i)) t) =
          (starRingEnd ℂ z) ^ q := by
        have ht : ∀ i : Fin q, (∫ t in Set.Icc (0 : ℝ) 1, g (finTwoEquiv q (Sum.inr i)) t) =
            starRingEnd ℂ z := fun i ↦ by
          rw [hz_conj]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
            simp [g, ε₀, rademacherBase, finTwoEquiv])
        simp [ht]
      rw [h1, h2]
    have hpi : (volume.restrict S : Measure (Fin (2 * q) → ℝ)) =
        Measure.pi (fun _ : Fin (2 * q) ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      dsimp only [S, unitClosedCube]; rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hfub : (∫ u in S, ∏ j : Fin (2 * q), g j (u j)) =
        ∏ j : Fin (2 * q), (∫ t in Set.Icc (0 : ℝ) 1, g j t) := by
      rw [hpi]; exact integral_fintype_prod_eq_prod (fun j t ↦ g j t)
    have hF_prod : ∀ u : Fin (2 * q) → ℝ, ∏ j : Fin (2 * q), g j (u j) = F u ω := fun u ↦ by
      dsimp only [g, F]
      rw [← Complex.exp_sum]
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      congr 3
      rw [← Complex.ofReal_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnorm_pow, ← hprod_eq, ← hfub]
    exact integral_congr_ae (Filter.Eventually.of_forall hF_prod)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict S).prod P) := by
    have hsum_m : AEStronglyMeasurable
        (fun p : (Fin (2 * q) → ℝ) × Ω ↦
          ∑ j : Fin (2 * q), (ε₀ j : ℝ) * (ξ₁ * p.1 j + ξ₂ * B (p.1 j).toNNReal p.2))
        ((volume.restrict S).prod P) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
        have hB_m := aestronglyMeasurable_prod_fbm hB.aemeasurable hB_cont (2 * q) S j
        have hca : Continuous fun u : Fin (2 * q) → ℝ ↦ u j := continuous_apply j
        have hu_m : AEStronglyMeasurable (fun p : (Fin (2 * q) → ℝ) × Ω ↦ p.1 j)
            ((volume.restrict S).prod P) :=
          (hca.measurable.comp measurable_fst).aestronglyMeasurable
        exact ((hu_m.const_mul ξ₁).add (hB_m.const_mul ξ₂)).const_mul (ε₀ j : ℝ)
    exact (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)).comp_aestronglyMeasurable hsum_m
  have hS_fin : IsFiniteMeasure (volume.restrict S) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hvol : volume S = 1 := by
      dsimp only [S, unitClosedCube]; rw [MeasureTheory.volume_pi, Measure.pi_pi]; simp
    rw [hvol]; exact ENNReal.one_lt_top
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict S).prod P) :=
    Integrable.of_bound hF_meas 1 (Filter.Eventually.of_forall fun p ↦ by
      change ‖Complex.exp (-((2 * Real.pi * ∑ j : Fin (2 * q),
        (ε₀ j : ℝ) * (ξ₁ * p.1 j + ξ₂ * B (p.1 j).toNNReal p.2) : ℝ) : ℂ) * Complex.I)‖ ≤ 1
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
  have hLHS_eq : (∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P : ℂ) =
      ∫ u in S, ∫ ω, F u ω ∂P := by
    simp_rw [← Complex.ofReal_pow, hF_repr]
    exact (MeasureTheory.integral_integral_swap hF_int).symm
  have hinner : ∀ u : Fin (2 * q) → ℝ,
      ∫ ω, F u ω ∂P =
        Complex.exp (-((2 * Real.pi * ξ₁ * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (2 * Real.pi ^ 2 * ξ₂ ^ 2 *
            fbmVarKernel H (fun j ↦ (ε₀ j : ℝ)) u) : ℝ) : ℂ) := by
    intro u
    let Z : Ω → ℝ := fun ω ↦ ∑ j : Fin (2 * q), (ε₀ j : ℝ) * B (u j).toNNReal ω
    have hF_fac : ∀ ω : Ω, F u ω =
        Complex.exp (-((2 * Real.pi * ξ₁ * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(2 * Real.pi * ξ₂) * Z ω : ℝ) : ℂ) * Complex.I) := fun ω ↦ by
      have hsplit_u : ∑ j : Fin (2 * q), (ε₀ j : ℝ) * (ξ₁ * u j + ξ₂ * B (u j).toNNReal ω) =
          ξ₁ * (∑ j, (ε₀ j : ℝ) * u j) + ξ₂ * Z ω := by
        dsimp only [Z]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [F]
      rw [hsplit_u, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
        ← Complex.ofReal_add]
      congr 2; push_cast; ring
    simp_rw [hF_fac, integral_const_mul]
    congr 1
    let I : Finset ℝ≥0 := Finset.univ.image (fun j : Fin (2 * q) ↦ (u j).toNNReal)
    let L : (I → ℝ) →L[ℝ] ℝ := ∑ j : Fin (2 * q),
      (ε₀ j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
        ⟨(u j).toNNReal, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hZ_eq : Z = L ∘ (fun ω ↦ I.restrict (B · ω)) := by
      ext ω; simp [Z, L, sum_apply, Finset.restrict_def]
    have hZ_gauss : HasGaussianLaw Z P := by
      rw [hZ_eq]; exact (hB.isGaussianProcess.hasGaussianLaw I).map L
    let t : ℝ := -(2 * Real.pi * ξ₂)
    have hchar : (∫ ω, Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) ∂P) =
        charFun (P.map Z) t := by
      rw [charFun_apply_real, integral_map hZ_gauss.aemeasurable (by fun_prop)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by push_cast; rfl)
    have hmean : ∫ ω, ⟪t, Z ω⟫_ℝ ∂P = 0 := by
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (fun ω ↦ Z ω * t) = fun ω ↦ t * Z ω from funext fun _ ↦ mul_comm _ _,
        integral_const_mul]
      have hEz : ∫ ω, Z ω ∂P = 0 := by
        dsimp only [Z]
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hB.integrable_eval _).const_mul _]
        simp [integral_const_mul, hB.integral_eval]
      rw [hEz, mul_zero]
    have hvar : Var[fun ω ↦ ⟪t, Z ω⟫_ℝ; P] =
        -(2 * Real.pi * ξ₂) ^ 2 * fbmVarKernel H (fun j ↦ (ε₀ j : ℝ)) u := by
      have hZ_var : Var[Z; P] = -fbmVarKernel H (fun j ↦ (ε₀ j : ℝ)) u := by
        dsimp only [Z]
        rw [IsFractionalBrownianMotion.variance_linearCombination_eq hB, fbmVarKernel_apply,
          neg_neg]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [show (fun ω ↦ Z ω * t) = fun ω ↦ t * Z ω from funext fun _ ↦ mul_comm _ _,
        variance_const_mul, hZ_var]
      dsimp only [t]; ring
    rw [hchar, hZ_gauss.charFun_map_eq t, hmean, hvar, Complex.ofReal_zero, zero_mul,
      zero_sub, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hLHS_eq]; simp_rw [hinner]
  let Φ : (Fin (2 * q) → ℝ) → ℂ := fun u ↦
    Complex.exp (-((2 * Real.pi * ξ₁ * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (2 * Real.pi ^ 2 * ξ₂ ^ 2 * fbmVarKernel H (fun j ↦ (ε₀ j : ℝ)) u) : ℝ) : ℂ)
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict S) :=
    ((by fun_prop : Continuous fun u : Fin (2 * q) → ℝ ↦
        Complex.exp (-((2 * Real.pi * ξ₁ * ∑ j, (ε₀ j : ℝ) * u j : ℝ) : ℂ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fbmVarKernel H hH0.le _))))).aestronglyMeasurable
  have hΦ_int : IntegrableOn Φ S := Integrable.of_bound hΦ_meas 1
    (Filter.Eventually.of_forall fun u ↦ by
      dsimp only [Φ]
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (fbmVarKernel_nonpos hH0 hH1 _ _))
  change ∫ u in S, Φ u = _
  rw [integral_unitClosedCube_eq_sum_simplexDelta Φ hΦ_int]
  let Ψ : (Fin (2 * q) → ℤ) → ℂ := fun ε ↦
    ∫ w in simplexDelta (2 * q) 1,
      Complex.exp (-((2 * Real.pi * ξ₁ * ∑ i, (ε i : ℝ) * w i : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (2 * Real.pi ^ 2 * ξ₂ ^ 2 * fbmVarKernel H (fun i ↦ (ε i : ℝ)) w) : ℝ) : ℂ)
  have hperm_eq : ∀ σ : Equiv.Perm (Fin (2 * q)),
      (∫ w in simplexDelta (2 * q) 1,
        Φ (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * q) ↦ ℝ) σ w)) =
      Ψ (fun i ↦ ε₀ (σ i)) := fun σ ↦ by
    refine setIntegral_congr_fun (measurableSet_simplexDelta (2 * q) 1) fun w _ ↦ ?_
    dsimp only [Φ, Ψ]
    have hsum1 : (∑ j, (ε₀ j : ℝ) * (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * q) ↦ ℝ) σ w) j) =
        ∑ i, (ε₀ (σ i) : ℝ) * w i := by
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have hvar : fbmVarKernel H (fun j ↦ (ε₀ j : ℝ))
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * q) ↦ ℝ) σ w) =
        fbmVarKernel H (fun i ↦ (ε₀ (σ i) : ℝ)) w := by
      simp only [fbmVarKernel_apply]; congr 1
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp σ]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
          Equiv.piCongrLeft_apply_apply]
    rw [hsum1, hvar]
  simp_rw [hperm_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := rademacherZeroSum q)
    (g := fun σ : Equiv.Perm (Fin (2 * q)) ↦ fun i ↦ ε₀ (σ i))
    (fun σ _ ↦ by
      rw [mem_rademacherZeroSum_iff]
      refine ⟨fun i ↦ (mem_rademacherZeroSum_iff.mp (rademacherBase_mem q)).1 (σ i), ?_⟩
      rw [Equiv.sum_comp σ ε₀]
      exact (mem_rademacherZeroSum_iff.mp (rademacherBase_mem q)).2)
    (fun σ ↦ Ψ (fun i ↦ ε₀ (σ i)))]
  have hfiber_sum : ∀ ε ∈ rademacherZeroSum q,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * q)) ↦
        (fun i ↦ ε₀ (σ i)) = ε), Ψ (fun i ↦ ε₀ (σ i))) =
      ((q.factorial : ℝ) ^ 2 : ℂ) * Ψ ε := fun ε hε ↦ by
    rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, card_rademacher_perm_fiber q hε, nsmul_eq_mul]
    push_cast; rfl
  rw [Finset.sum_congr rfl hfiber_sum, ← Finset.mul_sum]
  set T : ℝ := |ξ₂| ^ (1 / H)
  have hξ₂_pos : 0 < |ξ₂| := abs_pos.mpr hξ₂
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hξ₂_pos _
  have hT_pow_2H : T ^ (2 * H) = ξ₂ ^ 2 := by
    rw [show T = |ξ₂| ^ (1 / H) from rfl, ← Real.rpow_mul hξ₂_pos.le,
      show (1 / H) * (2 * H) = (2 : ℝ) by field_simp [hH0.ne'], Real.rpow_two, sq_abs]
  have hT_pow_2q : T ^ (2 * q) = |ξ₂| ^ (2 * (q : ℝ) / H) := by
    rw [show T = |ξ₂| ^ (1 / H) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hξ₂_pos.le]
    congr 1; push_cast; ring
  have hscale : ∀ ε ∈ rademacherZeroSum q,
      Ψ ε = ((|ξ₂| ^ (2 * (q : ℝ) / H) : ℝ) : ℂ)⁻¹ *
        simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
          (fbmGaussianExp H (fun i ↦ some (ε i))) := by
    intro ε _
    rw [simplexOscIntegral_some]
    let f : (Fin (2 * q) → ℝ) → ℂ := fun v ↦
      Complex.exp (-((2 * Real.pi * (ξ₁ / T) * ∑ i, (ε i : ℝ) * v i : ℝ) : ℂ) * Complex.I) *
        ((fbmGaussianExp H (fun i ↦ some (ε i)) v : ℝ) : ℂ)
    have hf_comp : ∀ w ∈ simplexDelta (2 * q) 1,
        f (T • w) =
          Complex.exp (-((2 * Real.pi * ξ₁ * ∑ i, (ε i : ℝ) * w i : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (2 * Real.pi ^ 2 * ξ₂ ^ 2 *
              fbmVarKernel H (fun i ↦ (ε i : ℝ)) w) : ℝ) : ℂ) := fun w hw ↦ by
      rw [mem_simplexDelta_iff] at hw
      have hTw0 : ∀ i, 0 ≤ (T • w) i := fun i ↦ mul_nonneg hT_pos.le (hw.1 i).le
      have hsum : (ξ₁ / T) * ∑ i, (ε i : ℝ) * (T • w) i = ξ₁ * ∑ i, (ε i : ℝ) * w i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        have hpull : (∑ i : Fin (2 * q), (ε i : ℝ) * (T * w i)) =
            T * ∑ i : Fin (2 * q), (ε i : ℝ) * w i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hpull]
        field_simp [hT_pos.ne']
      have hfbm : fbmGaussianExp H (fun i ↦ some (ε i)) (T • w) =
          Real.exp (2 * Real.pi ^ 2 * ξ₂ ^ 2 * fbmVarKernel H (fun i ↦ (ε i : ℝ)) w) := by
        rw [fbmGaussianExp_apply]
        have hw_eq : w = T⁻¹ • (T • w) := by ext i; simp [hT_pos.ne']
        have hker : fbmVarKernel H (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) (T • w) =
            ξ₂ ^ 2 * fbmVarKernel H (fun i ↦ (ε i : ℝ)) w := by
          conv_rhs => rw [hw_eq, fbmVarKernel_inv_smul hT_pos _ hTw0]
          rw [hT_pow_2H]; simp [hξ₂]
        rw [hker]; congr 1; ring
      have hexp_eq : 2 * Real.pi * (ξ₁ / T) * ∑ i, (ε i : ℝ) * (T • w) i =
          2 * Real.pi * ξ₁ * ∑ i, (ε i : ℝ) * w i := by
        rw [mul_assoc (2 * Real.pi), hsum, ← mul_assoc]
      dsimp only [f]; rw [hexp_eq, hfbm]
    have hsmul_set : T • simplexDelta (2 * q) 1 = simplexDelta (2 * q) T := by
      ext v
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hT_pos.ne', mem_simplexDelta_iff, mem_simplexDelta_iff]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨fun ⟨h0, h1, hm⟩ ↦ ⟨fun i ↦ (mul_pos_iff_of_pos_left (inv_pos.mpr hT_pos)).mp (h0 i),
          fun i ↦ (inv_mul_lt_one₀ hT_pos).mp (h1 i),
          fun i j hij ↦ (mul_lt_mul_iff_right₀ (inv_pos.mpr hT_pos)).mp (hm hij)⟩,
        fun ⟨h0, h1, hm⟩ ↦ ⟨fun i ↦ mul_pos (inv_pos.mpr hT_pos) (h0 i),
          fun i ↦ by rw [inv_mul_lt_one₀ hT_pos]; exact h1 i,
          fun i j hij ↦ mul_lt_mul_of_pos_left (hm hij) (inv_pos.mpr hT_pos)⟩⟩
    have hchange := Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (Fin (2 * q) → ℝ))) f (simplexDelta (2 * q) 1) hT_pos
    rw [Module.finrank_fin_fun, hsmul_set, hT_pow_2q, Complex.real_smul, Complex.ofReal_inv]
      at hchange
    have hΨ_eq : Ψ ε = ∫ w in simplexDelta (2 * q) 1, f (T • w) :=
      setIntegral_congr_fun (measurableSet_simplexDelta (2 * q) 1) fun w hw ↦ (hf_comp w hw).symm
    exact hΨ_eq.trans hchange
  rw [Finset.sum_congr rfl hscale, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

end KahaneMomentIdentity

/-! ### 2. Case 1 Discrepancy Counterexample -/

section DiscrepancyCounterexample

private lemma fbmVarKernel_half_fin_two {ε : Fin 2 → ℤ} (hε : ε ∈ rademacherZeroSum 1)
    {u : Fin 2 → ℝ} (hu : u ∈ simplexDelta 2 1) :
    fbmVarKernel (1 / 2) (fun i ↦ (ε i : ℝ)) u = -(u 1 - u 0) := by
  rw [mem_simplexDelta_iff] at hu
  rw [mem_rademacherZeroSum_iff] at hε
  have hsum : ε 0 + ε 1 = 0 := by simpa [Fin.sum_univ_two] using hε.2
  have hsq0 : (ε 0 : ℝ) * (ε 0 : ℝ) = 1 := by rcases hε.1 0 with h | h <;> simp [h]
  have hsq1 : (ε 1 : ℝ) * (ε 1 : ℝ) = 1 := by rcases hε.1 1 with h | h <;> simp [h]
  have hmul : (ε 0 : ℝ) * (ε 1 : ℝ) = -1 := by
    have h1 : (ε 1 : ℝ) = -(ε 0 : ℝ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hsum
    rw [h1]; linarith [hsq0]
  have h01 : u 0 < u 1 := hu.2.2 (by decide : (0 : Fin 2) < 1)
  have hu0 : ((u 0).toNNReal : ℝ) = u 0 := Real.coe_toNNReal _ (hu.1 0).le
  have hu1 : ((u 1).toNNReal : ℝ) = u 1 := Real.coe_toNNReal _ (hu.1 1).le
  rw [fbmVarKernel_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [fbmCov_half, hu0, hu1, min_self, min_eq_left h01.le, min_eq_right h01.le]
  rw [hsq0, hsq1, hmul, mul_comm (ε 1 : ℝ) (ε 0 : ℝ), hmul]
  ring

/-- **Counterexample to literal formula**: the literal paper formula with `fbmGaussianExpLiteral`
(`exp (π g_ε)`) is false at `H = 1 / 2`, `q = 1`, `ξ₁ = 1 / 8 ≠ 0`, `ξ₂ = 1 ≠ 0`, because
`cos(2π(1/8)(u₁ - u₀)) > 0` and `2π² > π` yield strictly smaller real part on `simplexDelta 2 1`. -/
theorem literal_moment_formula_false :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (1 / 2) B P ∧ (∀ ω, Continuous (B · ω)) ∧
        (∫ ω, ‖graphFourier (B · ω) (1 / 8) 1‖ ^ 2 ∂P : ℂ) ≠
          ((((1 : ℕ).factorial : ℝ) ^ 2 / |(1 : ℝ)| ^ (2 * (1 : ℝ) / (1 / 2)) : ℝ) : ℂ) *
            ∑ ε ∈ rademacherZeroSum 1,
              simplexOscIntegral (|(1 : ℝ)| ^ (1 / (1 / 2 : ℝ)))
                ((1 / 8 : ℝ) / |(1 : ℝ)| ^ (1 / (1 / 2 : ℝ)))
                (fun i ↦ some (ε i)) (fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i))) := by
  obtain ⟨P, hP, B, hB, hB_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨P, hP, B, hB, hB_cont, ?_⟩
  have hmom := moment_graphFourier_eq (H := 1 / 2) (by norm_num) (by norm_num) hB hB_cont
    (q := 1) le_rfl (1 / 8) (by norm_num : (1 : ℝ) ≠ 0)
  simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_pow, abs_one, Real.one_rpow,
    div_one, Complex.ofReal_one, one_mul] at hmom ⊢
  rw [hmom]
  intro heq
  have hre_eq := congrArg Complex.re heq
  simp only [Complex.re_sum] at hre_eq
  have hΔ_fin : IsFiniteMeasure (volume.restrict (simplexDelta 2 1)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (volume_simplexDelta_le 2 zero_le_one).trans_lt (by simp)⟩
  let phaseCos : (Fin 2 → ℤ) → (Fin 2 → ℝ) → ℝ := fun ε u ↦
    Real.cos (2 * Real.pi * (1 / 8) * ∑ i : Fin 2, (ε i : ℝ) * u i)
  have hre_eval : ∀ (ε : Fin 2 → ℤ) (G : (Fin 2 → ℝ) → ℝ),
      Continuous G → (∀ u, ‖G u‖ ≤ 1) →
      (simplexOscIntegral 1 (1 / 8) (fun i ↦ some (ε i)) G).re =
        ∫ u in simplexDelta 2 1, phaseCos ε u * G u := by
    intro ε G hGc hGb
    rw [simplexOscIntegral_some]
    let f : (Fin 2 → ℝ) → ℂ := fun u ↦
      Complex.exp (-((2 * Real.pi * (1 / 8) * ∑ i, (ε i : ℝ) * u i : ℝ) : ℂ) * Complex.I) *
        (G u : ℂ)
    have hf_int : Integrable f (volume.restrict (simplexDelta 2 1)) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u ↦ ?_)
      · exact ((by fun_prop : Continuous fun u : Fin 2 → ℝ ↦
            Complex.exp (-((2 * Real.pi * (1 / 8) * ∑ i, (ε i : ℝ) * u i : ℝ) : ℂ) *
              Complex.I)).mul (Complex.continuous_ofReal.comp hGc)).aestronglyMeasurable
      · dsimp only [f]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real]
        exact hGb u
    have hcomm := Complex.reCLM.integral_comp_comm hf_int
    change (∫ u in simplexDelta 2 1, f u).re = _
    rw [← show Complex.reCLM (∫ u in simplexDelta 2 1, f u) = (∫ u in simplexDelta 2 1, f u).re
      from rfl, ← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [f, phaseCos, Complex.reCLM_apply]
    rw [← Complex.ofReal_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero, Real.cos_neg]
  have hlt : ∑ ε ∈ rademacherZeroSum 1,
      (simplexOscIntegral 1 (1 / 8) (fun i ↦ some (ε i))
        (fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)))).re <
      ∑ ε ∈ rademacherZeroSum 1,
      (simplexOscIntegral 1 (1 / 8) (fun i ↦ some (ε i))
        (fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i)))).re := by
    refine Finset.sum_lt_sum_of_nonempty ⟨rademacherBase 1, rademacherBase_mem 1⟩ fun ε hε ↦ ?_
    have hε_rad := mem_rademacherZeroSum_iff.mp hε
    have hc_rep : Continuous (fbmGaussianExp (1 / 2) (fun i ↦ some (ε i))) := by
      simp_rw [fbmGaussianExp_def]
      exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_fbmVarKernel _ (by norm_num) _))
    have hc_lit : Continuous (fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i))) := by
      simp_rw [fbmGaussianExpLiteral_def]
      exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_fbmVarKernel _ (by norm_num) _))
    rw [hre_eval ε _ hc_rep (fun u ↦ by
        rw [Real.norm_of_nonneg (fbmGaussianExp_pos _ _ _).le]
        exact fbmGaussianExp_le_one (by norm_num) (by norm_num) _ _),
      hre_eval ε _ hc_lit (fun u ↦ by
        rw [Real.norm_of_nonneg (fbmGaussianExpLiteral_pos _ _ _).le]
        exact fbmGaussianExpLiteral_le_one (by norm_num) (by norm_num) _ _)]
    have hvol_pos : 0 < volume (simplexDelta 2 1) := by
      refine (isOpen_simplexDelta 2 1).measure_pos volume ⟨![1 / 3, 2 / 3], ?_⟩
      rw [mem_simplexDelta_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
    let diff : (Fin 2 → ℝ) → ℝ := fun u ↦
      phaseCos ε u * (fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i)) u -
        fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)) u)
    have hcos_pos : ∀ u ∈ simplexDelta 2 1, 0 < phaseCos ε u := fun u hu ↦ by
      rw [mem_simplexDelta_iff] at hu
      have hsum0 : ε 0 + ε 1 = 0 := by simpa [Fin.sum_univ_two] using hε_rad.2
      have habs0 : |(ε 0 : ℝ)| = 1 := by
        rcases hε_rad.1 0 with h | h <;> simp [h]
      have hsum_u : ∑ i : Fin 2, (ε i : ℝ) * u i = (ε 0 : ℝ) * (u 0 - u 1) := by
        have h1 : (ε 1 : ℝ) = -(ε 0 : ℝ) := by exact_mod_cast eq_neg_of_add_eq_zero_right hsum0
        rw [Fin.sum_univ_two, h1]; ring
      have hgap_lt : |u 0 - u 1| < 1 := by
        have h01 := hu.2.2 (by decide : (0 : Fin 2) < 1)
        have h1_lt : u 1 < 1 := hu.2.1 1
        have h0_pos : 0 < u 0 := hu.1 0
        rw [abs_of_neg (sub_neg.mpr h01)]; linarith
      have harg_abs : |2 * Real.pi * (1 / 8) * ∑ i : Fin 2, (ε i : ℝ) * u i| < Real.pi / 2 := by
        rw [hsum_u, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), habs0, one_mul]
        nlinarith [Real.pi_pos]
      have hmem : 2 * Real.pi * (1 / 8) * ∑ i : Fin 2, (ε i : ℝ) * u i ∈
          Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp harg_abs
      exact Real.cos_pos_of_mem_Ioo hmem
    have hdiff_pos : ∀ u ∈ simplexDelta 2 1, 0 < diff u := fun u hu ↦ by
      refine mul_pos (hcos_pos u hu) ?_
      rw [sub_pos, fbmGaussianExp_apply, fbmGaussianExpLiteral_apply, Real.exp_lt_exp]
      have hg : (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) = fun i ↦ (ε i : ℝ) := rfl
      rw [hg, fbmVarKernel_half_fin_two hε hu]
      rw [mem_simplexDelta_iff] at hu
      have hgap : 0 < u 1 - u 0 := sub_pos.mpr (hu.2.2 (by decide : (0 : Fin 2) < 1))
      have hpi : Real.pi < 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have hint_lit : IntegrableOn (fun u ↦ phaseCos ε u *
        fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i)) u) (simplexDelta 2 1) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u ↦ ?_)
      · exact ((by fun_prop : Continuous (phaseCos ε)).mul hc_lit).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        calc |phaseCos ε u| * |fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i)) u|
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
              (by rw [abs_of_pos (fbmGaussianExpLiteral_pos _ _ _)]
                  exact fbmGaussianExpLiteral_le_one (by norm_num) (by norm_num) _ _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hint_rep : IntegrableOn (fun u ↦ phaseCos ε u *
        fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)) u) (simplexDelta 2 1) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun u ↦ ?_)
      · exact ((by fun_prop : Continuous (phaseCos ε)).mul hc_rep).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        calc |phaseCos ε u| * |fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)) u|
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
              (by rw [abs_of_pos (fbmGaussianExp_pos _ _ _)]
                  exact fbmGaussianExp_le_one (by norm_num) (by norm_num) _ _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hdiff_int_pos : 0 < ∫ u in simplexDelta 2 1, diff u := by
      have hnonneg : 0 ≤ ∫ u in simplexDelta 2 1, diff u :=
        setIntegral_nonneg (measurableSet_simplexDelta 2 1) fun u hu ↦ (hdiff_pos u hu).le
      refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
      have hae : diff =ᵐ[volume.restrict (simplexDelta 2 1)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          ((ae_restrict_iff' (measurableSet_simplexDelta 2 1)).mpr
            (Filter.Eventually.of_forall fun u hu ↦ (hdiff_pos u hu).le))
          ((hint_lit.sub hint_rep).congr (Filter.Eventually.of_forall fun u ↦ by
            simp [diff, mul_sub]))).mp h0.symm
      have hfalse : ∀ᵐ u ∂volume.restrict (simplexDelta 2 1), False := by
        filter_upwards [hae, ae_restrict_mem (measurableSet_simplexDelta 2 1)] with u hu0 humem
        exact (hdiff_pos u humem).ne' hu0
      have hvol0 : volume (simplexDelta 2 1) = 0 := by
        rw [← Measure.restrict_apply_univ]
        exact measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hfalse)
      exact hvol_pos.ne' hvol0
    have hsub_eq : ∫ u in simplexDelta 2 1, diff u =
        (∫ u in simplexDelta 2 1, phaseCos ε u *
          fbmGaussianExpLiteral (1 / 2) (fun i ↦ some (ε i)) u) -
        ∫ u in simplexDelta 2 1, phaseCos ε u *
          fbmGaussianExp (1 / 2) (fun i ↦ some (ε i)) u := by
      rw [← integral_sub hint_lit hint_rep]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [diff, mul_sub])
    linarith
  exact hlt.ne hre_eq

end DiscrepancyCounterexample

/-! ### 3. Unconditional Vertical Moment Bound via Strong Local Nondeterminism -/

section VerticalMomentBound

private def diffLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun v k := v k - prevCoord v k
  map_add' u v := by
    ext k; simp only [Pi.add_apply, prevCoord_def]; split_ifs <;> ring
  map_smul' c v := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, prevCoord_def]
    split_ifs <;> ring

private def cumSumLinearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun d k := ∑ j : Fin n, if j ≤ k then d j else 0
  map_add' u v := by
    ext k; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  map_smul' c d := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private lemma diffLinearMap_det (n : ℕ) : LinearMap.det (diffLinearMap n) = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (diffLinearMap n)
  have hlt : M.IsLowerTriangular := by
    intro k j hkj
    simp only [M, LinearMap.toMatrix'_apply, diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply]
    rw [prevCoord_def]
    have hkj' : k ≠ j := by
      intro h; subst h; exact lt_irrefl _ hkj
    simp only [hkj', ↓reduceIte, zero_sub, neg_eq_zero]
    split_ifs with hk
    · have : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have hlt' : (k : ℕ) < j := hkj
        rw [← h] at hlt'; simp at hlt'; omega
      simp [this]
    · rfl
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular M hlt]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  simp only [M, LinearMap.toMatrix'_apply, diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply, ↓reduceIte]
  rw [prevCoord_def]
  split_ifs with hk
  · have hne : (⟨k.1 - 1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
      simp [Fin.ext_iff] at h; omega
    simp [hne]
  · simp

private lemma diffLinearMap_leftInv (n : ℕ) (v : Fin n → ℝ) :
    cumSumLinearMap n (diffLinearMap n v) = v := by
  ext k
  have hk_ind : ∀ m : ℕ, ∀ hm : m < n,
      (∑ j : Fin n, if j ≤ ⟨m, hm⟩ then diffLinearMap n v j else 0) = v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : ∀ j : Fin n, (j ≤ (⟨0, hm⟩ : Fin n)) ↔ j = ⟨0, hm⟩ := fun j ↦ by
        simp [Fin.le_iff_val_le_val, Fin.ext_iff]
      simp_rw [h0]
      simp [diffLinearMap, prevCoord_def]
    | succ m ih =>
      intro hm
      have hm0 : m < n := Nat.lt_of_succ_lt hm
      have hsplit : ∀ j : Fin n,
          (if j ≤ (⟨m + 1, hm⟩ : Fin n) then diffLinearMap n v j else 0) =
          (if j ≤ (⟨m, hm0⟩ : Fin n) then diffLinearMap n v j else 0) +
          (if j = (⟨m + 1, hm⟩ : Fin n) then diffLinearMap n v j else 0) := fun j ↦ by
        have h1 : j ≤ (⟨m + 1, hm⟩ : Fin n) ↔ j ≤ ⟨m, hm0⟩ ∨ j = ⟨m + 1, hm⟩ := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        have hdisj : ¬ (j ≤ (⟨m, hm0⟩ : Fin n) ∧ j = ⟨m + 1, hm⟩) := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        split_ifs <;> simp_all
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih hm0]
      simp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [prevCoord_of_pos _ (Nat.zero_lt_succ m)]
      have hpred : (⟨(m + 1) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hm⟩ : Fin n) = ⟨m, hm0⟩ :=
        rfl
      rw [hpred]; ring
  exact hk_ind k.1 k.2

private lemma diffLinearMap_rightInv (n : ℕ) (d : Fin n → ℝ) :
    diffLinearMap n (cumSumLinearMap n d) = d := by
  ext k
  dsimp only [diffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, cumSumLinearMap]
  rw [prevCoord_def]
  by_cases hk : 0 < k.1
  · simp only [hk, ↓reduceIte, ← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        ((if j ≤ k then d j else 0) - (if j ≤ ⟨k.1 - 1, by omega⟩ then d j else 0)) =
        if j = k then d j else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        have hnot : ¬ (j ≤ (⟨j.1 - 1, by omega⟩ : Fin n)) := by
          simp only [Fin.le_iff_val_le_val]; omega
        simp [hnot]
      · have hiff : j ≤ k ↔ j ≤ (⟨k.1 - 1, by omega⟩ : Fin n) := by
          simp only [Fin.le_iff_val_le_val, Fin.ext_iff] at hjk ⊢; omega
        simp [hjk, hiff]
    simp_rw [hterm]; simp
  · simp only [hk, ↓reduceIte, sub_zero]
    have h0 : ∀ j : Fin n, j ≤ k ↔ j = k := fun j ↦ by
      simp only [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    simp_rw [h0]; simp

private lemma measurePreserving_diffLinearMap (n : ℕ) :
    MeasurePreserving (diffLinearMap n) volume volume := by
  refine ⟨(diffLinearMap n).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (diffLinearMap_det n ▸ one_ne_zero)]
  simp [diffLinearMap_det n]

private lemma integral_simplexDelta_prod_exp_le {n : ℕ} {H c T : ℝ}
    (hH0 : 0 < H) (hc : 0 < c) (hT : 0 < T) (A : Finset (Fin n)) :
    (∫ v in simplexDelta n T,
      ∏ k : Fin n, if k ∈ A then Real.exp (-c * (v k - prevCoord v k) ^ (2 * H)) else 1) ≤
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ (2 * H))) ^ A.card * T ^ (n - A.card) := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := diffLinearMap n, invFun := cumSumLinearMap n,
        left_inv := diffLinearMap_leftInv n, right_inv := diffLinearMap_rightInv n }
  have hmp : MeasurePreserving e volume volume := measurePreserving_diffLinearMap n
  let g : (Fin n → ℝ) → ℝ := fun d ↦
    ∏ k : Fin n, if k ∈ A then Real.exp (-c * (d k) ^ (2 * H)) else 1
  have hpre_eq : e ⁻¹' (e.symm ⁻¹' simplexDelta n T) = simplexDelta n T := by ext v; simp
  have hchg : (∫ v in simplexDelta n T, g (e v)) = ∫ d in e.symm ⁻¹' simplexDelta n T, g d := by
    conv_lhs => rw [← hpre_eq]
    exact hmp.setIntegral_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      g (e.symm ⁻¹' simplexDelta n T)
  change (∫ v in simplexDelta n T, g (e v)) ≤ _
  rw [hchg]
  let box : Set (Fin n → ℝ) :=
    Set.univ.pi (fun k ↦ if k ∈ A then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T)
  have hsub : e.symm ⁻¹' simplexDelta n T ⊆ box := by
    intro d hd k _
    have hd' : e.symm d ∈ simplexDelta n T := hd
    have hdk : d k = e.symm d k - prevCoord (e.symm d) k :=
      calc d k = e (e.symm d) k := congrFun (e.apply_symm_apply d).symm k
        _ = diffLinearMap n (e.symm d) k := rfl
        _ = e.symm d k - prevCoord (e.symm d) k := rfl
    rw [mem_simplexDelta_iff] at hd'
    have hpos : 0 < d k := by
      rw [hdk]
      by_cases hk : 0 < k.1
      · rw [prevCoord_of_pos _ hk, sub_pos]
        exact hd'.2.2 (Fin.mk_lt_mk.mpr (by omega))
      · rw [prevCoord_zero _ (Nat.eq_zero_of_not_pos hk), sub_zero]
        exact hd'.1 k
    have hlt : d k < T := by
      rw [hdk]
      have hp0 : 0 ≤ prevCoord (e.symm d) k := by
        rw [prevCoord_def]; split_ifs
        · exact (hd'.1 _).le
        · exact le_rfl
      linarith [hd'.2.1 k]
    by_cases hkA : k ∈ A <;> simp [hkA, hpos, hlt]
  have hfac_int : ∀ k : Fin n, Integrable
      (fun t : ℝ ↦ if k ∈ A then Real.exp (-c * t ^ (2 * H)) else 1)
      (volume.restrict (if k ∈ A then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T)) := fun k ↦ by
    split_ifs
    · have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2 * H) (s := 0) (b := c)
        (by norm_num) (by positivity) hc
      simpa [IntegrableOn, neg_mul] using hint
    · exact integrableOn_const (by simp)
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun k ↦ by
    split_ifs <;> [exact measurableSet_Ioi; exact measurableSet_Ioo]
  have hpi_meas : (volume.restrict box : Measure (Fin n → ℝ)) =
      Measure.pi (fun k : Fin n ↦
        volume.restrict (if k ∈ A then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T)) := by
    dsimp only [box]; rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hbox_int : IntegrableOn g box := by
    rw [IntegrableOn, hpi_meas]; exact Integrable.fintype_prod hfac_int
  have hg_nonneg : ∀ d ∈ box, 0 ≤ g d := fun d _ ↦ Finset.prod_nonneg fun k _ ↦ by
    split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one]
  have hmono := setIntegral_mono_set hbox_int
    ((ae_restrict_iff' hbox_meas).mpr (Filter.Eventually.of_forall hg_nonneg))
    (Filter.Eventually.of_forall hsub)
  have hprod : ∫ d in box, g d =
      ∏ k : Fin n, ∫ t in (if k ∈ A then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T),
        (if k ∈ A then Real.exp (-c * t ^ (2 * H)) else 1) := by
    change ∫ d in box, ∏ k : Fin n, (if k ∈ A then Real.exp (-c * d k ^ (2 * H)) else 1) = _
    rw [hpi_meas]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ ℝ)
      (fun k t ↦ if k ∈ A then Real.exp (-c * t ^ (2 * H)) else 1)
  refine hmono.trans_eq ?_
  rw [hprod]
  let I_val : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ (2 * H))
  have hterm : ∀ k : Fin n,
      (∫ t in (if k ∈ A then Set.Ioi (0 : ℝ) else Set.Ioo (0 : ℝ) T),
        if k ∈ A then Real.exp (-c * t ^ (2 * H)) else 1) =
      if k ∈ A then I_val else T := fun k ↦ by
    split_ifs
    · rfl
    · simp [Real.volume_real_Ioo_of_le hT.le]
  have hfa : Finset.univ.filter (fun k ↦ k ∈ A) = A := by ext; simp
  have hfna : Finset.univ.filter (fun k ↦ k ∉ A) = Finset.univ \ A := by ext; simp
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
  rw [hfa, hfna, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma exists_active_tail_subset {q : ℕ} (ε : Fin (2 * q) → ℤ)
    (hε : ε ∈ rademacherZeroSum q) :
    ∃ A : Finset (Fin (2 * q)), A.card = q ∧
      ∀ k ∈ A, (1 : ℝ) ≤ (∑ j ∈ Finset.Ici k, (ε j : ℝ)) ^ 2 := by
  have hε_ne : ∀ j : Fin (2 * q), ε j ≠ 0 := fun j h0 ↦ by
    rcases (mem_rademacherZeroSum_iff.mp hε).1 j with h | h <;> omega
  let idx : Fin q → Fin (2 * q) := fun r ↦
    if ∑ j ∈ Finset.Ici (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * q)), ε j = 0 then
      ⟨2 * r.1, by omega⟩
    else ⟨2 * r.1 + 1, by omega⟩
  have hidx_div : ∀ r : Fin q, (idx r).1 / 2 = r.1 := fun r ↦ by
    dsimp only [idx]; split_ifs <;> [simp; (dsimp; omega)]
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h ↦ by
    have h1 := congrArg (fun k : Fin (2 * q) ↦ k.1 / 2) h
    rw [hidx_div, hidx_div] at h1; exact Fin.ext h1
  refine ⟨Finset.univ.image idx, ?_, fun k hk ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
    have hint_ne : ∑ j ∈ Finset.Ici (idx r), ε j ≠ 0 := by
      dsimp only [idx]; split_ifs with h0
      · let k₀ : Fin (2 * q) := ⟨2 * r.1, by omega⟩
        let k₁ : Fin (2 * q) := ⟨2 * r.1 + 1, by omega⟩
        have hIci : Finset.Ici k₀ = insert k₀ (Finset.Ici k₁) := by
          ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
          dsimp only [k₀, k₁]; omega
        have hk₀_not : k₀ ∉ Finset.Ici k₁ := by
          simp only [Finset.mem_Ici, Fin.le_iff_val_le_val]; dsimp only [k₀, k₁]; omega
        change ∑ j ∈ Finset.Ici k₀, ε j ≠ 0
        rw [hIci, Finset.sum_insert hk₀_not, h0, add_zero]; exact hε_ne k₀
      · exact h0
    have hsq_int : (1 : ℤ) ≤ (∑ j ∈ Finset.Ici (idx r), ε j) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |∑ j ∈ Finset.Ici (idx r), ε j| := Int.one_le_abs hint_ne
      nlinarith [sq_abs (∑ j ∈ Finset.Ici (idx r), ε j)]
    have hcast : ((∑ j ∈ Finset.Ici (idx r), ε j : ℤ) : ℝ) ^ 2 =
        (∑ j ∈ Finset.Ici (idx r), (ε j : ℝ)) ^ 2 := by push_cast; rfl
    rw [← hcast]; exact_mod_cast hsq_int

/-- **Uniform vertical moment bound for the graph Fourier transform**: for every `0 < H < 1` and
every `1 ≤ q`, `∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) / H)`
uniformly over all `ξ₁ : ℝ` and `ξ₂ ≠ 0`. -/
theorem moment_graphFourier_vertical_le
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ξ₁ ξ₂ : ℝ), ξ₂ ≠ 0 →
        ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) / H) := by
  obtain ⟨C₀, hC₀_pos, _, hSLND⟩ := fbmCov_strongLocalNondeterminism hH0 hH1
  let c : ℝ := 2 * Real.pi ^ 2 * (C₀ ^ (2 * q - 1) / ((2 * q : ℕ) : ℝ))
  have hc_pos : 0 < c := mul_pos (by positivity) (div_pos (pow_pos hC₀_pos _) (by positivity))
  let I_val : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t ^ (2 * H))
  have hI_pos : 0 < I_val := by
    have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2 * H) (s := 0) (b := c)
      (by norm_num) (by positivity) hc_pos
    simp only [Real.rpow_zero, one_mul] at hint
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h ↦ h.1
    have hc_le : Real.exp (-c) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-c * t ^ (2 * H)) := by
      calc Real.exp (-c)
          = ∫ _ in Set.Ioo (0 : ℝ) 1, Real.exp (-c) := by simp
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-c * t ^ (2 * H)) :=
            setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
              measurableSet_Ioo fun t ht ↦ by
                rw [Real.exp_le_exp]
                have ht1 : t ^ (2 * H) ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le (by positivity)
                nlinarith
    have hmono := setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
    exact lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) hc_le) hmono
  let C : ℝ := (q.factorial : ℝ) ^ 2 * ((rademacherZeroSum q).card : ℝ) * I_val ^ q
  have hC_pos : 0 < C :=
    mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨rademacherBase q, rademacherBase_mem q⟩))) (pow_pos hI_pos _)
  refine ⟨C, hC_pos, fun ξ₁ ξ₂ hξ₂ ↦ ?_⟩
  set T : ℝ := |ξ₂| ^ (1 / H)
  have hξ₂_pos : 0 < |ξ₂| := abs_pos.mpr hξ₂
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hξ₂_pos _
  have hmom := moment_graphFourier_eq hH0 hH1.le hB hB_cont hq ξ₁ hξ₂
  simp_rw [← Complex.ofReal_pow] at hmom
  rw [integral_complex_ofReal] at hmom
  have hlhs_nonneg : 0 ≤ ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hnorm_lhs : ∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P =
      ‖((∫ ω, ‖graphFourier (B · ω) ξ₁ ξ₂‖ ^ (2 * q) ∂P : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlhs_nonneg]
  rw [hnorm_lhs, hmom, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (abs_nonneg _) _))]
  have hsum_norm :
      ‖∑ ε ∈ rademacherZeroSum q,
        simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
          (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
      ∑ ε ∈ rademacherZeroSum q,
        ‖simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
          (fbmGaussianExp H (fun i ↦ some (ε i)))‖ :=
    norm_sum_le _ _
  have heach : ∀ ε ∈ rademacherZeroSum q,
      ‖simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
        (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤ I_val ^ q * T ^ q := fun ε hε ↦ by
    have hosc := norm_simplexOscIntegral_le T (ξ₁ / T) (fun i ↦ some (ε i))
      (fbmGaussianExp H (fun i ↦ some (ε i)))
    have hpos_int :
        (∫ u in simplexDelta (activePositions (fun i : Fin (2 * q) ↦ some (ε i))).card T,
          |fbmGaussianExp H (fun i ↦ some (ε i)) (extendVar (fun i ↦ some (ε i)) u)|) =
        ∫ v in simplexDelta (2 * q) T, fbmGaussianExp H (fun i ↦ some (ε i)) v := by
      have h1 := simplexOscIntegral_some T 0 ε (fbmGaussianExp H (fun i ↦ some (ε i)))
      simp only [simplexOscIntegral_def, mul_zero, zero_mul, Complex.ofReal_zero, neg_zero,
        Complex.exp_zero, one_mul, integral_complex_ofReal] at h1
      have h1_re := congrArg Complex.re h1
      simp only [Complex.ofReal_re] at h1_re
      rw [← h1_re]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [abs_of_pos (fbmGaussianExp_pos _ _ _)])
    obtain ⟨A, hA_card, hA_bd⟩ := exists_active_tail_subset ε hε
    let ub : (Fin (2 * q) → ℝ) → ℝ := fun v ↦
      ∏ k : Fin (2 * q), if k ∈ A then Real.exp (-c * (v k - prevCoord v k) ^ (2 * H)) else 1
    have hpw : ∀ v ∈ simplexDelta (2 * q) T,
        fbmGaussianExp H (fun i ↦ some (ε i)) v ≤ ub v := fun v hv ↦ by
      rw [mem_simplexDelta_iff] at hv
      rw [fbmGaussianExp_apply]
      let t : Fin (2 * q) → ℝ≥0 := fun i ↦ (v i).toNNReal
      have h2q : 1 ≤ 2 * q := by omega
      have ht0 : 0 < t ⟨0, h2q⟩ := Real.toNNReal_pos.mpr (hv.1 _)
      have ht_mono : StrictMono t := fun i j hij ↦ by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hv.1 i).le,
          Real.coe_toNNReal _ (hv.1 j).le]
        exact hv.2.2 hij
      have hslnd := hSLND h2q ht0 ht_mono (fun i ↦ (ε i : ℝ))
      have hgap_eq : ∀ k : Fin (2 * q),
          ((t k : ℝ) - if hk : 0 < (k : ℕ) then
            (t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ : ℝ) else 0) =
          v k - prevCoord v k := fun k ↦ by
        dsimp only [t]; rw [prevCoord_def, Real.coe_toNNReal _ (hv.1 k).le]
        split_ifs <;> simp [Real.coe_toNNReal _ (hv.1 _).le]
      have hgap_nonneg : ∀ k : Fin (2 * q), 0 ≤ v k - prevCoord v k := fun k ↦ by
        rw [prevCoord_def]; split_ifs with hk
        · exact sub_nonneg.mpr (hv.2.2 (Fin.mk_lt_mk.mpr (by omega))).le
        · rw [sub_zero]; exact (hv.1 k).le
      simp_rw [hgap_eq] at hslnd
      have hsum_ge : (∑ r ∈ A, (v r - prevCoord v r) ^ (2 * H)) ≤
          ∑ k : Fin (2 * q), (∑ j ∈ Finset.Ici k, (ε j : ℝ)) ^ 2 *
            (v k - prevCoord v k) ^ (2 * H) :=
        (Finset.sum_le_sum fun r hr ↦ le_mul_of_one_le_left
          (Real.rpow_nonneg (hgap_nonneg r) _) (hA_bd r hr)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun k _ _ ↦
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hgap_nonneg k) _))
      have hvar_neg : -fbmVarKernel H (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) v =
          ∑ i, ∑ j, (ε i : ℝ) * (ε j : ℝ) * fbmCov H (t i) (t j) := by
        rw [fbmVarKernel_apply, neg_neg]; rfl
      have hexp_le : 2 * Real.pi ^ 2 *
          fbmVarKernel H (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) v ≤
          -c * ∑ r ∈ A, (v r - prevCoord v r) ^ (2 * H) := by
        have hslnd' : (C₀ ^ (2 * q - 1) / ((2 * q : ℕ) : ℝ)) *
            ∑ r ∈ A, (v r - prevCoord v r) ^ (2 * H) ≤
            -fbmVarKernel H (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) v := by
          rw [hvar_neg]
          exact (mul_le_mul_of_nonneg_left hsum_ge
            (div_nonneg (pow_nonneg hC₀_pos.le _) (by positivity))).trans hslnd
        have hmul2pi := mul_le_mul_of_nonneg_left hslnd' (by positivity : 0 ≤ 2 * Real.pi ^ 2)
        dsimp only [c]; linarith
      calc Real.exp (2 * Real.pi ^ 2 *
              fbmVarKernel H (fun i ↦ ((some (ε i) : Option ℤ).getD 0 : ℝ)) v)
          ≤ Real.exp (-c * ∑ r ∈ A, (v r - prevCoord v r) ^ (2 * H)) :=
            Real.exp_le_exp.mpr hexp_le
        _ = ∏ r ∈ A, Real.exp (-c * (v r - prevCoord v r) ^ (2 * H)) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ = ub v := by
            dsimp only [ub]
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hΔ_fin : IsFiniteMeasure (volume.restrict (simplexDelta (2 * q) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (volume_simplexDelta_le (2 * q) hT_pos.le).trans_lt (by simp)⟩
    have hub_int : IntegrableOn ub (simplexDelta (2 * q) T) := by
      refine Integrable.of_bound ?_ 1 ?_
      · have hcont : Continuous ub := by
          refine continuous_finsetProd _ fun k _ ↦ ?_
          split_ifs
          · refine Real.continuous_exp.comp (continuous_const.mul
              ((Real.continuous_rpow_const (mul_nonneg zero_le_two hH0.le)).comp ?_))
            simp_rw [prevCoord_def]
            split_ifs
            · exact (continuous_apply k).sub (continuous_apply _)
            · exact (continuous_apply k).sub continuous_const
          · exact continuous_const
        exact hcont.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_simplexDelta (2 * q) T)] with v hv
        rw [mem_simplexDelta_iff] at hv
        have hub_nonneg : 0 ≤ ub v := Finset.prod_nonneg fun k _ ↦ by
          split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one]
        have hub_le1 : ub v ≤ 1 := Finset.prod_le_one₀
          (fun k _ ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact zero_le_one])
          fun k _ ↦ by
            split_ifs with hkA
            · rw [Real.exp_le_one_iff, prevCoord_def]
              have hnn : 0 ≤ v k - if 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0 := by
                split_ifs with hk
                · exact sub_nonneg.mpr (hv.2.2 (Fin.mk_lt_mk.mpr (by omega))).le
                · rw [sub_zero]; exact (hv.1 k).le
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le)
                (Real.rpow_nonneg hnn _)
            · exact le_rfl
        rw [Real.norm_of_nonneg hub_nonneg]; exact hub_le1
    have hexp_int : IntegrableOn (fbmGaussianExp H (fun i ↦ some (ε i)))
        (simplexDelta (2 * q) T) := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun v ↦ ?_)
      · simp_rw [fbmGaussianExp_def]
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_fbmVarKernel H hH0.le _))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (fbmGaussianExp_pos _ _ _).le]
        exact fbmGaussianExp_le_one hH0 hH1.le _ _
    have hint_le : (∫ v in simplexDelta (2 * q) T, fbmGaussianExp H (fun i ↦ some (ε i)) v) ≤
        I_val ^ q * T ^ q := by
      calc (∫ v in simplexDelta (2 * q) T, fbmGaussianExp H (fun i ↦ some (ε i)) v)
          ≤ ∫ v in simplexDelta (2 * q) T, ub v :=
            setIntegral_mono_on hexp_int hub_int (measurableSet_simplexDelta (2 * q) T) hpw
        _ ≤ I_val ^ A.card * T ^ (2 * q - A.card) :=
            integral_simplexDelta_prod_exp_le hH0 hc_pos hT_pos A
        _ = I_val ^ q * T ^ q := by rw [hA_card, show 2 * q - q = q by omega]
    exact hosc.trans (hpos_int ▸ hint_le)
  have hsum_le : ∑ ε ∈ rademacherZeroSum q,
      ‖simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
        (fbmGaussianExp H (fun i ↦ some (ε i)))‖ ≤
      ((rademacherZeroSum q).card : ℝ) * (I_val ^ q * T ^ q) :=
    (Finset.sum_le_sum heach).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hT_pow_q : T ^ q / |ξ₂| ^ (2 * (q : ℝ) / H) = |ξ₂| ^ (-(q : ℝ) / H) := by
    have hTq : T ^ q = |ξ₂| ^ ((q : ℝ) / H) := by
      rw [show T = |ξ₂| ^ (1 / H) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hξ₂_pos.le]
      congr 1; ring
    rw [hTq, ← Real.rpow_sub hξ₂_pos]; congr 1; ring
  calc ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
        ‖∑ ε ∈ rademacherZeroSum q,
          simplexOscIntegral T (ξ₁ / T) (fun i ↦ some (ε i))
            (fbmGaussianExp H (fun i ↦ some (ε i)))‖
      ≤ ((q.factorial : ℝ) ^ 2 / |ξ₂| ^ (2 * (q : ℝ) / H)) *
          (((rademacherZeroSum q).card : ℝ) * (I_val ^ q * T ^ q)) :=
        mul_le_mul_of_nonneg_left (hsum_norm.trans hsum_le)
          (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
    _ = C * (T ^ q / |ξ₂| ^ (2 * (q : ℝ) / H)) := by dsimp only [C]; ring
    _ = C * |ξ₂| ^ (-(q : ℝ) / H) := by rw [hT_pow_q]

/-- **Uniform vertical moment bound for the image Fourier transform** (`ξ₁ = 0`). -/
theorem moment_imageFourier_vertical_le
    {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsFractionalBrownianMotion H B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ξ₂ : ℝ, ξ₂ ≠ 0 →
        ∫ ω, ‖imageFourier (B · ω) ξ₂‖ ^ (2 * q) ∂P ≤ C * |ξ₂| ^ (-(q : ℝ) / H) := by
  obtain ⟨C, hC_pos, hbd⟩ := moment_graphFourier_vertical_le hH0 hH1 hB hB_cont hq
  refine ⟨C, hC_pos, fun ξ₂ hξ₂ ↦ ?_⟩
  have heq : ∀ ω : Ω, imageFourier (B · ω) ξ₂ = graphFourier (B · ω) 0 ξ₂ := fun ω ↦
    imageFourier_eq_graphFourier_zero
      (((hB_cont ω).comp continuous_real_toNNReal).aemeasurable) ξ₂
  simp_rw [heq]
  exact hbd 0 ξ₂ hξ₂

end VerticalMomentBound

end Papers.arxiv_2510_09818
