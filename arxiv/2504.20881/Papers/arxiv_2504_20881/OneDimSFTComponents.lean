module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.OneDimSFTMatrix

import TauCeti.Probability.MarkovChain.Stationary

/-!
# Parry Measures on Communicating Classes of One-Step SFTs

This module constructs Parry measures on communicating classes of a one-step subshift of finite
type and establishes the equal-entropy transitive-components criterion for the MME supports to
generate `X0p` (`arXiv:2504.20881`, Section 5):

1. `sftClassSubshift` and `mem_sftClassSubshift_iff`: restriction of a one-step SFT to a
   communicating class `J ⊆ A`.
2. `exists_parryMeasure_of_isCommunicatingClass`: constructs the stationary Parry Markov measure on
   `sftClassSubshift X0p J` with full support on `sftClassSubshift X0p J` and entropy
   `Real.log (Matrix.submatrixClass (essentialMatrix X0p) J).perronRoot`.
3. `isSmallestOneSidedSubshiftContainingSupports_mme_of_equal_entropy_components`: proves the
   repaired equal-entropy transitive-components criterion for `oneSidedMME X0p`.

## Source correspondence

* Section 5, final sentence of Theorem 5.1 (`thm:one_sided_SFT`) of `arXiv:2504.20881`.

## Formalization Notes

* The final sentence of Theorem 5.1 (freezing on `X₀⁺` when all transitive components have the
  same entropy) requires `X₀⁺` to be the union of its transitive components; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2504_20881

section ParryComponents

variable {A : Type*}

/-- Subshift of `X0p` restricted to a communicating class `J ⊆ A` of `essentialMatrix X0p`
(a transitive component of a one-step SFT). -/
def sftClassSubshift [TopologicalSpace A] [DiscreteTopology A]
    (X0p : Subshift A ℕ) (J : Set A) : Subshift A ℕ where
  carrier := X0p.carrier ∩ {x | ∀ n : ℕ, x n ∈ J}
  isClosed := X0p.isClosed.inter <| by
    rw [show {x : ℕ → A | ∀ n : ℕ, x n ∈ J} = ⋂ n : ℕ, (fun x : ℕ → A ↦ x n) ⁻¹' J by
      ext x; simp]
    exact isClosed_iInter fun n ↦ (isClosed_discrete J).preimage (continuous_apply n)
  mapsTo k x hx := ⟨X0p.mapsTo k hx.1, fun n ↦ hx.2 (k + n)⟩

lemma mem_sftClassSubshift_iff [TopologicalSpace A] [DiscreteTopology A]
    {X0p : Subshift A ℕ} {J : Set A} {x : ℕ → A} :
    x ∈ (sftClassSubshift X0p J).carrier ↔ x ∈ X0p.carrier ∧ ∀ n : ℕ, x n ∈ J := by
  exact Iff.rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma oneSidedLanguageCard_sftClassSubshift_le_sum_pow [TopologicalSpace A]
    [DiscreteTopology A] {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p) (J : Set A) [Fintype J]
    [DecidableEq J] (m : ℕ) :
    (oneSidedLanguageCard (sftClassSubshift X0p J) (m + 1) : ℝ) ≤
      ∑ i : J, ∑ j : J, ((Matrix.submatrixClass (essentialMatrix X0p) J) ^ m) i j := by
  classical
  let B : Matrix J J ℝ := Matrix.submatrixClass (essentialMatrix X0p) J
  have hB_01 : ∀ i j : J, B i j = 0 ∨ B i j = 1 := fun i j ↦
    essentialMatrix_zero_or_one X0p i.1 j.1
  change (oneSidedLanguageCard (sftClassSubshift X0p J) (m + 1) : ℝ) ≤
    ∑ i : J, ∑ j : J, (B ^ m) i j
  simp_rw [zeroOne_matrix_pow_eq_pathCard hB_01 m]
  norm_cast
  let W : Finset (Fin (m + 1) → J) := Finset.univ.filter fun u ↦
    ∀ k : Fin m, B (u k.castSucc) (u k.succ) = 1
  let g : (Fin (m + 1) → J) → (Fin (m + 1) → A) := fun u k ↦ (u k).1
  have hsub : oneSidedWords (sftClassSubshift X0p J).carrier (m + 1) ⊆ g '' (W : Set _) := by
    intro w hw
    obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
    obtain ⟨hxX, hxJ⟩ := mem_sftClassSubshift_iff.mp hx
    refine ⟨fun k ↦ ⟨x k.1, hxJ k.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩,
      funext fun k ↦ hxw k⟩
    exact (mem_carrier_iff_essentialMatrix hSFT).mp hxX k.1
  have hle_W : oneSidedLanguageCard (sftClassSubshift X0p J) (m + 1) ≤ W.card := by
    rw [oneSidedLanguageCard_def]
    have hsub' : oneSidedWords (sftClassSubshift X0p J).carrier (m + 1) ⊆
        ((W.image g : Finset _) : Set _) := by
      simpa [Finset.coe_image] using hsub
    calc Nat.card (oneSidedWords (sftClassSubshift X0p J).carrier (m + 1))
        ≤ Nat.card ((W.image g : Finset _) : Set _) := Nat.card_mono (W.image g).finite_toSet hsub'
      _ = (W.image g).card := by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      _ ≤ W.card := Finset.card_image_le
  refine hle_W.trans_eq ?_
  have h1 : W.card = ∑ p : J × J, (W.filter fun u ↦ (u 0, u (Fin.last m)) = p).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun u : Fin (m + 1) → J ↦ (u 0, u (Fin.last m)))
      (s := W) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext u
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨hB, h0, hl⟩ ↦ ⟨h0, hl, hB⟩, fun ⟨h0, hl, hB⟩ ↦ ⟨hB, h0, hl⟩⟩

private lemma exists_parryMeasure_of_isCommunicatingClass [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {X0p : Subshift A ℕ} (hSFT : IsOneStepSFT X0p)
    {J : Set A} [Fintype J] (hJ : Matrix.IsCommunicatingClass (essentialMatrix X0p) J) :
    let X_J := sftClassSubshift X0p J
    X_J.carrier.Nonempty ∧
    ∃ μp ∈ oneSidedInvariantProbOn X_J,
      oneSidedMeasureEntropy (μp : Measure (ℕ → A)) = oneSidedTopEntropy X_J ∧
      oneSidedTopEntropy X_J =
        Real.log (Matrix.submatrixClass (essentialMatrix X0p) J).perronRoot ∧
      ∀ (n : ℕ) (w : Fin n → A),
        (oneSidedPrefixCylinder n w ∩ X_J.carrier).Nonempty →
        0 < (μp : Measure (ℕ → A)) (oneSidedPrefixCylinder n w) := by
  classical
  intro X_J
  let M := essentialMatrix X0p
  let B : Matrix J J ℝ := Matrix.submatrixClass M J
  have hM_nn : ∀ a b, 0 ≤ M a b := essentialMatrix_nonneg X0p
  have hB_nn : ∀ i j : J, 0 ≤ B i j := fun i j ↦ hM_nn i.1 j.1
  have hB_irr : B.IsIrreducible := Matrix.isIrreducible_submatrixClass hM_nn hJ
  have hJ_ne : J.Nonempty := hJ.1
  have : Nonempty J := ⟨⟨hJ_ne.choose, hJ_ne.choose_spec⟩⟩
  obtain ⟨r, hr_pos, hr_eq, v, w_eig, hv_pos, hw_pos, hBv, hBw, hwv⟩ :=
    hB_irr.exists_normalized_perron_eigenvectors
  -- Every vertex in `J` has an outgoing `M`-edge in `J`, so `X_J` is nonempty
  have hex_edge : ∀ a : J, ∃ b : J, M a.1 b.1 = 1 := fun a ↦ by
    have hsum : ∑ b : J, B a b * v b = r * v a := by
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hBv a
    have hpos : ∑ _b : J, (0 : ℝ) < ∑ b : J, B a b * v b := by
      simpa [hsum] using mul_pos hr_pos (hv_pos a)
    obtain ⟨b, _, hb_pos⟩ := Finset.exists_lt_of_sum_lt hpos
    have hBpos : 0 < B a b := pos_of_mul_pos_left hb_pos (hv_pos b).le
    refine ⟨b, (essentialMatrix_zero_or_one X0p a.1 b.1).resolve_left ?_⟩
    simpa [B, Matrix.submatrixClass_apply] using hBpos.ne'
  choose nextEdge hnextEdge using hex_edge
  have hXJ_ne : X_J.carrier.Nonempty := by
    let a₀ : J := Classical.arbitrary J
    let seq : ℕ → J := fun n ↦ nextEdge^[n] a₀
    refine ⟨fun n ↦ (seq n).1, mem_sftClassSubshift_iff.mpr
      ⟨(mem_carrier_iff_essentialMatrix hSFT).mpr fun n ↦ ?_, fun n ↦ (seq n).2⟩⟩
    simpa [seq, Function.iterate_succ_apply'] using hnextEdge (seq n)
  -- Initial stationary distribution `ν` and Markov transition kernel `κ` on `A`
  let ν : Measure A := ∑ i : J, ENNReal.ofReal (w_eig i * v i) • Measure.dirac i.1
  have hν_sing : ∀ a : A,
      ν {a} = if ha : a ∈ J then ENNReal.ofReal (w_eig ⟨a, ha⟩ * v ⟨a, ha⟩) else 0 := fun a ↦ by
    simp only [ν, measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a, ha⟩]
      · simp
      · intro i _ hne
        have : i.1 ≠ a := fun h ↦ hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun i _ ↦ by
        have : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
        simp [this]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (hv_pos i).le]
    simpa [dotProduct] using congrArg ENNReal.ofReal hwv⟩
  let κFun : A → Measure A := fun a ↦
    if ha : a ∈ J then
      ∑ j : J, ENNReal.ofReal (B ⟨a, ha⟩ j * v j / (r * v ⟨a, ha⟩)) • Measure.dirac j.1
    else Measure.dirac a
  let κ : Kernel A A := Kernel.ofFunOfCountable κFun
  have hκ_apply : ∀ a : A, κ a = κFun a := fun _ ↦ rfl
  have hκ_sing : ∀ a b : A,
      κ a {b} =
        if ha : a ∈ J then
          if hb : b ∈ J then ENNReal.ofReal (B ⟨a, ha⟩ ⟨b, hb⟩ * v ⟨b, hb⟩ / (r * v ⟨a, ha⟩))
          else 0
        else if b = a then 1 else 0 := fun a b ↦ by
    rw [hκ_apply]; dsimp only [κFun]
    split_ifs with ha hb hba
    · simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
        Set.mem_singleton_iff]
      rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro j _ hne
        have : j.1 ≠ b := fun h ↦ hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
        Set.mem_singleton_iff]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have : j.1 ≠ b := fun h ↦ hb (h ▸ j.2)
        simp [this]
    · subst hba; simp
    · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Ne.symm hba]
  have hκ_markov : IsMarkovKernel κ := ⟨fun a ↦ ⟨by
    rw [hκ_apply]; dsimp only [κFun]
    split_ifs with ha
    · simp only [measure_finset_sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        div_nonneg (mul_nonneg (hB_nn _ j) (hv_pos j).le) (mul_nonneg hr_pos.le (hv_pos _).le)]
      have hsum : ∑ j : J, B ⟨a, ha⟩ j * v j / (r * v ⟨a, ha⟩) = 1 := by
        rw [← Finset.sum_div]
        have h1 : ∑ j : J, B ⟨a, ha⟩ j * v j = r * v ⟨a, ha⟩ := by
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
            congrFun hBv ⟨a, ha⟩
        rw [h1, div_self (mul_pos hr_pos (hv_pos ⟨a, ha⟩)).ne']
      rw [hsum, ENNReal.ofReal_one]
    · simp⟩⟩
  -- Verify stationarity `κ.Invariant ν`
  have hν_inv : κ.Invariant ν := by
    rw [Kernel.Invariant]
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.bind_apply MeasurableSet.of_discrete κ.aemeasurable, lintegral_fintype]
    have hcomm : (∑ x : A, κ x {b} * ν {x}) = ∑ a : A, ν {a} * κ a {b} :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    rw [hν_sing b]
    by_cases hb : b ∈ J
    · simp only [hb, ↓reduceDIte]
      have hsum_A : ∑ a : A, ν {a} * κ a {b} =
          ∑ a : J, ENNReal.ofReal (w_eig a * v a) *
            ENNReal.ofReal (B a ⟨b, hb⟩ * v ⟨b, hb⟩ / (r * v a)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : A ↦ a ∈ J)]
        have h0 : ∑ a ∈ Finset.univ.filter (fun a : A ↦ ¬ a ∈ J), ν {a} * κ a {b} = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            simp [hν_sing a, (Finset.mem_filter.mp ha).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) (fun a ha ↦ ?_)
        have haJ : a ∈ J := (Finset.mem_filter.mp ha).2
        simp [hν_sing a, hκ_sing a b, haJ, hb]
      rw [hsum_A]
      simp_rw [← ENNReal.ofReal_mul (mul_nonneg (hw_pos _).le (hv_pos _).le)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦
        mul_nonneg (mul_nonneg (hw_pos a).le (hv_pos a).le)
          (div_nonneg (mul_nonneg (hB_nn a ⟨b, hb⟩) (hv_pos ⟨b, hb⟩).le)
            (mul_nonneg hr_pos.le (hv_pos a).le))]
      congr 1
      have halg : ∑ a : J, w_eig a * v a * (B a ⟨b, hb⟩ * v ⟨b, hb⟩ / (r * v a)) =
          (v ⟨b, hb⟩ / r) * ∑ a : J, B a ⟨b, hb⟩ * w_eig a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hva : v a ≠ 0 := (hv_pos a).ne'
        have hr0 : r ≠ 0 := hr_pos.ne'
        field_simp [hva, hr0]
      have hleft : ∑ a : J, B a ⟨b, hb⟩ * w_eig a = r * w_eig ⟨b, hb⟩ := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hBw ⟨b, hb⟩
      rw [halg, hleft]
      field_simp [hr_pos.ne']
    · simp only [hb, ↓reduceDIte]
      exact Finset.sum_eq_zero fun a _ ↦ by
        by_cases ha : a ∈ J <;> simp [hν_sing a, hκ_sing a b, ha, hb]
  -- Construct the stationary Markov measure `μm` on `ℕ → A`
  let μm : Measure (ℕ → A) := TauCeti.Probability.markovChainLaw ν κ
  have hshift_eq : (TauCeti.Probability.shift A) = SymbolicDynamics.FullShift.shift (1 : ℕ) :=
    funext fun x ↦ funext fun n ↦ congrArg x (add_comm n 1)
  have hμm_inv : IsOneSidedShiftInvariant μm := by
    rw [isOneSidedShiftInvariant_def, ← hshift_eq]
    exact hν_inv.measurePreserving_shift_markovChainLaw
  -- Exact cylinder measure formula via `markovChainLaw_map_prefix_apply_singleton`
  have hcyl_eq : ∀ (n : ℕ) (w : Fin (n + 1) → A),
      μm (oneSidedPrefixCylinder (n + 1) w) =
        ν {w 0} * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := fun n w ↦ by
    have hpre : (fun x : ℕ → A ↦ fun i : Fin (n + 1) ↦ x i.1) ⁻¹' {w} =
        oneSidedPrefixCylinder (n + 1) w := by
      ext x; simp [funext_iff]
    have hmeas_f : Measurable (fun x : ℕ → A ↦ fun i : Fin (n + 1) ↦ x i.1) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    rw [← hpre, ← Measure.map_apply hmeas_f MeasurableSet.of_discrete]
    exact TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton ν κ n w
  -- Telescoping formula on valid `J`-words and vanishing outside
  have hcyl_valid : ∀ (n : ℕ) (w : Fin (n + 1) → A) (hwJ : ∀ i, w i ∈ J)
      (hwM : ∀ i : Fin n, M (w i.castSucc) (w i.succ) = 1),
      μm (oneSidedPrefixCylinder (n + 1) w) =
        ENNReal.ofReal (w_eig ⟨w 0, hwJ 0⟩ * v ⟨w (Fin.last n), hwJ _⟩ * (r⁻¹) ^ n) := by
    intro n w hwJ hwM
    rw [hcyl_eq n w, hν_sing (w 0)]
    simp only [hwJ 0, ↓reduceDIte]
    have hprod : ∏ i : Fin n, κ (w i.castSucc) {w i.succ} =
        ENNReal.ofReal (v ⟨w (Fin.last n), hwJ _⟩ / (v ⟨w 0, hwJ 0⟩ * r ^ n)) := by
      have hterm : ∀ i : Fin n, κ (w i.castSucc) {w i.succ} =
          ENNReal.ofReal (v ⟨w i.succ, hwJ _⟩ / (r * v ⟨w i.castSucc, hwJ _⟩)) := fun i ↦ by
        rw [hκ_sing]
        simp [hwJ i.castSucc, hwJ i.succ, B, Matrix.submatrixClass_apply, hwM i]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        div_nonneg (hv_pos _).le (mul_nonneg hr_pos.le (hv_pos _).le)]
      congr 1
      have htel : ∀ m : ℕ, (hm : m ≤ n) →
          ∏ i : Fin m, (v ⟨w ⟨i.1 + 1, by omega⟩, hwJ _⟩ /
            (r * v ⟨w ⟨i.1, by omega⟩, hwJ _⟩)) =
          v ⟨w ⟨m, by omega⟩, hwJ _⟩ / (v ⟨w 0, hwJ 0⟩ * r ^ m) := fun m ↦ by
        induction m with
        | zero => intro _; simp [div_self (hv_pos _).ne']
        | succ m ihm =>
          intro hm
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihm (by omega)]
          have hvm : v ⟨w ⟨m, by omega⟩, hwJ _⟩ ≠ 0 := (hv_pos _).ne'
          have hv0 : v ⟨w 0, hwJ 0⟩ ≠ 0 := (hv_pos _).ne'
          have hr0 : r ≠ 0 := hr_pos.ne'
          rw [pow_succ]
          field_simp [hvm, hv0, hr0]
      exact (Finset.prod_congr rfl fun i _ ↦ rfl).trans (htel n le_rfl)
    rw [hprod, ← ENNReal.ofReal_mul (mul_nonneg (hw_pos _).le (hv_pos _).le)]
    congr 1
    have hv0 : v ⟨w 0, hwJ 0⟩ ≠ 0 := (hv_pos _).ne'
    have hr0 : r ≠ 0 := hr_pos.ne'
    rw [inv_pow]
    field_simp [hv0, hr0]
  have hcyl_zero : ∀ (n : ℕ) (w : Fin (n + 1) → A),
      (¬ (∀ i, w i ∈ J) ∨ ¬ (∀ i : Fin n, M (w i.castSucc) (w i.succ) = 1)) →
      μm (oneSidedPrefixCylinder (n + 1) w) = 0 := by
    intro n w hnot
    rw [hcyl_eq n w]
    by_cases h0 : w 0 ∈ J
    · have hex_exit : ∀ k : Fin (n + 1), w k ∉ J →
          ∃ i : Fin n, w i.castSucc ∈ J ∧ w i.succ ∉ J := fun k hk ↦ by
        set m := sInf {t : ℕ | ∃ ht : t < n + 1, w ⟨t, ht⟩ ∉ J} with hm_def
        have hne : {t : ℕ | ∃ ht : t < n + 1, w ⟨t, ht⟩ ∉ J}.Nonempty := ⟨k.1, k.2, hk⟩
        have hmem := Nat.sInf_mem hne
        rw [← hm_def] at hmem
        obtain ⟨hm_lt, hm_not⟩ := hmem
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          exact hm_not (by simpa [hm_eq] using h0)
        refine ⟨⟨m - 1, by omega⟩, by_contra fun hprev ↦ ?_, ?_⟩
        · have hle : m ≤ m - 1 :=
            Nat.sInf_le (s := {t : ℕ | ∃ ht : t < n + 1, w ⟨t, ht⟩ ∉ J}) ⟨by omega, hprev⟩
          omega
        · have hidx : (⟨m - 1, by omega⟩ : Fin n).succ = ⟨m, hm_lt⟩ :=
            Fin.ext (by simp [Fin.succ]; omega)
          rw [hidx]
          exact hm_not
      rcases hnot with hnotJ | hnotM
      · push Not at hnotJ
        obtain ⟨k, hk⟩ := hnotJ
        obtain ⟨i, hi1, hi2⟩ := hex_exit k hk
        have hzero : κ (w i.castSucc) {w i.succ} = 0 := by
          rw [hκ_sing]; simp [hi1, hi2]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
      · push Not at hnotM
        obtain ⟨i, hiM⟩ := hnotM
        by_cases h1 : w i.castSucc ∈ J
        · by_cases h2 : w i.succ ∈ J
          · have hB0 : B ⟨w i.castSucc, h1⟩ ⟨w i.succ, h2⟩ = 0 :=
              (essentialMatrix_zero_or_one X0p _ _).resolve_right hiM
            have hzero : κ (w i.castSucc) {w i.succ} = 0 := by
              rw [hκ_sing]; simp [h1, h2, hB0]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
          · have hzero : κ (w i.castSucc) {w i.succ} = 0 := by
              rw [hκ_sing]; simp [h1, h2]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
        · obtain ⟨j, hj1, hj2⟩ := hex_exit i.castSucc h1
          have hzero : κ (w j.castSucc) {w j.succ} = 0 := by
            rw [hκ_sing]; simp [hj1, hj2]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
    · simp [hν_sing, h0]
  -- Support of `μm` lies in `X_J`
  have hμm_supp : μm X_J.carrierᶜ = 0 := by
    have hcompl : X_J.carrierᶜ =
        (⋃ n : ℕ, ⋃ w ∈ (Finset.univ.filter fun w : Fin (n + 1) → A ↦
          ¬ (∀ i, w i ∈ J) ∨ ¬ (∀ i : Fin n, M (w i.castSucc) (w i.succ) = 1)),
          oneSidedPrefixCylinder (n + 1) w) := by
      ext x
      simp only [X_J, Set.mem_compl_iff, mem_sftClassSubshift_iff,
        mem_carrier_iff_essentialMatrix hSFT, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_oneSidedPrefixCylinder, exists_prop, not_and_or, not_forall]
      constructor
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · refine ⟨k + 1, fun i ↦ x i.1, Or.inr ⟨⟨k, by omega⟩, by simpa [M] using hk⟩,
            fun _ ↦ rfl⟩
        · refine ⟨k, fun i ↦ x i.1, Or.inl ⟨⟨k, by omega⟩, hk⟩, fun _ ↦ rfl⟩
      · rintro ⟨n, w, (⟨i, hi⟩ | ⟨i, hi⟩), hxw⟩
        · exact Or.inr ⟨i.1, by rwa [hxw i]⟩
        · have h1 := hxw i.castSucc
          have h2 := hxw i.succ
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          exact Or.inl ⟨i.1, by rw [h1, h2]; exact hi⟩
    rw [hcompl]
    exact measure_iUnion_null fun n ↦
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun w hw ↦
        hcyl_zero n w (Finset.mem_filter.mp hw).2
  let μp : ProbabilityMeasure (ℕ → A) := ⟨μm, inferInstance⟩
  have hμp_on : μp ∈ oneSidedInvariantProbOn X_J :=
    mem_oneSidedInvariantProbOn_iff.mpr ⟨mem_oneSidedInvariantProb_iff.mpr hμm_inv, hμm_supp⟩
  -- Lower bound `Real.log r ≤ oneSidedMeasureEntropy μm`
  let K_eig : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : J × J ↦
    |Real.log (w_eig p.1 * v p.2)|
  have hpart_ge : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.log r - K_eig ≤
        setFamilyEntropy μm (oneSidedPrefixPartition A (n + 1)) := by
    intro n _
    have hinj : Function.Injective (oneSidedPrefixCylinder (A := A) (n + 1)) :=
      fun w₁ w₂ heq ↦ funext fun i ↦ by
        let x : ℕ → A := fun k ↦ if hk : k < n + 1 then w₁ ⟨k, hk⟩ else Classical.arbitrary A
        have hx₂ : x ∈ oneSidedPrefixCylinder (n + 1) w₂ :=
          heq ▸ mem_oneSidedPrefixCylinder.mpr fun j ↦ by simp only [x, j.2, ↓reduceDIte]
        have hi := mem_oneSidedPrefixCylinder.mp hx₂ i
        simpa only [x, i.2, ↓reduceDIte] using hi
    have hsum_ent : setFamilyEntropy μm (oneSidedPrefixPartition A (n + 1)) =
        ∑ w : Fin (n + 1) → A, Real.negMulLog (μm.real (oneSidedPrefixCylinder (n + 1) w)) := by
      rw [setFamilyEntropy_def, oneSidedPrefixPartition_def]
      convert Finset.sum_image (f := fun C ↦ Real.negMulLog (μm.real C))
        (g := oneSidedPrefixCylinder (n + 1)) (fun _ _ _ _ h ↦ hinj h)
    have hsum_one : ∑ w : Fin (n + 1) → A, μm.real (oneSidedPrefixCylinder (n + 1) w) = 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n + 1) → A)) :
          Set (Fin (n + 1) → A)) (oneSidedPrefixCylinder (n + 1)) := fun w₁ _ w₂ _ hne ↦
        Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (funext fun i ↦
          (mem_oneSidedPrefixCylinder.mp h₁ i).symm.trans (mem_oneSidedPrefixCylinder.mp h₂ i))
      have hunion : (⋃ w ∈ (Finset.univ : Finset (Fin (n + 1) → A)),
          oneSidedPrefixCylinder (n + 1) w) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ,
          iff_true, mem_oneSidedPrefixCylinder]
        exact ⟨fun i ↦ x i.1, fun _ ↦ rfl⟩
      rw [← measureReal_biUnion_finset hdisj (fun w _ ↦ measurableSet_oneSidedPrefixCylinder _ w),
        hunion, measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hsum_ent]
    calc (n : ℝ) * Real.log r - K_eig
        = ∑ w : Fin (n + 1) → A,
            μm.real (oneSidedPrefixCylinder (n + 1) w) * ((n : ℝ) * Real.log r - K_eig) := by
          rw [← Finset.sum_mul, hsum_one, one_mul]
      _ ≤ ∑ w : Fin (n + 1) → A, Real.negMulLog (μm.real (oneSidedPrefixCylinder (n + 1) w)) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hvalid : (∀ i, w i ∈ J) ∧ (∀ i : Fin n, M (w i.castSucc) (w i.succ) = 1)
          · have hval : μm.real (oneSidedPrefixCylinder (n + 1) w) =
                w_eig ⟨w 0, hvalid.1 0⟩ * v ⟨w (Fin.last n), hvalid.1 _⟩ * (r⁻¹) ^ n := by
              rw [measureReal_def, hcyl_valid n w hvalid.1 hvalid.2,
                ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hw_pos _).le (hv_pos _).le)
                  (pow_nonneg (inv_nonneg.mpr hr_pos.le) n))]
            have hpos : 0 < μm.real (oneSidedPrefixCylinder (n + 1) w) := by
              rw [hval]
              exact mul_pos (mul_pos (hw_pos _) (hv_pos _)) (pow_pos (inv_pos.mpr hr_pos) n)
            have hlog : -Real.log (μm.real (oneSidedPrefixCylinder (n + 1) w)) =
                (n : ℝ) * Real.log r -
                  Real.log (w_eig ⟨w 0, hvalid.1 0⟩ * v ⟨w (Fin.last n), hvalid.1 _⟩) := by
              rw [hval, Real.log_mul (mul_pos (hw_pos _) (hv_pos _)).ne'
                (pow_pos (inv_pos.mpr hr_pos) n).ne', Real.log_pow, Real.log_inv]
              ring
            have hle_K : Real.log (w_eig ⟨w 0, hvalid.1 0⟩ * v ⟨w (Fin.last n), hvalid.1 _⟩) ≤
                K_eig := (le_abs_self _).trans
              (Finset.le_sup' (fun p : J × J ↦ |Real.log (w_eig p.1 * v p.2)|)
                (Finset.mem_univ (⟨w 0, hvalid.1 0⟩, ⟨w (Fin.last n), hvalid.1 _⟩)))
            rw [Real.negMulLog_def]
            dsimp only
            rw [show -(μm.real (oneSidedPrefixCylinder (n + 1) w)) *
                Real.log (μm.real (oneSidedPrefixCylinder (n + 1) w)) =
                μm.real (oneSidedPrefixCylinder (n + 1) w) *
                  (-Real.log (μm.real (oneSidedPrefixCylinder (n + 1) w))) by ring, hlog]
            exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
          · have hnot : ¬ (∀ i, w i ∈ J) ∨ ¬ (∀ i : Fin n, M (w i.castSucc) (w i.succ) = 1) :=
              not_and_or.mp hvalid
            have h0 : μm.real (oneSidedPrefixCylinder (n + 1) w) = 0 := by
              rw [measureReal_def, hcyl_zero n w hnot, ENNReal.toReal_zero]
            simp [h0]
  -- Connect to the two-sided lift: `log r ≤ oneSidedMeasureEntropy μm ≤ oneSidedTopEntropy X_J`
  obtain ⟨μ2, hμ2_inv, hμ2_proj⟩ := bijOn_oneSidedProjProb.surjOn
    ((mem_oneSidedInvariantProb_iff (μ := μp)).mpr hμm_inv)
  have hμ2_on : μ2 ∈ zdInvariantProbOn (twoSidedOfOneSidedSubshift X_J) :=
    (oneSidedProjProb_mem_oneSidedInvariantProbOn_iff hμ2_inv).mp (hμ2_proj ▸ hμp_on)
  have hμm_eq_map : μm = (μ2 : Measure ((Fin 1 → ℤ) → A)).map oneSidedProj := by
    rw [← coe_oneSidedProjProb, hμ2_proj]; rfl
  have hent_le_top : oneSidedMeasureEntropy μm ≤ oneSidedTopEntropy X_J := by
    rw [hμm_eq_map, oneSidedMeasureEntropy_map_oneSidedProj,
      ← zdTopEntropy_twoSidedOfOneSidedSubshift hXJ_ne]
    exact zdMeasureEntropy_le_zdTopEntropy (twoSidedOfOneSidedSubshift_nonempty hXJ_ne)
      (hμ := mem_zdInvariantProb_iff.mp hμ2_inv) (mem_zdInvariantProbOn_iff.mp hμ2_on).2
  have hratio_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  have hlogr_le_ent : Real.log r ≤ oneSidedMeasureEntropy μm := by
    have htend_box := tendsto_boxEntropy_div_zdMeasureEntropy
      (mem_zdInvariantProb_iff.mp hμ2_inv)
    have hbox_eq : ∀ m : ℕ, setFamilyEntropy (μ2 : Measure _) (boxPartition A 1 (ergBox 1 m)) =
        setFamilyEntropy μm (oneSidedPrefixPartition A m) := fun m ↦ by
      rw [hμm_eq_map]
      have hinj : Function.Injective (oneSidedPrefixCylinder (A := A) m) :=
        fun w₁ w₂ heq ↦ funext fun i ↦ by
          let x : ℕ → A := fun k ↦ if hk : k < m then w₁ ⟨k, hk⟩ else Classical.arbitrary A
          have hx₂ : x ∈ oneSidedPrefixCylinder m w₂ :=
            heq ▸ mem_oneSidedPrefixCylinder.mpr fun j ↦ by simp only [x, j.2, ↓reduceDIte]
          have hi := mem_oneSidedPrefixCylinder.mp hx₂ i
          simpa only [x, i.2, ↓reduceDIte] using hi
      have hsum1 : setFamilyEntropy ((μ2 : Measure _).map oneSidedProj)
          (oneSidedPrefixPartition A m) =
          ∑ w : Fin m → A,
            Real.negMulLog (((μ2 : Measure _).map oneSidedProj).real
              (oneSidedPrefixCylinder m w)) := by
        rw [setFamilyEntropy_def, oneSidedPrefixPartition_def]
        convert Finset.sum_image (f := fun C ↦
            Real.negMulLog (((μ2 : Measure _).map oneSidedProj).real C))
          (g := oneSidedPrefixCylinder m) (fun _ _ _ _ h ↦ hinj h)
      rw [hsum1, setFamilyEntropy_boxPartition]
      let e0 : ergBox 1 m ≃ Fin m :=
        { toFun := fun v ↦ ⟨(v.1 0).toNat, by have := (mem_ergBox.mp v.2) 0; omega⟩
          invFun := fun i ↦ ⟨natToInt1 i.1, mem_ergBox.mpr fun j ↦ by fin_cases j; simp⟩
          left_inv := fun v ↦ Subtype.ext (funext fun j ↦ by
            fin_cases j; have := (mem_ergBox.mp v.2) 0; simp; omega)
          right_inv := fun i ↦ Fin.ext (by simp) }
      let e : (ergBox 1 m → A) ≃ (Fin m → A) := Equiv.arrowCongr e0 (Equiv.refl A)
      refine Fintype.sum_equiv e _ _ fun w ↦ ?_
      congr 1
      rw [measureReal_def, measureReal_def,
        Measure.map_apply measurable_oneSidedProj (measurableSet_oneSidedPrefixCylinder m (e w))]
      congr 2; ext x
      simp only [Set.mem_preimage, mem_oneSidedPrefixCylinder, mem_boxCylinder, e, Equiv.arrowCongr,
        Equiv.coe_fn_mk]
      refine ⟨fun hx i ↦ ?_, fun hx v ↦ ?_⟩
      · simpa [e0] using hx (e0.symm i)
      · have hv0 := (mem_ergBox.mp v.2) 0
        have hv_eq : natToInt1 (v.1 0).toNat = v.1 := by
          ext j; fin_cases j; simp; omega
        simpa [e0, hv_eq] using hx (e0 v)
    have htend_one : Tendsto (fun n : ℕ ↦
        setFamilyEntropy μm (oneSidedPrefixPartition A (n + 1)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (oneSidedMeasureEntropy μm)) := by
      have hent_eq2 : oneSidedMeasureEntropy μm =
          zdMeasureEntropy (μ2 : Measure ((Fin 1 → ℤ) → A)) := by
        rw [hμm_eq_map, oneSidedMeasureEntropy_map_oneSidedProj]
      rw [hent_eq2]
      exact (htend_box.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [Function.comp_apply, pow_one, hbox_eq]
    have htend_lb : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log r - K_eig) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.log r)) := by
      have h2 := (hratio_one.mul_const (Real.log r)).sub
        ((tendsto_const_nhds (x := K_eig)).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      rw [one_mul, sub_zero] at h2
      exact h2.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    exact le_of_tendsto_of_tendsto htend_lb htend_one
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        div_le_div_of_nonneg_right (hpart_ge n hn) (Nat.cast_nonneg _)⟩)
  -- Upper bound `oneSidedTopEntropy X_J ≤ Real.log r` from irreducible eigenvector bound on `B`
  have htop_le_logr : oneSidedTopEntropy X_J ≤ Real.log r := by
    obtain ⟨C_B, hCB_pos, hCB_bd⟩ :=
      exists_pos_matrix_pow_le_of_mulVec_eigen hB_nn hr_pos.le hv_pos hBv
    let K_J : ℝ := (Fintype.card J : ℝ) ^ 2 * C_B
    have hKJ_pos : 0 < K_J := by positivity
    have hcard_le : ∀ n : ℕ, 1 ≤ n →
        (oneSidedLanguageCard X_J (n + 1) : ℝ) ≤ K_J * r ^ n := fun n _ ↦ by
      refine (oneSidedLanguageCard_sftClassSubshift_le_sum_pow hSFT J n).trans ?_
      calc ∑ i : J, ∑ j : J, (B ^ n) i j
          ≤ ∑ _i : J, ∑ _j : J, C_B * r ^ n :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hCB_bd n i j
        _ = K_J * r ^ n := by simp [K_J, Finset.sum_const, nsmul_eq_mul]; ring
    have hle_n : ∀ n : ℕ, 1 ≤ n →
        oneSidedTopEntropy X_J ≤ (Real.log K_J + (n : ℝ) * Real.log r) / ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      refine (oneSidedTopEntropy_le_div hXJ_ne (by omega)).trans (div_le_div_of_nonneg_right ?_
        (Nat.cast_nonneg _))
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hXJ_ne (n + 1)))
        (hcard_le n hn)
      rwa [Real.log_mul hKJ_pos.ne' (pow_pos hr_pos n).ne', Real.log_pow] at h1
    have htend_ub : Tendsto (fun n : ℕ ↦ (Real.log K_J + (n : ℝ) * Real.log r) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (Real.log r)) := by
      have h2 := ((tendsto_const_nhds (x := Real.log K_J)).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).add
        (hratio_one.mul_const (Real.log r))
      rw [zero_add, one_mul] at h2
      exact h2.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    exact ge_of_tendsto htend_ub (eventually_atTop.mpr ⟨1, hle_n⟩)
  refine ⟨hXJ_ne, μp, hμp_on, le_antisymm hent_le_top (htop_le_logr.trans hlogr_le_ent),
    hr_eq ▸ le_antisymm htop_le_logr (hlogr_le_ent.trans hent_le_top), fun n w ⟨x, hxw, hxXJ⟩ ↦ ?_⟩
  rcases n with _ | m
  · have huniv : oneSidedPrefixCylinder 0 w = Set.univ := by
      ext z; simp
    rw [huniv]; simp
  · obtain ⟨hxX, hxJ⟩ := mem_sftClassSubshift_iff.mp hxXJ
    have hwJ : ∀ i : Fin (m + 1), w i ∈ J := fun i ↦ by
      rw [← mem_oneSidedPrefixCylinder.mp hxw i]; exact hxJ i.1
    have hwM : ∀ i : Fin m, M (w i.castSucc) (w i.succ) = 1 := fun i ↦ by
      rw [← mem_oneSidedPrefixCylinder.mp hxw i.castSucc,
        ← mem_oneSidedPrefixCylinder.mp hxw i.succ]
      exact (mem_carrier_iff_essentialMatrix hSFT).mp hxX i.1
    change 0 < μm (oneSidedPrefixCylinder (m + 1) w)
    rw [hcyl_valid m w hwJ hwM]
    exact ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (hw_pos _) (hv_pos _))
      (pow_pos (inv_pos.mpr hr_pos) m))

/-- Repaired equal-entropy transitive-components criterion: if a nonempty one-step SFT `X0p` is
the union of its transitive components (`sftClassSubshift X0p J` for communicating classes `J` of
`essentialMatrix X0p`) and all transitive components have the same topological entropy, then `X0p`
is the smallest one-sided subshift containing the supports of all measures in `oneSidedMME X0p`. -/
theorem isSmallestOneSidedSubshiftContainingSupports_mme_of_equal_entropy_components
    [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {X0p : Subshift A ℕ}
    (hSFT : IsOneStepSFT X0p) (hX₀ : X0p.carrier.Nonempty)
    (hcover : ∀ x ∈ X0p.carrier, ∃ J : Set A,
      Matrix.IsCommunicatingClass (essentialMatrix X0p) J ∧ x ∈ (sftClassSubshift X0p J).carrier)
    (hequal : ∀ J₁ J₂ : Set A,
      Matrix.IsCommunicatingClass (essentialMatrix X0p) J₁ →
      Matrix.IsCommunicatingClass (essentialMatrix X0p) J₂ →
      oneSidedTopEntropy (sftClassSubshift X0p J₁) =
        oneSidedTopEntropy (sftClassSubshift X0p J₂)) :
    IsSmallestOneSidedSubshiftContainingSupports X0p (oneSidedMME X0p) := by
  classical
  let M := essentialMatrix X0p
  have ⟨x₀, hx₀⟩ := hX₀
  obtain ⟨J₀, hJ₀, _⟩ := hcover x₀ hx₀
  let h_common : ℝ := oneSidedTopEntropy (sftClassSubshift X0p J₀)
  -- Show `h_common = oneSidedTopEntropy X0p`
  have hcomp_eq_top : ∀ J : Set A, Matrix.IsCommunicatingClass M J →
      oneSidedTopEntropy (sftClassSubshift X0p J) = oneSidedTopEntropy X0p := by
    have hle_top : h_common ≤ oneSidedTopEntropy X0p := by
      obtain ⟨hXJ0_ne, μ0, hμ0_on, hμ0_ent, _, _⟩ :=
        exists_parryMeasure_of_isCommunicatingClass hSFT hJ₀
      obtain ⟨μ2, hμ2_inv, hμ2_proj⟩ := bijOn_oneSidedProjProb.surjOn
        (mem_oneSidedInvariantProbOn_iff.mp hμ0_on).1
      have hμ0_onX : μ0 ∈ oneSidedInvariantProbOn X0p :=
        mem_oneSidedInvariantProbOn_iff.mpr
          ⟨(mem_oneSidedInvariantProbOn_iff.mp hμ0_on).1,
            measure_mono_null
              (Set.compl_subset_compl.mpr fun _ hx ↦ (mem_sftClassSubshift_iff.mp hx).1)
              (mem_oneSidedInvariantProbOn_iff.mp hμ0_on).2⟩
      have hμ2_onX := (oneSidedProjProb_mem_oneSidedInvariantProbOn_iff hμ2_inv).mp
        (hμ2_proj ▸ hμ0_onX)
      have hle := zdMeasureEntropy_le_zdTopEntropy (twoSidedOfOneSidedSubshift_nonempty hX₀)
        (hμ := mem_zdInvariantProb_iff.mp hμ2_inv) (mem_zdInvariantProbOn_iff.mp hμ2_onX).2
      rw [← oneSidedMeasureEntropy_map_oneSidedProj, ← coe_oneSidedProjProb, hμ2_proj, hμ0_ent,
        zdTopEntropy_twoSidedOfOneSidedSubshift hX₀] at hle
      exact hle
    have htop_le : oneSidedTopEntropy X0p ≤ h_common := by
      let F : Finset (Set A) := (Finset.univ.image (Matrix.communicatingClass M)).filter
        (Matrix.IsCommunicatingClass M)
      have hcard_le_sum : ∀ n : ℕ, 1 ≤ n →
          oneSidedLanguageCard X0p n ≤
            ∑ J ∈ F, oneSidedLanguageCard (sftClassSubshift X0p J) n := fun n _ ↦ by
        have hsub : oneSidedWords X0p.carrier n ⊆
            ⋃ J ∈ F, oneSidedWords (sftClassSubshift X0p J).carrier n := by
          intro w hw
          obtain ⟨x, hx, hxw⟩ := mem_oneSidedWords.mp hw
          obtain ⟨J, hJ, hxJ⟩ := hcover x hx
          have hJF : J ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨x 0, Finset.mem_univ _,
              (hJ.eq_communicatingClass (essentialMatrix_nonneg X0p)
                ((mem_sftClassSubshift_iff.mp hxJ).2 0)).symm⟩, hJ⟩
          exact Set.mem_biUnion hJF (mem_oneSidedWords.mpr ⟨x, hxJ, hxw⟩)
        simp_rw [oneSidedLanguageCard_def]
        calc Nat.card (oneSidedWords X0p.carrier n)
            ≤ Nat.card (⋃ J ∈ F, oneSidedWords (sftClassSubshift X0p J).carrier n) :=
              Nat.card_mono (Set.toFinite _) hsub
          _ = (⋃ J ∈ F, oneSidedWords (sftClassSubshift X0p J).carrier n).toFinset.card := by
              rw [Set.toFinset_card, Nat.card_eq_fintype_card]
          _ ≤ ∑ J ∈ F, (oneSidedWords (sftClassSubshift X0p J).carrier n).toFinset.card := by
              have hfin : (⋃ J ∈ F, oneSidedWords (sftClassSubshift X0p J).carrier n).toFinset =
                  F.biUnion fun J ↦
                    (oneSidedWords (sftClassSubshift X0p J).carrier n).toFinset := by
                ext w; simp
              rw [hfin]
              exact Finset.card_biUnion_le
          _ = ∑ J ∈ F, Nat.card (oneSidedWords (sftClassSubshift X0p J).carrier n) := by
              refine Finset.sum_congr rfl fun J _ ↦ ?_
              rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      -- Upper bound each `J ∈ F` by `C_J * exp(n * h_common)`
      have hJ_bound : ∀ J ∈ F, ∃ C_J : ℝ, 0 < C_J ∧ ∀ n : ℕ, 1 ≤ n →
          (oneSidedLanguageCard (sftClassSubshift X0p J) n : ℝ) ≤
            C_J * Real.exp ((n : ℝ) * h_common) := by
        intro J hJF
        have hJ : Matrix.IsCommunicatingClass M J := (Finset.mem_filter.mp hJF).2
        obtain ⟨_, _, _, _, hent_eq, _⟩ := exists_parryMeasure_of_isCommunicatingClass hSFT hJ
        let B := Matrix.submatrixClass M J
        have hB_nn : ∀ a b : J, 0 ≤ B a b := fun a b ↦ essentialMatrix_nonneg X0p a.1 b.1
        have hB_irr : B.IsIrreducible := Matrix.isIrreducible_submatrixClass
          (essentialMatrix_nonneg X0p) hJ
        have : Nonempty J := ⟨⟨hJ.1.choose, hJ.1.choose_spec⟩⟩
        obtain ⟨r, hr_pos, hr_eq, v, _, hv_pos, _, hBv, _, _⟩ :=
          hB_irr.exists_normalized_perron_eigenvectors
        have hr_exp : r = Real.exp h_common := by
          have heq_h : Real.log r = h_common := by
            rw [hr_eq, ← hent_eq]; exact hequal J J₀ hJ hJ₀
          rw [← heq_h, Real.exp_log hr_pos]
        have hr_ge1 : 1 ≤ r := by
          rw [hr_exp]
          have hnn : 0 ≤ h_common := by
            obtain ⟨hXJ0_ne, _, _, _, _, _⟩ :=
              exists_parryMeasure_of_isCommunicatingClass hSFT hJ₀
            dsimp only [h_common]
            rw [← zdTopEntropy_twoSidedOfOneSidedSubshift hXJ0_ne]
            exact zdTopEntropy_nonneg (twoSidedOfOneSidedSubshift_nonempty hXJ0_ne)
          exact Real.one_le_exp hnn
        obtain ⟨C_B, _, hCB_bd⟩ := exists_pos_matrix_pow_le_of_mulVec_eigen
          hB_nn hr_pos.le hv_pos hBv
        let C_J : ℝ := max (Fintype.card A : ℝ) ((Fintype.card J : ℝ) ^ 2 * C_B)
        refine ⟨C_J, lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) (le_max_left _ _),
          fun n hn ↦ ?_⟩
        rw [Real.exp_nat_mul, ← hr_exp]
        rcases eq_or_lt_of_le hn with rfl | hn2
        · have h1 : oneSidedLanguageCard (sftClassSubshift X0p J) 1 ≤ Fintype.card A := by
            rw [oneSidedLanguageCard_def]
            calc Nat.card (oneSidedWords (sftClassSubshift X0p J).carrier 1)
                ≤ Nat.card (Set.univ : Set (Fin 1 → A)) :=
                  Nat.card_mono (Set.toFinite _) (Set.subset_univ _)
              _ = Fintype.card A := by simp
          calc (oneSidedLanguageCard (sftClassSubshift X0p J) 1 : ℝ) ≤ C_J :=
                (by exact_mod_cast h1 : _ ≤ (Fintype.card A : ℝ)).trans (le_max_left _ _)
            _ ≤ C_J * r ^ 1 := by
                rw [pow_one]
                exact le_mul_of_one_le_right
                  (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) hr_ge1
        · have hm : n = (n - 1) + 1 := by omega
          have hcard_paths : (oneSidedLanguageCard (sftClassSubshift X0p J) n : ℝ) ≤
              ∑ i : J, ∑ j : J, (B ^ (n - 1)) i j := by
            rw [hm]
            exact oneSidedLanguageCard_sftClassSubshift_le_sum_pow hSFT J (n - 1)
          refine hcard_paths.trans ?_
          calc ∑ i : J, ∑ j : J, (B ^ (n - 1)) i j
              ≤ ∑ _i : J, ∑ _j : J, C_B * r ^ (n - 1) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hCB_bd (n - 1) i j
            _ = ((Fintype.card J : ℝ) ^ 2 * C_B) * r ^ (n - 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ C_J * r ^ n :=
                mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hr_ge1 (Nat.sub_le n 1))
                  (pow_nonneg hr_pos.le _) (le_trans (Nat.cast_nonneg _) (le_max_left _ _))
      choose C_of hC_pos hC_bd using hJ_bound
      let C_tot : ℝ := 1 + ∑ J ∈ F.attach, C_of J.1 J.2
      have hC_tot_pos : 0 < C_tot := by
        have : 0 ≤ ∑ J ∈ F.attach, C_of J.1 J.2 :=
          Finset.sum_nonneg fun J _ ↦ (hC_pos J.1 J.2).le
        linarith
      have hle_n : ∀ n : ℕ, 1 ≤ n →
          oneSidedTopEntropy X0p ≤ Real.log C_tot / (n : ℝ) + h_common := fun n hn ↦ by
        have htot : (oneSidedLanguageCard X0p n : ℝ) ≤
            C_tot * Real.exp ((n : ℝ) * h_common) := by
          calc (oneSidedLanguageCard X0p n : ℝ)
              ≤ ∑ J ∈ F, (oneSidedLanguageCard (sftClassSubshift X0p J) n : ℝ) := by
                exact_mod_cast hcard_le_sum n hn
            _ = ∑ J ∈ F.attach, (oneSidedLanguageCard (sftClassSubshift X0p J.1) n : ℝ) :=
                (Finset.sum_attach F _).symm
            _ ≤ ∑ J ∈ F.attach, C_of J.1 J.2 * Real.exp ((n : ℝ) * h_common) :=
                Finset.sum_le_sum fun J _ ↦ hC_bd J.1 J.2 n hn
            _ = (∑ J ∈ F.attach, C_of J.1 J.2) * Real.exp ((n : ℝ) * h_common) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ C_tot * Real.exp ((n : ℝ) * h_common) :=
                mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) (Real.exp_pos _).le
        refine (oneSidedTopEntropy_le_div hX₀ hn).trans ?_
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (one_le_oneSidedLanguageCard hX₀ n)) htot
        rw [Real.log_mul hC_tot_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        have hdiv := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc Real.log (oneSidedLanguageCard X0p n) / (n : ℝ)
            ≤ (Real.log C_tot + (n : ℝ) * h_common) / (n : ℝ) := hdiv
          _ = Real.log C_tot / (n : ℝ) + h_common := by field_simp [hn_ne]
      have htend : Tendsto (fun n : ℕ ↦ Real.log C_tot / (n : ℝ) + h_common)
          atTop (𝓝 h_common) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const h_common
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hle_n⟩)
    intro J hJ
    exact (hequal J J₀ hJ hJ₀).trans (le_antisymm hle_top htop_le)
  -- Apply `isSmallestOneSidedSubshiftContainingSupports_of_forall_prefix_pos`
  refine isSmallestOneSidedSubshiftContainingSupports_of_forall_prefix_pos
    (fun μ hμ ↦ (mem_oneSidedInvariantProbOn_iff.mp (mem_oneSidedMME_iff.mp hμ).1).2) ?_
  intro n w ⟨x, hxw, hxX⟩
  obtain ⟨J, hJ, hxJ⟩ := hcover x hxX
  obtain ⟨_, μp, hμp_on, hμp_ent, _, hμp_pos⟩ :=
    exists_parryMeasure_of_isCommunicatingClass hSFT hJ
  have hμp_mme : μp ∈ oneSidedMME X0p := by
    refine mem_oneSidedMME_iff.mpr ⟨mem_oneSidedInvariantProbOn_iff.mpr
      ⟨(mem_oneSidedInvariantProbOn_iff.mp hμp_on).1,
        measure_mono_null
          (Set.compl_subset_compl.mpr fun _ hz ↦ (mem_sftClassSubshift_iff.mp hz).1)
          (mem_oneSidedInvariantProbOn_iff.mp hμp_on).2⟩, ?_⟩
    rw [hμp_ent, hcomp_eq_top J hJ]
  exact ⟨μp, hμp_mme, hμp_pos n w ⟨x, hxw, hxJ⟩⟩

end ParryComponents

end Papers.arxiv_2504_20881
