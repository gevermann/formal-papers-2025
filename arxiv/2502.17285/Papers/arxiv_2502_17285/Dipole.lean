module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Nachmias, Yuval Peres, "Every
   recurrent network has a potential tending to infinity", arXiv:2502.17285,
   https://arxiv.org/abs/2502.17285, DOI: https://doi.org/10.5802/crmath.758. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17285.Defs

/-!
# Killed Green Kernel, Dipoles, Compactness of Potentials, and Excursion Identities

Formalizes Section 2.1 (`\label{claim:GreenIsDipole}`, `\label{claim:compact}`) and the excursion
and hitting-before-return Green identities (`\label{lem:PathsConverge}`) of Asaf Nachmias and
Yuval Peres, *Every recurrent network has a potential tending to infinity* (`arXiv:2502.17285`).

## Main declarations

- `Papers.«arxiv-2502.17285».killedGreenKernel`,
  `Papers.«arxiv-2502.17285».summable_killedGreenTerm`, `Papers.«arxiv-2502.17285».greenDensity`,
  `Papers.«arxiv-2502.17285».greenDensity_symm`,
  `Papers.«arxiv-2502.17285».infVertexConductance_mul_killedGreenKernel_symm`.
- `Papers.«arxiv-2502.17285».IsDipole`,
  `Papers.«arxiv-2502.17285».killedGreenKernel_eq_ite_add_sum_of_ne`,
  `Papers.«arxiv-2502.17285».discreteLaplacian_greenDensity_of_ne`,
  `Papers.«arxiv-2502.17285».sum_neighborFinset_mul_greenDensity_root`,
  `Papers.«arxiv-2502.17285».isDipole_greenDensity`,
  `Papers.«arxiv-2502.17285».bddAbove_range_greenDensity`,
  `Papers.«arxiv-2502.17285».isDipole_greenDensity_and_bddAbove`.
- `Papers.«arxiv-2502.17285».isClosed_potentialSet`,
  `Papers.«arxiv-2502.17285».isCompact_potentialSet`,
  `Papers.«arxiv-2502.17285».nonempty_potentialSet`,
  `Papers.«arxiv-2502.17285».nonempty_isCompact_convex_potentialSet`.
- `Papers.«arxiv-2502.17285».killedGreenKernel_eq_prob_hit_before_mul_diag`,
  `Papers.«arxiv-2502.17285».greenDensity_eq_prob_hit_before_mul_diag`,
  `Papers.«arxiv-2502.17285».pos_greenDensity_self`,
  `Papers.«arxiv-2502.17285».pos_prob_hit_before_posReturn`,
  `Papers.«arxiv-2502.17285».killedGreenKernel_self_mul_prob_return`,
  `Papers.«arxiv-2502.17285».infVertexConductance_mul_prob_hit_before_posReturn`,
- `Papers.«arxiv-2502.17285».infVertexConductance_mul_prob_hit_before_posReturn_eq_inv_greenDensity`
  gives excursion hitting-probability and diagonal Green density identities.

## Source correspondence

- `PotentialKernel.tex`, §2.1: `killedGreenKernel`, `greenDensity`,
  `IsDipole`.
- `\label{claim:GreenIsDipole}`: `isDipole_greenDensity_and_bddAbove`.
- `\label{claim:compact}`: `nonempty_isCompact_convex_potentialSet`.
- `\label{lem:PathsConverge}`: `greenDensity_eq_prob_hit_before_mul_diag`,
  `infVertexConductance_mul_prob_hit_before_posReturn_eq_inv_greenDensity`.
-/

public section

namespace Papers.arxiv_2502_17285

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Path-space, Markov-shift, and finite-prefix reversal helpers -/

section Helpers

variable {V : Type*}

private abbrev killedEvent (o y : V) (n : ℕ) : Set (ℕ → V) :=
  {ω | ω n = y ∧ (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {o} 0 ω}
private abbrev hitBeforeEvent (a b : V) (m₁ m₂ : ℕ) : Set (ℕ → V) :=
  {ω | hittingAfter (fun t ω ↦ ω t) {a} m₁ ω < hittingAfter (fun t ω ↦ ω t) {b} m₂ ω}
private lemma lt_hittingAfter_singleton_iff {z : V} {m n : ℕ} {ω : ℕ → V} :
    (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {z} m ω ↔ ∀ j, m ≤ j → j ≤ n → ω j ≠ z := by
  rw [← not_le, Nat.cast_withTop, hittingAfter_le_iff]
  simp only [Set.mem_Icc, Set.mem_singleton_iff, not_exists, not_and]
  exact ⟨fun h j hmj hjn ↦ h j ⟨hmj, hjn⟩, fun h j ⟨hmj, hjn⟩ ↦ h j hmj hjn⟩
private lemma killedEvent_self (o : V) (n : ℕ) : killedEvent o o n = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hω ↦
    (lt_hittingAfter_singleton_iff.mp hω.2) n (Nat.zero_le n) le_rfl hω.1
private lemma hittingAfter_singleton_eq_coe_iff {z : V} {m n : ℕ} {ω : ℕ → V} :
    hittingAfter (fun k ω ↦ ω k) {z} m ω = (n : WithTop ℕ) ↔
      m ≤ n ∧ ω n = z ∧ ∀ j, m ≤ j → j < n → ω j ≠ z := by
  rw [eq_iff_le_not_lt, Nat.cast_withTop, hittingAfter_le_iff, hittingAfter_lt_iff]
  simp only [Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff, not_exists, not_and]
  refine ⟨fun ⟨⟨j, ⟨hmj, hjn⟩, hjz⟩, hno⟩ ↦ ?_,
    fun ⟨hmn, hnz, hno⟩ ↦ ⟨⟨n, ⟨hmn, le_rfl⟩, hnz⟩, fun j ⟨hmj, hjn⟩ ↦ hno j hmj hjn⟩⟩
  rcases lt_or_eq_of_le hjn with hlt | rfl
  · exact absurd hjz (hno j ⟨hmj, hlt⟩)
  · exact ⟨hmj, hjz, fun i hmi hin ↦ hno i ⟨hmi, hin⟩⟩
private lemma measureReal_iUnion_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hd : Pairwise (Function.onFun Disjoint E))
    (hm : ∀ n, MeasurableSet (E n)) :
    Summable (fun n : ℕ ↦ μ.real (E n)) ∧ μ.real (⋃ n : ℕ, E n) = ∑' n : ℕ, μ.real (E n) := by
  refine ⟨ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top μ _)
    (measure_iUnion hd hm).ge), ?_⟩
  rw [Measure.real, measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl
private def revTuple {n : ℕ} (w : Fin (n + 1) → V) : Fin (n + 1) → V := fun i ↦ w i.rev
private lemma revTuple_involutive (n : ℕ) : Function.Involutive (revTuple (V := V) (n := n)) :=
  fun _ ↦ funext fun _ ↦ by simp [revTuple]
variable [MeasurableSpace V]
private lemma markovChainLaw_real_inter_shift_iterate_of_eval_eq {κ : Kernel V V}
    [IsMarkovKernel κ] (x y : V) (k : ℕ) {H : Set (ℕ → V)}
    (hH : MeasurableSet[Filtration.piLE k] H) (hy : ∀ ω ∈ H, ω k = y) {B : Set (ℕ → V)}
    (hB : MeasurableSet B) : (markovChainLaw (Measure.dirac x) κ).real (H ∩ (shift V)^[k] ⁻¹' B) =
      (markovChainLaw (Measure.dirac x) κ).real H *
        (markovChainLaw (Measure.dirac y) κ).real B := by
  have hH_amb : MeasurableSet H := Filtration.le _ k _ hH
  rw [Filtration.piLE_eq_comap_prefix] at hH; obtain ⟨A, hA, rfl⟩ := hH
  set P := markovChainLaw (Measure.dirac x) κ
  set H' : Set (ℕ → V) := (fun ω (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' A
  have hmap_y : (P.restrict H').map (fun ω ↦ ω k) = P H' • Measure.dirac y := by
    rw [Measure.map_congr (ae_restrict_of_forall_mem hH_amb hy), Measure.map_const,
      Measure.restrict_apply_univ]
  rw [Measure.real, Measure.real, Measure.real, Set.inter_comm,
    ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate k)),
    ← Measure.map_apply (measurable_shift_iterate k) hB,
    Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k hA, hmap_y,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable,
    ← Measure.markovChainLaw_eq_comp, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
variable [MeasurableSingletonClass V]
private lemma measurableSet_piLE_lt_hittingAfter (z : V) (m n : ℕ) :
    MeasurableSet[Filtration.piLE n]
      {ω : ℕ → V | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {z} m ω} := by
  have heq : {ω : ℕ → V | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {z} m ω} =
      {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {z} m ω ≤ WithTop.some n}ᶜ := by
    ext ω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Nat.cast_withTop, not_le]
  exact heq ▸ ((Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (measurableSet_singleton z)).measurableSet_le n).compl
private lemma measurableSet_piLE_hittingAfter_eq_coe (z : V) (m n : ℕ) :
    MeasurableSet[Filtration.piLE n]
      {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {z} m ω = (n : WithTop ℕ)} := by
  simpa only [Nat.cast_withTop] using (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (measurableSet_singleton z)).measurableSet_eq_of_countable n
private lemma measurableSet_hittingAfter_eq_coe (z : V) (m n : ℕ) :
    MeasurableSet {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {z} m ω = (n : WithTop ℕ)} :=
  Filtration.le _ n _ (measurableSet_piLE_hittingAfter_eq_coe z m n)
private lemma measurableSet_piLE_killedEvent (o y : V) (n : ℕ) :
    MeasurableSet[Filtration.piLE n] (killedEvent o y n) := by
  have hy : MeasurableSet[Filtration.piLE n] {ω : ℕ → V | ω n = y} := by
    change MeasurableSet[Filtration.piLE n] ((fun ω : ℕ → V ↦ ω n) ⁻¹' {y})
    exact Filtration.adapted_piLE n (measurableSet_singleton y)
  exact hy.inter (measurableSet_piLE_lt_hittingAfter o 0 n)
private lemma measurableSet_hitBeforeEvent (z₁ z₂ : V) (m₁ m₂ : ℕ) :
    MeasurableSet (hitBeforeEvent z₁ z₂ m₁ m₂) := by
  have heq : hitBeforeEvent z₁ z₂ m₁ m₂ =
      ⋃ n : ℕ, ({ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {z₁} m₁ ω = (n : WithTop ℕ)} ∩
        {ω : ℕ → V | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {z₂} m₂ ω}) := by
    ext ω; simp only [hitBeforeEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hn, hlt⟩ ↦ hn ▸ hlt⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hn] at hlt; exact ⟨n, hn.symm, hlt⟩
  exact heq ▸ MeasurableSet.iUnion fun n ↦ (measurableSet_hittingAfter_eq_coe z₁ m₁ n).inter
    (Filtration.le _ n _ (measurableSet_piLE_lt_hittingAfter z₂ m₂ n))
private lemma markovChainLaw_real_hittingAfter_lt_eq_tsum {κ : Kernel V V} [IsMarkovKernel κ]
    {a b : V} (hab : a ≠ b) {T : (ℕ → V) → WithTop ℕ}
    (hT : ∀ k : ℕ, MeasurableSet {ω | ((k + 1 : ℕ) : WithTop ℕ) < T ω}) :
    (markovChainLaw (Measure.dirac a) κ).real {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω < T ω} =
      ∑' k : ℕ, (markovChainLaw (Measure.dirac a) κ).real
        {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω = ((k + 1 : ℕ) : WithTop ℕ) ∧
          ((k + 1 : ℕ) : WithTop ℕ) < T ω} := by
  let P_a := markovChainLaw (Measure.dirac a) κ
  let E : ℕ → Set (ℕ → V) := fun k ↦ {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω =
    ((k + 1 : ℕ) : WithTop ℕ) ∧ ((k + 1 : ℕ) : WithTop ℕ) < T ω}
  have hunion : (⋃ k : ℕ, E k) =ᵐ[P_a] {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω < T ω} := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ a] with ω hω0
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    refine ⟨fun ⟨k, hk, hlt⟩ ↦ hk ▸ hlt, fun hlt ↦ ?_⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt); cases n with
    | zero => exact absurd (hω0.symm.trans (hittingAfter_singleton_eq_coe_iff.mp hn.symm).2.1) hab
    | succ k => rw [← hn] at hlt; exact ⟨k, hn.symm, hlt⟩
  rw [← measureReal_congr hunion, (measureReal_iUnion_eq_tsum P_a (E := E)
    (fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Nat.succ.inj (WithTop.coe_injective (h1.1.symm.trans h2.1))))
    (fun k ↦ (measurableSet_hittingAfter_eq_coe b 0 (k + 1)).inter (hT k))).2]
private lemma markovChainLaw_real_cylinder_of_zero_eq {κ : Kernel V V} [IsMarkovKernel κ]
    (n : ℕ) {x : V} {w : Fin (n + 1) → V} (hw0 : w 0 = x) :
    (markovChainLaw (Measure.dirac x) κ).real {ω : ℕ → V | ∀ i : Fin (n + 1), ω i.1 = w i} =
      ∏ i : Fin n, (κ (w i.castSucc)).real {w i.succ} := by
  have hpre : Measurable (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) := by fun_prop
  have hset : {ω : ℕ → V | ∀ i : Fin (n + 1), ω i.1 = w i} =
      (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w} := by ext ω; simp [funext_iff]
  rw [Measure.real, hset, ← Measure.map_apply hpre (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton, hw0,
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_mem rfl, Pi.one_apply,
    one_mul, ENNReal.toReal_prod]; rfl

variable [Countable V] {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

private lemma kernel_apply_eq_zero_of_notMem_neighborFinset [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {x z : V} (hz : z ∉ G.neighborFinset x) :
    infConductanceKernel c x {z} = 0 := by
  rw [infConductanceKernel_apply_singleton_of_pos (hc.isLocallyFiniteConductance.finite_support x)
    (hc.infVertexConductance_pos hconn x),
    hc.eq_zero_iff.mpr (mt (G.mem_neighborFinset x z).mpr hz)]; simp
private lemma detailed_balance_prod [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) : ∀ (n : ℕ) (w : Fin (n + 1) → V),
      ENNReal.ofReal (infVertexConductance c (w 0)) *
          (∏ i : Fin n, infConductanceKernel c (w i.castSucc) {w i.succ}) =
        ENNReal.ofReal (infVertexConductance c (w (Fin.last n))) *
          (∏ i : Fin n, infConductanceKernel c (revTuple w i.castSucc) {revTuple w i.succ})
  | 0, _ => by simp [Fin.last]
  | n + 1, w => by
    let u := w (Fin.last n).castSucc; let v := w (Fin.last (n + 1))
    have hstep : ENNReal.ofReal (infVertexConductance c u) * infConductanceKernel c u {v} =
        ENNReal.ofReal (infVertexConductance c v) * infConductanceKernel c v {u} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (infConductanceKernel c u) {v}),
        ← ENNReal.ofReal_toReal (measure_ne_top (infConductanceKernel c v) {u}),
        ← ENNReal.ofReal_mul (infVertexConductance_nonneg _ _),
        ← ENNReal.ofReal_mul (infVertexConductance_nonneg _ _)]
      exact congrArg ENNReal.ofReal (hc.detailed_balance_infConductanceKernel hconn u v)
    have ih := detailed_balance_prod hconn hc n (Fin.init w)
    change ENNReal.ofReal (infVertexConductance c (w 0)) *
        ∏ i : Fin n, infConductanceKernel c (Fin.init w i.castSucc) {Fin.init w i.succ} =
      ENNReal.ofReal (infVertexConductance c u) * _ at ih
    have hlhs : (∏ i : Fin n, infConductanceKernel c (w i.castSucc.castSucc) {w i.castSucc.succ}) =
        ∏ i : Fin n, infConductanceKernel c (Fin.init w i.castSucc) {Fin.init w i.succ} := rfl
    rw [Fin.prod_univ_castSucc, Fin.succ_last, ← mul_assoc, hlhs, ih, mul_right_comm, hstep,
      Fin.prod_univ_succ]
    have hrest : (∏ i : Fin n, infConductanceKernel c (revTuple (Fin.init w) i.castSucc)
          {revTuple (Fin.init w) i.succ}) =
        ∏ i : Fin n, infConductanceKernel c (revTuple w i.succ.castSucc)
          {revTuple w i.succ.succ} := Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [Fin.init, revTuple]
      rw [show i.castSucc.rev.castSucc = i.succ.castSucc.rev by ext; simp,
        show i.succ.rev.castSucc = i.succ.succ.rev by ext; simp]
    rw [show revTuple w (0 : Fin (n + 1)).castSucc = v by simp [revTuple, v],
      show revTuple w (0 : Fin (n + 1)).succ = u from rfl, ← hrest]; ring
private lemma infVertexConductance_mul_prefix_real_symm [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (n : ℕ) (x y : V) {P : (Fin (n + 1) → V) → Prop}
    (hP : ∀ w, P w → P (revTuple w)) :
    infVertexConductance c x * (markovChainLaw (Measure.dirac x) (infConductanceKernel c)).real
        {ω | ω n = y ∧ P (fun i : Fin (n + 1) ↦ ω i.1)} =
      infVertexConductance c y * (markovChainLaw (Measure.dirac y) (infConductanceKernel c)).real
        {ω | ω n = x ∧ P (fun i : Fin (n + 1) ↦ ω i.1)} := by
  let κ := infConductanceKernel c; let proj : (ℕ → V) → (Fin (n + 1) → V) := fun ω i ↦ ω i.1
  have hproj : Measurable proj := by fun_prop
  let S : V → V → Set (Fin (n + 1) → V) := fun a b ↦ {w | w 0 = a ∧ w (Fin.last n) = b ∧ P w}
  have hmap : ∀ a b : V, (markovChainLaw (Measure.dirac a) κ).real {ω | ω n = b ∧ P (proj ω)} =
      (((markovChainLaw (Measure.dirac a) κ).map proj) (S a b)).toReal := fun a b ↦ by
    rw [Measure.map_apply hproj (Set.to_countable (S a b)).measurableSet, Measure.real]
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ a] with ω hω0
    exact ⟨fun ⟨hbn, hp⟩ ↦ ⟨hω0, hbn, hp⟩, fun ⟨_, hbn, hp⟩ ↦ ⟨hbn, hp⟩⟩
  have hdis : ∀ (z : V) (T : Set (Fin (n + 1) → V)), ((markovChainLaw (Measure.dirac z) κ).map proj)
      T = ∑' w : Fin (n + 1) → V, T.indicator (fun w ↦ ((markovChainLaw (Measure.dirac z) κ).map
        proj) {w}) w := fun z T ↦ by
    rw [← lintegral_indicator_one (Set.to_countable T).measurableSet, lintegral_countable']
    exact tsum_congr fun w ↦ by by_cases hw : w ∈ T <;> simp [hw]
  have heq_enn : ENNReal.ofReal (infVertexConductance c x) *
        ((markovChainLaw (Measure.dirac x) κ).map proj) (S x y) =
      ENNReal.ofReal (infVertexConductance c y) *
        ((markovChainLaw (Measure.dirac y) κ).map proj) (S y x) := by
    rw [hdis x (S x y), hdis y (S y x), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    conv_rhs => rw [← (revTuple_involutive (V := V) n).toPerm.tsum_eq]
    refine tsum_congr fun w ↦ ?_; change _ = _ * (S y x).indicator _ (revTuple w)
    have hmem : revTuple w ∈ S y x ↔ w ∈ S x y := by
      simp only [S, Set.mem_ofPred_eq, revTuple, Fin.rev_zero, Fin.rev_last]
      exact ⟨fun ⟨h0, hn, hp⟩ ↦ ⟨hn, h0, revTuple_involutive n w ▸ hP _ hp⟩,
        fun ⟨h0, hn, hp⟩ ↦ ⟨hn, h0, hP w hp⟩⟩
    by_cases hw : w ∈ S x y
    · have ⟨hw0, hwn, _⟩ := hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mpr hw),
        markovChainLaw_map_prefix_apply_singleton, markovChainLaw_map_prefix_apply_singleton, hw0,
        Measure.dirac_apply' _ (measurableSet_singleton x),
        show revTuple w 0 = y by simp [revTuple, Fin.rev_zero, hwn],
        Measure.dirac_apply' _ (measurableSet_singleton y)]
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul]
      rw [← hw0, ← hwn]; exact detailed_balance_prod hconn hc n w
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mp hw), mul_zero, mul_zero]
  rw [hmap x y, hmap y x]; simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (infVertexConductance_nonneg _ _)] using congrArg ENNReal.toReal heq_enn

end Helpers

/-! ### Killed Green kernel, summability, Green density, and symmetry -/

section KilledGreenAndDensity

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **killed Green kernel** $\mathcal{G}_o(x, y) = \sum_{n=0}^{\infty} \mathbb{P}_x(X_n = y,
\tau_o > n)$ of the network random walk killed upon hitting `o`. -/
noncomputable def killedGreenKernel (c : V → V → ℝ≥0) (o x y : V) : ℝ :=
  ∑' n : ℕ, (markovChainLaw (Measure.dirac x) (infConductanceKernel c)).real
    {ω | ω n = y ∧ (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {o} 0 ω}
theorem killedGreenKernel_def (c : V → V → ℝ≥0) (o x y : V) :
    killedGreenKernel c o x y = ∑' n : ℕ, (markovChainLaw (Measure.dirac x)
      (infConductanceKernel c)).real
        {ω | ω n = y ∧ (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {o} 0 ω} := by rfl
/-- The killed Green kernel is nonnegative everywhere. -/
theorem killedGreenKernel_nonneg (c : V → V → ℝ≥0) (o x y : V) :
    0 ≤ killedGreenKernel c o x y := tsum_nonneg fun _ ↦ measureReal_nonneg
@[simp, grind =] theorem killedGreenKernel_root_left (c : V → V → ℝ≥0) (o y : V) :
    killedGreenKernel c o o y = 0 := by
  rw [killedGreenKernel_def]; refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  rw [measureReal_eq_zero_iff]; exact measure_mono_null
    (fun _ hω ↦ (lt_hittingAfter_singleton_iff.mp hω.2) 0 le_rfl (Nat.zero_le n))
    (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) o))
@[simp, grind =] theorem killedGreenKernel_root_right (c : V → V → ℝ≥0) (o x : V) :
    killedGreenKernel c o x o = 0 := by
  have h := killedEvent_self o; simp only [killedEvent] at h; simp [killedGreenKernel_def, h]

/-- The **Green density** $g_o(x, y) = \mathcal{G}_o(x, y) / c_y$ of the walk killed at `o`. -/
noncomputable def greenDensity (c : V → V → ℝ≥0) (o x y : V) : ℝ :=
  killedGreenKernel c o x y / infVertexConductance c y
theorem greenDensity_def (c : V → V → ℝ≥0) (o x y : V) :
    greenDensity c o x y = killedGreenKernel c o x y / infVertexConductance c y := by rfl
/-- The Green density is nonnegative everywhere. -/
theorem greenDensity_nonneg (c : V → V → ℝ≥0) (o x y : V) : 0 ≤ greenDensity c o x y :=
  div_nonneg (killedGreenKernel_nonneg c o x y) (infVertexConductance_nonneg c y)
@[simp, grind =] theorem greenDensity_root_left (c : V → V → ℝ≥0) (o y : V) :
    greenDensity c o o y = 0 := by simp [greenDensity_def]
@[simp, grind =] theorem greenDensity_root_right (c : V → V → ℝ≥0) (o x : V) :
    greenDensity c o x o = 0 := by simp [greenDensity_def]

variable {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

private lemma pos_walk_cylinder_real [Nontrivial V] (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {u v : V} (p : G.Walk u v) :
    0 < (markovChainLaw (Measure.dirac u) (infConductanceKernel c)).real
      {ω : ℕ → V | ∀ i : Fin (p.length + 1), ω i.1 = p.getVert i.1} := by
  rw [markovChainLaw_real_cylinder_of_zero_eq p.length
    (w := fun i : Fin (p.length + 1) ↦ p.getVert i.1) p.getVert_zero]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hcpos := NNReal.coe_pos.mpr (hc.pos_iff.mpr (p.adj_getVert_succ i.2))
  have hvpos := hc.infVertexConductance_pos hconn (p.getVert i.1)
  change 0 < (infConductanceKernel c (p.getVert i.1)).real {p.getVert (i.1 + 1)}
  rw [infConductanceKernel_real_singleton_of_pos (hc.isLocallyFiniteConductance.finite_support _)
    hvpos]; exact div_pos hcpos hvpos

/-- Summability of the killed Green series on a connected locally finite conductance network. -/
theorem summable_killedGreenTerm (hconn : G.Connected) (hc : IsEdgeConductance G c) (o x y : V) :
    Summable (fun n : ℕ ↦ (markovChainLaw (Measure.dirac x) (infConductanceKernel c)).real
      {ω | ω n = y ∧ (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {o} 0 ω}) := by
  by_cases hyo : y = o
  · subst hyo; have h := killedEvent_self y; simp only [killedEvent] at h; simp [h]
  · have : Nontrivial V := ⟨⟨y, o, hyo⟩⟩; obtain ⟨p, hp⟩ := hconn.exists_isPath y o
    let B : Set (ℕ → V) := {ω | ∀ i : Fin (p.length + 1), ω i.1 = p.getVert i.1}
    have hB_meas : MeasurableSet B := by
      have heq : B = ⋂ i : Fin (p.length + 1), (fun ω : ℕ → V ↦ ω i.1) ⁻¹' {p.getVert i.1} := by
        ext ω; simp [B]
      exact heq ▸ MeasurableSet.iInter fun i ↦
        (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
    let E : ℕ → Set (ℕ → V) := fun n ↦
      {ω | hittingAfter (fun k ω ↦ ω k) {o} 0 ω = ((n + p.length : ℕ) : WithTop ℕ)}
    have hE_summ := (measureReal_iUnion_eq_tsum
      (markovChainLaw (Measure.dirac x) (infConductanceKernel c)) (E := E)
      (fun m n hmn ↦ Set.disjoint_left.mpr fun _ hm hn ↦
        hmn (Nat.add_right_cancel (WithTop.coe_injective (hm.symm.trans hn))))
      (fun n ↦ measurableSet_hittingAfter_eq_coe o 0 (n + p.length))).1
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (hE_summ.div_const ((markovChainLaw (Measure.dirac y) (infConductanceKernel c)).real B))
    rw [le_div_iff₀ (pos_walk_cylinder_real hconn hc p),
      ← markovChainLaw_real_inter_shift_iterate_of_eval_eq x y n (H := killedEvent o y n)
        (measurableSet_piLE_killedEvent o y n) (fun _ h ↦ h.1) hB_meas]
    refine measureReal_mono fun ω ⟨⟨_, hlt⟩, hshift⟩ ↦ ?_
    rw [Set.mem_ofPred_eq, hittingAfter_singleton_eq_coe_iff]
    refine ⟨Nat.zero_le _, by simpa only [shift_iterate_apply, Nat.add_comm p.length n,
      p.getVert_length] using hshift ⟨p.length, Nat.lt_succ_self p.length⟩, fun j _ hjnL ↦ ?_⟩
    rcases le_or_gt j n with hjn | hnj
    · exact lt_hittingAfter_singleton_iff.mp hlt j (Nat.zero_le j) hjn
    · have hjL : j - n < p.length := by omega
      have hstep := hshift ⟨j - n, Nat.lt_succ_of_lt hjL⟩
      simp only [shift_iterate_apply, Nat.sub_add_cancel hnj.le] at hstep; rw [hstep]; intro hpo
      have hm1 : j - n ∈ {i | i ≤ p.length} := by simp only [Set.mem_ofPred_eq]; exact hjL.le
      have hm2 : p.length ∈ {i | i ≤ p.length} := by simp only [Set.mem_ofPred_eq]; exact le_rfl
      exact absurd (hp.getVert_injOn hm1 hm2 (hpo.trans p.getVert_length.symm)) (by omega)

/-- Reversibility $c_x \mathcal{G}_o(x, y) = c_y \mathcal{G}_o(y, x)$ of `killedGreenKernel`. -/
theorem infVertexConductance_mul_killedGreenKernel_symm (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (o x y : V) :
    infVertexConductance c x * killedGreenKernel c o x y =
      infVertexConductance c y * killedGreenKernel c o y x := by
  by_cases hsub : Subsingleton V
  · rw [hsub.elim x y]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [killedGreenKernel_def, killedGreenKernel_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hev : ∀ b : V, killedEvent o b n =
        {ω : ℕ → V | ω n = b ∧ ∀ i : Fin (n + 1), ω i.1 ≠ o} := fun b ↦ by
      ext ω; simp only [killedEvent, Set.mem_ofPred_eq, lt_hittingAfter_singleton_iff]
      exact ⟨fun ⟨hb, hav⟩ ↦ ⟨hb, fun i ↦ hav i.1 (Nat.zero_le _) (Nat.lt_succ_iff.mp i.2)⟩,
        fun ⟨hb, hav⟩ ↦ ⟨hb, fun j _ hjn ↦ hav ⟨j, Nat.lt_succ_of_le hjn⟩⟩⟩
    change _ * (markovChainLaw _ _).real (killedEvent o y n) =
      _ * (markovChainLaw _ _).real (killedEvent o x n)
    rw [hev y, hev x]; exact infVertexConductance_mul_prefix_real_symm hconn hc n x y
      (P := fun w ↦ ∀ i : Fin (n + 1), w i ≠ o) (fun _ hw i ↦ hw i.rev)

/-- Symmetry $g_o(x, y) = g_o(y, x)$ of `greenDensity` on a connected locally finite network. -/
theorem greenDensity_symm (hconn : G.Connected) (hc : IsEdgeConductance G c) (o x y : V) :
    greenDensity c o x y = greenDensity c o y x := by
  by_cases hsub : Subsingleton V
  · rw [hsub.elim x y]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [greenDensity_def, greenDensity_def, div_eq_div_iff (hc.infVertexConductance_pos hconn y).ne'
      (hc.infVertexConductance_pos hconn x).ne', mul_comm,
      infVertexConductance_mul_killedGreenKernel_symm hconn hc o x y, mul_comm]

end KilledGreenAndDensity

/-! ### Dipoles, Harnack upper bound, and Claim 2.1 (`\label{claim:GreenIsDipole}`) -/

section Dipoles

/-- A **dipole** from `o` to `y` on `c` is a nonnegative function `f : V → ℝ` vanishing at `o`
such that $\Delta f(v) = \mathbf{1}_o(v) - \mathbf{1}_y(v)$ for all `v : V`. -/
def IsDipole {V : Type*} (c : V → V → ℝ≥0) (o y : V) (f : V → ℝ) : Prop := by
  classical exact ((∀ v, 0 ≤ f v) ∧ f o = 0 ∧
    ∀ v, discreteLaplacian c f v = (if v = o then 1 else 0) - (if v = y then 1 else 0))
theorem isDipole_def {V : Type*} (c : V → V → ℝ≥0) (o y : V) (f : V → ℝ) :
    IsDipole c o y f ↔ (by classical exact ((∀ v, 0 ≤ f v) ∧ f o = 0 ∧
      ∀ v, discreteLaplacian c f v = (if v = o then 1 else 0) - (if v = y then 1 else 0))) :=
  Iff.rfl
@[simp, grind =] theorem isDipole_iff {V : Type*} {c : V → V → ℝ≥0} {o y : V} {f : V → ℝ} :
    IsDipole c o y f ↔ (by classical exact ((∀ v, 0 ≤ f v) ∧ f o = 0 ∧
      ∀ v, discreteLaplacian c f v = (if v = o then 1 else 0) - (if v = y then 1 else 0))) :=
  Iff.rfl

private lemma exists_upperBound_of_dist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hconn : G.Connected) (hc : IsEdgeConductance G c) (o : V) :
    ∀ (n : ℕ) (x : V), G.dist o x = n → ∃ B : ℝ, 0 ≤ B ∧ ∀ u : V → ℝ, (∀ v, 0 ≤ u v) → u o = 0 →
      discreteLaplacian c u o ≤ 1 → (∀ v, v ≠ o → discreteLaplacian c u v ≤ 0) → u x ≤ B
  | 0, x, hx => by
    obtain rfl := hconn.dist_eq_zero_iff.mp hx; exact ⟨0, le_rfl, fun _ _ huo _ _ ↦ huo.le⟩
  | 1, x, hx => by
    have hadj := G.dist_eq_one_iff_adj.mp hx
    have hcpos := NNReal.coe_pos.mpr (hc.pos_iff.mpr hadj)
    refine ⟨((c o x : ℝ))⁻¹, inv_nonneg.mpr hcpos.le, fun u hunn huo hlapo _ ↦ ?_⟩
    rw [hc.discreteLaplacian_eq_sum, huo] at hlapo; simp only [sub_zero] at hlapo
    exact ((le_div_iff₀' hcpos).mpr ((Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (NNReal.coe_nonneg _) (hunn z))
      ((G.mem_neighborFinset o x).mpr hadj)).trans hlapo)).trans_eq (one_div _)
  | n + 2, x, hx => by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o x
    have hrev : p.reverse.length = n + 2 := by rw [SimpleGraph.Walk.length_reverse, hp, hx]
    cases hrp : p.reverse with
    | nil => simp [hrp] at hrev
    | cons hadj q =>
      rename_i w; have hdw_le : G.dist o w ≤ n + 1 := (G.dist_le q.reverse).trans_eq
        (by rw [SimpleGraph.Walk.length_reverse]; simp [hrp] at hrev; omega)
      have htri : G.dist o x ≤ G.dist o w + G.dist w x := hconn.dist_triangle
      have hwx := G.dist_eq_one_iff_adj.mpr hadj.symm; have hdw : G.dist o w = n + 1 := by omega
      obtain ⟨Bw, hBw_nn, hBw⟩ := exists_upperBound_of_dist hconn hc o (n + 1) w hdw
      have hcwx := NNReal.coe_pos.mpr (hc.pos_iff.mpr hadj.symm)
      refine ⟨(infVertexConductance c w / (c w x : ℝ)) * Bw,
        mul_nonneg (div_nonneg (infVertexConductance_nonneg c w) hcwx.le) hBw_nn,
        fun u hunn huo hlapo hsuper ↦ ?_⟩
      have hlapw := hsuper w (by intro rfl; simp at hdw); rw [hc.discreteLaplacian_eq_sum] at hlapw
      have hsplit : (∑ z ∈ G.neighborFinset w, (c w z : ℝ) * (u z - u w)) =
          (∑ z ∈ G.neighborFinset w, (c w z : ℝ) * u z) - infVertexConductance c w * u w := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← hc.infVertexConductance_eq_sum w]
      have hsingle := Finset.single_le_sum (fun z _ ↦ mul_nonneg (NNReal.coe_nonneg (c w z))
        (hunn z)) ((G.mem_neighborFinset w x).mpr hadj.symm)
      rw [div_mul_eq_mul_div, le_div_iff₀' hcwx]
      exact (by linarith : (c w x : ℝ) * u x ≤ infVertexConductance c w * u w).trans
        (mul_le_mul_of_nonneg_left (hBw u hunn huo hlapo hsuper) (infVertexConductance_nonneg c w))
private noncomputable def superharmonicUpperBound {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {c : V → V → ℝ≥0} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (o x : V) : ℝ := Classical.choose (exists_upperBound_of_dist hconn hc o (G.dist o x) x rfl)
private lemma le_superharmonicUpperBound {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hconn : G.Connected) (hc : IsEdgeConductance G c) (o x : V) {u : V → ℝ}
    (hunn : ∀ v, 0 ≤ u v) (huo : u o = 0) (hlapo : discreteLaplacian c u o ≤ 1)
    (hsuper : ∀ v, v ≠ o → discreteLaplacian c u v ≤ 0) :
    u x ≤ superharmonicUpperBound hconn hc o x :=
  (Classical.choose_spec (exists_upperBound_of_dist hconn hc o (G.dist o x) x rfl)).2
    u hunn huo hlapo hsuper

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- One-step Markov decomposition of `killedGreenKernel` at any non-root vertex `x ≠ o`. -/
theorem killedGreenKernel_eq_ite_add_sum_of_ne (hconn : G.Connected) (hc : IsEdgeConductance G c)
    {o x : V} (hx : x ≠ o) (y : V) :
    killedGreenKernel c o x y = (by classical exact if x = y then 1 else 0) +
      ∑ z ∈ G.neighborFinset x,
        (infConductanceKernel c x).real {z} * killedGreenKernel c o z y := by
  classical
  have : Nontrivial V := ⟨⟨x, o, hx⟩⟩
  let κ := infConductanceKernel c; let P_x := markovChainLaw (Measure.dirac x) κ
  rw [killedGreenKernel_def, (summable_killedGreenTerm hconn hc o x y).tsum_eq_zero_add]; congr 1
  · have hae0 := markovChainLaw_dirac_ae_apply_zero κ x; by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left rfl]
      have heq : P_x.real (killedEvent o x 0) = P_x.real Set.univ := by
        refine measureReal_congr ?_; filter_upwards [hae0] with ω hω0
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨hω0, lt_hittingAfter_singleton_iff.mpr
          fun j _ hj0 ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj0; rwa [hω0]⟩⟩
      change P_x.real (killedEvent o x 0) = 1; rw [heq]; simp [Measure.real, P_x]
    · rw [ite_eq_right hxy, measureReal_eq_zero_iff]
      refine measure_mono_null (fun _ hω ↦ ?_) (ae_iff.mp hae0)
      intro hω0; exact hxy (hω0.symm.trans hω.1)
  · have hstep : ∀ n : ℕ, P_x.real (killedEvent o y (n + 1)) = ∑ z ∈ G.neighborFinset x,
        (κ x).real {z} * (markovChainLaw (Measure.dirac z) κ).real (killedEvent o y n) := fun n ↦ by
      have hae : killedEvent o y (n + 1) =ᵐ[P_x] (shift V)^[1] ⁻¹' killedEvent o y n := by
        filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x] with ω hω0
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, shift_iterate_apply,
          lt_hittingAfter_singleton_iff]
        refine ⟨fun ⟨hyn, hav⟩ ↦ ⟨hyn, fun j _ _ ↦ hav (j + 1) (Nat.zero_le _) (by omega)⟩,
          fun ⟨hyn, hav⟩ ↦ ⟨hyn, fun j _ _ ↦ ?_⟩⟩
        cases j with | zero => rwa [hω0] | succ m => exact hav m (Nat.zero_le _) (by omega)
      have hkm := Filtration.le _ n _ (measurableSet_piLE_killedEvent o y n)
      have h_enn : P_x ((shift V)^[1] ⁻¹' killedEvent o y n) = ∑ z ∈ G.neighborFinset x,
          κ x {z} * markovChainLaw (Measure.dirac z) κ (killedEvent o y n) := by
        rw [← Measure.map_apply (measurable_shift_iterate 1) hkm,
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
          Measure.markovChainLaw_eq_comp, Measure.bind_apply hkm κ.markovChainKernel.aemeasurable,
          lintegral_countable', tsum_eq_sum (s := G.neighborFinset x)]
        · exact Finset.sum_congr rfl fun z _ ↦ by rw [Kernel.markovChainKernel_apply, mul_comm]
        · intro z hz; rw [kernel_apply_eq_zero_of_notMem_neighborFinset hconn hc hz, mul_zero]
      rw [measureReal_congr hae, Measure.real, h_enn, ENNReal.toReal_sum fun z _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [ENNReal.toReal_mul]; rfl
    change (∑' n : ℕ, P_x.real (killedEvent o y (n + 1))) = _
    rw [tsum_congr hstep, Summable.tsum_finsetSum fun z _ ↦
      (summable_killedGreenTerm hconn hc o z y).mul_left ((κ x).real {z})]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [tsum_mul_left, ← killedGreenKernel_def]

/-- Off the root (`v ≠ o`), the discrete Laplacian of `x ↦ greenDensity c o x y` equals
`-(if v = y then 1 else 0)`. -/
theorem discreteLaplacian_greenDensity_of_ne (hconn : G.Connected) (hc : IsEdgeConductance G c)
    {o v : V} (hv : v ≠ o) (y : V) : discreteLaplacian c (fun x ↦ greenDensity c o x y) v =
      -(by classical exact if v = y then 1 else 0) := by
  classical
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩; have hcy := hc.infVertexConductance_pos hconn y
  rw [hc.discreteLaplacian_eq_sum]
  have hsplit : (∑ z ∈ G.neighborFinset v, (c v z : ℝ) *
        (greenDensity c o z y - greenDensity c o v y)) =
      (∑ z ∈ G.neighborFinset v, (c v z : ℝ) * greenDensity c o z y) -
        infVertexConductance c v * greenDensity c o v y := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← hc.infVertexConductance_eq_sum v]
  have hsum : (∑ z ∈ G.neighborFinset v, (c v z : ℝ) * greenDensity c o z y) =
      (infVertexConductance c v / infVertexConductance c y) * ∑ z ∈ G.neighborFinset v,
        (infConductanceKernel c v).real {z} * killedGreenKernel c o z y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [greenDensity_def, ← hc.infVertexConductance_mul_infConductanceKernel_real hconn v z]; ring
  have hrec_eq := killedGreenKernel_eq_ite_add_sum_of_ne hconn hc hv y
  have hsub_eq : (∑ z ∈ G.neighborFinset v,
        (infConductanceKernel c v).real {z} * killedGreenKernel c o z y) =
      killedGreenKernel c o v y - (if v = y then 1 else 0) := by linarith
  rw [hsplit, hsum, hsub_eq, greenDensity_def]; by_cases hvy : v = y
  · subst hvy; rw [ite_eq_left rfl, div_self hcy.ne', mul_div_cancel₀ _ hcy.ne']; ring
  · rw [ite_eq_right hvy]; ring

private lemma sum_neighborFinset_mul_greenDensity_root_eq_prob_hit (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {o y : V} (hy : y ≠ o) :
    ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * greenDensity c o x y =
      (markovChainLaw (Measure.dirac y) (infConductanceKernel c)).real
        {ω | hittingAfter (fun k ω ↦ ω k) {o} 0 ω ≠ ⊤} := by
  have : Nontrivial V := ⟨⟨y, o, hy⟩⟩
  let κ := infConductanceKernel c; let P_y := markovChainLaw (Measure.dirac y) κ
  have hterm : ∀ x ∈ G.neighborFinset o, (c o x : ℝ) * greenDensity c o x y =
      (κ x).real {o} * killedGreenKernel c o y x := fun x _ ↦ by
    rw [greenDensity_symm hconn hc o x y, greenDensity_def, hc.symm o x,
      infConductanceKernel_real_singleton_of_pos (hc.isLocallyFiniteConductance.finite_support x)
        (hc.infVertexConductance_pos hconn x)]; ring
  rw [Finset.sum_congr rfl hterm]; simp_rw [killedGreenKernel_def, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun x _ ↦
    (summable_killedGreenTerm hconn hc o y x).mul_left ((κ x).real {o})]
  have hstep : ∀ n : ℕ, (∑ x ∈ G.neighborFinset o, (κ x).real {o} * P_y.real (killedEvent o x n)) =
      P_y.real {ω | hittingAfter (fun k ω ↦ ω k) {o} 0 ω = ((n + 1 : ℕ) : WithTop ℕ) ∧
        ((n + 1 : ℕ) : WithTop ℕ) < ⊤} := fun n ↦ by
    let B : Set (ℕ → V) := {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {o} 0 ω}
    have hev : {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {o} 0 ω = ((n + 1 : ℕ) : WithTop ℕ) ∧
        ((n + 1 : ℕ) : WithTop ℕ) < ⊤} = B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {o} := by
      ext ω; simp only [WithTop.natCast_lt_top, and_true, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, B, hittingAfter_singleton_eq_coe_iff,
        lt_hittingAfter_singleton_iff, Nat.zero_le, true_implies, true_and]
      exact ⟨fun ⟨ho, hav⟩ ↦ ⟨fun j hjn ↦ hav j (Nat.lt_succ_of_le hjn), ho⟩,
        fun ⟨hav, ho⟩ ↦ ⟨ho, fun j hjn ↦ hav j (Nat.le_of_lt_succ hjn)⟩⟩
    have h_enn : P_y (B ∩ (fun ω : ℕ → V ↦ ω (n + 1)) ⁻¹' {o}) =
        ∑ x ∈ G.neighborFinset o, κ x {o} * P_y (killedEvent o x n) := by
      rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac y) κ n
          (measurableSet_piLE_lt_hittingAfter o 0 n) (measurableSet_singleton o),
        ← lintegral_map (κ.measurable_coe (measurableSet_singleton o)) (measurable_pi_apply n),
        lintegral_countable', tsum_eq_sum (s := G.neighborFinset o)]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x),
          Measure.restrict_apply ((measurableSet_singleton x).preimage (measurable_pi_apply n))]
        rfl
      · intro x hx
        have hno : o ∉ G.neighborFinset x := by simpa [G.mem_neighborFinset, G.adj_comm] using hx
        rw [kernel_apply_eq_zero_of_notMem_neighborFinset hconn hc hno, zero_mul]
    rw [hev, Measure.real, h_enn, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul]; rfl
  have hne_eq : {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {o} 0 ω ≠ ⊤} =
      {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {o} 0 ω < ⊤} :=
    Set.ext fun _ ↦ lt_top_iff_ne_top.symm
  rw [tsum_congr hstep, hne_eq, ← markovChainLaw_real_hittingAfter_lt_eq_tsum hy
    (fun _ ↦ by simp [WithTop.natCast_lt_top])]
private lemma sum_neighborFinset_mul_greenDensity_root_le_one (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (o y : V) :
    ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * greenDensity c o x y ≤ 1 := by
  by_cases hy : y = o
  · subst hy; simp
  · exact (sum_neighborFinset_mul_greenDensity_root_eq_prob_hit hconn hc hy).trans_le
      measureReal_le_one
private lemma greenDensity_le_superharmonicUpperBound (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (o x y : V) :
    greenDensity c o x y ≤ superharmonicUpperBound hconn hc o x := by
  refine le_superharmonicUpperBound hconn hc o x
    (fun v ↦ greenDensity_nonneg c o v y) (greenDensity_root_left c o y) ?_ (fun v hv ↦ ?_)
  · rw [hc.discreteLaplacian_eq_sum, greenDensity_root_left]
    simpa only [sub_zero] using sum_neighborFinset_mul_greenDensity_root_le_one hconn hc o y
  · classical rw [discreteLaplacian_greenDensity_of_ne hconn hc hv y]; split_ifs <;> norm_num

/-- On a connected locally finite recurrent network, $\sum_{x \sim o} c_{ox}\, g_o(x, y) = 1$ for
`y ≠ o`. -/
theorem sum_neighborFinset_mul_greenDensity_root (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {o : V} (hrec : (infConductanceKernel c).IsRecurrent o)
    {y : V} (hy : y ≠ o) : ∑ x ∈ G.neighborFinset o, (c o x : ℝ) * greenDensity c o x y = 1 := by
  have _ := hc.isIrreducible_infConductanceKernel hconn
  rw [sum_neighborFinset_mul_greenDensity_root_eq_prob_hit hconn hc hy]
  have hae := hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac y) o
  rw [Measure.real, measure_congr (ae_eq_univ.mpr hae), measure_univ, ENNReal.toReal_one]

/-- On a connected locally finite recurrent network, `x ↦ greenDensity c o x y` is a dipole from
`o` to `y` for every `y : V` (`\label{claim:GreenIsDipole}`, part 1). -/
theorem isDipole_greenDensity (hconn : G.Connected) (hc : IsEdgeConductance G c) {o : V}
    (hrec : (infConductanceKernel c).IsRecurrent o) (y : V) :
    IsDipole c o y (fun x ↦ greenDensity c o x y) := by
  classical
  rw [isDipole_iff]
  refine ⟨fun v ↦ greenDensity_nonneg c o v y, greenDensity_root_left c o y, fun v ↦ ?_⟩
  by_cases hyo : y = o
  · subst hyo; simp
  · by_cases hvo : v = o
    · subst hvo
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hyo), sub_zero, hc.discreteLaplacian_eq_sum,
        greenDensity_root_left]
      simpa only [sub_zero] using sum_neighborFinset_mul_greenDensity_root hconn hc hrec hyo
    · rw [ite_eq_right hvo, zero_sub]; exact discreteLaplacian_greenDensity_of_ne hconn hc hvo y

/-- Pointwise Harnack boundedness $\sup_y g_o(x, y) < \infty$ (`\label{claim:GreenIsDipole}`). -/
theorem bddAbove_range_greenDensity (hconn : G.Connected) (hc : IsEdgeConductance G c) (o x : V) :
    BddAbove (Set.range (greenDensity c o x)) := ⟨superharmonicUpperBound hconn hc o x, by
  rintro _ ⟨y, rfl⟩; exact greenDensity_le_superharmonicUpperBound hconn hc o x y⟩

/-- **Claim 2.1 (`\label{claim:GreenIsDipole}`).** On a connected locally finite recurrent network,
`x ↦ greenDensity c o x y` is a dipole for each `y`, and `Set.range (greenDensity c o x)` is
bounded above for each `x`. -/
theorem isDipole_greenDensity_and_bddAbove (hconn : G.Connected) (hc : IsEdgeConductance G c)
    {o : V} (hrec : (infConductanceKernel c).IsRecurrent o) :
    (∀ y : V, IsDipole c o y (fun x ↦ greenDensity c o x y)) ∧
      ∀ x : V, BddAbove (Set.range (greenDensity c o x)) :=
  ⟨isDipole_greenDensity hconn hc hrec, bddAbove_range_greenDensity hconn hc o⟩

end Dipoles

/-! ### Compactness and nonemptiness of `potentialSet` (`\label{claim:compact}`) -/

section CompactPotentialSet

private lemma continuous_discreteLaplacian {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) (v : V) :
    Continuous (fun h : V → ℝ ↦ discreteLaplacian c h v) := by
  have heq : (fun h : V → ℝ ↦ discreteLaplacian c h v) = fun h ↦ ∑ x ∈ G.neighborFinset v,
    (c v x : ℝ) * (h x - h v) := funext fun h ↦ hc.discreteLaplacian_eq_sum h v
  rw [heq]; fun_prop

/-- On a locally finite conductance network, `potentialSet c o` is closed in `V → ℝ`. -/
theorem isClosed_potentialSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hc : IsEdgeConductance G c) (o : V) : IsClosed (potentialSet c o) := by
  have heq : potentialSet c o = (⋂ v : V, {h : V → ℝ | 0 ≤ h v}) ∩ {h : V → ℝ | h o = 0} ∩
      {h : V → ℝ | discreteLaplacian c h o = 1} ∩
      ⋂ (v : V) (_ : v ≠ o), {h : V → ℝ | discreteLaplacian c h v = 0} := by
    ext h; simp [mem_potentialSet, isNetworkPotential_iff, and_assoc]
  exact heq ▸ (((isClosed_iInter fun v ↦ isClosed_Ici.preimage (continuous_apply v)).inter
      (isClosed_eq (continuous_apply o) continuous_const)).inter
      (isClosed_eq (continuous_discreteLaplacian hc o) continuous_const)).inter
    (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_discreteLaplacian hc v) continuous_const)

/-- On a connected locally finite conductance network, `potentialSet c o` is compact in `V → ℝ`. -/
theorem isCompact_potentialSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} (hconn : G.Connected) (hc : IsEdgeConductance G c) (o : V) :
    IsCompact (potentialSet c o) := by
  refine (isCompact_univ_pi fun x : V ↦ isCompact_Icc (a := (0 : ℝ))
    (b := superharmonicUpperBound hconn hc o x)).of_isClosed_subset
    (isClosed_potentialSet hc o) fun h hh x _ ↦ ?_
  have hpot := mem_potentialSet.mp hh
  exact ⟨hpot.nonneg x, le_superharmonicUpperBound hconn hc o x hpot.nonneg hpot.apply_root
    hpot.discreteLaplacian_root.le fun v hv ↦ (hpot.discreteLaplacian_of_ne hv).le⟩

/-- On an infinite connected locally finite recurrent network, `potentialSet c o` is nonempty. -/
theorem nonempty_potentialSet {V : Type*} [Countable V] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}
    {o : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) : (potentialSet c o).Nonempty := by
  classical
  let y : ℕ → V := fun n ↦ Classical.choose (nonempty_sphere hconn o (n + 1))
  have hy_dist : ∀ n : ℕ, G.dist o (y n) = n + 1 := fun n ↦
    mem_sphere.mp (Classical.choose_spec (nonempty_sphere hconn o (n + 1)))
  let g : ℕ → V → ℝ := fun n x ↦ greenDensity c o x (y n)
  let K : Set (V → ℝ) := Set.univ.pi fun x : V ↦ Set.Icc 0 (superharmonicUpperBound hconn hc o x)
  obtain ⟨h, hK, φ, hφ, htend⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K)
    |>.isSeqCompact fun n x _ ↦ ⟨greenDensity_nonneg c o x (y n),
      greenDensity_le_superharmonicUpperBound hconn hc o x (y n)⟩
  refine ⟨h, mem_potentialSet.mpr (isNetworkPotential_iff.mpr
    ⟨fun v ↦ (hK v trivial).1, ?_, ?_, fun v hv ↦ ?_⟩)⟩
  · refine tendsto_nhds_unique (((continuous_apply o).tendsto h).comp htend) ?_
    change Filter.Tendsto (fun n ↦ g (φ n) o) Filter.atTop (nhds 0); simp [g]
  · refine tendsto_nhds_unique (((continuous_discreteLaplacian hc o).tendsto h).comp htend) ?_
    change Filter.Tendsto (fun n ↦ discreteLaplacian c (g (φ n)) o) Filter.atTop (nhds 1)
    have heq : (fun n ↦ discreteLaplacian c (g (φ n)) o) = fun _ ↦ 1 := funext fun n ↦ by
      have hne : o ≠ y (φ n) := fun h0 ↦ by
        have := hy_dist (φ n); rw [← h0, G.dist_self] at this; omega
      simpa [g, hne] using (isDipole_greenDensity hconn hc hrec (y (φ n))).2.2 o
    rw [heq]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (((continuous_discreteLaplacian hc v).tendsto h).comp htend)
      (tendsto_const_nhds.congr' ?_)
    rw [Filter.EventuallyEq, Filter.eventually_atTop]; refine ⟨G.dist o v, fun n hn ↦ ?_⟩
    have hphin := hn.trans (hφ.id_le n)
    have hne : v ≠ y (φ n) := fun hvy ↦ by have := hy_dist (φ n); rw [← hvy] at this; omega
    simpa [g, hv, hne] using ((isDipole_greenDensity hconn hc hrec (y (φ n))).2.2 v).symm

/-- **Claim 2.2 (`\label{claim:compact}`).** On an infinite connected locally finite recurrent
network `(G, c, o)`, `potentialSet c o` is nonempty, compact, and convex in `V → ℝ`. -/
theorem nonempty_isCompact_convex_potentialSet {V : Type*} [Countable V] [Infinite V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite]
    {c : V → V → ℝ≥0} {o : V} (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (hrec : (infConductanceKernel c).IsRecurrent o) :
    (potentialSet c o).Nonempty ∧ IsCompact (potentialSet c o) ∧ Convex ℝ (potentialSet c o) :=
  ⟨nonempty_potentialSet hconn hc hrec, isCompact_potentialSet hconn hc o,
    convex_potentialSet hc.isLocallyFiniteConductance o⟩

end CompactPotentialSet

/-! ### Excursion and hitting-before-return Green identities -/

section ExcursionIdentities

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ≥0}

/-- First-entrance decomposition $\mathcal{G}_o(w, v) = \mathbb{P}_w(\tau_v < \tau_o)\,
\mathcal{G}_o(v, v)$ of `killedGreenKernel`. -/
theorem killedGreenKernel_eq_prob_hit_before_mul_diag (hconn : G.Connected)
    (hc : IsEdgeConductance G c) (o w v : V) : killedGreenKernel c o w v =
      (markovChainLaw (Measure.dirac w) (infConductanceKernel c)).real
        {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} *
        killedGreenKernel c o v v := by
  let P_w := markovChainLaw (Measure.dirac w) (infConductanceKernel c)
  let P_v := markovChainLaw (Measure.dirac v) (infConductanceKernel c)
  let H : ℕ → Set (ℕ → V) := fun k ↦ {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω = (k : WithTop ℕ) ∧
    (k : WithTop ℕ) < hittingAfter (fun t ω ↦ ω t) {o} 0 ω}
  have hH_piLE : ∀ k, MeasurableSet[Filtration.piLE k] (H k) := fun k ↦
    (measurableSet_piLE_hittingAfter_eq_coe v 0 k).inter (measurableSet_piLE_lt_hittingAfter o 0 k)
  have hH_disj : Pairwise (Function.onFun Disjoint H) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (WithTop.coe_injective (h1.1.symm.trans h2.1))
  have hH_union : (⋃ k : ℕ, H k) = hitBeforeEvent v o 0 0 := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, H, hitBeforeEvent]
    refine ⟨fun ⟨k, hk, hlt⟩ ↦ hk ▸ hlt, fun hlt ↦ ?_⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hk] at hlt; exact ⟨k, hk.symm, hlt⟩
  obtain ⟨hH_summ, hH_tsum⟩ := measureReal_iUnion_eq_tsum P_w hH_disj
    (fun k ↦ Filtration.le _ k _ (hH_piLE k))
  have hpart : ∀ n : ℕ, killedEvent o v n =
      ⋃ k ∈ Finset.range (n + 1), (H k ∩ (shift V)^[k] ⁻¹' killedEvent o v (n - k)) := fun n ↦ by
    ext ω; simp only [killedEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Finset.mem_range, Nat.lt_succ_iff, H, shift_iterate_apply]
    refine ⟨fun ⟨hωn, havoid⟩ ↦ ?_, fun ⟨k, hkn, ⟨_, hko⟩, hωn, havoid⟩ ↦ ?_⟩
    · have hhit_le : hittingAfter (fun t ω ↦ ω t) {v} 0 ω ≤ (n : WithTop ℕ) := by
        rw [Nat.cast_withTop]; exact hittingAfter_le_of_mem (Nat.zero_le n) hωn
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le)
      have hkn : k ≤ n := WithTop.coe_le_coe.mp (hk ▸ hhit_le)
      refine ⟨k, hkn, ⟨hk.symm, (WithTop.coe_le_coe.mpr hkn).trans_lt havoid⟩,
        by rwa [Nat.sub_add_cancel hkn], ?_⟩
      rw [lt_hittingAfter_singleton_iff] at havoid ⊢
      intro j _ _; simpa only [shift_iterate_apply] using havoid (j + k) (Nat.zero_le _) (by omega)
    · refine ⟨by rwa [Nat.sub_add_cancel hkn] at hωn,
        lt_hittingAfter_singleton_iff.mpr fun j _ _ ↦ ?_⟩
      rcases le_or_gt j k with hjk | hkj
      · exact lt_hittingAfter_singleton_iff.mp hko j (Nat.zero_le _) hjk
      · simpa only [shift_iterate_apply, Nat.sub_add_cancel hkj.le] using
          lt_hittingAfter_singleton_iff.mp havoid (j - k) (Nat.zero_le _) (by omega)
  have hstep : ∀ n : ℕ, P_w.real (killedEvent o v n) =
      ∑ k ∈ Finset.range (n + 1), P_w.real (H k) * P_v.real (killedEvent o v (n - k)) := fun n ↦ by
    rw [hpart n, measureReal_biUnion_finset]
    · exact Finset.sum_congr rfl fun k _ ↦ markovChainLaw_real_inter_shift_iterate_of_eval_eq w v k
        (hH_piLE k) (fun _ h ↦ (hittingAfter_singleton_eq_coe_iff.mp h.1).2.1)
        (Filtration.le _ (n - k) _ (measurableSet_piLE_killedEvent o v (n - k)))
    · intro k₁ _ k₂ _ hne
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hH_disj hne) h1.1 h2.1
    · intro k _; exact (Filtration.le _ k _ (hH_piLE k)).inter
        ((Filtration.le _ (n - k) _ (measurableSet_piLE_killedEvent o v (n - k))).preimage
          (measurable_shift_iterate k))
  change _ = P_w.real (hitBeforeEvent v o 0 0) * _
  rw [← hH_union, hH_tsum, killedGreenKernel_def, killedGreenKernel_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hH_summ.norm
      (summable_killedGreenTerm hconn hc o v v).norm]; exact tsum_congr hstep

/-- First-entrance decomposition $g_o(w, v) = \mathbb{P}_w(\tau_v < \tau_o)\, g_o(v, v)$ of
`greenDensity`. -/
theorem greenDensity_eq_prob_hit_before_mul_diag (hconn : G.Connected) (hc : IsEdgeConductance G c)
    (o w v : V) : greenDensity c o w v =
      (markovChainLaw (Measure.dirac w) (infConductanceKernel c)).real
        {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 0 ω} *
        greenDensity c o v v := by
  rw [greenDensity_def, greenDensity_def,
    killedGreenKernel_eq_prob_hit_before_mul_diag hconn hc o w v, mul_div_assoc]

/-- For every `v ≠ o` on a connected locally finite network, $g_o(v, v) > 0$. -/
theorem pos_greenDensity_self (hconn : G.Connected) (hc : IsEdgeConductance G c) {o v : V}
    (hv : v ≠ o) : 0 < greenDensity c o v v := by
  classical
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩
  have h1 : 1 ≤ killedGreenKernel c o v v := by
    rw [killedGreenKernel_eq_ite_add_sum_of_ne hconn hc hv v, ite_eq_left rfl]
    have hnn : 0 ≤ ∑ z ∈ G.neighborFinset v,
        (infConductanceKernel c v).real {z} * killedGreenKernel c o z v :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg measureReal_nonneg (killedGreenKernel_nonneg c o z v)
    linarith
  exact div_pos (lt_of_lt_of_le zero_lt_one h1) (hc.infVertexConductance_pos hconn v)

/-- For `v ≠ o` on a connected locally finite network, $\mathbb{P}_o(\tau_v < \tau_o^+) > 0$. -/
theorem pos_prob_hit_before_posReturn (hconn : G.Connected) (hc : IsEdgeConductance G c)
    {o v : V} (hv : v ≠ o) : 0 < (markovChainLaw (Measure.dirac o) (infConductanceKernel c)).real
      {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω} := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩; obtain ⟨p, hp⟩ := hconn.exists_isPath o v
  refine (pos_walk_cylinder_real hconn hc p).trans_le (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq]
  have hhit_v : hittingAfter (fun t ω ↦ ω t) {v} 0 ω ≤ (p.length : WithTop ℕ) := by
    rw [Nat.cast_withTop]; exact hittingAfter_le_of_mem (Nat.zero_le p.length)
      (Set.mem_singleton_iff.mpr
        ((hω ⟨p.length, Nat.lt_succ_self p.length⟩).trans p.getVert_length))
  refine hhit_v.trans_lt (lt_hittingAfter_singleton_iff.mpr fun j hj1 hjL hωjo ↦ ?_)
  have hj_eq : ω j = p.getVert j := hω ⟨j, Nat.lt_succ_of_le hjL⟩
  exact absurd (hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; exact hjL)
    (by simp only [Set.mem_ofPred_eq]; exact Nat.zero_le p.length)
    ((hj_eq.symm.trans hωjo).trans p.getVert_zero.symm)) (by omega)

/-- Last-exit identity $\mathcal{G}_o(v, v)\, \mathbb{P}_v(\tau_o < \tau_v^+) = 1$ on a connected
locally finite recurrent network (`v ≠ o`). -/
theorem killedGreenKernel_self_mul_prob_return (hconn : G.Connected) (hc : IsEdgeConductance G c)
    {o v : V} (hrec : (infConductanceKernel c).IsRecurrent o) (hv : v ≠ o) :
    killedGreenKernel c o v v * (markovChainLaw (Measure.dirac v) (infConductanceKernel c)).real
      {ω | hittingAfter (fun t ω ↦ ω t) {o} 0 ω < hittingAfter (fun t ω ↦ ω t) {v} 1 ω} = 1 := by
  classical
  have _ := hc.isIrreducible_infConductanceKernel hconn
  let P_v := markovChainLaw (Measure.dirac v) (infConductanceKernel c)
  let E : ℕ → Set (ℕ → V) := fun m ↦ killedEvent o v m ∩ (shift V)^[m] ⁻¹' hitBeforeEvent o v 0 1
  have hB := measurableSet_hitBeforeEvent o v 0 1
  have hdisj_lt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → Disjoint (E m₁) (E m₂) := fun {m₁ m₂} hlt ↦
    Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨⟨hωm₂, hm₂o⟩, _⟩ ↦ by
      have hhit_v : hittingAfter (fun t ω ↦ ω t) {v} 1 ((shift V)^[m₁] ω) ≤
          ((m₂ - m₁ : ℕ) : WithTop ℕ) := by
        rw [Nat.cast_withTop]
        refine hittingAfter_le_of_mem (by omega) (Set.mem_singleton_iff.mpr ?_)
        simpa only [shift_iterate_apply, Nat.sub_add_cancel hlt.le] using hωm₂
      have hav_o : ((m₂ - m₁ : ℕ) : WithTop ℕ) <
          hittingAfter (fun t ω ↦ ω t) {o} 0 ((shift V)^[m₁] ω) :=
        lt_hittingAfter_singleton_iff.mpr fun i _ _ ↦ by
          rw [shift_iterate_apply]
          exact lt_hittingAfter_singleton_iff.mp hm₂o (i + m₁) (Nat.zero_le _) (by omega)
      exact not_lt.mpr (hhit_v.trans hav_o.le) h1
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦
    (lt_or_gt_of_ne hne).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm
  have hunion_ae : (⋃ m : ℕ, E m) =ᵐ[P_v] Set.univ := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (infConductanceKernel c) v,
      hrec.ae_hittingAfter_ne_top_of_isIrreducible (Measure.dirac v) o] with ω hω0 hfin
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hfin
    obtain ⟨-, hNo, havoid_o⟩ := hittingAfter_singleton_eq_coe_iff.mp hN.symm
    have hN_pos : 0 < N := (Nat.eq_zero_or_pos N).resolve_left fun h0 ↦
      hv (hω0.symm.trans (h0 ▸ hNo))
    let S : Finset ℕ := (Finset.range N).filter fun j ↦ ω j = v
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, hω0⟩⟩
    let m := S.max' hS_ne; have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hmN : m < N := Finset.mem_range.mp hm_mem.1
    refine ⟨m, ⟨hm_mem.2, hN.symm ▸ WithTop.coe_lt_coe.mpr hmN⟩, ?_⟩
    change hittingAfter _ {o} 0 ((shift V)^[m] ω) < hittingAfter _ {v} 1 ((shift V)^[m] ω)
    have hhit_shift : hittingAfter (fun t ω ↦ ω t) {o} 0 ((shift V)^[m] ω) =
        ((N - m : ℕ) : WithTop ℕ) := hittingAfter_singleton_eq_coe_iff.mpr
      ⟨Nat.zero_le _, by rw [shift_iterate_apply, Nat.sub_add_cancel hmN.le]; exact hNo,
        fun i _ _ ↦ by
          rw [shift_iterate_apply]; exact havoid_o (i + m) (Nat.zero_le _) (by omega)⟩
    rw [hhit_shift, lt_hittingAfter_singleton_iff]; intro i _ hik; rw [shift_iterate_apply]
    rcases lt_or_eq_of_le hik with hlt | rfl
    · intro hωiv; exact absurd (Finset.le_max' S (i + m)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hωiv⟩)) (by omega)
    · rw [Nat.sub_add_cancel hmN.le, hNo]; exact hv.symm
  change _ * P_v.real (hitBeforeEvent o v 0 1) = 1
  rw [killedGreenKernel_def, ← tsum_mul_right, tsum_congr (fun m ↦
    (markovChainLaw_real_inter_shift_iterate_of_eval_eq v v m (measurableSet_piLE_killedEvent o v m)
      (fun _ h ↦ h.1) hB).symm),
    ← (measureReal_iUnion_eq_tsum P_v (E := E) hE_disj fun m ↦
      (Filtration.le _ m _ (measurableSet_piLE_killedEvent o v m)).inter
        (hB.preimage (measurable_shift_iterate m))).2,
    measureReal_congr hunion_ae]; simp [Measure.real, P_v]

/-- Path-reversal symmetry $c_o\, \mathbb{P}_o(\tau_v < \tau_o^+) = c_v\,
\mathbb{P}_v(\tau_o < \tau_v^+)$ of excursion hitting probabilities (`v ≠ o`). -/
theorem infVertexConductance_mul_prob_hit_before_posReturn (hconn : G.Connected)
    (hc : IsEdgeConductance G c) {o v : V} (hv : v ≠ o) :
    infVertexConductance c o * (markovChainLaw (Measure.dirac o) (infConductanceKernel c)).real
        {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω} =
      infVertexConductance c v * (markovChainLaw (Measure.dirac v) (infConductanceKernel c)).real
        {ω | hittingAfter (fun t ω ↦ ω t) {o} 0 ω < hittingAfter (fun t ω ↦ ω t) {v} 1 ω} := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩; let κ := infConductanceKernel c
  let P_int : (k : ℕ) → (Fin (k + 2) → V) → Prop :=
    fun k w ↦ ∀ i : Fin (k + 2), 0 < i.1 → i.1 < k + 1 → w i ≠ o ∧ w i ≠ v
  have hslice : ∀ {a b : V} (hab : a ≠ b) (hpair : ∀ z : V, z ≠ a ∧ z ≠ b ↔ z ≠ o ∧ z ≠ v) (k : ℕ),
      (markovChainLaw (Measure.dirac a) κ).real
        {ω | hittingAfter (fun t ω ↦ ω t) {b} 0 ω = ((k + 1 : ℕ) : WithTop ℕ) ∧
          ((k + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun t ω ↦ ω t) {a} 1 ω} =
      (markovChainLaw (Measure.dirac a) κ).real
        {ω | ω (k + 1) = b ∧ P_int k (fun i : Fin (k + 2) ↦ ω i.1)} := fun hab hpair k ↦ by
    refine measureReal_congr ?_; filter_upwards [markovChainLaw_dirac_ae_apply_zero κ _] with ω hω0
    simp only [P_int, hittingAfter_singleton_eq_coe_iff, lt_hittingAfter_singleton_iff,
      Nat.zero_le, true_implies, true_and]
    refine ⟨fun ⟨⟨hkb, hav_b⟩, hav_a⟩ ↦
        ⟨hkb, fun i hi0 hik ↦ (hpair _).mp ⟨hav_a i.1 hi0 hik.le, hav_b i.1 hik⟩⟩,
      fun ⟨hkb, hav⟩ ↦ ⟨⟨hkb, fun j hjk ↦ ?_⟩, fun j hj1 hjk ↦ ?_⟩⟩
    · exact (Nat.eq_zero_or_pos j).elim (fun h0 ↦ h0 ▸ hω0 ▸ hab)
        fun hpos ↦ ((hpair _).mpr (hav ⟨j, Nat.lt_succ_of_lt hjk⟩ hpos hjk)).2
    · exact (lt_or_eq_of_le hjk).elim
        (fun hlt ↦ ((hpair _).mpr (hav ⟨j, Nat.lt_succ_of_lt hlt⟩ hj1 hlt)).1)
        fun heq ↦ heq ▸ hkb ▸ hab.symm
  rw [markovChainLaw_real_hittingAfter_lt_eq_tsum hv.symm
      (fun k ↦ Filtration.le _ (k + 1) _ (measurableSet_piLE_lt_hittingAfter o 1 (k + 1))),
    markovChainLaw_real_hittingAfter_lt_eq_tsum hv
      (fun k ↦ Filtration.le _ (k + 1) _ (measurableSet_piLE_lt_hittingAfter v 1 (k + 1))),
    ← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [hslice hv.symm (fun _ ↦ Iff.rfl) k, hslice hv (fun _ ↦ and_comm) k]
  exact infVertexConductance_mul_prefix_real_symm hconn hc (k + 1) o v
    (fun _ hw i hi0 hik ↦ hw i.rev (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega))

/-- Excursion hitting probability and diagonal Green density identity (`\label{lem:PathsConverge}`):
on a connected locally finite recurrent network, for `v ≠ o`,
$c_o\, \mathbb{P}_o(\tau_v < \tau_o^+) = g_o(v, v)^{-1}$. -/
theorem infVertexConductance_mul_prob_hit_before_posReturn_eq_inv_greenDensity
    (hconn : G.Connected) (hc : IsEdgeConductance G c) {o v : V}
    (hrec : (infConductanceKernel c).IsRecurrent o) (hv : v ≠ o) :
    infVertexConductance c o * (markovChainLaw (Measure.dirac o) (infConductanceKernel c)).real
      {ω | hittingAfter (fun t ω ↦ ω t) {v} 0 ω < hittingAfter (fun t ω ↦ ω t) {o} 1 ω} =
      (greenDensity c o v v)⁻¹ := by
  have : Nontrivial V := ⟨⟨v, o, hv⟩⟩
  have hprod := killedGreenKernel_self_mul_prob_return hconn hc hrec hv
  have hgpos := (div_pos_iff_of_pos_right (hc.infVertexConductance_pos hconn v)).mp
    (greenDensity_def c o v v ▸ pos_greenDensity_self hconn hc hv)
  rw [infVertexConductance_mul_prob_hit_before_posReturn hconn hc hv, greenDensity_def, inv_div]
  refine (eq_div_iff hgpos.ne').mpr ?_
  set P := (markovChainLaw (Measure.dirac v) (infConductanceKernel c)).real (hitBeforeEvent o v 0 1)
  have hprod' : killedGreenKernel c o v v * P = 1 := hprod
  change infVertexConductance c v * P * killedGreenKernel c o v v = infVertexConductance c v
  linear_combination infVertexConductance c v * hprod'

end ExcursionIdentities

end Papers.arxiv_2502_17285

end
