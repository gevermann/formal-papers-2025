module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.HeightProcess
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Height-Sensitive and Standard Process Coupling

Formalizes the canonical infinite-product fair-coin probability spaces (`fairCoinHalf`,
`fairCoinPi`, `fairStdCoinPi`) and bidirectional couplings between the height-sensitive process
`hsRun` and the standard discrete load balancing process `standardRun`:
- `coupledStandardCoins`, `hsRun_load_eq_standardRun_coupled`, `isFairStandardCoinProcess_coupled`
- `exists_hsRun_load_eq_standardRun_prod`, `exists_hsRun_load_eq_standardRun_prod_fixed`

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2510_15473

section CouplingConstruction

/-- Fair coin probability measure `(1 / 2) • count` on `Bool`. -/
noncomputable def fairCoinHalf : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definitional unfolding of `fairCoinHalf`. -/
theorem fairCoinHalf_def : fairCoinHalf = (1 / 2 : ℝ≥0∞) • Measure.count := by rfl

/-- `fairCoinHalf` is a probability measure. -/
instance instIsProbabilityMeasureFairCoinHalf : IsProbabilityMeasure fairCoinHalf :=
  ⟨by rw [fairCoinHalf_def, smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
        Finset.card_univ, Fintype.card_bool, one_div]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Each singleton `{b}` has measure `2⁻¹` under `fairCoinHalf`. -/
@[simp] theorem fairCoinHalf_singleton (b : Bool) : fairCoinHalf {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [fairCoinHalf_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one, one_div]

/-- Canonical infinite product measure of fair i.i.d. height-sensitive coin tables. -/
noncomputable def fairCoinPi (V : Type*) : Measure (ℕ × Sym2 V × ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ fairCoinHalf

/-- Definitional unfolding of `fairCoinPi`. -/
theorem fairCoinPi_def (V : Type*) : fairCoinPi V = Measure.infinitePi fun _ ↦ fairCoinHalf := by
  rfl

/-- `fairCoinPi V` is a probability measure. -/
instance instIsProbabilityMeasureFairCoinPi (V : Type*) : IsProbabilityMeasure (fairCoinPi V) := by
  rw [fairCoinPi_def]; infer_instance

/-- Canonical infinite product measure of fair i.i.d. per-round per-edge coins. -/
noncomputable def fairStdCoinPi (V : Type*) : Measure (ℕ × Sym2 V → Bool) :=
  Measure.infinitePi fun _ ↦ fairCoinHalf

/-- Definitional unfolding of `fairStdCoinPi`. -/
theorem fairStdCoinPi_def (V : Type*) :
    fairStdCoinPi V = Measure.infinitePi fun _ ↦ fairCoinHalf := by rfl

/-- `fairStdCoinPi V` is a probability measure. -/
instance instIsProbabilityMeasureFairStdCoinPi (V : Type*) :
    IsProbabilityMeasure (fairStdCoinPi V) := by rw [fairStdCoinPi_def]; infer_instance

private lemma measure_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Bool} (hm : Measurable f)
    (hf : P.real {ω | f ω = true} = 1 / 2) (b : Bool) : P {ω | f ω = b} = (1 / 2 : ℝ≥0∞) := by
  have hr : P.real {ω | f ω = b} = 1 / 2 := by
    cases b
    · rw [show {ω | f ω = false} = (f ⁻¹' {true})ᶜ by ext; simp,
        measureReal_compl (hm (MeasurableSet.singleton true)), probReal_univ]
      change 1 - P.real {ω | f ω = true} = 1 / 2; rw [hf]; norm_num
    · exact hf
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def, hr,
    ENNReal.ofReal_div_of_pos two_pos]; norm_num

private lemma countable_tokenConfig {V T : Type*} [Finite V] [Finite T] :
    Countable (TokenConfig V T) :=
  Function.Injective.countable (f := fun c : TokenConfig V T ↦ (c.loc, c.height)) fun _ _ h ↦ by
    ext i <;> [exact congrFun (Prod.ext_iff.mp h).1 i; exact congrFun (Prod.ext_iff.mp h).2 i]

private noncomputable def hsExcessH {V T : Type*} [Fintype T] (cfg : TokenConfig V T)
    (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (cfg.load u + cfg.load v + 1) / 2, fun u v ↦ by
    dsimp only; rw [Nat.add_comm (cfg.load u) (cfg.load v)]⟩ e

private lemma indepFun_comp_mp {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'} {e : Ω → Ω'}
    (hmp : MeasurePreserving e μ ν) {f : Ω' → α} {g : Ω' → β}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g ν) : IndepFun (f ∘ e) (g ∘ e) μ :=
  indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
      hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
      hmp.measure_preimage (hf hs).nullMeasurableSet,
      hmp.measure_preimage (hg ht).nullMeasurableSet]
    exact h.measure_inter_preimage_eq_mul s t hs ht

private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)] {μ : Measure Ω} {ν : Measure Ω'}
    {e : Ω → Ω'} (hmp : MeasurePreserving e μ ν) {f : ∀ i, Ω' → β i}
    (hf : ∀ i, Measurable (f i)) (h : iIndepFun f ν) : iIndepFun (fun i ↦ f i ∘ e) μ :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S {sets} hS ↦ by
    rw [show (⋂ i ∈ S, (f i ∘ e) ⁻¹' sets i) = e ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) by ext; simp,
      hmp.measure_preimage
        (Finset.measurableSet_biInter _ fun i hi ↦ hf i (hS i hi)).nullMeasurableSet,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp h S hS]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Set.preimage_comp, hmp.measure_preimage (hf i (hS i hi)).nullMeasurableSet]

private lemma indepFun_prod_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : IndepFun f (fun ω ↦ (g ω, h ω)) P) (hgh : IndepFun g h P) :
    IndepFun (fun ω ↦ (f ω, g ω)) h P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hh.aemeasurable,
    ← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    (hfgh.comp measurable_id measurable_fst).map_prod_eq_prod_map_map
      hf.aemeasurable hg.aemeasurable,
    Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hf.prodMk hg).prodMk hh)]
  change P.map (fun ω ↦ (f ω, (g ω, h ω))) = (P.map f).prod ((P.map g).prod (P.map h))
  rw [hfgh.map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable,
    hgh.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable]

private lemma indepFun_and_fair_of_box {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → ι → Bool}
    (hmf : Measurable f) (hmg : ∀ i, Measurable (fun ω ↦ g ω i))
    (hbox : ∀ (A : Set α) (I : Finset ι) (T : ι → Bool), MeasurableSet A →
      P (f ⁻¹' A ∩ g ⁻¹' Set.pi (I : Set ι) (fun i ↦ {T i})) =
        P (f ⁻¹' A) * (1 / 2 : ℝ≥0∞) ^ I.card) :
    (∀ i, P.real {ω | g ω i = true} = 1 / 2) ∧ iIndepFun (fun i ω ↦ g ω i) P ∧ IndepFun f g P := by
  classical
  have hm_g : Measurable g := measurable_pi_iff.2 hmg
  have hsing (i b) : P {ω | g ω i = b} = (1 / 2 : ℝ≥0∞) := by
    have h := hbox Set.univ {i} (fun _ ↦ b) MeasurableSet.univ
    rwa [show f ⁻¹' Set.univ ∩ g ⁻¹' Set.pi (({i} : Finset ι) : Set ι) (fun _ ↦ {b}) =
      {ω | g ω i = b} by ext; simp, Set.preimage_univ, measure_univ, one_mul,
      Finset.card_singleton, pow_one] at h
  have hcyl (A : Set α) (hA : MeasurableSet A) (I : Finset ι) (S : Set (I → Bool)) :
      P (f ⁻¹' A ∩ g ⁻¹' cylinder I S) =
        (S.toFinset.card : ℝ≥0∞) * (P (f ⁻¹' A) * (1 / 2 : ℝ≥0∞) ^ I.card) := by
    let extφ (φ : I → Bool) (i : ι) : Bool := if hi : i ∈ I then φ ⟨i, hi⟩ else true
    have h1 : cylinder I S = ⋃ φ ∈ S.toFinset, Set.pi (I : Set ι) (fun i ↦ {extφ φ i}) := by
      ext x; simp only [mem_cylinder, Set.mem_iUnion, Set.mem_pi, Finset.mem_coe,
        Set.mem_singleton_iff, exists_prop, Set.mem_toFinset]
      exact ⟨fun hx ↦ ⟨I.restrict x, hx, fun i hi ↦ by simp [extφ, hi]⟩,
        fun ⟨φ, hφ, hx⟩ ↦ by convert hφ; ext ⟨i, hi⟩; simpa [extφ, hi] using hx i hi⟩
    have hd : (S.toFinset : Set (I → Bool)).PairwiseDisjoint
        (fun φ ↦ f ⁻¹' A ∩ g ⁻¹' Set.pi (I : Set ι) (fun i ↦ {extφ φ i})) := fun φ₁ _ φ₂ _ hne ↦
      Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne <| funext fun ⟨i, hi⟩ ↦ by
        have a1 := h1 i hi; have a2 := h2 i hi
        simp only [extφ, hi, ↓reduceDIte, Set.mem_singleton_iff] at a1 a2; exact a1.symm.trans a2
    rw [h1, Set.preimage_iUnion₂, Set.inter_iUnion₂, measure_biUnion_finset hd
      (fun _ _ ↦ (hmf hA).inter (hm_g (MeasurableSet.pi I.countable_toSet fun _ _ ↦
        MeasurableSet.singleton _)))]
    simp_rw [hbox A I _ hA, Finset.sum_const, nsmul_eq_mul]
  have hmap_eval (i) : P.map (fun ω ↦ g ω i) = fairCoinHalf := Measure.ext_of_singleton fun b ↦ by
    rw [Measure.map_apply (hmg i) (MeasurableSet.singleton b), fairCoinHalf_singleton, ← one_div]
    exact hsing i b
  have hmap_g : P.map g = Measure.infinitePi fun _ ↦ fairCoinHalf :=
    Measure.eq_infinitePi (fun _ ↦ fairCoinHalf) fun s t ht ↦ by
      let S : Set (s → Bool) := Set.univ.pi fun i : s ↦ t i.1
      have hS : P.map g (Set.pi s t) = P (f ⁻¹' Set.univ ∩ g ⁻¹' cylinder s S) := by
        rw [Measure.map_apply hm_g (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _),
          show Set.pi (s : Set ι) t = cylinder s S by ext; simp [S],
          Set.preimage_univ, Set.univ_inter]
      rw [hS, hcyl Set.univ MeasurableSet.univ s S, Set.preimage_univ, measure_univ, one_mul,
        show S.toFinset = Fintype.piFinset fun i : s ↦ (t i.1).toFinset by ext; simp [S],
        Fintype.card_piFinset, Nat.cast_prod,
        show (1 / 2 : ℝ≥0∞) ^ s.card = ∏ _ : s, (1 / 2 : ℝ≥0∞) by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe],
        ← Finset.prod_mul_distrib,
        Finset.prod_coe_sort s fun i ↦ (t i).toFinset.card * (1 / 2 : ℝ≥0∞)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fairCoinHalf_def, smul_apply, smul_eq_mul, ← Measure.count_apply_finset (t i).toFinset,
        Set.coe_toFinset, mul_comm]
  refine ⟨fun i ↦ by rw [Measure.real_def, hsing i true, one_div, ENNReal.toReal_inv]; norm_num,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hmg).mpr (by simpa [hmap_eval] using hmap_g), ?_⟩
  let p₁ : Set (Set Ω) := (fun A ↦ f ⁻¹' A) '' {A | MeasurableSet A}
  let p₂ : Set (Set Ω) := (fun C ↦ g ⁻¹' C) '' measurableCylinders (fun _ : ι ↦ Bool)
  have hp₁ : IsPiSystem p₁ := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _; exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩
  have hp₂ : IsPiSystem p₂ := by
    rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ ⟨ω, h₁, h₂⟩
    exact ⟨C₁ ∩ C₂, isPiSystem_measurableCylinders C₁ hC₁ C₂ hC₂ ⟨g ω, h₁, h₂⟩, rfl⟩
  refine IndepSets.indep hmf.comap_le hm_g.comap_le hp₁ hp₂
    (by
      rw [← MeasurableSpace.generateFrom_measurableSet (α := α),
        MeasurableSpace.comap_generateFrom])
    (by rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom])
    ((IndepSets_iff _ _ _).mpr ?_)
  rintro _ _ ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩; obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders _).mp hC
  dsimp only
  rw [hcyl A hA I S, show g ⁻¹' cylinder I S = f ⁻¹' Set.univ ∩ g ⁻¹' cylinder I S by simp,
    hcyl Set.univ MeasurableSet.univ I S, Set.preimage_univ, measure_univ, one_mul]; ring

private lemma fair_adaptive_process {Ω α β ι σ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable σ] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hmf : Measurable f) {base : β → Ω → Bool} (hbase_m : ∀ b, Measurable (base b))
    (hbase_f : ∀ b, P.real {ω | base b ω = true} = 1 / 2) (hbase_i : iIndepFun base P)
    (hf_base : IndepFun f (fun ω b ↦ base b ω) P) (roundOf : β → ℕ) (round : ι → ℕ)
    (state : ℕ → Ω → σ) (pick : σ → ι → β)
    (hstate_m : ∀ k s, MeasurableSet[MeasurableSpace.comap f inferInstance ⊔
      ⨆ (b : {b : β // roundOf b < k}), MeasurableSpace.comap (base b.1) inferInstance]
        {ω | state k ω = s})
    (hround : ∀ s i, roundOf (pick s i) = round i) (hinj : ∀ s, Function.Injective (pick s)) :
    let g : Ω → ι → Bool := fun ω i ↦ base (pick (state (round i) ω) i) ω
    (∀ i, Measurable (fun ω ↦ g ω i)) ∧ (∀ i, P.real {ω | g ω i = true} = 1 / 2) ∧
      iIndepFun (fun i ω ↦ g ω i) P ∧ IndepFun f g P := by
  classical
  intro g
  let fil (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap f inferInstance ⊔
    ⨆ (b : {b : β // roundOf b < k}), MeasurableSpace.comap (base b.1) inferInstance
  have hfil_mono : Monotone fil := fun _ _ hk ↦ sup_le le_sup_left
    (le_sup_of_le_right (iSup_le fun b ↦ le_iSup_of_le ⟨b.1, b.2.trans_le hk⟩ le_rfl))
  have hfil_le (k) : fil k ≤ ‹MeasurableSpace Ω› :=
    sup_le hmf.comap_le (iSup_le fun b ↦ (hbase_m b.1).comap_le)
  have hg_fil k i (hi : round i < k) b : MeasurableSet[fil k] {ω | g ω i = b} := by
    rw [show {ω | g ω i = b} = ⋃ s : σ, {ω | state (round i) ω = s} ∩ {ω | base (pick s i) ω = b} by
      ext; simp [g]]
    exact MeasurableSet.iUnion fun s ↦ (hfil_mono hi.le _ (hstate_m _ s)).inter
      ((le_sup_of_le_right (le_iSup (fun b' : {b' : β // roundOf b' < k} ↦
        MeasurableSpace.comap (base b'.1) inferInstance) ⟨pick s i, (hround s i).trans_lt hi⟩))
        _ ⟨{b}, trivial, rfl⟩)
  have hmg (i) : Measurable (fun ω ↦ g ω i) := fun S _ ↦ by
    rw [show (fun ω ↦ g ω i) ⁻¹' S = ⋃ b ∈ S, {ω | g ω i = b} by ext; simp]
    exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun _ ↦
      hfil_le (round i + 1) _ (hg_fil (round i + 1) i (Nat.lt_succ_self _) b)
  have hbox_k (k : ℕ) (A : Set α) (I : Finset ι) (T : ι → Bool) (hA : MeasurableSet A)
      (hI : ∀ i ∈ I, round i < k) : P (f ⁻¹' A ∩ g ⁻¹' Set.pi (I : Set ι) (fun i ↦ {T i})) =
        P (f ⁻¹' A) * (1 / 2 : ℝ≥0∞) ^ I.card := by
    induction k generalizing A I T with
    | zero => rw [Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero _ (hI i hi)]; simp
    | succ k ih =>
      let I_lt := I.filter (round · < k); let I_eq := I.filter (fun i ↦ ¬ round i < k)
      have hI_card : I_lt.card + I_eq.card = I.card := Finset.card_filter_add_card_filter_not _
      have hI_eq_r i (hi : i ∈ I_eq) : round i = k := by
        have := hI i (Finset.mem_filter.mp hi).1; have := (Finset.mem_filter.mp hi).2; omega
      let B_lt := f ⁻¹' A ∩ g ⁻¹' Set.pi (I_lt : Set ι) (fun i ↦ {T i})
      have hB_lt_m : MeasurableSet[fil k] B_lt :=
        ((le_sup_left : MeasurableSpace.comap f inferInstance ≤ fil k) _ ⟨A, hA, rfl⟩).inter <| by
          rw [show g ⁻¹' Set.pi (I_lt : Set ι) (fun i ↦ {T i}) =
            ⋂ i ∈ I_lt, {ω | g ω i = T i} by ext; simp]
          exact Finset.measurableSet_biInter _ fun i hi ↦
            hg_fil k i (Finset.mem_filter.mp hi).2 (T i)
      have h_split : f ⁻¹' A ∩ g ⁻¹' Set.pi (I : Set ι) (fun i ↦ {T i}) =
          ⋃ s : σ, (B_lt ∩ {ω | state k ω = s}) ∩ (⋂ i ∈ I_eq, {ω | base (pick s i) ω = T i}) := by
        ext ω; simp only [B_lt, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
          Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, I_lt, I_eq,
          Finset.mem_filter]
        exact ⟨fun ⟨hfA, hgI⟩ ↦ ⟨state k ω, ⟨⟨hfA, fun i ⟨hi, _⟩ ↦ hgI i hi⟩, rfl⟩,
            fun i hi ↦ by simpa [g, hI_eq_r i (Finset.mem_filter.mpr hi)] using hgI i hi.1⟩,
          fun ⟨s, ⟨⟨hfA, hlt⟩, hs⟩, heq⟩ ↦ ⟨hfA, fun i hi ↦
            if hlt' : round i < k then hlt i ⟨hi, hlt'⟩
            else by
              simpa [g, hI_eq_r i (Finset.mem_filter.mpr ⟨hi, hlt'⟩), hs] using heq i ⟨hi, hlt'⟩⟩⟩
      let T_k : Set β := {b | roundOf b < k}; let S_k : Set β := {b | roundOf b = k}
      have hind_pf : IndepFun (fun ω ↦ (f ω, fun (b : T_k) ↦ base b.1 ω))
          (fun ω (b : S_k) ↦ base b.1 ω) P :=
        indepFun_prod_of_indepFun hmf (measurable_pi_iff.2 fun b ↦ hbase_m b.1)
          (measurable_pi_iff.2 fun b ↦ hbase_m b.1)
          (hf_base.comp measurable_id ((measurable_pi_iff.2 fun (b : T_k) ↦
            measurable_pi_apply b.1).prodMk
              (measurable_pi_iff.2 fun (b : S_k) ↦ measurable_pi_apply b.1)))
          (hbase_i.indepFun_set T_k S_k (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
            simp only [T_k, S_k, Set.mem_ofPred_eq] at h1 h2; omega) hbase_m)
      have hpast_le : fil k ≤ MeasurableSpace.comap
          (fun ω ↦ (f ω, fun (b : T_k) ↦ base b.1 ω)) inferInstance := by
        rw [show (inferInstance : MeasurableSpace (α × (T_k → Bool))) =
            MeasurableSpace.prod inferInstance inferInstance from rfl, MeasurableSpace.comap_prodMk]
        refine sup_le le_sup_left (le_sup_of_le_right (iSup_le fun b ↦ ?_))
        rw [show base b.1 = (fun φ : T_k → Bool ↦ φ b) ∘ (fun ω (b' : T_k) ↦ base b'.1 ω) from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply b).comap_le
      rw [h_split, measure_iUnion (f := fun s ↦ (B_lt ∩ {ω | state k ω = s}) ∩
            ⋂ i ∈ I_eq, {ω | base (pick s i) ω = T i})
          (fun s₁ s₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.symm.trans h2.1.2))
          (fun s ↦ (hfil_le k _ (hB_lt_m.inter (hstate_m k s))).inter
            (Finset.measurableSet_biInter _ fun i _ ↦ hbase_m _ (MeasurableSet.singleton _)))]
      have hterm_s (s : σ) :
          P ((B_lt ∩ {ω | state k ω = s}) ∩ (⋂ i ∈ I_eq, {ω | base (pick s i) ω = T i})) =
            P (B_lt ∩ {ω | state k ω = s}) * (1 / 2 : ℝ≥0∞) ^ I_eq.card := by
        have hind_ind :
            Indep (fil k) (MeasurableSpace.comap (fun ω (b : S_k) ↦ base b.1 ω) inferInstance) P :=
          indep_of_indep_of_le hind_pf hpast_le le_rfl
        have hI_eq_m :
            MeasurableSet[MeasurableSpace.comap (fun ω (b : S_k) ↦ base b.1 ω) inferInstance]
              (⋂ i ∈ I_eq, {ω | base (pick s i) ω = T i}) :=
          Finset.measurableSet_biInter _ fun i hi ↦
            ⟨(fun φ : S_k → Bool ↦ φ ⟨pick s i, by simp [S_k, hround s i, hI_eq_r i hi]⟩) ⁻¹'
              {T i}, (measurable_pi_apply _) (MeasurableSet.singleton _), rfl⟩
        rw [(hind_ind.indepSet_of_measurableSet (hB_lt_m.inter (hstate_m k s))
          hI_eq_m).measure_inter_eq_mul]
        congr 1
        rw [show (⋂ i ∈ I_eq, {ω | base (pick s i) ω = T i}) =
            ⋂ i ∈ I_eq, base (pick s i) ⁻¹' {T i} from rfl,
          iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hbase_i.precomp (hinj s)) I_eq
            (fun _ _ ↦ MeasurableSet.singleton _),
          Finset.prod_congr rfl fun i _ ↦ show P (base (pick s i) ⁻¹' {T i}) = 1 / 2 from
            measure_eq_half (hbase_m _) (hbase_f _) _,
          Finset.prod_const]
      simp_rw [hterm_s, ENNReal.tsum_mul_right]
      rw [← measure_iUnion (f := fun s ↦ B_lt ∩ {ω | state k ω = s})
            (fun s₁ s₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2))
            (fun s ↦ hfil_le k _ (hB_lt_m.inter (hstate_m k s))),
        show (⋃ s : σ, B_lt ∩ {ω | state k ω = s}) = B_lt by ext; simp,
        ih A I_lt T hA fun i hi ↦ (Finset.mem_filter.mp hi).2, mul_assoc, ← pow_add, hI_card]
  exact ⟨hmg, indepFun_and_fair_of_box hmf hmg fun A I T hA ↦
    hbox_k (I.sup round + 1) A I T hA fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup hi)⟩

private noncomputable def adaptiveRun {V T Ω β : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ t ω, (M t ω).IsMatching) (base : β → Ω → Bool)
    (coord : ℕ → TokenConfig V T → Sym2 V → ℕ → β) (cfg₀ : TokenConfig V T) :
    ℕ → Ω → TokenConfig V T
  | 0, _ => cfg₀
  | r + 1, ω => let prev := adaptiveRun M hM base coord cfg₀ r ω
    hsStep (M (r + 1) ω) (hM (r + 1) ω) (fun e h ↦ base (coord (r + 1) prev e h) ω) prev

private lemma measurableSet_pastFil_adaptiveRun {V T Ω β : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ t ω, (M t ω).IsMatching) (base : β → Ω → Bool) (roundOf : β → ℕ)
    (coord : ℕ → TokenConfig V T → Sym2 V → ℕ → β) (hcr : ∀ r c e h, roundOf (coord r c e h) = r)
    (cfg₀ : TokenConfig V T) (r : ℕ) (cfg' : TokenConfig V T) :
    MeasurableSet[MeasurableSpace.comap (fun ω s ↦ M s ω) inferInstance ⊔
      ⨆ (b : {b : β // roundOf b < r + 1}), MeasurableSpace.comap (base b.1) inferInstance]
      {ω | adaptiveRun M hM base coord cfg₀ r ω = cfg'} := by
  classical
  have : Countable (TokenConfig V T) := countable_tokenConfig
  have : Finite {m : Subgraph G // m.IsMatching} := inferInstance
  induction r generalizing cfg' with
  | zero => by_cases h : cfg₀ = cfg' <;> simp [adaptiveRun, h]
  | succ r ih =>
    rw [show {ω | adaptiveRun M hM base coord cfg₀ (r + 1) ω = cfg'} =
        ⋃ (c : TokenConfig V T) (m : {m : Subgraph G // m.IsMatching}),
          {ω | adaptiveRun M hM base coord cfg₀ r ω = c} ∩ {ω | M (r + 1) ω = m.1} ∩
            {ω | hsStep m.1 m.2 (fun e h ↦ base (coord (r + 1) c e h) ω) c = cfg'} by
      ext ω
      simp only [adaptiveRun, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
      exact ⟨fun h ↦ ⟨_, M (r + 1) ω, hM (r + 1) ω, ⟨rfl, rfl⟩, h⟩,
        fun ⟨c, m, hm, ⟨hc, hm_eq⟩, hst⟩ ↦ by simpa [hc, hm_eq] using hst⟩]
    refine MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun m ↦ ?_
    have hm_mono : MeasurableSpace.comap (fun ω s ↦ M s ω) inferInstance ⊔
          ⨆ (b : {b : β // roundOf b < r + 1}), MeasurableSpace.comap (base b.1) inferInstance ≤
        MeasurableSpace.comap (fun ω s ↦ M s ω) inferInstance ⊔
          ⨆ (b : {b : β // roundOf b < r + 2}), MeasurableSpace.comap (base b.1) inferInstance :=
      sup_le le_sup_left (le_sup_of_le_right (iSup_le fun b ↦ le_iSup_of_le ⟨b.1, by omega⟩ le_rfl))
    have hMle : MeasurableSpace.comap (fun ω s ↦ M s ω) inferInstance ≤
        MeasurableSpace.comap (fun ω s ↦ M s ω) inferInstance ⊔
          ⨆ (b : {b : β // roundOf b < r + 2}), MeasurableSpace.comap (base b.1) inferInstance :=
      le_sup_left
    exact ((hm_mono _ (ih c)).inter (hMle _ ⟨(fun mf : ℕ → Subgraph G ↦ mf (r + 1)) ⁻¹' {m.1},
      (measurable_pi_apply (r + 1)) (MeasurableSet.singleton m.1), rfl⟩)).inter <|
      measurableSet_hsStep_of_coins m.1 m.2 c cfg' fun e h _ b ↦ (le_sup_of_le_right (le_iSup
        (fun b' : {b' : β // roundOf b' < r + 2} ↦ MeasurableSpace.comap (base b'.1) inferInstance)
        ⟨coord (r + 1) c e h, by rw [hcr]; omega⟩)) _ ⟨{b}, trivial, rfl⟩

/-- Per-round per-edge binary coins `coupledStandardCoins` induced by `hsRun` via `hsExcessCoin`. -/
noncomputable def coupledStandardCoins {V T Ω : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ t ω, (M t ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) : ℕ → Sym2 V → Ω → Bool
  | 0, e, ω => coins 0 e 0 ω
  | t' + 1, e, ω => hsExcessCoin (fun e' h ↦ coins (t' + 1) e' h ω)
      (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e' h ↦ coins s e' h ω) cfg₀ t') e

/-- Definitional unfolding of `coupledStandardCoins` at round `t + 1`. -/
theorem coupledStandardCoins_succ {V T Ω : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ t ω, (M t ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (t : ℕ) (e : Sym2 V)
    (ω : Ω) : coupledStandardCoins M hM coins cfg₀ (t + 1) e ω =
      hsExcessCoin (fun e' h ↦ coins (t + 1) e' h ω)
        (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e' h ↦ coins s e' h ω) cfg₀ t) e := by rfl

/-- Pointwise load coupling between `hsRun` and `standardRun` via `coupledStandardCoins`. -/
theorem hsRun_load_eq_standardRun_coupled {V T Ω : Type*} [Fintype T] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (hM : ∀ t ω, (M t ω).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    (ω : Ω) (t : ℕ) :
    (hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t).load =
      standardRun (fun s ↦ M s ω) (fun s ↦ hM s ω)
        (fun s e ↦ coupledStandardCoins M hM coins cfg₀ s e ω) cfg₀.load t := by
  induction t with | zero => simp [hsRun_zero, standardRun_zero] | succ t ih =>
    rw [hsRun_succ, standardRun_succ,
      hsStep_load_eq_standardStep _ _ _ (hsRun_preserves_isValidConfig _ _ _ hvalid t), ih]; rfl

/-- `coupledStandardCoins` forms a fair standard coin process. -/
theorem isFairStandardCoinProcess_coupled {V T Ω : Type*} [Finite V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ t ω, (M t ω).IsMatching) (hmM : ∀ t, Measurable (M t))
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T)
    {P : Measure Ω} (hc : IsFairCoinProcess M coins P) :
    IsFairStandardCoinProcess M (coupledStandardCoins M hM coins cfg₀) P := by
  classical
  obtain ⟨hcm, hcf, hci, hcM⟩ := (isFairCoinProcess_iff M coins P).mp hc
  have := hci.isProbabilityMeasure; have : Countable (TokenConfig V T) := countable_tokenConfig
  let base : (ℕ × Sym2 V × ℕ) → Ω → Bool := fun p ω ↦ coins p.1 p.2.1 p.2.2 ω
  let state : ℕ → Ω → TokenConfig V T := fun k ω ↦ match k with
    | 0 => cfg₀ | r + 1 => hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ r
  let pick (c : TokenConfig V T) (p : ℕ × Sym2 V) : ℕ × Sym2 V × ℕ :=
    if p.1 = 0 then (0, p.2, 0) else (p.1, p.2, hsExcessH c p.2)
  have har_eq r ω : adaptiveRun M hM base (fun s _ e h ↦ (s, e, h)) cfg₀ r ω =
      hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ r := by
    induction r with | zero => simp [adaptiveRun, hsRun_zero] | succ r ih =>
      simp only [adaptiveRun, hsRun_succ, ih, base]
  have hstate_m k s : MeasurableSet[MeasurableSpace.comap (fun ω t ↦ M t ω) inferInstance ⊔
      ⨆ (b : {b : ℕ × Sym2 V × ℕ // b.1 < k}), MeasurableSpace.comap (base b.1) inferInstance]
      {ω | state k ω = s} := by
    cases k with
    | zero => by_cases h : cfg₀ = s <;> simp [state, h]
    | succ r =>
      simpa only [state, har_eq r] using measurableSet_pastFil_adaptiveRun M hM base Prod.fst
        (fun s _ e h ↦ (s, e, h)) (fun _ _ _ _ ↦ rfl) cfg₀ r s
  have hinj (c) : Function.Injective (pick c) := fun ⟨t₁, e₁⟩ ⟨t₂, e₂⟩ h ↦ by
    rcases t₁ with _ | t₁ <;> rcases t₂ with _ | t₂ <;>
      simp only [pick, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Prod.mk.injEq,
        Nat.succ.injEq] at h
    · exact Prod.ext rfl h.2.1
    · cases h.1
    · cases h.1
    · exact Prod.ext (congrArg Nat.succ h.1) h.2.1
  have hcM' : IndepFun (fun ω t ↦ M t ω) (fun ω (p : ℕ × Sym2 V × ℕ) ↦ base p ω) P :=
    hcM.comp (φ := id)
      (ψ := fun (f : ℕ → Sym2 V → ℕ → Bool) (p : ℕ × Sym2 V × ℕ) ↦ f p.1 p.2.1 p.2.2)
      measurable_id (measurable_pi_iff.2 fun (p : ℕ × Sym2 V × ℕ) ↦
        (measurable_pi_apply p.2.2).comp
          ((measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)))
  have hg := fair_adaptive_process (measurable_pi_iff.2 hmM) (fun p ↦ hcm p.1 p.2.1 p.2.2)
    (fun p ↦ hcf p.1 p.2.1 p.2.2) hci hcM' Prod.fst Prod.fst state pick hstate_m
    (fun c ⟨t, e⟩ ↦ by cases t <;> rfl) hinj
  have h_eq t e : coupledStandardCoins M hM coins cfg₀ t e =
      fun ω ↦ base (pick (state t ω) (t, e)) ω := by
    ext ω; cases t with | zero => rfl | succ t =>
      refine Sym2.inductionOn e fun u v ↦ ?_
      simp [coupledStandardCoins_succ, hsExcessCoin_mk, hsExcessH, pick, state, base]
  have h_eq_fn : (fun ω t e ↦ coupledStandardCoins M hM coins cfg₀ t e ω) =
      (fun (φ : ℕ × Sym2 V → Bool) t e ↦ φ (t, e)) ∘
        (fun ω p ↦ base (pick (state p.1 ω) p) ω) := by
    ext ω t e; exact congrFun (h_eq t e) ω
  exact (isFairStandardCoinProcess_iff _ _ _).mpr
    ⟨fun t e ↦ by simpa only [h_eq t e] using hg.1 (t, e),
    fun t e ↦ by simpa only [h_eq t e] using hg.2.1 (t, e),
    by simpa only [h_eq] using hg.2.2.1,
    by rw [h_eq_fn]; exact hg.2.2.2.comp measurable_id (measurable_pi_iff.2 fun t ↦
      measurable_pi_iff.2 fun e ↦ measurable_pi_apply (t, e))⟩

/-- Product-space coupling constructing a fair height-sensitive coin family `coins` on
`Ω × (ℕ × Sym2 V × ℕ → Bool)` whose `hsRun` load vector matches `standardRun` pointwise. -/
theorem exists_hsRun_load_eq_standardRun_prod {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (M : ℕ → Ω → Subgraph G) (hM : ∀ t ω, (M t ω).IsMatching) (hmM : ∀ t, Measurable (M t))
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs : IsFairStandardCoinProcess M sCoins P) (x₀ : V → ℕ) :
    ∃ coins : ℕ → Sym2 V → ℕ → (Ω × (ℕ × Sym2 V × ℕ → Bool)) → Bool,
      IsFairCoinProcess (fun t p ↦ M t p.1) coins (P.prod (fairCoinPi V)) ∧
      ∀ (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) (t : ℕ),
        (hsRun (fun s ↦ M s p.1) (fun s ↦ hM s p.1) (fun s e h ↦ coins s e h p)
          (canonicalInitConfig x₀) t).load =
        standardRun (fun s ↦ M s p.1) (fun s ↦ hM s p.1) (fun s e ↦ sCoins s e p.1) x₀ t := by
  classical
  obtain ⟨hsm, hsf, hsi, hsM⟩ := (isFairStandardCoinProcess_iff M sCoins P).mp hs
  let μ : Measure (Ω × (ℕ × Sym2 V × ℕ → Bool)) := P.prod (fairCoinPi V)
  let β := (ℕ × Sym2 V) ⊕ (ℕ × Sym2 V × ℕ)
  let base : β → (Ω × (ℕ × Sym2 V × ℕ → Bool)) → Bool :=
    Sum.elim (fun q p ↦ sCoins q.1 q.2 p.1) (fun q p ↦ p.2 q)
  let roundOf : β → ℕ := Sum.elim Prod.fst Prod.fst
  let coord r (c : TokenConfig V (Σ u : V, Fin (x₀ u))) e h : β :=
    if h = hsExcessH c e then Sum.inl (r, e) else Sum.inr (r, e, h)
  let cfg₀ := canonicalInitConfig x₀
  let arun := adaptiveRun (fun t p ↦ M t p.1) (fun t p ↦ hM t p.1) base coord cfg₀
  let state k p := match k with | 0 => cfg₀ | r + 1 => arun r p
  let pick c (q : ℕ × Sym2 V × ℕ) : β := if q.1 = 0 then Sum.inr q else coord q.1 c q.2.1 q.2.2
  let coins t e h p := base (pick (state t p) (t, e, h)) p
  have hbase_m b : Measurable (base b) := match b with
    | Sum.inl (q : ℕ × Sym2 V) => (hsm q.1 q.2).comp measurable_fst
    | Sum.inr (q : ℕ × Sym2 V × ℕ) => (measurable_pi_apply q).comp measurable_snd
  have hm_f : Measurable (fun p : Ω × (ℕ × Sym2 V × ℕ → Bool) ↦ fun t ↦ M t p.1) :=
    measurable_pi_iff.2 fun t ↦ (hmM t).comp measurable_fst
  have hi_X₁ : iIndepFun
      (fun (q : ℕ × Sym2 V) (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) ↦ sCoins q.1 q.2 p.1) μ :=
    iIndepFun_comp_mp measurePreserving_fst (fun q ↦ hsm q.1 q.2) hsi
  have hi_X₂ : iIndepFun (fun (q : ℕ × Sym2 V × ℕ) (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) ↦ p.2 q) μ :=
    iIndepFun_comp_mp measurePreserving_snd (fun q ↦ measurable_pi_apply q)
      (iIndepFun_infinitePi fun _ ↦ measurable_id)
  have hbase_f b : μ.real {p | base b p = true} = 1 / 2 := match b with
    | Sum.inl (q : ℕ × Sym2 V) => by
      change μ.real (Prod.fst ⁻¹' {ω | sCoins q.1 q.2 ω = true}) = 1 / 2
      rw [Measure.real_def, show Prod.fst ⁻¹' {ω | sCoins q.1 q.2 ω = true} =
          {ω | sCoins q.1 q.2 ω = true} ×ˢ Set.univ by ext ⟨a, b⟩; simp,
        Measure.prod_prod, measure_univ, mul_one, ← Measure.real_def]; exact hsf q.1 q.2
    | Sum.inr (q : ℕ × Sym2 V × ℕ) => by
      change μ.real (Prod.snd ⁻¹' {ξ | ξ q = true}) = 1 / 2
      rw [Measure.real_def, show Prod.snd ⁻¹' {ξ : ℕ × Sym2 V × ℕ → Bool | ξ q = true} =
          Set.univ ×ˢ {ξ | ξ q = true} by ext ⟨a, b⟩; simp, Measure.prod_prod, measure_univ,
        one_mul, show {ξ : ℕ × Sym2 V × ℕ → Bool | ξ q = true} =
          (fun ξ : ℕ × Sym2 V × ℕ → Bool ↦ ξ q) ⁻¹' {true} from rfl,
        ← Measure.map_apply (measurable_pi_apply q) (MeasurableSet.singleton true),
        fairCoinPi_def, Measure.infinitePi_map_eval, fairCoinHalf_singleton, ENNReal.toReal_inv]
      norm_num
  have h12 : IndepFun (fun (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) (q : ℕ × Sym2 V) ↦ sCoins q.1 q.2 p.1)
      (fun p (q : ℕ × Sym2 V × ℕ) ↦ p.2 q) μ :=
    indepFun_prod (ν := fairCoinPi V) (measurable_pi_iff.2 fun (q : ℕ × Sym2 V) ↦ hsm q.1 q.2)
      measurable_id
  have hbase_i : iIndepFun base μ :=
    iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun I {sets} hS ↦ by
      set I₁ := I.preimage Sum.inl Sum.inl_injective.injOn
      set I₂ := I.preimage Sum.inr Sum.inr_injective.injOn
      have hu : I₁.image Sum.inl ∪ I₂.image Sum.inr = I := by ext x; cases x <;> simp [I₁, I₂]
      have hd : Disjoint (I₁.image Sum.inl) (I₂.image Sum.inr) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hsplit : (⋂ b ∈ I, base b ⁻¹' sets b) =
          ((fun p (q : ℕ × Sym2 V) ↦ sCoins q.1 q.2 p.1) ⁻¹'
              ⋂ q ∈ I₁, Function.eval q ⁻¹' sets (Sum.inl q)) ∩
            ((fun p (q : ℕ × Sym2 V × ℕ) ↦ p.2 q) ⁻¹'
              ⋂ q ∈ I₂, Function.eval q ⁻¹' sets (Sum.inr q)) := by
        ext p; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, I₁, I₂,
          Finset.mem_preimage]
        exact ⟨fun h ↦ ⟨fun q hq ↦ h _ hq, fun q hq ↦ h _ hq⟩,
          fun ⟨h1, h2⟩ b hb ↦ by cases b <;> [exact h1 _ hb; exact h2 _ hb]⟩
      rw [hsplit, h12.measure_inter_preimage_eq_mul _ _
          (Finset.measurableSet_biInter _ fun q hq ↦
            (measurable_pi_apply q) (hS _ (Finset.mem_preimage.mp hq)))
          (Finset.measurableSet_biInter _ fun q hq ↦
            (measurable_pi_apply q) (hS _ (Finset.mem_preimage.mp hq))),
        Set.preimage_iInter₂, Set.preimage_iInter₂]
      change μ (⋂ q ∈ I₁, (fun p ↦ sCoins q.1 q.2 p.1) ⁻¹' sets (Sum.inl q)) *
          μ (⋂ q ∈ I₂, (fun p ↦ p.2 q) ⁻¹' sets (Sum.inr q)) = _
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi_X₁ I₁
          (fun q hq ↦ hS _ (Finset.mem_preimage.mp hq)),
        iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi_X₂ I₂
          (fun q hq ↦ hS _ (Finset.mem_preimage.mp hq)),
        ← hu, Finset.prod_union hd, Finset.prod_image Sum.inl_injective.injOn,
        Finset.prod_image Sum.inr_injective.injOn]; rfl
  have hf_base : IndepFun (fun p t ↦ M t p.1) (fun p b ↦ base b p) μ := by
    have hcomp := (indepFun_prod_of_indepFun
      (measurable_pi_iff.2 fun (q : ℕ × Sym2 V × ℕ) ↦ (measurable_pi_apply q).comp measurable_snd)
      (measurable_pi_iff.2 fun (q : ℕ × Sym2 V) ↦ (hsm q.1 q.2).comp measurable_fst) hm_f
      ((indepFun_prod (ν := fairCoinPi V) ((measurable_pi_iff.2 fun (q : ℕ × Sym2 V) ↦
        hsm q.1 q.2).prodMk (measurable_pi_iff.2 hmM)) measurable_id).symm)
      (indepFun_comp_mp (μ := μ) measurePreserving_fst
        (measurable_pi_iff.2 fun (q : ℕ × Sym2 V) ↦ hsm q.1 q.2) (measurable_pi_iff.2 hmM)
        (hsM.comp (φ := id) (ψ := fun (f : ℕ → Sym2 V → Bool) (q : ℕ × Sym2 V) ↦ f q.1 q.2)
          measurable_id (measurable_pi_iff.2 fun (q : ℕ × Sym2 V) ↦
            (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))).symm)).symm.comp
      measurable_id (ψ := fun (z : (ℕ × Sym2 V × ℕ → Bool) × (ℕ × Sym2 V → Bool)) (b : β) ↦
        Sum.elim (fun q ↦ z.2 q) (fun q ↦ z.1 q) b)
      (measurable_pi_iff.2 fun b ↦ match b with
        | Sum.inl (q : ℕ × Sym2 V) => (measurable_pi_apply q).comp measurable_snd
        | Sum.inr (q : ℕ × Sym2 V × ℕ) => (measurable_pi_apply q).comp measurable_fst)
    have hl : (id ∘ fun (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) t ↦ M t p.1) =
        fun p t ↦ M t p.1 := rfl
    have hr : (fun z (b : β) ↦ Sum.elim (fun q ↦ z.2 q) (fun q ↦ z.1 q) b) ∘
          (fun (ω : Ω × (ℕ × Sym2 V × ℕ → Bool)) ↦
            (fun q ↦ ((fun f ↦ f q) ∘ Prod.snd) ω, fun q ↦ (sCoins q.1 q.2 ∘ Prod.fst) ω)) =
        fun p b ↦ base b p := by
      ext p b; cases b <;> rfl
    simpa only [hl, hr] using hcomp
  have : Countable (TokenConfig V (Σ u : V, Fin (x₀ u))) := countable_tokenConfig
  have hstate_m k s : MeasurableSet[MeasurableSpace.comap (fun p t ↦ M t p.1) inferInstance ⊔
      ⨆ (b : {b : β // roundOf b < k}), MeasurableSpace.comap (base b.1) inferInstance]
      {p | state k p = s} := by
    cases k with
    | zero => by_cases h : cfg₀ = s <;> simp [state, h]
    | succ r =>
      exact measurableSet_pastFil_adaptiveRun (fun t p ↦ M t p.1) (fun t p ↦ hM t p.1)
        base roundOf coord (fun s _ e h ↦ by simp only [coord]; split_ifs <;> rfl) cfg₀ r s
  have hinj c : Function.Injective (pick c) := fun ⟨t₁, e₁, h₁⟩ ⟨t₂, e₂, h₂⟩ heq ↦ by
    rcases t₁ with _ | t₁ <;> rcases t₂ with _ | t₂ <;>
      simp only [pick, coord, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heq
    · cases heq; rfl
    · split_ifs at heq; cases heq
    · split_ifs at heq; cases heq
    · split_ifs at heq with ha hb <;> cases heq
      · exact Prod.ext rfl (Prod.ext rfl (ha.trans hb.symm))
      · rfl
  have hg := fair_adaptive_process hm_f hbase_m hbase_f hbase_i hf_base roundOf Prod.fst state pick
    hstate_m (fun c ⟨t, e, h⟩ ↦ by cases t with
      | zero => rfl
      | succ t => dsimp only [pick, coord]; split_ifs <;> rfl) hinj
  have har_hs p t :
      arun t p = hsRun (fun s ↦ M s p.1) (fun s ↦ hM s p.1) (fun s e h ↦ coins s e h p) cfg₀ t := by
    induction t with | zero => simp [arun, adaptiveRun, hsRun_zero] | succ t ih =>
      simp only [arun, adaptiveRun, hsRun_succ, ih, coins, pick, state, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
  refine ⟨coins, (isFairCoinProcess_iff _ _ _).mpr ⟨fun t e h ↦ hg.1 (t, e, h),
    fun t e h ↦ hg.2.1 (t, e, h), hg.2.2.1, ?_⟩, fun p t ↦ ?_⟩
  · have hcomp := hg.2.2.2.comp measurable_id (measurable_pi_iff.2 fun t ↦
      measurable_pi_iff.2 fun e ↦ measurable_pi_iff.2 fun h ↦ measurable_pi_apply (t, e, h))
    exact hcomp
  · induction t with
    | zero => simp only [hsRun_zero, standardRun_zero]; ext u; exact canonicalInitConfig_load x₀ u
    | succ t ih =>
      rw [hsRun_succ, standardRun_succ, hsStep_load_eq_standardStep _ _ _
        (hsRun_preserves_isValidConfig _ _ _ (isValidConfig_canonicalInitConfig x₀) t)]
      have hc : hsExcessCoin (fun e h ↦ coins (t + 1) e h p)
          (hsRun (fun s ↦ M s p.1) (fun s ↦ hM s p.1) (fun s e h ↦ coins s e h p) cfg₀ t) =
          fun e ↦ sCoins (t + 1) e p.1 := by
        ext e; refine Sym2.inductionOn e fun u v ↦ ?_
        rw [hsExcessCoin_mk]; simp [coins, pick, state, har_hs p t, coord, hsExcessH, base]
      rw [hc, ih]

/-- Fixed-matching specialization of `exists_hsRun_load_eq_standardRun_prod`. -/
theorem exists_hsRun_load_eq_standardRun_prod_fixed {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (sCoins : ℕ → Sym2 V → Ω → Bool) {P : Measure Ω} [IsProbabilityMeasure P]
    (hs_meas : ∀ t e, Measurable (sCoins t e))
    (hs_fair : ∀ t e, P.real {ω | sCoins t e ω = true} = 1 / 2)
    (hs_ind : iIndepFun (fun p : ℕ × Sym2 V ↦ sCoins p.1 p.2) P) (x₀ : V → ℕ) :
    ∃ coins : ℕ → Sym2 V → ℕ → (Ω × (ℕ × Sym2 V × ℕ → Bool)) → Bool,
      (∀ t e h, Measurable (coins t e h)) ∧
      (∀ t e h, (P.prod (fairCoinPi V)).real {p | coins t e h p = true} = 1 / 2) ∧
      iIndepFun (fun q : ℕ × Sym2 V × ℕ ↦ coins q.1 q.2.1 q.2.2) (P.prod (fairCoinPi V)) ∧
      ∀ (p : Ω × (ℕ × Sym2 V × ℕ → Bool)) (t : ℕ),
        (hsRun M hM (fun s e h ↦ coins s e h p) (canonicalInitConfig x₀) t).load =
        standardRun M hM (fun s e ↦ sCoins s e p.1) x₀ t := by
  let _ : MeasurableSpace (Subgraph G) := ⊤
  obtain ⟨coins, hc, hload⟩ := exists_hsRun_load_eq_standardRun_prod (fun t _ ↦ M t)
    (fun t _ ↦ hM t) (fun _ ↦ measurable_const) sCoins
    ((isFairStandardCoinProcess_iff _ _ _).mpr
      ⟨hs_meas, hs_fair, hs_ind, indepFun_const_left _ _⟩) x₀
  obtain ⟨h1, h2, h3, _⟩ := (isFairCoinProcess_iff _ _ _).mp hc; exact ⟨coins, h1, h2, h3, hload⟩

end CouplingConstruction

end Papers.arxiv_2510_15473
