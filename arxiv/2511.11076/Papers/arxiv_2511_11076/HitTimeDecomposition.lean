module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.AlternativeConstruction

import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Strong Markov Hitting-Time Decomposition for Birth-and-Death CTRWs

Formalization of the hitting-time additivity and distributional decomposition for monotone
hitting sequences in Section 5.1 of Pilipenko and Tkachenko (`arXiv:2511.11076`):
* Strong Markov splitting of `canonicalCtrwHitTime z` at intermediate state `y`
  (`canonicalCtrwMeasure_map_hitTime_add_shift`).
* Convolution identity for independent coordinate hitting times along any monotone sequence
  (`map_sum_coord_hitTime_eq`).
* Distributional equality `θ_n + ... + θ_1 =^d σ_0` under `mathsf{P}_n`
  (`map_sum_downwardHitTime_eq`).

## Main declarations

* `map_sum_coord_hitTime_eq`: general distributional sum identity for independent hitting times.
* `map_sum_downwardHitTime_eq`: distributional identity between `∑_{k=1}^n θ_k` and `σ_0` under
  `canonicalCtrwMeasure (Measure.dirac n)`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex` (Section 5.1, lines 463–478).

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

private def withTopNatGetD (d : WithTop ℕ) : ℕ :=
  match d with | ⊤ => 0 | (n : ℕ) => n

private def shiftCtrw (m : ℕ) (ω : CanonicalCtrwSpace) : CanonicalCtrwSpace :=
  ((shift ℕ)^[m] ω.1, fun ik ↦ ω.2.1 (ik.1, m + ik.2), fun ik ↦ ω.2.2 (ik.1, m + ik.2))

private lemma measurable_shiftCtrw (m : ℕ) : Measurable (shiftCtrw m) :=
  ((measurable_shift_iterate m).comp measurable_fst).prodMk
    ((Measurable.of_eval fun ik ↦
        (measurable_pi_apply (ik.1, m + ik.2)).comp (measurable_fst.comp measurable_snd)).prodMk
      (Measurable.of_eval fun ik ↦
        (measurable_pi_apply (ik.1, m + ik.2)).comp (measurable_snd.comp measurable_snd)))

private lemma ctrwJumpTime_add_eq_shift (m r : ℕ) (ω : CanonicalCtrwSpace) :
    ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus (m + r) ω =
      ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω +
        ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus r (shiftCtrw m ω) := by
  simp_rw [ctrwJumpTime_def]
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ctrwStepDuration_def, canonicalChain_def, canonicalTauPlus_def, canonicalTauMinus_def,
    shiftCtrw, shift_iterate_apply]
  have h1 : m + j + 1 = m + (j + 1) := by omega
  have h2 : j + 1 + m = m + (j + 1) := by omega
  have h3 : j + m = m + j := by omega
  simp only [h1, h2, h3]

lemma isNearestNeighborPath_dist_le {u : ℕ → ℕ}
    (hnn : IsNearestNeighborPath u) {a b : ℕ} (hab : a ≤ b) :
    u b ≤ u a + (b - a) ∧ u a ≤ u b + (b - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rcases hnn k with hup | hdn <;> omega

lemma nearestNeighbor_intermediate {u : ℕ → ℕ}
    (hnn : ∀ k : ℕ, u (k + 1) = u k + 1 ∨ u (k + 1) + 1 = u k)
    {y z : ℕ} (hmid : (z ≤ y ∧ y ≤ u 0) ∨ (u 0 ≤ y ∧ y ≤ z)) {k : ℕ} (hk : u k = z) :
    ∃ j ≤ k, u j = y := by
  rcases eq_or_ne y z with rfl | hyz_ne
  · exact ⟨k, le_rfl, hk⟩
  have hside : ∀ r ≤ k,
      (z < y → y ≤ u r ∨ ∃ j ≤ r, u j = y) ∧ (y < z → u r ≤ y ∨ ∃ j ≤ r, u j = y) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨fun hzy ↦ ?_, fun hyz ↦ ?_⟩
      · rcases hmid with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inl h2
        · omega
      · rcases hmid with ⟨h1, _⟩ | ⟨h1, _⟩
        · omega
        · exact Or.inl h1
    | succ r ih =>
      intro hr; obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hr)
      rcases hnn r with hup | hdn
      · refine ⟨fun hzy ↦ ?_, fun hyz ↦ ?_⟩
        · by_cases hry : u (r + 1) = y
          · exact Or.inr ⟨r + 1, le_rfl, hry⟩
          · rcases ih1 hzy with hle | ⟨j, hjr, hj⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨j, hjr.trans (Nat.le_succ r), hj⟩
        · by_cases hry : u (r + 1) = y
          · exact Or.inr ⟨r + 1, le_rfl, hry⟩
          · rcases ih2 hyz with hle | ⟨j, hjr, hj⟩
            · by_cases hury : u r = y
              · exact Or.inr ⟨r, Nat.le_succ r, hury⟩
              · exact Or.inl (by omega)
            · exact Or.inr ⟨j, hjr.trans (Nat.le_succ r), hj⟩
      · refine ⟨fun hzy ↦ ?_, fun hyz ↦ ?_⟩
        · by_cases hry : u (r + 1) = y
          · exact Or.inr ⟨r + 1, le_rfl, hry⟩
          · rcases ih1 hzy with hle | ⟨j, hjr, hj⟩
            · by_cases hury : u r = y
              · exact Or.inr ⟨r, Nat.le_succ r, hury⟩
              · exact Or.inl (by omega)
            · exact Or.inr ⟨j, hjr.trans (Nat.le_succ r), hj⟩
        · by_cases hry : u (r + 1) = y
          · exact Or.inr ⟨r + 1, le_rfl, hry⟩
          · rcases ih2 hyz with hle | ⟨j, hjr, hj⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨j, hjr.trans (Nat.le_succ r), hj⟩
  obtain ⟨h1, h2⟩ := hside k le_rfl
  rcases hmid with ⟨hzy, _⟩ | ⟨_, hyz⟩
  · rcases h1 (lt_of_le_of_ne hzy hyz_ne.symm) with hle | hex
    · exact ⟨k, le_rfl, hk.trans (le_antisymm hzy (hk ▸ hle))⟩
    · exact hex
  · rcases h2 (lt_of_le_of_ne hyz hyz_ne) with hle | hex
    · exact ⟨k, le_rfl, hk.trans (le_antisymm (hk ▸ hle) hyz)⟩
    · exact hex

private lemma chainHitStep_eq_add_shift {x y z : ℕ}
    (hmid : (z ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ z)) {ω : CanonicalCtrwSpace}
    (hnn : IsNearestNeighborPath (fun k ↦ canonicalChain k ω)) (hx0 : ω.1 0 = x)
    {m : ℕ} (hm : hittingAfter (fun k (u : ℕ → ℕ) ↦ u k) {y} 0 ω.1 = (m : WithTop ℕ)) :
    chainHitStep canonicalChain z ω =
      (m : WithTop ℕ) + chainHitStep canonicalChain z (shiftCtrw m ω) := by
  classical
  subst hx0
  rw [isNearestNeighborPath_iff] at hnn
  simp only [canonicalChain_def] at hnn
  rw [chainHitStep_canonicalChain_eq_hittingAfter, chainHitStep_canonicalChain_eq_hittingAfter]
  have hnot_before : ∀ k < m, ω.1 k ≠ y := fun k hkm hky ↦ by
    have hle : hittingAfter (fun j (u : ℕ → ℕ) ↦ u j) {y} 0 ω.1 ≤ (k : WithTop ℕ) :=
      (hittingAfter_le_iff (u := fun j (u : ℕ → ℕ) ↦ u j) (ω := ω.1) (s := {y})
        (n := 0) (i := k)).mpr ⟨k, ⟨Nat.zero_le _, le_rfl⟩, hky⟩
    rw [hm, Nat.cast_le] at hle; omega
  have hcross : ∀ k : ℕ, ω.1 k = z → m ≤ k := fun k hkz ↦ by
    by_contra! hkm
    obtain ⟨j, hjk, hj⟩ := nearestNeighbor_intermediate hnn hmid hkz
    exact hnot_before j (lt_of_le_of_lt hjk hkm) hj
  dsimp only [shiftCtrw]; simp only [hittingAfter_def, shift_iterate_apply]
  by_cases h1 : ∃ j, 0 ≤ j ∧ ω.1 j ∈ ({z} : Set ℕ)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    have ⟨k, _, hk⟩ := h1
    have h2 : ∃ j, 0 ≤ j ∧ ω.1 (j + m) ∈ ({z} : Set ℕ) :=
      ⟨k - m, Nat.zero_le _, by
        simp only [mem_singleton_iff] at hk ⊢; rwa [Nat.sub_add_cancel (hcross k hk)]⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
    have hnat : sInf {i | 0 ≤ i ∧ ω.1 i ∈ ({z} : Set ℕ)} =
        m + sInf {j | 0 ≤ j ∧ ω.1 (j + m) ∈ ({z} : Set ℕ)} := by
      apply le_antisymm
      · rw [Nat.add_comm]
        have h2' : {j | 0 ≤ j ∧ ω.1 (j + m) ∈ ({z} : Set ℕ)}.Nonempty := h2
        exact Nat.sInf_le (s := {i | 0 ≤ i ∧ ω.1 i ∈ ({z} : Set ℕ)})
          ⟨Nat.zero_le _, (Nat.sInf_mem h2').2⟩
      · let s₁ : Set ℕ := {i | 0 ≤ i ∧ ω.1 i ∈ ({z} : Set ℕ)}
        let s₂ : Set ℕ := {j | 0 ≤ j ∧ ω.1 (j + m) ∈ ({z} : Set ℕ)}
        change m + sInf s₂ ≤ sInf s₁
        have h1' : s₁.Nonempty := h1
        have hmin := Nat.sInf_mem h1'
        have hm_le : m ≤ sInf s₁ := hcross _ hmin.2
        have hmem2 : sInf s₁ - m ∈ s₂ :=
          ⟨Nat.zero_le _, show ω.1 (sInf s₁ - m + m) ∈ ({z} : Set ℕ) by
            rw [Nat.sub_add_cancel hm_le]; exact hmin.2⟩
        have hle2 : sInf s₂ ≤ sInf s₁ - m := Nat.sInf_le hmem2
        omega
    exact congrArg (Nat.cast : ℕ → WithTop ℕ) hnat
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1]
    have h2 : ¬∃ j, 0 ≤ j ∧ ω.1 (j + m) ∈ ({z} : Set ℕ) :=
      fun ⟨j, _, hj⟩ ↦ h1 ⟨j + m, Nat.zero_le _, hj⟩
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]; simp

private lemma iIndepFun_finset_sum_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf_ind : iIndepFun f μ)
    (hf_meas : ∀ k, Measurable (f k)) {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    IndepFun (fun ω ↦ ∑ k ∈ S, f k ω) (f a) μ := by
  have h1 := hf_ind.indepFun_finset S {a} (Finset.disjoint_singleton_right.mpr ha) hf_meas
  have h2 := h1.comp (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
    (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ)))
  have heq : ((fun g : S → ℝ≥0∞ ↦ ∑ i : S, g i) ∘ fun ω (i : S) ↦ f i.1 ω) =
      fun ω ↦ ∑ k ∈ S, f k ω := funext fun ω ↦ Finset.sum_coe_sort S (fun k ↦ f k ω)
  rwa [heq] at h2

private lemma isProbabilityMeasure_map_of_measurable {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → Ω'} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma prod_map_swap_middle {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun q : (α₁ × α₂) × (β₁ × β₂) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let swap : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswap : Measurable swap := by fun_prop
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hswap (hA.prod hB), Measure.prod_apply ((hA.prod hB).preimage hswap),
    Measure.prod_prod, Measure.prod_apply hA, Measure.prod_apply hB]
  have hs1 : ∀ (a₁ : α₁) (a₂ : α₂),
      (ν₁.prod ν₂) (Prod.mk (a₁, a₂) ⁻¹' (swap ⁻¹' (A ×ˢ B))) =
      ν₁ (Prod.mk a₁ ⁻¹' A) * ν₂ (Prod.mk a₂ ⁻¹' B) := by
    intro a₁ a₂
    rw [Measure.prod_apply (((hA.prod hB).preimage hswap).preimage measurable_prodMk_left)]
    have hstep : ∀ b₁ : β₁,
        ν₂ (Prod.mk b₁ ⁻¹' (Prod.mk (a₁, a₂) ⁻¹' (swap ⁻¹' (A ×ˢ B)))) =
        (Prod.mk a₁ ⁻¹' A).indicator (fun _ ↦ ν₂ (Prod.mk a₂ ⁻¹' B)) b₁ := by
      intro b₁; by_cases hb : (a₁, b₁) ∈ A
      · rw [indicator_of_mem (show b₁ ∈ Prod.mk a₁ ⁻¹' A from hb)]
        congr 1; ext b₂; simp [swap, hb]
      · rw [indicator_of_notMem (show b₁ ∉ Prod.mk a₁ ⁻¹' A from hb)]
        have hemp : Prod.mk b₁ ⁻¹' (Prod.mk (a₁, a₂) ⁻¹' (swap ⁻¹' (A ×ˢ B))) = ∅ := by
          ext b₂; simp [swap, hb]
        rw [hemp, measure_empty]
    simp_rw [hstep]
    exact (lintegral_indicator_const (hA.preimage measurable_prodMk_left)
      (ν₂ (Prod.mk a₂ ⁻¹' B))).trans (mul_comm _ _)
  rw [lintegral_prod _
    (measurable_measure_prodMk_left ((hA.prod hB).preimage hswap)).aemeasurable]
  simp_rw [hs1, lintegral_const_mul _ (measurable_measure_prodMk_left hB),
    lintegral_mul_const _ (measurable_measure_prodMk_left hA)]

private lemma prod_map_pair_eq_prod_map_left {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f₁ : α₁ → β₁} {g₁ : α₁ → α₁} {f₂ : α₂ → β₂} {g₂ : α₂ → α₂}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h1 : μ₁.map (fun x ↦ (f₁ x, g₁ x)) = (μ₁.map f₁).prod μ₁)
    (h2 : μ₂.map (fun y ↦ (f₂ y, g₂ y)) = (μ₂.map f₂).prod μ₂) :
    (μ₁.prod μ₂).map (fun p : α₁ × α₂ ↦ ((f₁ p.1, f₂ p.2), (g₁ p.1, g₂ p.2))) =
      ((μ₁.prod μ₂).map (fun p : α₁ × α₂ ↦ (f₁ p.1, f₂ p.2))).prod (μ₁.prod μ₂) := by
  have := isProbabilityMeasure_map_of_measurable μ₁ hf₁
  have := isProbabilityMeasure_map_of_measurable μ₂ hf₂
  let swap : (β₁ × α₁) × (β₂ × α₂) → (β₁ × β₂) × (α₁ × α₂) :=
    fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hswap : Measurable swap := by fun_prop
  have h12 : (μ₁.prod μ₂).map (Prod.map (fun x ↦ (f₁ x, g₁ x)) (fun y ↦ (f₂ y, g₂ y))) =
      ((μ₁.map f₁).prod μ₁).prod ((μ₂.map f₂).prod μ₂) := by
    rw [← Measure.map_prod_map μ₁ μ₂ (hf₁.prodMk hg₁) (hf₂.prodMk hg₂), h1, h2]
  have hprod12 : (μ₁.prod μ₂).map (Prod.map f₁ f₂) = (μ₁.map f₁).prod (μ₂.map f₂) :=
    (Measure.map_prod_map μ₁ μ₂ hf₁ hf₂).symm
  change (μ₁.prod μ₂).map (swap ∘ Prod.map (fun x ↦ (f₁ x, g₁ x)) (fun y ↦ (f₂ y, g₂ y))) =
    ((μ₁.prod μ₂).map (Prod.map f₁ f₂)).prod (μ₁.prod μ₂)
  rw [← Measure.map_map hswap ((hf₁.prodMk hg₁).prodMap (hf₂.prodMk hg₂)), h12, hprod12]
  exact prod_map_swap_middle (μ₁.map f₁) μ₁ (μ₂.map f₂) μ₂

private lemma map_eq_restrict_add_dirac_top {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (htop : f =ᵐ[ν.restrict Sᶜ] fun _ ↦ (⊤ : ℝ≥0∞)) :
    ν.map f = (ν.restrict S).map f + ν Sᶜ • Measure.dirac ⊤ := by
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := ν) hS]
  rw [Measure.map_add _ _ hf, Measure.map_congr htop, Measure.map_const,
    Measure.restrict_apply_univ]

private lemma canonicalCtrwMeasure_map_hitTime_add_shift
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) {x y z : ℕ}
    (hmid : (z ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ z)) :
    (canonicalCtrwMeasure (Measure.dirac x) p μPlus μMinus).map (canonicalCtrwHitTime z) =
      ((canonicalCtrwMeasure (Measure.dirac x) p μPlus μMinus).map (canonicalCtrwHitTime y) |>.prod
        ((canonicalCtrwMeasure (Measure.dirac y) p μPlus μMinus).map (canonicalCtrwHitTime z))).map
        (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) := by
  classical
  have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
  have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
  let κ := birthDeathKernel p
  let PX (a : ℕ) := markovChainLaw (Measure.dirac a) κ
  let PW := (Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
    (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1)
  let P (a : ℕ) := canonicalCtrwMeasure (Measure.dirac a) p μPlus μMinus
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun k (u : ℕ → ℕ) ↦ u k) {y} 0
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  have hmap_eq (a b : ℕ) : (P a).map (canonicalCtrwHitTime b) =
      (P a).map (canonicalCtrwHitTimeMeas b) :=
    Measure.map_congr ((ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac a)).mono fun _ h ↦ h b)
  change (P x).map (canonicalCtrwHitTime z) =
    (((P x).map (canonicalCtrwHitTime y)).prod ((P y).map (canonicalCtrwHitTime z))).map
      (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2)
  rw [hmap_eq x z, hmap_eq x y, hmap_eq y z]
  let IsFirst (m : ℕ) (w : Fin (m + 1) → ℕ) : Prop :=
    (∀ i : Fin m, w i.castSucc ≠ y) ∧ w (Fin.last m) = y
  let Idx := Σ m : ℕ, {w : Fin (m + 1) → ℕ // IsFirst m w}
  have : Countable Idx := inferInstance
  let C : Idx → Set CanonicalCtrwSpace := fun idx ↦
    ((fun u (i : Fin (idx.1 + 1)) ↦ u i.1) ⁻¹' {idx.2.1}) ×ˢ Set.univ
  have hC_meas : ∀ idx : Idx, MeasurableSet (C idx) := fun idx ↦
    (MeasurableSet.of_discrete.preimage (by fun_prop)).prod MeasurableSet.univ
  have hC_tau : ∀ (idx : Idx) (ω : CanonicalCtrwSpace),
      ω ∈ C idx ↔ τ ω.1 = (idx.1 : WithTop ℕ) ∧ ∀ i : Fin (idx.1 + 1), ω.1 i.1 = idx.2.1 i := by
    intro ⟨m, ⟨w, hw1, hw2⟩⟩ ω
    refine ⟨fun hω ↦ ?_, fun ⟨_, hpre⟩ ↦ ⟨by ext i; exact hpre i, mem_univ _⟩⟩
    have hpre : ∀ i : Fin (m + 1), ω.1 i.1 = w i := fun i ↦ congrFun hω.1 i
    have hlast : ω.1 m = y := (hpre (Fin.last m)).trans hw2
    refine ⟨?_, hpre⟩; dsimp only [τ]; rw [hittingAfter_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨m, Nat.zero_le m, hlast⟩ hn]
    congr 1; apply le_antisymm
    · exact Nat.sInf_le ⟨Nat.zero_le m, hlast⟩
    · refine le_csInf ⟨m, Nat.zero_le m, hlast⟩ fun k hk ↦ ?_; by_contra! hkm
      exact hw1 ⟨k, hkm⟩ ((hpre ⟨k, Nat.lt_succ_of_lt hkm⟩).symm.trans hk.2)
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro idx₁ idx₂ hne; dsimp only [Function.onFun]
    rw [Set.disjoint_left]; intro ω hω₁ hω₂
    obtain ⟨htau₁, hpre₁⟩ := (hC_tau idx₁ ω).mp hω₁
    obtain ⟨htau₂, hpre₂⟩ := (hC_tau idx₂ ω).mp hω₂
    have hm : idx₁.1 = idx₂.1 := WithTop.coe_inj.mp (htau₁.symm.trans htau₂)
    rcases idx₁ with ⟨m₁, ⟨w₁, hw₁1, hw₁2⟩⟩; rcases idx₂ with ⟨m₂, ⟨w₂, hw₂1, hw₂2⟩⟩
    dsimp only at hm; subst hm
    apply hne; congr 1; apply Subtype.ext; ext i
    exact (hpre₁ i).symm.trans (hpre₂ i)
  let S_fin : Set CanonicalCtrwSpace := {ω | τ ω.1 ≠ ⊤}
  have hS_fin_meas : MeasurableSet S_fin :=
    (measurableSet_singleton (⊤ : WithTop ℕ)).preimage (hτ_meas.comp measurable_fst) |>.compl
  have hS_union : (⋃ idx : Idx, C idx) = S_fin := by
    ext ω; simp only [mem_iUnion, S_fin, mem_ofPred_eq, ne_eq]
    refine ⟨fun ⟨idx, hω⟩ ↦ by rw [((hC_tau idx ω).mp hω).1]; exact WithTop.coe_ne_top,
      fun hne ↦ ?_⟩
    cases hτw : τ ω.1 with
    | top => exact absurd hτw hne
    | coe m =>
      dsimp only [τ] at hτw
      obtain ⟨j₀, ⟨_, hj₀m⟩, hj₀y⟩ :=
        (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := ω.1) (s := {y})
          (n := 0) (i := m)).mp (by rw [hτw])
      have hym : ω.1 m = y := by
        have hle := (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := ω.1) (s := {y})
          (n := 0) (i := j₀)).mpr ⟨j₀, ⟨Nat.zero_le _, le_rfl⟩, hj₀y⟩
        rw [hτw] at hle; have : j₀ = m := by have := Nat.cast_le.mp hle; omega
        subst this; exact hj₀y
      have hw1 : ∀ i : Fin m, ω.1 i.castSucc ≠ y := fun i hi ↦ by
        have hle := (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := ω.1) (s := {y})
          (n := 0) (i := i.1)).mpr ⟨i.1, ⟨Nat.zero_le _, le_rfl⟩, hi⟩
        rw [hτw] at hle; exact absurd (Nat.cast_le.mp hle) (not_le_of_gt i.isLt)
      exact ⟨⟨m, ⟨fun i : Fin (m + 1) ↦ ω.1 i.1, hw1, hym⟩⟩, rfl, mem_univ _⟩
  have hC_law : ∀ idx : Idx,
      ((P x).restrict (C idx)).map
        (fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw idx.1 ω)) =
      (((P x).restrict (C idx)).map (canonicalCtrwHitTimeMeas y)).prod (P y) := by
    intro ⟨m, ⟨w, hw1, hw2⟩⟩
    let Cyl : Set (ℕ → ℕ) := (fun u (i : Fin (m + 1)) ↦ u i.1) ⁻¹' {w}
    have hCyl_meas : MeasurableSet Cyl := MeasurableSet.of_discrete.preimage (by fun_prop)
    have hPre : (P x).restrict (C ⟨m, ⟨w, hw1, hw2⟩⟩) = ((PX x).restrict Cyl).prod PW := by
      have hC_eq : C ⟨m, ⟨w, hw1, hw2⟩⟩ = Cyl ×ˢ univ := rfl
      rw [hC_eq]
      refine (Measure.ext_prod fun {A B} hA hB ↦ ?_).symm
      rw [Measure.prod_prod, Measure.restrict_apply hA, Measure.restrict_apply (hA.prod hB),
        Set.prod_inter_prod, Set.inter_univ]
      dsimp only [P, PX, PW]; rw [canonicalCtrwMeasure_def, Measure.prod_prod]
    let wExt (k : ℕ) : ℕ := if hk : k < m + 1 then w ⟨k, hk⟩ else y
    let jumpW (v : ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (∑ j ∈ Finset.range m,
        if wExt (j + 1) = wExt j + 1 then v.1 (wExt j, j) else v.2 (wExt j, j))
    have hjumpW_meas : Measurable jumpW :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
        (p := fun _ ↦ wExt (j + 1) = wExt j + 1) (MeasurableSet.const _)
        ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_snd))
    have hhit_eq : ∀ ω ∈ C ⟨m, ⟨w, hw1, hw2⟩⟩, canonicalCtrwHitTimeMeas y ω = jumpW ω.2 := by
      intro ω hω; obtain ⟨htau, hpre⟩ := (hC_tau ⟨m, ⟨w, hw1, hw2⟩⟩ ω).mp hω
      rw [canonicalCtrwHitTimeMeas_def]
      change (match τ ω.1 with | ⊤ => ⊤ | (k : ℕ) => _) = jumpW ω.2; rw [htau]
      simp only [jumpW, ctrwJumpTime_def, ctrwStepDuration_def, canonicalChain_def,
        canonicalTauPlus_def, canonicalTauMinus_def]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Finset.mem_range.mp hj
      have hwj : wExt j = ω.1 j := by
        simp only [wExt, Nat.lt_succ_of_lt hjm, ↓reduceDIte]
        exact (hpre ⟨j, Nat.lt_succ_of_lt hjm⟩).symm
      have hwj1 : wExt (j + 1) = ω.1 (j + 1) := by
        simp only [wExt, Nat.add_lt_add_right hjm 1, ↓reduceDIte]
        exact (hpre ⟨j + 1, Nat.add_lt_add_right hjm 1⟩).symm
      rw [hwj, hwj1]; split_ifs with h <;> simp [h]
    let e : ℕ × Fin m → ℕ × ℕ := fun ij ↦ (ij.1, ij.2.1)
    let g : ℕ × ℕ → ℕ × ℕ := fun ik ↦ (ik.1, m + ik.2)
    have hg : Function.Injective g := fun a b hab ↦ by
      simp only [g, Prod.mk.injEq] at hab; exact Prod.ext hab.1 (Nat.add_left_cancel hab.2)
    have heg : Disjoint (Set.range e) (Set.range g) := by
      rw [disjoint_left]; rintro _ ⟨ij, rfl⟩ ⟨ik, hik⟩
      simp only [e, g, Prod.mk.injEq] at hik; have := ij.2.2; omega
    let shiftW (v : ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)) :
        ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ) := (fun ik ↦ v.1 (g ik), fun ik ↦ v.2 (g ik))
    have hg_coord : Measurable fun f : (ℕ × ℕ) → ℝ ↦ fun ik : ℕ × ℕ ↦ f (g ik) :=
      measurable_pi_iff.mpr fun ik ↦ measurable_pi_apply (g ik)
    have he_coord : Measurable fun f : (ℕ × ℕ) → ℝ ↦ fun ij : ℕ × Fin m ↦ f (e ij) :=
      measurable_pi_iff.mpr fun ij ↦ measurable_pi_apply (e ij)
    have hshiftW_meas : Measurable shiftW :=
      (hg_coord.comp measurable_fst).prodMk (hg_coord.comp measurable_snd)
    have hPW_split : PW.map (fun v ↦ (jumpW v, shiftW v)) = (PW.map jumpW).prod PW := by
      let preW (v : ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)) :
          ((ℕ × Fin m) → ℝ) × ((ℕ × Fin m) → ℝ) := (fun ij ↦ v.1 (e ij), fun ij ↦ v.2 (e ij))
      let f_pre (ab : ((ℕ × Fin m) → ℝ) × ((ℕ × Fin m) → ℝ)) : ℝ≥0∞ :=
        ENNReal.ofReal (∑ j : Fin m,
          if wExt (j.1 + 1) = wExt j.1 + 1 then ab.1 (wExt j.1, j) else ab.2 (wExt j.1, j))
      have hpreW_meas : Measurable preW :=
        (he_coord.comp measurable_fst).prodMk (he_coord.comp measurable_snd)
      have hf_pre_meas : Measurable f_pre :=
        ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
          (p := fun _ ↦ wExt (j.1 + 1) = wExt j.1 + 1) (MeasurableSet.const _)
          ((measurable_pi_apply (wExt j.1, j)).comp measurable_fst)
          ((measurable_pi_apply (wExt j.1, j)).comp measurable_snd))
      have hpair_prod : PW.map (fun v ↦ (preW v, shiftW v)) = (PW.map preW).prod PW :=
        prod_map_pair_eq_prod_map_left he_coord hg_coord he_coord hg_coord
          (TauCeti.Probability.infinitePi_map_pair_comp (fun ik : ℕ × ℕ ↦ μPlus ik.1) hg heg)
          (TauCeti.Probability.infinitePi_map_pair_comp (fun ik : ℕ × ℕ ↦ μMinus ik.1) hg heg)
      have hf_jump : f_pre ∘ preW = jumpW := funext fun v ↦ by
        dsimp only [Function.comp_apply, f_pre, jumpW, preW, e]
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          if wExt (k + 1) = wExt k + 1 then v.1 (wExt k, k) else v.2 (wExt k, k))]
      have hcomp : (fun v ↦ (jumpW v, shiftW v)) =
          Prod.map f_pre id ∘ (fun v ↦ (preW v, shiftW v)) := funext fun v ↦ by
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        rw [← hf_jump]; rfl
      rw [hcomp, ← Measure.map_map (hf_pre_meas.prodMap measurable_id)
        (hpreW_meas.prodMk hshiftW_meas), hpair_prod,
        ← Measure.map_prod_map _ _ hf_pre_meas measurable_id,
        Measure.map_id, Measure.map_map hf_pre_meas hpreW_meas, hf_jump]
    have hPX_shift : ((PX x).restrict Cyl).map ((shift ℕ)^[m]) = PX x Cyl • PX y := by
      have hshift_eq := Measure.markovChainLaw_restrict_map_shift_iterate
        (Measure.dirac x) κ m (MeasurableSet.of_discrete (s := {w}))
      have hdirac : (((PX x).restrict Cyl).map fun u ↦ u m) = PX x Cyl • Measure.dirac y := by
        ext s hs; rw [Measure.map_apply (measurable_pi_apply m) hs,
          Measure.restrict_apply (hs.preimage (measurable_pi_apply m)), smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hs]
        by_cases hy : y ∈ s
        · rw [indicator_of_mem hy, Pi.one_apply, mul_one]; congr 1; ext u
          simp only [mem_inter_iff, mem_preimage, Cyl, mem_singleton_iff]
          refine ⟨fun h ↦ h.2, fun hu ↦ ⟨?_, hu⟩⟩
          have := congrFun hu (Fin.last m); rw [hw2] at this; exact this ▸ hy
        · simp only [indicator_of_notMem hy, mul_zero]
          have hemp : (fun u : ℕ → ℕ ↦ u m) ⁻¹' s ∩ Cyl = ∅ := by
            ext u; simp only [mem_inter_iff, mem_preimage, Cyl, mem_singleton_iff,
              mem_empty_iff_false, iff_false, not_and]; intro hms hu
            have := congrFun hu (Fin.last m); rw [hw2] at this; exact hy (this ▸ hms)
          rw [hemp, measure_empty]
      rw [hshift_eq, hdirac]; simp only [PX, Measure.markovChainLaw_eq_comp]
      exact Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable
    have hrestrict_hit : ((P x).restrict (C ⟨m, ⟨w, hw1, hw2⟩⟩)).map
        (canonicalCtrwHitTimeMeas y) = PX x Cyl • PW.map jumpW := by
      rw [Measure.map_congr (ae_restrict_of_forall_mem (hC_meas _) hhit_eq), hPre]
      ext s hs
      change Measure.map (jumpW ∘ Prod.snd) (((PX x).restrict Cyl).prod PW) s = _
      rw [Measure.map_apply (hjumpW_meas.comp measurable_snd) hs,
        Measure.prod_apply (hs.preimage (hjumpW_meas.comp measurable_snd)),
        smul_apply, smul_eq_mul, Measure.map_apply hjumpW_meas hs]
      simp_rw [show ∀ u : ℕ → ℕ, PW (Prod.mk u ⁻¹' (jumpW ∘ Prod.snd ⁻¹' s)) = PW (jumpW ⁻¹' s)
        from fun _ ↦ rfl]
      rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    rw [hrestrict_hit, Measure.map_congr (ae_restrict_of_forall_mem (hC_meas _) fun ω hω ↦
      show (canonicalCtrwHitTimeMeas y ω, shiftCtrw m ω) = (jumpW ω.2, shiftCtrw m ω) by
        rw [hhit_eq ω hω]), hPre]
    have := isProbabilityMeasure_map_of_measurable PW hjumpW_meas
    let φ : (ℕ → ℕ) × (ℝ≥0∞ × (((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ))) →
        ℝ≥0∞ × CanonicalCtrwSpace := fun p ↦ (p.2.1, (p.1, p.2.2))
    have hφ : Measurable φ := by fun_prop
    have hcomp_φ : (fun ω : CanonicalCtrwSpace ↦ (jumpW ω.2, ((shift ℕ)^[m] ω.1, shiftW ω.2))) =
        φ ∘ Prod.map ((shift ℕ)^[m]) (fun v ↦ (jumpW v, shiftW v)) := rfl
    have hmp_prod : (((PX x).restrict Cyl).prod PW).map
        (Prod.map ((shift ℕ)^[m]) (fun v ↦ (jumpW v, shiftW v))) =
        (((PX x).restrict Cyl).map ((shift ℕ)^[m])).prod
          (PW.map (fun v ↦ (jumpW v, shiftW v))) :=
      (Measure.map_prod_map _ _ (measurable_shift_iterate m)
        (hjumpW_meas.prodMk hshiftW_meas)).symm
    dsimp only [shiftCtrw]
    rw [hcomp_φ, ← Measure.map_map hφ
        ((measurable_shift_iterate m).prodMap (hjumpW_meas.prodMk hshiftW_meas)),
      hmp_prod, hPX_shift, hPW_split]
    have : IsFiniteMeasure (PX x Cyl • PX y) := ⟨by simp⟩
    have : IsFiniteMeasure (PX x Cyl • PW.map jumpW) := ⟨by simp⟩
    have hsmul_l : (PX x Cyl • PX y).prod ((PW.map jumpW).prod PW) =
        PX x Cyl • (PX y).prod ((PW.map jumpW).prod PW) :=
      Measure.ext_prod fun {A B} _ _ ↦ by simp [Measure.prod_prod, mul_assoc]
    have hsmul_r : (PX x Cyl • PW.map jumpW).prod (P y) =
        PX x Cyl • (PW.map jumpW).prod (P y) :=
      Measure.ext_prod fun {A B} _ _ ↦ by simp [Measure.prod_prod, mul_assoc]
    have hswap : ((PX y).prod ((PW.map jumpW).prod PW)).map φ = (PW.map jumpW).prod (P y) := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hφ (hA.prod hB), Measure.prod_apply ((hA.prod hB).preimage hφ),
        Measure.prod_prod]
      have hsec (u : ℕ → ℕ) :
          ((PW.map jumpW).prod PW) (Prod.mk u ⁻¹' (φ ⁻¹' (A ×ˢ B))) =
            (PW.map jumpW) A * PW (Prod.mk u ⁻¹' B) := by
        rw [Measure.prod_apply (((hA.prod hB).preimage hφ).preimage measurable_prodMk_left)]
        have h_ind (t : ℝ≥0∞) :
            PW (Prod.mk t ⁻¹' (Prod.mk u ⁻¹' (φ ⁻¹' (A ×ˢ B)))) =
              A.indicator (fun _ ↦ PW (Prod.mk u ⁻¹' B)) t := by
          by_cases ht : t ∈ A
          · rw [indicator_of_mem ht]; congr 1; ext w; simp [φ, ht]
          · rw [indicator_of_notMem ht]
            have hemp : Prod.mk t ⁻¹' (Prod.mk u ⁻¹' (φ ⁻¹' (A ×ˢ B))) = ∅ := by
              ext w; simp [φ, ht]
            rw [hemp, measure_empty]
        simp_rw [h_ind]
        exact (lintegral_indicator_const hA (PW (Prod.mk u ⁻¹' B))).trans (mul_comm _ _)
      simp_rw [hsec]
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hB), ← Measure.prod_apply hB]
      dsimp only [P, PX, PW]; rw [canonicalCtrwMeasure_def]
    rw [hsmul_l, Measure.map_smul, hswap, hsmul_r]
    exact hφ.aemeasurable
  have hgetD : Measurable withTopNatGetD := Measurable.of_discrete
  have hshift_prod : Measurable fun p : ℕ × CanonicalCtrwSpace ↦ shiftCtrw p.1 p.2 :=
    measurable_from_prod_countable_right (α := ℕ) (β := CanonicalCtrwSpace) fun k ↦
      measurable_shiftCtrw k
  have hmeas_shift_tau : Measurable fun ω : CanonicalCtrwSpace ↦
      shiftCtrw (withTopNatGetD (τ ω.1)) ω :=
    hshift_prod.comp ((hgetD.comp (hτ_meas.comp measurable_fst)).prodMk measurable_id)
  have hS_fin_law : ((P x).restrict S_fin).map
      (fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω)) =
      (((P x).restrict S_fin).map (canonicalCtrwHitTimeMeas y)).prod (P y) := by
    have hrest : (P x).restrict S_fin = Measure.sum fun idx : Idx ↦ (P x).restrict (C idx) := by
      rw [← hS_union, Measure.restrict_iUnion hC_disj hC_meas]
    have hmeas_lhs : Measurable fun ω : CanonicalCtrwSpace ↦
        (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω) :=
      (measurable_canonicalCtrwHitTimeMeas y).prodMk hmeas_shift_tau
    rw [hrest, Measure.map_sum hmeas_lhs.aemeasurable,
      Measure.map_sum (measurable_canonicalCtrwHitTimeMeas y).aemeasurable]
    ext s hs; rw [Measure.sum_apply _ hs, Measure.prod_apply hs]
    have hterm : ∀ idx : Idx,
        (((P x).restrict (C idx)).map
          (fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω))) s =
        (((P x).restrict (C idx)).map (canonicalCtrwHitTimeMeas y)).prod (P y) s := fun idx ↦ by
      have hae : (fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω))
          =ᵐ[(P x).restrict (C idx)]
          fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw idx.1 ω) :=
        ae_restrict_of_forall_mem (hC_meas idx) fun ω hω ↦ by
          dsimp only; rw [((hC_tau idx ω).mp hω).1]; rfl
      rw [Measure.map_congr hae, hC_law idx]
    simp_rw [hterm, Measure.prod_apply hs, lintegral_sum_measure]
  have hae_x := ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac x)
  have hae_add_fin : canonicalCtrwHitTimeMeas z =ᵐ[(P x).restrict S_fin]
      fun ω ↦ canonicalCtrwHitTimeMeas y ω +
        canonicalCtrwHitTimeMeas z (shiftCtrw (withTopNatGetD (τ ω.1)) ω) := by
    filter_upwards [ae_restrict_of_ae hae_x,
      ae_restrict_of_ae (ae_canonicalCtrw_eval_zero p μPlus μMinus x),
      ae_restrict_mem hS_fin_meas] with ω ⟨hnn, hpos⟩ hx0 hfin
    cases hτw : τ ω.1 with
    | top => exact absurd hτw hfin
    | coe m =>
      have hy_step : chainHitStep canonicalChain y ω = (m : WithTop ℕ) :=
        (chainHitStep_canonicalChain_eq_hittingAfter y ω).trans hτw
      have hz_step := chainHitStep_eq_add_shift hmid hnn hx0 hτw
      have hpos_shift : ∀ i k : ℕ, 0 < canonicalTauPlus i k (shiftCtrw m ω) ∧
          0 < canonicalTauMinus i k (shiftCtrw m ω) := fun i k ↦ hpos i (m + k)
      have hmeas_eq (a : ℕ) (ω' : CanonicalCtrwSpace) :
          canonicalCtrwHitTimeMeas a ω' =
            match chainHitStep canonicalChain a ω' with
            | ⊤ => ⊤ | (k : ℕ) => ENNReal.ofReal
                (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus k ω') := by
        rw [canonicalCtrwHitTimeMeas_def, chainHitStep_canonicalChain_eq_hittingAfter]; rfl
      dsimp only [withTopNatGetD]
      rw [hmeas_eq z ω, hmeas_eq y ω, hmeas_eq z (shiftCtrw m ω), hy_step, hz_step]
      cases hcs : chainHitStep canonicalChain z (shiftCtrw m ω) with
      | top => simp
      | coe r =>
        change ENNReal.ofReal
          (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus (m + r) ω) =
          ENNReal.ofReal
            (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus m ω) +
          ENNReal.ofReal
            (ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus r (shiftCtrw m ω))
        rw [ctrwJumpTime_add_eq_shift m r ω,
          ENNReal.ofReal_add (ctrwJumpTime_nonneg hpos m) (ctrwJumpTime_nonneg hpos_shift r)]
  have hae_top_y : canonicalCtrwHitTimeMeas y =ᵐ[(P x).restrict S_finᶜ] fun _ ↦ (⊤ : ℝ≥0∞) :=
    ae_restrict_of_forall_mem hS_fin_meas.compl fun ω hω ↦ by
      simp only [S_fin, mem_compl_iff, mem_ofPred_eq, not_not] at hω
      rw [canonicalCtrwHitTimeMeas_def]
      change (match τ ω.1 with | ⊤ => ⊤ | (k : ℕ) => _) = ⊤; rw [hω]
  have hae_top_z : canonicalCtrwHitTimeMeas z =ᵐ[(P x).restrict S_finᶜ] fun _ ↦ (⊤ : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae hae_x,
      ae_restrict_of_ae (ae_canonicalCtrw_eval_zero p μPlus μMinus x),
      ae_restrict_mem hS_fin_meas.compl] with ω ⟨hnn, _⟩ hx0 hinf
    simp only [S_fin, mem_compl_iff, mem_ofPred_eq, not_not] at hinf
    rw [isNearestNeighborPath_iff] at hnn; simp only [canonicalChain_def] at hnn
    rw [canonicalCtrwHitTimeMeas_def]
    change (match hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {z} 0 ω.1 with
      | ⊤ => ⊤ | (k : ℕ) => _) = ⊤
    cases hτz : hittingAfter (fun k (x : ℕ → ℕ) ↦ x k) {z} 0 ω.1 with
    | top => rfl
    | coe k =>
      exfalso
      obtain ⟨j₀, _, hj₀z⟩ :=
        (hittingAfter_le_iff (u := fun j (u : ℕ → ℕ) ↦ u j) (ω := ω.1) (s := {z})
          (n := 0) (i := k)).mp (by rw [hτz])
      have hmid' : (z ≤ y ∧ y ≤ ω.1 0) ∨ (ω.1 0 ≤ y ∧ y ≤ z) := by simpa [hx0] using hmid
      obtain ⟨j, _, hj⟩ := nearestNeighbor_intermediate hnn hmid' hj₀z
      have hle := (hittingAfter_le_iff (u := fun r (u : ℕ → ℕ) ↦ u r) (ω := ω.1) (s := {y})
        (n := 0) (i := j)).mpr ⟨j, ⟨Nat.zero_le _, le_rfl⟩, hj⟩
      dsimp only [τ] at hinf; rw [hinf] at hle; exact not_le_of_gt (WithTop.coe_lt_top j) hle
  have hmeas_add : Measurable fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2 := measurable_add
  have hfin_part : ((P x).restrict S_fin).map (canonicalCtrwHitTimeMeas z) =
      ((((P x).restrict S_fin).map (canonicalCtrwHitTimeMeas y)).prod
        ((P y).map (canonicalCtrwHitTimeMeas z))).map (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) := by
    rw [Measure.map_congr hae_add_fin]
    have hcomp_add : (fun ω ↦ canonicalCtrwHitTimeMeas y ω +
        canonicalCtrwHitTimeMeas z (shiftCtrw (withTopNatGetD (τ ω.1)) ω)) =
        (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) ∘
        (Prod.map id (canonicalCtrwHitTimeMeas z)) ∘
        (fun ω ↦ (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω)) := rfl
    have hmeas_mid : Measurable (Prod.map (id : ℝ≥0∞ → ℝ≥0∞) (canonicalCtrwHitTimeMeas z)) :=
      measurable_id.prodMap (measurable_canonicalCtrwHitTimeMeas z)
    have hmeas_first : Measurable fun ω : CanonicalCtrwSpace ↦
        (canonicalCtrwHitTimeMeas y ω, shiftCtrw (withTopNatGetD (τ ω.1)) ω) :=
      (measurable_canonicalCtrwHitTimeMeas y).prodMk hmeas_shift_tau
    rw [hcomp_add, ← Measure.map_map hmeas_add (hmeas_mid.comp hmeas_first),
      ← Measure.map_map hmeas_mid hmeas_first, hS_fin_law,
      ← Measure.map_prod_map _ _ measurable_id (measurable_canonicalCtrwHitTimeMeas z),
      Measure.map_id]
  have hinf_part : ((P x S_finᶜ • Measure.dirac (⊤ : ℝ≥0∞)).prod
      ((P y).map (canonicalCtrwHitTimeMeas z))).map (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) =
      P x S_finᶜ • Measure.dirac ⊤ := by
    have := isProbabilityMeasure_map_of_measurable (P y) (measurable_canonicalCtrwHitTimeMeas z)
    ext s hs; rw [Measure.map_apply hmeas_add hs,
      Measure.prod_apply_symm (hs.preimage hmeas_add),
      smul_apply, smul_eq_mul, Measure.dirac_apply' (⊤ : ℝ≥0∞) hs, mul_comm]
    have hslice : ∀ v : ℝ≥0∞,
        (P x S_finᶜ • Measure.dirac (⊤ : ℝ≥0∞))
          ((fun u : ℝ≥0∞ ↦ (u, v)) ⁻¹' ((fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) ⁻¹' s)) =
        P x S_finᶜ * s.indicator 1 ⊤ := fun v ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' (⊤ : ℝ≥0∞) ((hs.preimage hmeas_add).preimage measurable_prodMk_right)]
      by_cases hts : (⊤ : ℝ≥0∞) ∈ s <;> simp [hts]
    rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]; exact mul_comm _ _
  rw [map_eq_restrict_add_dirac_top (P x) hS_fin_meas (measurable_canonicalCtrwHitTimeMeas z)
      hae_top_z,
    map_eq_restrict_add_dirac_top (P x) hS_fin_meas (measurable_canonicalCtrwHitTimeMeas y)
      hae_top_y,
    Measure.add_prod, Measure.map_add _ _ measurable_add, hfin_part, hinf_part]

/-- Distributional convolution identity for independent step-by-step hitting times along any
monotone injective sequence `x : ℕ → ℕ`. -/
theorem map_sum_coord_hitTime_eq
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (x : ℕ → ℕ) (m : ℕ)
    (hx_inj : Set.InjOn x (Finset.range m))
    (hmono : (∀ k < m, x (k + 1) ≤ x k) ∨ (∀ k < m, x k ≤ x (k + 1))) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω ↦ ∑ k ∈ Finset.range m, canonicalCtrwHitTime (x (k + 1)) (ω (x k))) =
      (canonicalCtrwMeasure (Measure.dirac (x 0)) p μPlus μMinus).map
        (canonicalCtrwHitTime (x m)) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let hm_term (k : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ :=
    canonicalCtrwHitTimeMeas (x (k + 1)) (ω (x k))
  have hsum_ae (r : ℕ) :
      (fun ω ↦ ∑ k ∈ Finset.range r, canonicalCtrwHitTime (x (k + 1)) (ω (x k))) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range r, hm_term k ω := by
    induction r with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
    | succ r ih =>
      filter_upwards [ih, ae_eval_infinitePi_hitTime_eq_meas hp hμ (x r) (x (r + 1))] with ω h1 h2
      simp only [Finset.sum_range_succ, h1, h2, hm_term]
  rw [Measure.map_congr (hsum_ae m)]
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]; symm
    have h0 : canonicalCtrwHitTime (x 0) =ᵐ[
        canonicalCtrwMeasure (Measure.dirac (x 0)) p μPlus μMinus]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac (x 0)),
        ae_canonicalCtrw_eval_zero p μPlus μMinus (x 0)] with ω ⟨_, hpos⟩ hx0
      rw [canonicalCtrwHitTime_def, ctrwHitTime_eq_jumpTime_chainHitStep hpos (x 0),
        chainHitStep_canonicalChain_eq_hittingAfter]
      have hhit0 : hittingAfter (fun k (u : ℕ → ℕ) ↦ u k) {x 0} 0 ω.1 = (0 : WithTop ℕ) :=
        le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (by simp [hx0]))
      rw [hhit0]; simp
    rw [Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
  | succ m ih =>
    have hx_inj' : Set.InjOn x (Finset.range m) :=
      hx_inj.mono (Finset.coe_subset.mpr (Finset.range_mono (Nat.le_succ m)))
    have hmono' : (∀ k < m, x (k + 1) ≤ x k) ∨ (∀ k < m, x k ≤ x (k + 1)) :=
      hmono.imp (fun h k hk ↦ h k (Nat.lt_succ_of_lt hk))
        (fun h k hk ↦ h k (Nat.lt_succ_of_lt hk))
    have hmeas_k (k : ℕ) : Measurable (hm_term k) :=
      (measurable_canonicalCtrwHitTimeMeas (x (k + 1))).comp (measurable_pi_apply (x k))
    have hmeas_sum : Measurable fun ω ↦ ∑ k ∈ Finset.range m, hm_term k ω :=
      Finset.measurable_sum _ fun k _ ↦ hmeas_k k
    have hind : IndepFun (fun ω ↦ ∑ k ∈ Finset.range m, hm_term k ω) (hm_term m) μ := by
      have hind_coord : iIndepFun (fun k (ω : AltCtrwFamilySpace) ↦ ω k) μ :=
        iIndepFun_altCtrwFamily p μPlus μMinus
      have hnotMem : x m ∉ (Finset.range m).image x := by
        simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨k, hkm, hkx⟩
        have := hx_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkm)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self m))) hkx
        omega
      let g_coord (j : ℕ) (w : CanonicalCtrwSpace) : ℝ≥0∞ :=
        Finset.sum (Finset.filter (fun k ↦ x k = j) (Finset.range (m + 1)))
          (fun k ↦ canonicalCtrwHitTimeMeas (x (k + 1)) w)
      have hg_meas (j : ℕ) : Measurable (g_coord j) :=
        Finset.measurable_sum _ fun k _ ↦ measurable_canonicalCtrwHitTimeMeas (x (k + 1))
      have hblock := iIndepFun_finset_sum_left (hind_coord.comp g_coord hg_meas)
        (fun j ↦ (hg_meas j).comp (measurable_pi_apply j)) hnotMem
      dsimp only [Function.comp_apply] at hblock
      have hfilt_eq : ∀ k ≤ m, Finset.filter (fun r ↦ x r = x k) (Finset.range (m + 1)) = {k} := by
        intro k hk; ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨hr, hrx⟩ ↦ hx_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hr))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) hrx,
          fun hr ↦ ⟨hr ▸ Nat.lt_succ_of_le hk, hr ▸ rfl⟩⟩
      have hlhs_eq : (fun ω ↦ ∑ j ∈ (Finset.range m).image x, g_coord j (ω j)) =
          fun ω ↦ ∑ k ∈ Finset.range m, hm_term k ω := by
        ext ω; rw [Finset.sum_image (fun a ha b hb hab ↦ hx_inj' ha hb hab)]
        exact Finset.sum_congr rfl fun k hk ↦ by
          simp [g_coord, hm_term, hfilt_eq k (Nat.le_of_lt (Finset.mem_range.mp hk))]
      have hrhs_eq : (fun ω ↦ g_coord (x m) (ω (x m))) = hm_term m := by
        ext ω; simp [g_coord, hm_term, hfilt_eq m le_rfl]
      exact hblock.congr (Filter.Eventually.of_forall fun ω ↦ congrFun hlhs_eq ω)
        (Filter.Eventually.of_forall fun ω ↦ congrFun hrhs_eq ω)
    have hlaw_m : μ.map (hm_term m) =
        (canonicalCtrwMeasure (Measure.dirac (x m)) p μPlus μMinus).map
          (canonicalCtrwHitTime (x (m + 1))) := by
      rw [map_eval_infinitePi_hitTimeMeas p μPlus μMinus (x m) (x (m + 1))]
      exact Measure.map_congr
        ((ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac (x m))).mono
          fun _ hw ↦ (hw (x (m + 1))).symm)
    have hmid : (x (m + 1) ≤ x m ∧ x m ≤ x 0) ∨ (x 0 ≤ x m ∧ x m ≤ x (m + 1)) := by
      rcases hmono with hanti | hmon
      · left; refine ⟨hanti m (Nat.lt_succ_self m), ?_⟩
        have hle0 : ∀ r ≤ m, x r ≤ x 0 := fun r ↦ by
          induction r with
          | zero => intro _; exact le_rfl
          | succ r ihr => intro hr; exact (hanti r (by omega)).trans (ihr (by omega))
        exact hle0 m le_rfl
      · right; refine ⟨?_, hmon m (Nat.lt_succ_self m)⟩
        have hge0 : ∀ r ≤ m, x 0 ≤ x r := fun r ↦ by
          induction r with
          | zero => intro _; exact le_rfl
          | succ r ihr => intro hr; exact (ihr (by omega)).trans (hmon r (by omega))
        exact hge0 m le_rfl
    have hsum_step : (fun ω ↦ ∑ k ∈ Finset.range (m + 1), hm_term k ω) =
        (fun uv : ℝ≥0∞ × ℝ≥0∞ ↦ uv.1 + uv.2) ∘
        (fun ω ↦ (∑ k ∈ Finset.range m, hm_term k ω, hm_term m ω)) := by
      ext ω; simp [Finset.sum_range_succ]
    rw [hsum_step,
      ← Measure.map_map measurable_add (hmeas_sum.prodMk (hmeas_k m)),
      hind.map_prod_eq_prod_map_map hmeas_sum.aemeasurable (hmeas_k m).aemeasurable,
      ih hx_inj' hmono', hlaw_m,
      canonicalCtrwMeasure_map_hitTime_add_shift hp hμ hmid]

/-- Distributional identity for `θ_n + ... + θ_1`: under `altCtrwFamilyMeasure`, the sum
`∑ k ∈ Finset.range n, downwardHitTime (k + 1) ω` has the same law as `canonicalCtrwHitTime 0`
under `canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus`. -/
theorem map_sum_downwardHitTime_eq
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (n : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω ↦ ∑ k ∈ Finset.range n, downwardHitTime (k + 1) ω) =
      (canonicalCtrwMeasure (Measure.dirac n) p μPlus μMinus).map (canonicalCtrwHitTime 0) := by
  have hrefl : (fun ω : AltCtrwFamilySpace ↦ ∑ k ∈ Finset.range n, downwardHitTime (k + 1) ω) =
      fun ω ↦ ∑ k ∈ Finset.range n, canonicalCtrwHitTime (n - (k + 1)) (ω (n - k)) := by
    ext ω; rw [← Finset.sum_range_reflect (fun k ↦ downwardHitTime (k + 1) ω) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk; rw [downwardHitTime_def]
    have h1 : n - 1 - k + 1 - 1 = n - (k + 1) := by omega
    have h2 : n - 1 - k + 1 = n - k := by omega
    rw [h1, h2]
  rw [hrefl]
  have h := map_sum_coord_hitTime_eq hp hμ (fun k ↦ n - k) n
    (fun a ha b hb hab ↦ by
      have ha' : a < n := Finset.mem_range.mp ha; have hb' : b < n := Finset.mem_range.mp hb
      dsimp only at hab; omega)
    (Or.inl fun k hk ↦ by omega)
  simpa using h

end Papers.arxiv_2511_11076
