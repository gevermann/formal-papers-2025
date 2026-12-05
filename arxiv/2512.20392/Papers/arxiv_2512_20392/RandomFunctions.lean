module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20392.ProbSpace

import TauCeti.Probability.Independence.DisjointBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

/-!
# Properties of Random Functions $\pi_R, \pi_B$ for `arxiv-2512.20392`

This module formalizes Section 5 (`sec:coupling`) of Marcus Kühn, Lisa Sauermann, Raphael Steiner,
and Yuval Wigderson, *Disproof of the Odd Hadwiger Conjecture* (`arXiv:2512.20392`), proving
Lemma `lem:random coupling`: for any fixed $0 < \varepsilon < 1/10$, the event
$\mathcal{E}(\varepsilon)$ holds with high probability as $n \to \infty$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2512_20392.badPairEvent`: bad-map event on a single pair $p \in P$ relative to
  a forbidden subset $T \subseteq \binom{[m]}{2}$.
* `Papers.arxiv_2512_20392.exists_card_eq_floor_of_not_isRespectful`: any non-respectful map
  $\pi$ on an $s$-pairing $P$ collapses pairs or lands in a subset $T$ of size
  $\lfloor \varepsilon s \rfloor$.
* `Papers.arxiv_2512_20392.unifMapMeasure_real_biInter_badPairEvent` and
  `Papers.arxiv_2512_20392.unifMapMeasure_real_bad_pair_le`: mutual independence across disjoint
  pairs of a pairing and the single-pair probability bound $(m + 2|T|) / m^2$.
* `Papers.arxiv_2512_20392.measureReal_not_isRespectful_le`: single-map upper bound
  $\mathbb{P}[\pi \text{ not } \varepsilon\text{-respectful of } P] \le n^{-(5/8)\varepsilon n}$.
* `Papers.arxiv_2512_20392.eventually_measureReal_compl_eventE_le` and
  `Papers.arxiv_2512_20392.tendsto_measureReal_compl_eventE`: proof of Lemma
  `lem:random coupling`, showing $\mathbb{P}[\mathcal{E}(\varepsilon)^c] \le n^{-\varepsilon n/8}$
  eventually and $\mathbb{P}[\mathcal{E}(\varepsilon)^c] \to 0$.

## Source correspondence

* `main.tex` Section 3 (`lem:random coupling`) and Section 5
  (`sec:coupling`, equation `eq:one pi`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset

namespace Papers.arxiv_2512_20392

/-! ### 1. Witness Subset for Non-Respectful Maps -/

section WitnessSubset

/-- Bad-map event at a vertex pair `p : Fin n × Fin n` relative to a subset `T` of non-diagonal
pairs in `Fin (mParam n)`: either `π p.1 = π p.2` or `{π p.1, π p.2} ∈ T`. -/
def badPairEvent (n : ℕ) (T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag})
    (p : Fin n × Fin n) : Set (Fin n → Fin (mParam n)) :=
  {π | π p.1 = π p.2 ∨ ∃ h : π p.1 ≠ π p.2,
    (⟨s(π p.1, π p.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
      {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T}

lemma badPairEvent_def (n : ℕ) (T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag})
    (p : Fin n × Fin n) :
    badPairEvent n T p =
      {π : Fin n → Fin (mParam n) | π p.1 = π p.2 ∨ ∃ h : π p.1 ≠ π p.2,
        (⟨s(π p.1, π p.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
          {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T} := by
  rfl

@[simp, grind =]
lemma mem_badPairEvent {n : ℕ}
    {T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}} {p : Fin n × Fin n}
    {π : Fin n → Fin (mParam n)} :
    π ∈ badPairEvent n T p ↔
      π p.1 = π p.2 ∨ ∃ h : π p.1 ≠ π p.2,
        (⟨s(π p.1, π p.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
          {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T :=
  Iff.rfl

/-- If `π : Fin n → Fin (mParam n)` is not `ε`-respectful of an `s`-pairing `P`, then there exists
a subset `T` of non-diagonal pairs in `Fin (mParam n)` of cardinality `⌊ε s⌋₊` capturing all
non-collapsed pairs of `P`. -/
lemma exists_card_eq_floor_of_not_isRespectful {n s : ℕ} {P : Finset (Fin n × Fin n)}
    (hP : IsPairing P s) {ε : ℝ} (hε : 0 < ε) (π : Fin n → Fin (mParam n))
    (hnot : ¬ IsRespectful π P ε)
    (hm : Nat.floor (ε * (s : ℝ)) ≤ (mParam n).choose 2) :
    ∃ T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag},
      T.card = Nat.floor (ε * (s : ℝ)) ∧
        ∀ p ∈ P, π p.1 = π p.2 ∨
          ∃ h : π p.1 ≠ π p.2,
            (⟨s(π p.1, π p.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
              {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T := by
  classical
  let P' : Finset (Fin n × Fin n) := P.filter fun p ↦ π p.1 ≠ π p.2
  let f : P' → {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag} := fun p ↦
    ⟨s(π p.1.1, π p.1.2), by
      simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp p.2).2⟩
  let E : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag} := P'.attach.image f
  let pick (e : E) : ↥P' := Classical.choose (Finset.mem_image.mp e.2)
  have hpick (e : E) : pick e ∈ P'.attach ∧ f (pick e) = e.1 :=
    Classical.choose_spec (Finset.mem_image.mp e.2)
  let w (e : E) : Fin n × Fin n := (pick e).1
  have hw_inj : Function.Injective w := by
    intro e₁ e₂ heq
    have hp : pick e₁ = pick e₂ := Subtype.ext heq
    have hfe : f (pick e₁) = f (pick e₂) := congrArg f hp
    exact Subtype.ext ((hpick e₁).2.symm.trans (hfe.trans (hpick e₂).2))
  let I : Finset (Fin n × Fin n) := E.attach.image w
  have hIP : I ⊆ P := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (pick e).2).1
  have hI_ne : ∀ p ∈ I, π p.1 ≠ π p.2 := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (pick e).2).2
  have hI_injOn : (I : Set (Fin n × Fin n)).InjOn fun p ↦ s(π p.1, π p.2) := by
    intro p hp q hq heq
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hf1 : (f (pick e₁)).1 = s(π (w e₁).1, π (w e₁).2) := rfl
    have hf2 : (f (pick e₂)).1 = s(π (w e₂).1, π (w e₂).2) := rfl
    have he12 : e₁.1 = e₂.1 := Subtype.ext
      ((congrArg Subtype.val (hpick e₁).2).symm.trans
        (hf1.trans (heq.trans (hf2.symm.trans (congrArg Subtype.val (hpick e₂).2)))))
    exact congrArg w (Subtype.ext he12)
  have hI_card_lt : (I.card : ℝ) < ε * (P.card : ℝ) := by
    by_contra! hge
    exact hnot ((isRespectful_iff π P ε).mpr ⟨I, hIP, hge, hI_ne, hI_injOn⟩)
  have hI_eq_E : I.card = E.card := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_attach]
  have hP_card : P.card = s := ((isPairing_iff P s).mp hP).1
  have hE_le_floor : E.card ≤ Nat.floor (ε * (s : ℝ)) := by
    rw [Nat.le_floor_iff (mul_nonneg hε.le (Nat.cast_nonneg s)), ← hI_eq_E, ← hP_card]
    exact hI_card_lt.le
  have huniv_card :
      (Finset.univ : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}).card =
        (mParam n).choose 2 := by
    rw [Finset.card_univ]
    convert Sym2.card_subtype_not_diag (α := Fin (mParam n))
    exact (Fintype.card_fin (mParam n)).symm
  obtain ⟨T, hET, _, hTcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ E) hE_le_floor (huniv_card.symm ▸ hm)
  refine ⟨T, hTcard, fun p hpP ↦ ?_⟩
  by_cases hpi : π p.1 = π p.2
  · exact Or.inl hpi
  · refine Or.inr ⟨hpi, hET ?_⟩
    have hp' : p ∈ P' := Finset.mem_filter.mpr ⟨hpP, hpi⟩
    exact Finset.mem_image.mpr ⟨⟨p, hp'⟩, Finset.mem_attach _ _, rfl⟩

end WitnessSubset

/-! ### 2. Independence Across Disjoint Pairs and Single-Pair Probability -/

section PairwiseIndependence

private lemma measurableSet_biInter_finset {α β : Type*} (m : MeasurableSpace α)
    (s : Finset β) (f : β → Set α) (hf : ∀ b ∈ s, @MeasurableSet α m (f b)) :
    @MeasurableSet α m (⋂ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@MeasurableSet.univ α m]
  | insert b s _ ih =>
    rw [Finset.set_biInter_insert]
    exact @MeasurableSet.inter α m _ _ (hf b (Finset.mem_insert_self b s))
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma measurableSet_biUnion_finset {α β : Type*} (m : MeasurableSpace α)
    (s : Finset β) (f : β → Set α) (hf : ∀ b ∈ s, @MeasurableSet α m (f b)) :
    @MeasurableSet α m (⋃ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [@MeasurableSet.empty α m]
  | insert b s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact @MeasurableSet.union α m _ _ (hf b (Finset.mem_insert_self b s))
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- For any `s`-pairing `P` and forbidden pair set `T`, the events `badPairEvent n T p` for
`p ∈ P` are mutually independent under `unifMapMeasure n`, so the measure of their intersection
equals the product of their measures. -/
lemma unifMapMeasure_real_biInter_badPairEvent {n s : ℕ} (hn : 3 ≤ n)
    {P : Finset (Fin n × Fin n)} (hP : IsPairing P s)
    (T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) :
    (unifMapMeasure n).real (⋂ p ∈ P, badPairEvent n T p) =
      ∏ p ∈ P, (unifMapMeasure n).real (badPairEvent n T p) := by
  classical
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn
  let Z : Fin n → (Fin n → Fin (mParam n)) → Fin (mParam n) := fun u π ↦ π u
  have hmeas_pair (q : Fin n × Fin n) :
      MeasurableSet[TauCeti.Probability.blockSigma Z ({q.1, q.2} : Set (Fin n))]
        (badPairEvent n T q) := by
    let A : Finset (Fin (mParam n) × Fin (mParam n)) :=
      Finset.univ.filter fun xy : Fin (mParam n) × Fin (mParam n) ↦
        xy.1 = xy.2 ∨ ∃ h : xy.1 ≠ xy.2,
          (⟨s(xy.1, xy.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
            {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T
    have hpre : badPairEvent n T q = ⋃ xy ∈ A, (Z q.1 ⁻¹' {xy.1} ∩ Z q.2 ⁻¹' {xy.2}) := by
      ext π
      simp only [mem_badPairEvent, Set.mem_iUnion, exists_prop, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Z, A]
      exact ⟨fun h ↦ ⟨(π q.1, π q.2), h, rfl, rfl⟩,
        fun ⟨⟨x, y⟩, h, hx, hy⟩ ↦ by subst hx; subst hy; exact h⟩
    rw [hpre]
    refine measurableSet_biUnion_finset _ A _ fun xy _ ↦ @MeasurableSet.inter _ _ _ _ ?_ ?_
    · exact TauCeti.Probability.measurable_blockSigma_of_mem (by simp) (MeasurableSet.singleton _)
    · exact TauCeti.Probability.measurable_blockSigma_of_mem (by simp) (MeasurableSet.singleton _)
  have hQ : ∀ Q ⊆ P,
      (unifMapMeasure n).real (⋂ q ∈ Q, badPairEvent n T q) =
        ∏ q ∈ Q, (unifMapMeasure n).real (badPairEvent n T q) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; simp [measureReal_def]
    | @insert p Q hpQ ih =>
      intro hsub
      have hpP : p ∈ P := hsub (Finset.mem_insert_self p Q)
      have hQP : Q ⊆ P := Finset.Subset.trans (Finset.subset_insert p Q) hsub
      let R : Set (Fin n) := ⋃ q ∈ Q, ({q.1, q.2} : Set (Fin n))
      have hdisj : Disjoint ({p.1, p.2} : Set (Fin n)) R := by
        rw [Set.disjoint_left]
        intro x hxS hxR
        simp only [R, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
          exists_prop] at hxS hxR
        obtain ⟨q, hqQ, hxq⟩ := hxR
        have hpair := ((isPairing_iff P s).mp hP).2.2 hpP (hQP hqQ) (fun h ↦ hpQ (h ▸ hqQ))
        rcases hxS with rfl | rfl <;> rcases hxq with h | h
        · exact hpair.1 h
        · exact hpair.2.1 h
        · exact hpair.2.2.1 h
        · exact hpair.2.2.2 h
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
        (iIndepFun_eval_unifMapMeasure hn) measurable_pi_apply hdisj
      have hQ_meas :
          MeasurableSet[TauCeti.Probability.blockSigma Z R] (⋂ q ∈ Q, badPairEvent n T q) := by
        refine measurableSet_biInter_finset _ Q _ fun q hqQ ↦ ?_
        exact TauCeti.Probability.blockSigma_mono
          (Set.subset_biUnion_of_mem (u := fun r ↦ ({r.1, r.2} : Set (Fin n))) hqQ)
          _ (hmeas_pair q)
      have hinter := (Indep_iff _ _ _).mp hind _ _ (hmeas_pair p) hQ_meas
      have hinter_real :
          (unifMapMeasure n).real (badPairEvent n T p ∩ ⋂ q ∈ Q, badPairEvent n T q) =
            (unifMapMeasure n).real (badPairEvent n T p) *
              (unifMapMeasure n).real (⋂ q ∈ Q, badPairEvent n T q) := by
        rw [measureReal_def, measureReal_def, measureReal_def, hinter, ENNReal.toReal_mul]
      rw [Finset.set_biInter_insert, Finset.prod_insert hpQ, hinter_real, ih hQP]
  exact hQ P Finset.Subset.rfl

/-- Single-pair bad probability bound: for `p.1 ≠ p.2`, the probability under `unifMapMeasure n`
that `π p.1 = π p.2` or `{π p.1, π p.2} ∈ T` is at most `(m + 2|T|) / m^2`. -/
lemma unifMapMeasure_real_bad_pair_le {n : ℕ} (hn : 3 ≤ n)
    (T : Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag})
    {p : Fin n × Fin n} (hp : p.1 ≠ p.2) :
    (unifMapMeasure n).real
        {π : Fin n → Fin (mParam n) | π p.1 = π p.2 ∨ ∃ h : π p.1 ≠ π p.2,
          (⟨s(π p.1, π p.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
            {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) ∈ T} ≤
      ((mParam n : ℝ) + 2 * (T.card : ℝ)) / (mParam n : ℝ) ^ 2 := by
  classical
  let m : ℕ := mParam n
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun xy : Fin m × Fin m ↦
    xy.1 = xy.2 ∨ ∃ h : xy.1 ≠ xy.2,
      (⟨s(xy.1, xy.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
        {e : Sym2 (Fin m) // ¬ e.IsDiag}) ∈ T
  rw [← badPairEvent_def]
  have hcov :
      badPairEvent n T p = ⋃ xy ∈ S, {π : Fin n → Fin m | π p.1 = xy.1 ∧ π p.2 = xy.2} := by
    ext π
    simp only [mem_badPairEvent, Set.mem_iUnion, exists_prop, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    exact ⟨fun h ↦ ⟨(π p.1, π p.2), h, rfl, rfl⟩,
      fun ⟨⟨x, y⟩, hxy, hx, hy⟩ ↦ by subst hx; subst hy; exact hxy⟩
  have hpair_prob : ∀ xy : Fin m × Fin m,
      (unifMapMeasure n).real {π : Fin n → Fin m | π p.1 = xy.1 ∧ π p.2 = xy.2} =
        1 / (m : ℝ) ^ 2 := by
    intro xy
    have hind := (iIndepFun_eval_unifMapMeasure hn).indepFun hp
    have hinter := hind.measure_inter_preimage_eq_mul _ _
      (MeasurableSet.singleton xy.1) (MeasurableSet.singleton xy.2)
    have hset : {π : Fin n → Fin m | π p.1 = xy.1 ∧ π p.2 = xy.2} =
        (fun π : Fin n → Fin m ↦ π p.1) ⁻¹' {xy.1} ∩
          (fun π : Fin n → Fin m ↦ π p.2) ⁻¹' {xy.2} := rfl
    rw [hset, measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    change (unifMapMeasure n).real {π : Fin n → Fin m | π p.1 = xy.1} *
        (unifMapMeasure n).real {π : Fin n → Fin m | π p.2 = xy.2} = 1 / (m : ℝ) ^ 2
    rw [unifMapMeasure_real_eval_eq hn p.1 xy.1, unifMapMeasure_real_eval_eq hn p.2 xy.2]
    ring
  have hprob_le : (unifMapMeasure n).real (badPairEvent n T p) ≤ (S.card : ℝ) / (m : ℝ) ^ 2 := by
    rw [hcov]
    calc
      (unifMapMeasure n).real (⋃ xy ∈ S, {π : Fin n → Fin m | π p.1 = xy.1 ∧ π p.2 = xy.2})
        ≤ ∑ xy ∈ S,
            (unifMapMeasure n).real {π : Fin n → Fin m | π p.1 = xy.1 ∧ π p.2 = xy.2} :=
          measureReal_biUnion_finset_le S _
      _ = ∑ _xy ∈ S, (1 / (m : ℝ) ^ 2) := Finset.sum_congr rfl fun xy _ ↦ hpair_prob xy
      _ = (S.card : ℝ) / (m : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  let Sdiag : Finset (Fin m × Fin m) := Finset.univ.image fun x : Fin m ↦ (x, x)
  let Soff : Finset (Fin m × Fin m) := Finset.univ.filter fun xy : Fin m × Fin m ↦
    ∃ h : xy.1 ≠ xy.2,
      (⟨s(xy.1, xy.2), by simpa [Sym2.mk_isDiag_iff] using h⟩ :
        {e : Sym2 (Fin m) // ¬ e.IsDiag}) ∈ T
  have hS_sub : S ⊆ Sdiag ∪ Soff := by
    rintro ⟨x, y⟩ hxy
    rcases (Finset.mem_filter.mp hxy).2 with heq | hne
    · dsimp at heq; subst heq
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hSdiag_le : Sdiag.card ≤ m :=
    (Finset.card_image_le).trans_eq (Finset.card_fin m)
  have hSoff_le : Soff.card ≤ 2 * T.card := by
    let ψ : Soff → ↥T × Bool := fun xy ↦
      have hne := (Finset.mem_filter.mp xy.2).2
      (⟨⟨s(xy.1.1, xy.1.2), by simpa [Sym2.mk_isDiag_iff] using hne.1⟩, hne.2⟩,
        decide (xy.1.1 < xy.1.2))
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, _⟩ heq
      have ha := (Finset.mem_filter.mp hab).2.1
      have hsym : s(a, b) = s(c, d) := congrArg (fun z ↦ z.1.1.1) heq
      have hdec : decide (a < b) = decide (c < d) := congrArg Prod.snd heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · exact lt_asymm hlt (of_decide_eq_true (hdec.symm.trans (decide_eq_true hlt)))
        · exact (of_decide_eq_false
            (hdec.symm.trans (decide_eq_false (not_lt_of_gt hgt)))) hgt
    calc
      Soff.card = Fintype.card Soff := (Fintype.card_coe Soff).symm
      _ ≤ Fintype.card (↥T × Bool) := Fintype.card_le_of_injective ψ hψ_inj
      _ = 2 * T.card := by
          rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]
  have hScard : (S.card : ℝ) ≤ (m : ℝ) + 2 * (T.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hSdiag_le hSoff_le))
  exact hprob_le.trans (div_le_div_of_nonneg_right hScard (sq_nonneg _))

end PairwiseIndependence

/-! ### 3. Single-Map Upper Bound (`eq:one pi`) -/

section SingleMapBound

private lemma eventually_choose_count_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∀ᶠ n : ℕ in atTop,
      (((mParam n).choose 2).choose (Nat.floor (ε * (Nat.ceil (ε * (n : ℝ)) : ℝ))) : ℝ) ≤
        (n : ℝ) ^ (ε * (n : ℝ) / 4) := by
  have hn_large : ∀ᶠ n : ℕ in atTop, (40 / ε : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (40 / ε : ℝ))
  filter_upwards [eventually_mParam_bounds, hn_large, eventually_ge_atTop 3] with n hm hnL hn3
  obtain ⟨_, _, hm_le_n, _⟩ := hm
  let s : ℕ := Nat.ceil (ε * (n : ℝ))
  let k : ℕ := Nat.floor (ε * (s : ℝ))
  have hs_lt : (s : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_le : (k : ℝ) ≤ ε * (s : ℝ) := Nat.floor_le (by positivity)
  have h2k_le : ((2 * k : ℕ) : ℝ) ≤ ε * (n : ℝ) / 4 := by
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2e : 2 * ε ^ 2 ≤ ε / 5 := by nlinarith
    have h2_le : (2 : ℝ) ≤ (ε / 20) * (n : ℝ) := by rw [div_le_iff₀ hε0] at hnL; linarith
    push_cast; nlinarith
  have hnat : ((mParam n).choose 2).choose k ≤ n ^ (2 * k) := by
    calc
      ((mParam n).choose 2).choose k ≤ ((mParam n).choose 2) ^ k := Nat.choose_le_pow _ _
      _ ≤ ((mParam n) ^ 2) ^ k := Nat.pow_le_pow_left (Nat.choose_le_pow _ 2) k
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm_le_n 2) k
      _ = n ^ (2 * k) := by rw [← pow_mul]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  calc
    (((mParam n).choose 2).choose k : ℝ) ≤ (n : ℝ) ^ (2 * k) := by exact_mod_cast hnat
    _ = (n : ℝ) ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast (n : ℝ) (2 * k)).symm
    _ ≤ (n : ℝ) ^ (ε * (n : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hn1 h2k_le

private lemma eventually_bad_pair_pow_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧
        Nat.floor (ε * (Nat.ceil (ε * (n : ℝ)) : ℝ)) ≤ (mParam n).choose 2 ∧
        (((mParam n : ℝ) +
            2 * (Nat.floor (ε * (Nat.ceil (ε * (n : ℝ)) : ℝ)) : ℝ)) /
              (mParam n : ℝ) ^ 2) ^ Nat.ceil (ε * (n : ℝ)) ≤
          (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_pow : ∀ᶠ n : ℕ in atTop, 4 / ε ^ 2 ≤ (Real.log (n : ℝ)) ^ 8 :=
    ((tendsto_pow_atTop (by norm_num : 8 ≠ 0)).comp hlog).eventually
      (eventually_ge_atTop (4 / ε ^ 2))
  have hn_large : ∀ᶠ n : ℕ in atTop, 4 / ε ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 / ε ^ 2))
  have hratio : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 16 / (n : ℝ) ^ (1 / 8 : ℝ) ≤ 1 :=
    (tendsto_log_pow_div_rpow 16 (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_mParam_bounds, hlog_pow, hn_large, hratio,
    eventually_ge_atTop 5] with n hm hlp hnL hrat hn5
  obtain ⟨hm_lb, hm_ub, _, hm3⟩ := hm
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm_pos : (0 : ℝ) < (mParam n : ℝ) := by exact_mod_cast (by omega : 0 < mParam n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog8_pos : 0 < (Real.log (n : ℝ)) ^ 8 := pow_pos hlog_pos 8
  let s : ℕ := Nat.ceil (ε * (n : ℝ))
  let k : ℕ := Nat.floor (ε * (s : ℝ))
  have hs_ge : ε * (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt : (s : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_le : (k : ℝ) ≤ ε * (s : ℝ) := Nat.floor_le (by positivity)
  have hcancel : 4 / ε ^ 2 * ε ^ 2 = 4 := div_mul_cancel₀ 4 (pow_ne_zero 2 hε0.ne')
  have hm_le_eps : (mParam n : ℝ) ≤ (ε ^ 2 / 2) * (n : ℝ) := by
    have hdiv : 2 / (Real.log (n : ℝ)) ^ 8 ≤ ε ^ 2 / 2 := by
      rw [div_le_iff₀ hlog8_pos]
      linarith [mul_le_mul_of_nonneg_right hlp (sq_nonneg ε)]
    exact (hm_ub.trans_eq (by ring : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 8 =
      (2 / (Real.log (n : ℝ)) ^ 8) * (n : ℝ))).trans
      (mul_le_mul_of_nonneg_right hdiv hn_pos.le)
  have h2_le_eps : (2 : ℝ) ≤ (ε ^ 2 / 2) * (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hnL (sq_nonneg ε)]
  have hnum_le : (mParam n : ℝ) + 2 * (k : ℝ) ≤ 3 * ε ^ 2 * (n : ℝ) := by
    have h2e : 2 * ε ≤ 2 := by linarith
    nlinarith
  have hm_sq_lb : (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 16 ≤ (mParam n : ℝ) ^ 2 := by
    exact (by ring : (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 16 =
      ((n : ℝ) / (Real.log (n : ℝ)) ^ 8) ^ 2) ▸
      pow_le_pow_left₀ (div_nonneg hn_pos.le hlog8_pos.le) hm_lb 2
  have hbase_le :
      ((mParam n : ℝ) + 2 * (k : ℝ)) / (mParam n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hm_sq_lb
    have h2 : (3 * ε ^ 2 * (n : ℝ)) / ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 16) =
        3 * ε ^ 2 * ((Real.log (n : ℝ)) ^ 16 / (n : ℝ) ^ (1 / 8 : ℝ)) *
          (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
      have hrpow_split : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [Real.rpow_neg hn_pos.le]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ)).ne',
        (Real.rpow_pos_of_pos hn_pos (7 / 8 : ℝ)).ne']
      exact hrpow_split
    have hcoeff : 3 * ε ^ 2 * ((Real.log (n : ℝ)) ^ 16 / (n : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 := by
      have h3e : 3 * ε ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul h3e hrat (by positivity) (by norm_num)).trans_eq (one_mul 1)
    exact (h1.trans_eq h2).trans
      ((mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn_pos.le _)).trans_eq (one_mul _))
  have hnrpow_le : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ 1 / 4 := by
    have hpow8 : ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ (8 : ℕ) ≤ (1 / 4 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
      have h57 : (4 : ℝ) ^ 8 ≤ (n : ℝ) ^ 7 :=
        (by norm_num : (4 : ℝ) ^ 8 ≤ (5 : ℝ) ^ 7).trans
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn5 : (5 : ℝ) ≤ (n : ℝ)) 7)
      rw [show (1 / 65536 : ℝ) = ((4 : ℝ) ^ 8)⁻¹ by norm_num,
        inv_le_inv₀ (pow_pos hn_pos 7) (by norm_num)]
      exact h57
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4) hpow8
  have hk_le_choose : k ≤ (mParam n).choose 2 := by
    have hm_choose : (mParam n) ^ 2 ≤ 3 * (mParam n).choose 2 := by
      have hdvd : 2 ∣ mParam n * (mParam n - 1) := by
        rcases Nat.even_or_odd (mParam n) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]; exact dvd_mul_of_dvd_left ⟨t, by ring⟩ _
        · rw [ht]; exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
      have h2 : 2 * (mParam n).choose 2 = mParam n * (mParam n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' hdvd
      have hmul := Nat.mul_le_mul_right (mParam n) (by omega : 2 * mParam n ≤ 3 * (mParam n - 1))
      nlinarith
    have hk_real : (k : ℝ) ≤ (mParam n : ℝ) ^ 2 / 8 := by
      have hkm : (2 * (k : ℝ)) / (mParam n : ℝ) ^ 2 ≤
          ((mParam n : ℝ) + 2 * (k : ℝ)) / (mParam n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [mul_div_assoc] at hkm
      have hdiv : (k : ℝ) / (mParam n : ℝ) ^ 2 ≤ 1 / 8 := by linarith [hbase_le.trans hnrpow_le]
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by norm_num)] at hdiv
      linarith
    have hm_choose_r : (mParam n : ℝ) ^ 2 ≤ 3 * ((mParam n).choose 2 : ℝ) := by
      exact_mod_cast hm_choose
    exact_mod_cast (by linarith : (k : ℝ) ≤ ((mParam n).choose 2 : ℝ))
  have hpow_le :
      (((mParam n : ℝ) + 2 * (k : ℝ)) / (mParam n : ℝ) ^ 2) ^ s ≤
        (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) := by
    have hexp_le : -(7 / 8 : ℝ) * (s : ℝ) ≤ -(7 / 8 : ℝ) * ε * (n : ℝ) := by linarith
    calc
      (((mParam n : ℝ) + 2 * (k : ℝ)) / (mParam n : ℝ) ^ 2) ^ s
        ≤ ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
      _ = (n : ℝ) ^ (-(7 / 8 : ℝ) * (s : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  exact ⟨hn3, hk_le_choose, hpow_le⟩

/-- Equation `eq:one pi` of `arXiv:2512.20392`: for fixed `0 < ε < 1/10` and all sufficiently
large `n`, for every `⌈ε n⌉`-pairing `P`, a uniform random map `π : Fin n → Fin (mParam n)` fails
to be `ε`-respectful of `P` with probability at most `n ^ (-(5 / 8) * ε * n)`. -/
lemma measureReal_not_isRespectful_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset (Fin n × Fin n), IsPairing P (Nat.ceil (ε * (n : ℝ))) →
        (unifMapMeasure n).real {π : Fin n → Fin (mParam n) | ¬ IsRespectful π P ε} ≤
          (n : ℝ) ^ (-(5 / 8 : ℝ) * ε * (n : ℝ)) := by
  filter_upwards [eventually_choose_count_le hε0 hε1, eventually_bad_pair_pow_le hε0 hε1,
    eventually_ge_atTop 1] with n hcnt hbad hn1 P hP
  rcases hbad with ⟨hn3, hk_le, hpow_le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have : IsProbabilityMeasure (unifMapMeasure n) := isProbabilityMeasure_unifMapMeasure hn3
  let s : ℕ := Nat.ceil (ε * (n : ℝ))
  let k : ℕ := Nat.floor (ε * (s : ℝ))
  let choices : Finset (Finset {e : Sym2 (Fin (mParam n)) // ¬ e.IsDiag}) :=
    Finset.univ.powersetCard k
  have hsub :
      {π : Fin n → Fin (mParam n) | ¬ IsRespectful π P ε} ⊆
        ⋃ T ∈ choices, ⋂ p ∈ P, badPairEvent n T p := by
    intro π hπ
    obtain ⟨T, hTcard, hTcov⟩ := exists_card_eq_floor_of_not_isRespectful hP hε0 π hπ hk_le
    exact Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hTcard⟩, Set.mem_iInter₂.mpr fun p hpP ↦
        mem_badPairEvent.mpr (hTcov p hpP)⟩⟩
  have hterm : ∀ T ∈ choices,
      (unifMapMeasure n).real (⋂ p ∈ P, badPairEvent n T p) ≤
        (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [unifMapMeasure_real_biInter_badPairEvent hn3 hP T]
    have hprod_le :
        (∏ p ∈ P, (unifMapMeasure n).real (badPairEvent n T p)) ≤
          ∏ _p ∈ P, (((mParam n : ℝ) + 2 * (k : ℝ)) / (mParam n : ℝ) ^ 2) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun p hpP ↦ ?_
      rw [badPairEvent_def, ← hTcard]
      exact unifMapMeasure_real_bad_pair_le hn3 T (((isPairing_iff P s).mp hP).2.1 p hpP)
    rw [Finset.prod_const, ((isPairing_iff P s).mp hP).1] at hprod_le
    exact hprod_le.trans hpow_le
  have hchoices_card : (choices.card : ℝ) ≤ (n : ℝ) ^ (ε * (n : ℝ) / 4) := by
    have hc : choices.card = ((mParam n).choose 2).choose k := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      congr 1
      convert Sym2.card_subtype_not_diag (α := Fin (mParam n))
      exact (Fintype.card_fin (mParam n)).symm
    exact hc ▸ hcnt
  calc
    (unifMapMeasure n).real {π : Fin n → Fin (mParam n) | ¬ IsRespectful π P ε}
      ≤ (unifMapMeasure n).real (⋃ T ∈ choices, ⋂ p ∈ P, badPairEvent n T p) :=
          measureReal_mono hsub (measure_ne_top (unifMapMeasure n) _)
    _ ≤ ∑ T ∈ choices, (unifMapMeasure n).real (⋂ p ∈ P, badPairEvent n T p) :=
          measureReal_biUnion_finset_le choices _
    _ ≤ ∑ _T ∈ choices, (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) := Finset.sum_le_sum hterm
    _ = (choices.card : ℝ) * (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (ε * (n : ℝ) / 4) * (n : ℝ) ^ (-(7 / 8 : ℝ) * ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hchoices_card (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(5 / 8 : ℝ) * ε * (n : ℝ)) := by
          rw [← Real.rpow_add hn_pos,
            show ε * (n : ℝ) / 4 + -(7 / 8 : ℝ) * ε * (n : ℝ) = -(5 / 8 : ℝ) * ε * (n : ℝ) by
              ring]

end SingleMapBound

/-! ### 4. Proof of Lemma `lem:random coupling` -/

section RandomCouplingLemma

private lemma eventually_pairings_card_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.card {P : Finset (Fin n × Fin n) // IsPairing P (Nat.ceil (ε * (n : ℝ)))} : ℝ) ≤
        (n : ℝ) ^ ((9 / 8 : ℝ) * ε * (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge : ∀ᶠ n : ℕ in atTop, 32 * Real.log 2 / ε ≤ Real.log (n : ℝ) :=
    hlog.eventually (eventually_ge_atTop (32 * Real.log 2 / ε))
  have hn_large : ∀ᶠ n : ℕ in atTop, 16 / ε ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 / ε))
  filter_upwards [hlog_ge, hn_large, eventually_ge_atTop 2] with n hlg hnL hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let s : ℕ := Nat.ceil (ε * (n : ℝ))
  have hs_le_n : s ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hs_lt : (s : ℝ) < ε * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnat : Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} ≤ 2 ^ (2 * n) * n ^ s := by
    calc
      Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s}
        ≤ (n.choose s) ^ 2 * s.factorial := card_pairings_le_choose_sq_mul_factorial n s
      _ ≤ (2 ^ n) ^ 2 * s ^ s := Nat.mul_le_mul
          (Nat.pow_le_pow_left (Nat.choose_le_two_pow n s) 2) (Nat.factorial_le_pow s)
      _ ≤ (2 ^ n) ^ 2 * n ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs_le_n s)
      _ = 2 ^ (2 * n) * n ^ s := by rw [← pow_mul, mul_comm n 2]
  have h2pow : (2 : ℝ) ^ (2 * n) ≤ (n : ℝ) ^ (ε * (n : ℝ) / 16) := by
    have h1 : 32 * Real.log 2 ≤ ε * Real.log (n : ℝ) := by rw [div_le_iff₀ hε0] at hlg; linarith
    have hlog2 : Real.log 2 * (2 * (n : ℝ)) ≤ Real.log (n : ℝ) * (ε * (n : ℝ) / 16) := by
      nlinarith
    calc
      (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ ((2 * n : ℕ) : ℝ) := (Real.rpow_natCast 2 (2 * n)).symm
      _ = Real.exp (Real.log 2 * (2 * (n : ℝ))) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; rfl
      _ ≤ Real.exp (Real.log (n : ℝ) * (ε * (n : ℝ) / 16)) := Real.exp_le_exp.mpr hlog2
      _ = (n : ℝ) ^ (ε * (n : ℝ) / 16) :=
            (Real.rpow_def_of_pos hn_pos (ε * (n : ℝ) / 16)).symm
  have hnpow : (n : ℝ) ^ s ≤ (n : ℝ) ^ (ε * (n : ℝ) + ε * (n : ℝ) / 16) := by
    have h1_le : (1 : ℝ) ≤ ε * (n : ℝ) / 16 := by rw [div_le_iff₀ hε0] at hnL; linarith
    have hexp : (s : ℝ) ≤ ε * (n : ℝ) + ε * (n : ℝ) / 16 := by linarith
    exact (Real.rpow_natCast (n : ℝ) s).symm ▸ Real.rpow_le_rpow_of_exponent_le hn1 hexp
  calc
    (Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} : ℝ)
      ≤ (2 : ℝ) ^ (2 * n) * (n : ℝ) ^ s := by exact_mod_cast hnat
    _ ≤ (n : ℝ) ^ (ε * (n : ℝ) / 16) * (n : ℝ) ^ (ε * (n : ℝ) + ε * (n : ℝ) / 16) :=
          mul_le_mul h2pow hnpow (by positivity) (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ ((9 / 8 : ℝ) * ε * (n : ℝ)) := by
          rw [← Real.rpow_add hn_pos,
            show ε * (n : ℝ) / 16 + (ε * (n : ℝ) + ε * (n : ℝ) / 16) =
              (9 / 8 : ℝ) * ε * (n : ℝ) by ring]

/-- Quantitative Lemma `lem:random coupling`: for fixed `0 < ε < 1/10`, eventually
`ℙ[(eventE n ε)ᶜ] ≤ n ^ (-(1 / 8) * ε * n)`. -/
lemma eventually_measureReal_compl_eventE_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∀ᶠ n : ℕ in atTop,
      (sampleMeasure n).real (eventE n ε)ᶜ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ) * ε * (n : ℝ)) := by
  classical
  filter_upwards [measureReal_not_isRespectful_le hε0 hε1, eventually_pairings_card_le hε0 hε1,
    eventually_ge_atTop 3] with n hpi hcnt hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let s : ℕ := Nat.ceil (ε * (n : ℝ))
  let pairings : Finset (Finset (Fin n × Fin n)) := Finset.univ.filter fun P ↦ IsPairing P s
  let bad (P : Finset (Fin n × Fin n)) : Set (Sample n) :=
    {ω | ¬ IsRespectful ω.piR P ε ∧ ¬ IsRespectful ω.piB P ε}
  have hcompl : (eventE n ε)ᶜ = ⋃ P ∈ pairings, bad P := by
    ext ω
    simp only [Set.mem_compl_iff, mem_eventE, not_forall, not_or, Set.mem_iUnion, exists_prop,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, pairings, s, bad]
  have hterm : ∀ P ∈ pairings,
      (sampleMeasure n).real (bad P) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ) * ε * (n : ℝ)) := by
    intro P hP
    let A : Set (Fin n → Fin (mParam n)) := {π | ¬ IsRespectful π P ε}
    have hcomp : (fun ω : Sample n ↦ (ω.piR, ω.piB)) =
        Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd :=
      funext fun ω ↦ Prod.ext (Sample.piR_def ω) (Sample.piB_def ω)
    have hmeas_pair : Measurable (fun ω : Sample n ↦ (ω.piR, ω.piB)) :=
      hcomp ▸ measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hpre : bad P = (fun ω : Sample n ↦ (ω.piR, ω.piB)) ⁻¹' (A ×ˢ A) := by
      ext ω; simp [bad, A]
    have heq : (sampleMeasure n).real (bad P) = ((unifMapMeasure n).real A) ^ 2 := by
      rw [hpre, measureReal_def,
        ← Measure.map_apply hmeas_pair (A.toFinite.measurableSet.prod A.toFinite.measurableSet),
        map_piR_piB_sampleMeasure hn3, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← sq]
    calc
      (sampleMeasure n).real (bad P) = ((unifMapMeasure n).real A) ^ 2 := heq
      _ ≤ ((n : ℝ) ^ (-(5 / 8 : ℝ) * ε * (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ measureReal_nonneg (hpi P (Finset.mem_filter.mp hP).2) 2
      _ = (n : ℝ) ^ (-(5 / 4 : ℝ) * ε * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            show -(5 / 8 : ℝ) * ε * (n : ℝ) * ((2 : ℕ) : ℝ) = -(5 / 4 : ℝ) * ε * (n : ℝ) by
              norm_num; ring]
  have hcard_eq : pairings.card = Nat.card {P : Finset (Fin n × Fin n) // IsPairing P s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (sampleMeasure n).real (eventE n ε)ᶜ = (sampleMeasure n).real (⋃ P ∈ pairings, bad P) := by
          rw [hcompl]
    _ ≤ ∑ P ∈ pairings, (sampleMeasure n).real (bad P) := measureReal_biUnion_finset_le pairings _
    _ ≤ ∑ _P ∈ pairings, (n : ℝ) ^ (-(5 / 4 : ℝ) * ε * (n : ℝ)) := Finset.sum_le_sum hterm
    _ = (pairings.card : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ) * ε * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ ((9 / 8 : ℝ) * ε * (n : ℝ)) * (n : ℝ) ^ (-(5 / 4 : ℝ) * ε * (n : ℝ)) := by
          rw [hcard_eq]; exact mul_le_mul_of_nonneg_right hcnt (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-(1 / 8 : ℝ) * ε * (n : ℝ)) := by
          rw [← Real.rpow_add hn_pos,
            show (9 / 8 : ℝ) * ε * (n : ℝ) + -(5 / 4 : ℝ) * ε * (n : ℝ) =
              -(1 / 8 : ℝ) * ε * (n : ℝ) by ring]

/-- Lemma `lem:random coupling` of `arXiv:2512.20392`: for fixed `0 < ε < 1/10`, the event
`eventE n ε` holds with high probability as `n → ∞`. -/
lemma tendsto_measureReal_compl_eventE {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    Tendsto (fun n : ℕ ↦ (sampleMeasure n).real (eventE n ε)ᶜ) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hn_large : ∀ᶠ n : ℕ in atTop, 8 / ε ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8 / ε))
  filter_upwards [eventually_measureReal_compl_eventE_le hε0 hε1, hn_large,
    eventually_ge_atTop 1] with n hle hnL hn1
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hexp : -(1 / 8 : ℝ) * ε * (n : ℝ) ≤ (-1 : ℝ) := by
    rw [div_le_iff₀ hε0] at hnL
    linarith
  calc
    (sampleMeasure n).real (eventE n ε)ᶜ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ) * ε * (n : ℝ)) := hle
    _ ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1r hexp
    _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)

end RandomCouplingLemma

end Papers.arxiv_2512_20392
