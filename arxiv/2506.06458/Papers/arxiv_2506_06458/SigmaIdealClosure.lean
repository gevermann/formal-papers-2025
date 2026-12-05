module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Waldemar Hołubowski, Sławomir Kusiński, "On the methods of reduction of some types of
Marczewski-Burstin measurable functions to continuous functions on products of perfect sets",
arXiv:2506.06458 (arXiv:2506.06458v2), https://arxiv.org/abs/2506.06458. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Papers.arxiv_2506_06458.BurstinBase

import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.Topology.Instances.CantorSpace

/-!
# General Relative $\sigma$-Closure and Perfect $d$-Cube Fusion

This module formalizes the general relative countable-avoidance criterion for Marczewski–Burstin
bases together with stagewise perfect $d$-cube fusion (`perfectCube_fusion`) and the resulting
$\sigma$-algebra and $\sigma$-ideal closure of $s^d$ (`IsMarczewskiS`) and $s^d_0$
(`IsMarczewskiSNull`) from Section 2 of Hołubowski and Kusiński (`arXiv:2506.06458v2`).

## Main declarations

- `Papers.arxiv_2506_06458.isMarczewskiBurstinNull_iUnion_of_rel_avoid`,
  `Papers.arxiv_2506_06458.isMarczewskiBurstin_iUnion_of_rel_avoid`,
  `Papers.arxiv_2506_06458.marczewskiBurstinMeasurableSpace`,
  `Papers.arxiv_2506_06458.exists_isOpen_inter_subset_of_finite_disjoint_isClosed_cover`
- `Papers.arxiv_2506_06458.exists_isCompact_perfect_nonempty_ediam_le`,
  `Papers.arxiv_2506_06458.fintypeActiveLe`,
  `Papers.arxiv_2506_06458.fintypeActiveLt`
- `Papers.arxiv_2506_06458.perfectCube_fusion`,
  `Papers.arxiv_2506_06458.exists_perfectCube_subset_disjoint_iUnion`
- `Papers.arxiv_2506_06458.IsMarczewskiSNull.iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiS.iUnion`,
  `Papers.arxiv_2506_06458.IsMarczewskiS.iInter`,
  `Papers.arxiv_2506_06458.marczewskiSMeasurableSpace`

## Source correspondence

In `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`):
- Section 2 (Proposition at L176–178 and proof L179–244):
  `isMarczewskiBurstin_iUnion_of_rel_avoid`, `perfectCube_fusion`,
  `exists_perfectCube_subset_disjoint_iUnion`, `IsMarczewskiSNull.iUnion`,
  `IsMarczewskiS.iUnion`, `IsMarczewskiS.iInter`, `marczewskiSMeasurableSpace`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2506_06458

open Set Filter Function Topology Descriptive
open scoped ENNReal

section GeneralSigmaClosure

variable {Ω : Type*}

/-- Characterization of `IsMarczewskiBurstinNull` relative to `{Q ∈ ℱ | Q ⊆ P}`. -/
lemma isMarczewskiBurstinNull_subcubes_iff {ℱ : Set (Set Ω)} {P A : Set Ω} :
    IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} A ↔
      ∀ Q ∈ ℱ, Q ⊆ P → ∃ R ∈ ℱ, R ⊆ Q ∧ Disjoint R A := by
  rw [isMarczewskiBurstinNull_iff_disjoint]
  refine ⟨fun h Q hQ hQP ↦ ?_, fun h Q ⟨hQ, hQP⟩ ↦ ?_⟩
  · obtain ⟨R, ⟨hR, -⟩, hRQ, hRA⟩ := h Q ⟨hQ, hQP⟩
    exact ⟨R, hR, hRQ, hRA⟩
  · obtain ⟨R, hR, hRQ, hRA⟩ := h Q hQ hQP
    exact ⟨R, ⟨hR, hRQ.trans hQP⟩, hRQ, hRA⟩

/-- Every $\mathcal{S}_0(\mathcal{F})$-null set is null relative to `{Q ∈ ℱ | Q ⊆ P}`. -/
lemma IsMarczewskiBurstinNull.subcubes {ℱ : Set (Set Ω)} {A : Set Ω}
    (hA : IsMarczewskiBurstinNull ℱ A) (P : Set Ω) :
    IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} A := by
  rw [isMarczewskiBurstinNull_subcubes_iff]
  intro Q hQ _
  exact (isMarczewskiBurstinNull_iff_disjoint.mp hA) Q hQ

/-- Relative countable avoidance implies $\sigma$-ideal closure of `IsMarczewskiBurstinNull ℱ`. -/
theorem isMarczewskiBurstinNull_iUnion_of_rel_avoid {ℱ : Set (Set Ω)}
    (hAvoid : ∀ P ∈ ℱ, ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (B n)) →
      ∃ Q ∈ ℱ, Q ⊆ P ∧ Disjoint Q (⋃ n, B n))
    {B : ℕ → Set Ω} (hB : ∀ n : ℕ, IsMarczewskiBurstinNull ℱ (B n)) :
    IsMarczewskiBurstinNull ℱ (⋃ n, B n) := by
  rw [isMarczewskiBurstinNull_iff_disjoint]
  intro P hP
  exact hAvoid P hP B fun n ↦ (hB n).subcubes P

/-- Relative countable avoidance passes to subcube families `{Q ∈ ℱ | Q ⊆ P}`. -/
theorem isMarczewskiBurstinNull_subcubes_iUnion_of_rel_avoid {ℱ : Set (Set Ω)}
    (hAvoid : ∀ P ∈ ℱ, ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (B n)) →
      ∃ Q ∈ ℱ, Q ⊆ P ∧ Disjoint Q (⋃ n, B n))
    {P : Set Ω} {B : ℕ → Set Ω}
    (hB : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (B n)) :
    IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (⋃ n, B n) := by
  rw [isMarczewskiBurstinNull_subcubes_iff]
  intro Q hQ hQP
  refine hAvoid Q hQ B fun n ↦ ?_
  rw [isMarczewskiBurstinNull_subcubes_iff]
  intro R hR hRQ
  exact (isMarczewskiBurstinNull_subcubes_iff.mp (hB n)) R hR (hRQ.trans hQP)

/-- General Marczewski–Burstin countable union closure deduced from relative countable
avoidance. -/
theorem isMarczewskiBurstin_iUnion_of_rel_avoid {ℱ : Set (Set Ω)}
    (hAvoid : ∀ P ∈ ℱ, ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (B n)) →
      ∃ Q ∈ ℱ, Q ⊆ P ∧ Disjoint Q (⋃ n, B n))
    {A : ℕ → Set Ω} (hA : ∀ n : ℕ, IsMarczewskiBurstin ℱ (A n)) :
    IsMarczewskiBurstin ℱ (⋃ n, A n) := by
  rw [isMarczewskiBurstin_iff_subset_or_disjoint]
  intro P hP
  by_cases hex : ∃ n : ℕ, ∃ Q ∈ ℱ, Q ⊆ P ∧ Q ⊆ A n
  · obtain ⟨n, Q, hQ, hQP, hQA⟩ := hex
    exact ⟨Q, hQ, hQP, Or.inl (hQA.trans (subset_iUnion A n))⟩
  · have hrel : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (A n) := by
      intro n
      rw [isMarczewskiBurstinNull_subcubes_iff]
      intro Q hQ hQP
      obtain ⟨R, hR, hRQ, hRA | hRD⟩ :=
        (isMarczewskiBurstin_iff_subset_or_disjoint.mp (hA n)) Q hQ
      · exact False.elim (hex ⟨n, R, hR, hRQ.trans hQP, hRA⟩)
      · exact ⟨R, hR, hRQ, hRD⟩
    obtain ⟨Q, hQ, hQP, hQD⟩ := hAvoid P hP A hrel
    exact ⟨Q, hQ, hQP, Or.inr hQD⟩

/-- Countable intersection closure of `IsMarczewskiBurstin ℱ` deduced by complementation. -/
theorem isMarczewskiBurstin_iInter_of_iUnion {ℱ : Set (Set Ω)}
    (hiUnion : ∀ B : ℕ → Set Ω, (∀ n, IsMarczewskiBurstin ℱ (B n)) →
      IsMarczewskiBurstin ℱ (⋃ n, B n))
    {A : ℕ → Set Ω} (hA : ∀ n : ℕ, IsMarczewskiBurstin ℱ (A n)) :
    IsMarczewskiBurstin ℱ (⋂ n, A n) := by
  rw [← isMarczewskiBurstin_compl_iff, compl_iInter]
  exact hiUnion (fun n ↦ (A n)ᶜ) fun n ↦ (hA n).compl

/-- Bundled `MeasurableSpace` structure whose measurable sets are `IsMarczewskiBurstin ℱ`, given
relative countable avoidance for `ℱ`. -/
@[instance_reducible]
def marczewskiBurstinMeasurableSpace (ℱ : Set (Set Ω))
    (hAvoid : ∀ P ∈ ℱ, ∀ B : ℕ → Set Ω,
      (∀ n, IsMarczewskiBurstinNull {Q ∈ ℱ | Q ⊆ P} (B n)) →
      ∃ Q ∈ ℱ, Q ⊆ P ∧ Disjoint Q (⋃ n, B n)) :
    MeasurableSpace Ω where
  MeasurableSet' := IsMarczewskiBurstin ℱ
  measurableSet_empty := isMarczewskiBurstin_empty ℱ
  measurableSet_compl _ h := h.compl
  measurableSet_iUnion _ h := isMarczewskiBurstin_iUnion_of_rel_avoid hAvoid h

/-- If $Q$ is covered by a finite pairwise-disjoint family of closed sets $U_i$, every $x \in Q$
admits an open neighborhood $O \ni x$ with $Q \cap O \subseteq U_i$ for the unique $i$ containing
$x$. -/
theorem exists_isOpen_inter_subset_of_finite_disjoint_isClosed_cover [TopologicalSpace Ω]
    {Q : Set Ω} {ι : Type*} [Finite ι] {U : ι → Set Ω}
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (Disjoint on U))
    (hcover : Q ⊆ ⋃ i, U i) {x : Ω} (hx : x ∈ Q) :
    ∃ i : ι, ∃ O : Set Ω, IsOpen O ∧ x ∈ O ∧ Q ∩ O ⊆ U i := by
  classical
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  let O : Set Ω := (⋃ j ∈ {j : ι | j ≠ i}, U j)ᶜ
  have hO_open : IsOpen O :=
    ((Set.toFinite {j : ι | j ≠ i}).isClosed_biUnion fun j _ ↦ hclosed j).isOpen_compl
  have hxO : x ∈ O := by
    simp only [O, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
    intro j hj hxj
    exact Set.disjoint_left.mp (hdisj hj) hxj hxi
  refine ⟨i, O, hO_open, hxO, fun y ⟨hyQ, hyO⟩ ↦ ?_⟩
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover hyQ)
  by_cases hji : j = i
  · exact hji ▸ hyj
  · simp only [O, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hyO
    exact False.elim (hyO j hji hyj)

end GeneralSigmaClosure

section PerfectCubeSigmaClosure

private lemma perfect_range_of_continuous_injective {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : (ℕ → Bool) → Z} (hg_cont : Continuous g) (hg_inj : Injective g) :
    IsCompact (range g) ∧ Perfect (range g) ∧ (range g).Nonempty := by
  have hcomp : IsCompact (range g) := isCompact_range hg_cont
  refine ⟨hcomp, ⟨hcomp.isClosed, preperfect_iff_nhds.mpr ?_⟩, range_nonempty g⟩
  rintro _ ⟨w, rfl⟩ U hU
  let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
  have h_tendsto : Tendsto wSeq atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
      fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
  obtain ⟨n, hnU⟩ := (((hg_cont.tendsto w).comp h_tendsto).eventually hU).exists
  refine ⟨g (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩, hg_inj.ne fun h ↦ ?_⟩
  have h_coord : wSeq n n = w n := congrFun h n
  simp [wSeq] at h_coord

/-- Every nonempty perfect subset $P$ of a complete metric space contains a compact nonempty
perfect subset $Q \subseteq P$ of arbitrarily small positive extended diameter $\varepsilon$. -/
theorem exists_isCompact_perfect_nonempty_ediam_le {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] {P : Set Z} (hP : Perfect P) (hne : P.Nonempty)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Q ⊆ P, IsCompact Q ∧ Perfect Q ∧ Q.Nonempty ∧ Metric.ediam Q ≤ ε := by
  obtain ⟨f, hf_range, hf_cont, hf_inj⟩ := hP.exists_nat_bool_injection hne
  let x₀ : ℕ → Bool := fun _ ↦ false
  have hnhds : f ⁻¹' Metric.eball (f x₀) (ε / 2) ∈ 𝓝 x₀ :=
    (Metric.isOpen_eball.preimage hf_cont).mem_nhds
      (Metric.mem_eball_self (ENNReal.half_pos hε.ne'))
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  let N : ℕ := I.sup id + 1
  let w : List Bool := List.replicate N false
  have h_ball : PiNat.wordCylinder w ⊆ f ⁻¹' Metric.eball (f x₀) (ε / 2) := fun y hy ↦
    hsub fun i hi ↦ by
      have hi_len : i < w.length := by
        simpa [w, N] using Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have hyi : y i = false := by
        simpa [w] using PiNat.mem_wordCylinder_iff.mp hy i hi_len
      simpa [x₀, hyi] using mem_of_mem_nhds (ht i)
  let g : (ℕ → Bool) → Z := f ∘ PiNat.prependWord w
  have hg_cont : Continuous g := hf_cont.comp (PiNat.continuous_prependWord w)
  have hg_inj : Injective g := hf_inj.comp (PiNat.prependWord_injective w)
  obtain ⟨hcomp, hperf, hne_g⟩ := perfect_range_of_continuous_injective hg_cont hg_inj
  have h_sub : range g ⊆ P := (range_comp_subset_range _ _).trans hf_range
  have h_ediam : Metric.ediam (range g) ≤ ε := by
    rw [show range g = f '' PiNat.wordCylinder w by rw [range_comp, PiNat.range_prependWord]]
    calc
      Metric.ediam (f '' PiNat.wordCylinder w) ≤ Metric.ediam (Metric.eball (f x₀) (ε / 2)) :=
        Metric.ediam_mono (image_subset_iff.mpr h_ball)
      _ ≤ 2 * (ε / 2) := Metric.ediam_eball_le
      _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  exact ⟨range g, h_sub, hcomp, hperf, hne_g, h_ediam⟩

private lemma exists_fin_bool_disjoint_isCompact_perfect_ediam_le {Z : Type*} [MetricSpace Z]
    [CompleteSpace Z] {S : Set Z} (hS : Perfect S) (hne : S.Nonempty) (k : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ G : (Fin k → Bool) → Set Z,
      (∀ w, G w ⊆ S ∧ IsCompact (G w) ∧ Perfect (G w) ∧ (G w).Nonempty ∧
        Metric.ediam (G w) ≤ ε) ∧
      Pairwise (Disjoint on G) := by
  obtain ⟨P, hP_disj, hP⟩ := hS.exists_disjoint_family_isCompact_perfect_nonempty hne
  let emb : (Fin k → Bool) → (ℕ → Bool) := fun w i ↦ if hi : i < k then w ⟨i, hi⟩ else false
  have hemb_inj : Injective emb := fun w₁ w₂ hEq ↦ funext fun ⟨i, hi⟩ ↦ by
    simpa [emb, hi] using congrFun hEq i
  choose G hG using fun w : Fin k → Bool ↦
    exists_isCompact_perfect_nonempty_ediam_le (hP (emb w)).2.1 (hP (emb w)).2.2.1 hε
  refine ⟨G, fun w ↦ ⟨(hG w).1.trans (hP (emb w)).2.2.2, (hG w).2.1, (hG w).2.2.1,
    (hG w).2.2.2.1, (hG w).2.2.2.2⟩, fun w₁ w₂ hw ↦ ?_⟩
  exact (hP_disj (hemb_inj.ne hw)).mono (hG w₁).1 (hG w₂).1

/-- Finite index instance on active coordinates `{m : CubeIdx d // m.1 ≤ n}`. -/
@[instance_reducible]
noncomputable def fintypeActiveLe (d : ℕ∞) (n : ℕ) :
    Fintype {m : CubeIdx d // m.1 ≤ n} :=
  Fintype.ofInjective (fun m : {m : CubeIdx d // m.1 ≤ n} ↦
    (⟨m.1.1, Nat.lt_succ_of_le m.2⟩ : Fin (n + 1)))
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (congrArg Fin.val h))

/-- Finite index instance on strictly active coordinates `{m : CubeIdx d // m.1 < n}`. -/
@[instance_reducible]
noncomputable def fintypeActiveLt (d : ℕ∞) (n : ℕ) :
    Fintype {m : CubeIdx d // m.1 < n} :=
  Fintype.ofInjective (fun m : {m : CubeIdx d // m.1 < n} ↦ (⟨m.1.1, m.2⟩ : Fin n))
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Subtype.ext (Subtype.ext (congrArg Fin.val h))

private structure PerfectFusionState {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, MetricSpace (X m)] (F₀ : ∀ m, Set (X m)) (n : ℕ) where
  Q : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m)
  R : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m)
  hQ : ∀ m (hm : m.1 ≤ n) t, Q m hm t ⊆ F₀ m ∧ IsCompact (Q m hm t) ∧ Perfect (Q m hm t) ∧
    (Q m hm t).Nonempty ∧ Metric.ediam (Q m hm t) ≤ (1 / 2 : ℝ≥0∞) ^ n
  hQ_disj : ∀ m (hm : m.1 ≤ n), Pairwise (Disjoint on Q m hm)
  hR : ∀ m (hm : ¬ m.1 ≤ n), R m hm ⊆ F₀ m ∧ Perfect (R m hm) ∧ (R m hm).Nonempty

private def perfectStageCube {d : ℕ∞} {X : CubeIdx d → Type*} {n : ℕ}
    (Q : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m))
    (R : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m))
    (τ : {m : CubeIdx d // m.1 ≤ n} → (Fin n → Bool)) : Set (∀ m, X m) :=
  Set.univ.pi fun m ↦ if hm : m.1 ≤ n then Q m hm (τ ⟨m, hm⟩) else R m hm

private lemma perfectStageRefineList {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, MetricSpace (X m)] {F₀ : ∀ m, Set (X m)} {n : ℕ}
    {Φ : Set (∀ m, X m) → Prop}
    (hΦ_mono : ∀ {U V}, V ⊆ U → Φ U → Φ V)
    (hΦ_dense : ∀ U ∈ perfectCubes d X, U ⊆ Set.univ.pi F₀ →
      ∃ V ∈ perfectCubes d X, V ⊆ U ∧ Φ V)
    (Q₀ : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m))
    (R₀ : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m))
    (hQ₀ : ∀ m (hm : m.1 ≤ n) t, Q₀ m hm t ⊆ F₀ m ∧ Perfect (Q₀ m hm t) ∧ (Q₀ m hm t).Nonempty)
    (hR₀ : ∀ m (hm : ¬ m.1 ≤ n), R₀ m hm ⊆ F₀ m ∧ Perfect (R₀ m hm) ∧ (R₀ m hm).Nonempty)
    (l : List ({m : CubeIdx d // m.1 ≤ n} → (Fin n → Bool))) :
    ∃ (Q' : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m))
      (R' : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m)),
      (∀ m hm t, Q' m hm t ⊆ Q₀ m hm t ∧ Perfect (Q' m hm t) ∧ (Q' m hm t).Nonempty) ∧
      (∀ m hm, R' m hm ⊆ R₀ m hm ∧ Perfect (R' m hm) ∧ (R' m hm).Nonempty) ∧
      ∀ τ ∈ l, Φ (perfectStageCube Q' R' τ) := by
  classical
  induction l with
  | nil =>
    exact ⟨Q₀, R₀, fun m hm t ↦ ⟨Subset.rfl, (hQ₀ m hm t).2⟩,
      fun m hm ↦ ⟨Subset.rfl, (hR₀ m hm).2⟩, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons τ₀ l ih =>
    obtain ⟨Q₁, R₁, hQ₁, hR₁, hl⟩ := ih
    let U : Set (∀ m, X m) := perfectStageCube Q₁ R₁ τ₀
    have hU_perf : U ∈ perfectCubes d X := by
      rw [mem_perfectCubes_iff, isPerfectCube_iff]
      refine ⟨fun m ↦ if hm : m.1 ≤ n then Q₁ m hm (τ₀ ⟨m, hm⟩) else R₁ m hm, fun m ↦ ?_, rfl⟩
      by_cases hm : m.1 ≤ n
      · simpa [hm] using (hQ₁ m hm (τ₀ ⟨m, hm⟩)).2
      · simpa [hm] using (hR₁ m hm).2
    have hU_sub : U ⊆ Set.univ.pi F₀ := fun x hx m _ ↦ by
      by_cases hm : m.1 ≤ n
      · exact (hQ₀ m hm _).1 ((hQ₁ m hm _).1
          (by simpa [U, perfectStageCube, hm] using hx m trivial))
      · exact (hR₀ m hm).1 ((hR₁ m hm).1
          (by simpa [U, perfectStageCube, hm] using hx m trivial))
    obtain ⟨V, hV_mem, hVU, hΦV⟩ := hΦ_dense U hU_perf hU_sub
    rw [mem_perfectCubes_iff, isPerfectCube_iff] at hV_mem
    rcases hV_mem with ⟨G, hG, rfl⟩
    have hG_sub : ∀ m, G m ⊆ if hm : m.1 ≤ n then Q₁ m hm (τ₀ ⟨m, hm⟩) else R₁ m hm := by
      choose g hg using fun k ↦ (hG k).2
      intro m y hy
      have hmem : Function.update g m y ∈ Set.univ.pi G := fun k _ ↦ by
        rcases eq_or_ne k m with rfl | hne
        · simp [hy]
        · simp [hne, hg k]
      simpa [U, perfectStageCube] using hVU hmem m (mem_univ m)
    let Q₂ : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m) :=
      fun m hm t ↦ if t = τ₀ ⟨m, hm⟩ then G m else Q₁ m hm t
    let R₂ : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m) := fun m _ ↦ G m
    have hcube_eq : perfectStageCube Q₂ R₂ τ₀ = Set.univ.pi G := by
      ext x; simp [perfectStageCube, Q₂, R₂]
    have hcube_sub : ∀ τ, perfectStageCube Q₂ R₂ τ ⊆ perfectStageCube Q₁ R₁ τ := by
      intro τ x hx m _
      by_cases hm : m.1 ≤ n
      · by_cases ht : τ ⟨m, hm⟩ = τ₀ ⟨m, hm⟩
        · have hxG : x m ∈ G m := by simpa [perfectStageCube, hm, Q₂, ht] using hx m trivial
          have hsub := hG_sub m hxG
          simpa [perfectStageCube, hm, ht] using hsub
        · simpa [perfectStageCube, hm, Q₂, ht] using hx m trivial
      · have hxG : x m ∈ G m := by simpa [perfectStageCube, hm, R₂] using hx m trivial
        simpa [perfectStageCube, hm] using hG_sub m hxG
    refine ⟨Q₂, R₂, fun m hm t ↦ ?_, fun m hm ↦ ?_, ?_⟩
    · by_cases ht : t = τ₀ ⟨m, hm⟩
      · simp only [Q₂, ht, ↓reduceIte]
        exact ⟨fun y hy ↦ (hQ₁ m hm _).1 (by simpa [hm] using hG_sub m hy), hG m⟩
      · simpa [Q₂, ht] using hQ₁ m hm t
    · exact ⟨fun y hy ↦ (hR₁ m hm).1 (by simpa [hm] using hG_sub m hy), hG m⟩
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτl
      · exact hcube_eq ▸ hΦV
      · exact hΦ_mono (hcube_sub τ) (hl τ hτl)

/-- **Perfect $d$-cube fusion**: given a perfect $d$-cube $P \subseteq \prod_{m < d} X_m$ in a
product of completely metrizable spaces and a sequence of downward-closed properties $\Phi_n$ each
dense in perfect subcubes of $P$, there exists a perfect $d$-cube $Q \subseteq P$ which at every
stage $n$ is covered by a finite pairwise-disjoint family of closed perfect subcubes satisfying
$\Phi_n$. -/
theorem perfectCube_fusion {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X)
    {Φ : ℕ → Set (∀ m, X m) → Prop}
    (hΦ_mono : ∀ n {U V}, V ⊆ U → Φ n U → Φ n V)
    (hΦ_dense : ∀ n U, U ∈ perfectCubes d X → U ⊆ P → ∃ V ∈ perfectCubes d X, V ⊆ U ∧ Φ n V) :
    ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧
      ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set (∀ m, X m)),
        (∀ i, U i ∈ perfectCubes d X ∧ U i ⊆ P ∧ IsClosed (U i) ∧ Φ n (U i)) ∧
        Pairwise (Disjoint on U) ∧ Q ⊆ ⋃ i, U i := by
  classical
  let := fun m ↦ TopologicalSpace.upgradeIsCompletelyMetrizable (X m)
  rw [mem_perfectCubes_iff, isPerfectCube_iff] at hP
  rcases hP with ⟨F₀, hF₀, rfl⟩
  have hε_pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ n :=
    fun n ↦ ENNReal.pow_pos (by simp) n
  -- Initial state n = 0
  choose Q₀_init hQ₀_init using fun m : CubeIdx d ↦
    exists_isCompact_perfect_nonempty_ediam_le (hF₀ m).1 (hF₀ m).2 (hε_pos 0)
  let state0 : PerfectFusionState F₀ 0 :=
    { Q := fun m _ _ ↦ Q₀_init m
      R := fun m _ ↦ F₀ m
      hQ := fun m _ _ ↦ hQ₀_init m
      hQ_disj := fun _ _ t₁ t₂ hne ↦ False.elim (hne (Subsingleton.elim t₁ t₂))
      hR := fun m _ ↦ ⟨Subset.rfl, hF₀ m⟩ }
  -- Step function n → n + 1 together with the refined intermediate cubes (Q*, R*)
  have hstep : ∀ (n : ℕ) (st : PerfectFusionState F₀ n),
      ∃ (Qstar : ∀ m : CubeIdx d, m.1 ≤ n → (Fin n → Bool) → Set (X m))
        (Rstar : ∀ m : CubeIdx d, ¬ m.1 ≤ n → Set (X m))
        (st' : PerfectFusionState F₀ (n + 1)),
        (∀ m hm t, Qstar m hm t ⊆ st.Q m hm t ∧ IsCompact (Qstar m hm t) ∧
          Perfect (Qstar m hm t) ∧ (Qstar m hm t).Nonempty) ∧
        (∀ m hm, Rstar m hm ⊆ st.R m hm ∧ Perfect (Rstar m hm) ∧ (Rstar m hm).Nonempty) ∧
        (∀ τ : {m : CubeIdx d // m.1 ≤ n} → (Fin n → Bool),
          Φ n (perfectStageCube Qstar Rstar τ)) ∧
        (∀ m (hm : m.1 ≤ n) (hm' : m.1 ≤ n + 1) (t' : Fin (n + 1) → Bool),
          st'.Q m hm' t' ⊆ Qstar m hm (fun i ↦ t' i.castSucc)) ∧
        (∀ m (hm : ¬ m.1 ≤ n) (hm' : m.1 ≤ n + 1) (t' : Fin (n + 1) → Bool),
          st'.Q m hm' t' ⊆ Rstar m hm) ∧
        (∀ m (hm : ¬ m.1 ≤ n) (hm' : ¬ m.1 ≤ n + 1), st'.R m hm' ⊆ Rstar m hm) := by
    intro n st
    let _ : Fintype {m : CubeIdx d // m.1 ≤ n} := fintypeActiveLe d n
    let Assign := {m : CubeIdx d // m.1 ≤ n} → (Fin n → Bool)
    obtain ⟨Qstar, Rstar, hQs, hRs, hΦ_list⟩ :=
      perfectStageRefineList (hΦ_mono n) (hΦ_dense n) st.Q st.R
        (fun m hm t ↦ ⟨(st.hQ m hm t).1, (st.hQ m hm t).2.2.1, (st.hQ m hm t).2.2.2.1⟩)
        st.hR (Finset.univ : Finset Assign).toList
    have hQs_comp : ∀ m hm t, IsCompact (Qstar m hm t) := fun m hm t ↦
      (st.hQ m hm t).2.1.of_isClosed_subset (hQs m hm t).2.1.closed (hQs m hm t).1
    choose splitBin hsplitBin hsplitBin_disj using fun (m : CubeIdx d) (hm : m.1 ≤ n)
        (t : Fin n → Bool) ↦
      exists_fin_bool_disjoint_isCompact_perfect_ediam_le
        (hQs m hm t).2.1 (hQs m hm t).2.2 1 (hε_pos (n + 1))
    choose splitNew hsplitNew hsplitNew_disj using fun (m : CubeIdx d) (hm : ¬ m.1 ≤ n) ↦
      exists_fin_bool_disjoint_isCompact_perfect_ediam_le
        (hRs m hm).2.1 (hRs m hm).2.2 (n + 1) (hε_pos (n + 1))
    let Qnext : ∀ m : CubeIdx d, m.1 ≤ n + 1 → (Fin (n + 1) → Bool) → Set (X m) :=
      fun m _ t' ↦
        if hm : m.1 ≤ n then
          splitBin m hm (fun i ↦ t' i.castSucc) (fun _ ↦ t' (Fin.last n))
        else
          splitNew m hm t'
    let Rnext : ∀ m : CubeIdx d, ¬ m.1 ≤ n + 1 → Set (X m) :=
      fun m hm' ↦ Rstar m (fun hm ↦ hm' (Nat.le_succ_of_le hm))
    have hQnext : ∀ m (hm' : m.1 ≤ n + 1) t', Qnext m hm' t' ⊆ F₀ m ∧
        IsCompact (Qnext m hm' t') ∧ Perfect (Qnext m hm' t') ∧
        (Qnext m hm' t').Nonempty ∧ Metric.ediam (Qnext m hm' t') ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      intro m hm' t'
      by_cases hm : m.1 ≤ n
      · have hb := hsplitBin m hm (fun i ↦ t' i.castSucc) (fun _ ↦ t' (Fin.last n))
        simp only [Qnext, hm, ↓reduceDIte]
        exact ⟨hb.1.trans ((hQs m hm _).1.trans (st.hQ m hm _).1), hb.2⟩
      · have hn := hsplitNew m hm t'
        simp only [Qnext, hm, ↓reduceDIte]
        exact ⟨hn.1.trans ((hRs m hm).1.trans (st.hR m hm).1), hn.2⟩
    have hQnext_disj : ∀ m (hm' : m.1 ≤ n + 1), Pairwise (Disjoint on Qnext m hm') := by
      intro m hm' t₁ t₂ hne
      change Disjoint (Qnext m hm' t₁) (Qnext m hm' t₂)
      by_cases hm : m.1 ≤ n
      · simp only [Qnext, hm, ↓reduceDIte]
        by_cases hinit : (fun i : Fin n ↦ t₁ i.castSucc) = (fun i : Fin n ↦ t₂ i.castSucc)
        · have hlast : (fun _ : Fin 1 ↦ t₁ (Fin.last n)) ≠ (fun _ : Fin 1 ↦ t₂ (Fin.last n)) := by
            intro hEq
            apply hne
            ext j
            exact Fin.lastCases (motive := fun j ↦ t₁ j = t₂ j)
              (congrFun hEq 0) (fun i ↦ congrFun hinit i) j
          rw [hinit]
          exact hsplitBin_disj m hm _ hlast
        · have hdisj_parent := (st.hQ_disj m hm hinit).mono
            (hQs m hm (fun i ↦ t₁ i.castSucc)).1 (hQs m hm (fun i ↦ t₂ i.castSucc)).1
          exact hdisj_parent.mono (hsplitBin m hm _ _).1 (hsplitBin m hm _ _).1
      · simp only [Qnext, hm, ↓reduceDIte]
        exact hsplitNew_disj m hm hne
    have hRnext : ∀ m (hm' : ¬ m.1 ≤ n + 1),
        Rnext m hm' ⊆ F₀ m ∧ Perfect (Rnext m hm') ∧ (Rnext m hm').Nonempty := by
      intro m hm'
      have hm : ¬ m.1 ≤ n := fun h ↦ hm' (Nat.le_succ_of_le h)
      exact ⟨(hRs m hm).1.trans (st.hR m hm).1, (hRs m hm).2⟩
    refine ⟨Qstar, Rstar, ⟨Qnext, Rnext, hQnext, hQnext_disj, hRnext⟩,
      fun m hm t ↦ ⟨(hQs m hm t).1, hQs_comp m hm t, (hQs m hm t).2⟩,
      hRs, fun τ ↦ hΦ_list τ (Finset.mem_toList.mpr (Finset.mem_univ τ)),
      fun m hm hm' t' ↦ ?_, fun m hm hm' t' ↦ ?_, fun m hm hm' ↦ ?_⟩
    · simp only [Qnext, hm, ↓reduceDIte]
      exact (hsplitBin m hm _ _).1
    · simp only [Qnext, hm, ↓reduceDIte]
      exact (hsplitNew m hm t').1
    · exact Subset.rfl
  choose Qstar Rstar nextState hQs_prop hRs_prop hΦ_stage hQ_sub_Qs hQ_sub_Rs hR_sub_Rs
    using hstep
  let st : ∀ n : ℕ, PerfectFusionState F₀ n := fun n ↦ Nat.rec state0 (fun k s ↦ nextState k s) n
  have hst_succ : ∀ k : ℕ, st (k + 1) = nextState k (st k) := fun _ ↦ rfl
  let L : ∀ m : CubeIdx d, ℕ → Set (X m) := fun m k ↦
    ⋃ t : Fin (m.1 + k) → Bool, (st (m.1 + k)).Q m (Nat.le_add_right m.1 k) t
  have hL_comp : ∀ m k, IsCompact (L m k) := fun m k ↦
    isCompact_iUnion fun t ↦ ((st (m.1 + k)).hQ m _ t).2.1
  have hL_closed : ∀ m k, IsClosed (L m k) := fun m k ↦ (hL_comp m k).isClosed
  have hL_step : ∀ m k, L m (k + 1) ⊆ L m k := by
    intro m k y hy
    obtain ⟨t', ht'⟩ := mem_iUnion.mp hy
    have hsub1 : (st (m.1 + k + 1)).Q m (Nat.le_add_right m.1 (k + 1)) t' ⊆
        Qstar (m.1 + k) (st (m.1 + k)) m (Nat.le_add_right m.1 k) (fun i ↦ t' i.castSucc) :=
      hQ_sub_Qs (m.1 + k) (st (m.1 + k)) m (Nat.le_add_right m.1 k) _ t'
    have hsub2 := (hQs_prop (m.1 + k) (st (m.1 + k)) m (Nat.le_add_right m.1 k)
      (fun i ↦ t' i.castSucc)).1
    exact mem_iUnion.mpr ⟨fun i ↦ t' i.castSucc, hsub2 (hsub1 ht')⟩
  have hL_anti : ∀ m, Antitone (L m) := fun m ↦ antitone_nat_of_succ_le (hL_step m)
  let Q_final : ∀ m : CubeIdx d, Set (X m) := fun m ↦ ⋂ k : ℕ, L m k
  have hmem_L : ∀ {m : CubeIdx d} {k n' : ℕ} (hEq : n' = m.1 + k) (hm' : m.1 ≤ n')
      {y : X m} (t : Fin n' → Bool), y ∈ (st n').Q m hm' t → y ∈ L m k := by
    rintro m k _ rfl _ _ t hy
    exact mem_iUnion.mpr ⟨t, hy⟩
  have hdest_L : ∀ {m : CubeIdx d} {k n' : ℕ} (hEq : m.1 + k = n') (hm' : m.1 ≤ n')
      {y : X m}, y ∈ L m k → ∃ t : Fin n' → Bool, y ∈ (st n').Q m hm' t := by
    rintro m k _ rfl _ y hy
    exact mem_iUnion.mp hy
  -- Every node (st n).Q m hm t₀ meets Q_final m
  have hnode_nonempty : ∀ (m : CubeIdx d) (n : ℕ) (hm : m.1 ≤ n) (t₀ : Fin n → Bool),
      (Q_final m ∩ (st n).Q m hm t₀).Nonempty := by
    intro m n hm t₀
    let Sub : ℕ → Set (X m) := fun j ↦
      ⋃ (t : Fin (n + j) → Bool)
        (_ : ∀ i : Fin n, t ⟨i.1, i.2.trans_le (Nat.le_add_right n j)⟩ = t₀ i),
        (st (n + j)).Q m (hm.trans (Nat.le_add_right n j)) t
    have hSub_comp : ∀ j, IsCompact (Sub j) := fun j ↦
      isCompact_iUnion fun t ↦ by
        by_cases hp : ∀ i : Fin n, t ⟨i.1, i.2.trans_le (Nat.le_add_right n j)⟩ = t₀ i
        · simpa [hp] using ((st (n + j)).hQ m _ t).2.1
        · simp [hp]
    have hSub_ne : ∀ j, (Sub j).Nonempty := by
      intro j
      let t_def : Fin (n + j) → Bool := fun r ↦ if hr : r.1 < n then t₀ ⟨r.1, hr⟩ else false
      have ht_def : ∀ i : Fin n, t_def ⟨i.1, i.2.trans_le (Nat.le_add_right n j)⟩ = t₀ i :=
        fun i ↦ by simp [t_def, i.2]
      obtain ⟨y, hy⟩ := ((st (n + j)).hQ m (hm.trans (Nat.le_add_right n j)) t_def).2.2.2.1
      exact ⟨y, mem_iUnion₂.mpr ⟨t_def, ht_def, hy⟩⟩
    have hSub_step : ∀ j, Sub (j + 1) ⊆ Sub j := by
      intro j y hy
      obtain ⟨t', ht', hyt'⟩ := mem_iUnion₂.mp hy
      have hsub1 := hQ_sub_Qs (n + j) (st (n + j)) m (hm.trans (Nat.le_add_right n j))
        (hm.trans (Nat.le_add_right n (j + 1))) t'
      have hsub2 := (hQs_prop (n + j) (st (n + j)) m (hm.trans (Nat.le_add_right n j))
        (fun i ↦ t' i.castSucc)).1
      exact mem_iUnion₂.mpr ⟨fun i ↦ t' i.castSucc, fun i ↦ ht' i, hsub2 (hsub1 hyt')⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Sub
      hSub_step hSub_ne (hSub_comp 0) fun j ↦ (hSub_comp j).isClosed
    have hy0 : y ∈ (st n).Q m hm t₀ := by
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp (mem_iInter.mp hy 0)
      exact (funext fun i ↦ ht i) ▸ hyt
    refine ⟨y, mem_iInter.mpr fun k ↦ ?_, hy0⟩
    by_cases hnk : n ≤ m.1 + k
    · obtain ⟨t, -, hyt⟩ := mem_iUnion₂.mp (mem_iInter.mp hy (m.1 + k - n))
      exact hmem_L (Nat.add_sub_of_le hnk) _ t hyt
    · exact hL_anti m (by omega : k ≤ n - m.1) (hmem_L (Nat.add_sub_of_le hm).symm hm t₀ hy0)
  have hQ_final_perf : ∀ m : CubeIdx d, Perfect (Q_final m) ∧ (Q_final m).Nonempty := by
    intro m
    obtain ⟨x₀, hx₀, -⟩ := hnode_nonempty m m.1 le_rfl (fun _ ↦ false)
    refine ⟨⟨isClosed_iInter (hL_closed m), preperfect_iff_nhds.mpr ?_⟩, ⟨x₀, hx₀⟩⟩
    intro x hx V hV
    obtain ⟨r, hr_pos, hball⟩ := EMetric.mem_nhds_iff.mp hV
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (k + m.1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat m.1).mpr
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    obtain ⟨k, hk_raw⟩ := (htend.eventually (gt_mem_nhds hr_pos)).exists
    have hk : (1 / 2 : ℝ≥0∞) ^ (m.1 + k) < r := by simpa [add_comm] using hk_raw
    let n : ℕ := m.1 + k
    have hm : m.1 ≤ n := Nat.le_add_right m.1 k
    obtain ⟨t, hxt⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    let t0 : Fin (n + 1) → Bool := Fin.snoc t false
    let t1 : Fin (n + 1) → Bool := Fin.snoc t true
    have ht_ne : t0 ≠ t1 := fun hEq ↦ by
      have := congrFun hEq (Fin.last n)
      simp [t0, t1] at this
    obtain ⟨y0, hy0Q, hy0t⟩ := hnode_nonempty m (n + 1) (Nat.le_succ_of_le hm) t0
    obtain ⟨y1, hy1Q, hy1t⟩ := hnode_nonempty m (n + 1) (Nat.le_succ_of_le hm) t1
    have hy_ne : y0 ≠ y1 := fun hEq ↦
      Set.disjoint_left.mp ((st (n + 1)).hQ_disj m _ ht_ne) hy0t (hEq ▸ hy1t)
    have hy_mem_V : ∀ b : Bool, ∀ y,
        y ∈ (st (n + 1)).Q m (Nat.le_succ_of_le hm) (Fin.snoc (α := fun _ ↦ Bool) t b) →
        y ∈ V := by
      intro b y hyb
      have hinit : (fun i : Fin n ↦ (Fin.snoc (α := fun _ ↦ Bool) t b) i.castSucc) = t :=
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) b t i
      have hy_parent : y ∈ (st n).Q m hm t := by
        have h1 := hQ_sub_Qs n (st n) m hm (Nat.le_succ_of_le hm)
          (Fin.snoc (α := fun _ ↦ Bool) t b) hyb
        rw [hinit] at h1
        exact (hQs_prop n (st n) m hm t).1 h1
      have hdist : edist y x ≤ Metric.ediam ((st n).Q m hm t) :=
        Metric.edist_le_ediam_of_mem hy_parent hxt
      exact hball (lt_of_le_of_lt (hdist.trans ((st n).hQ m hm t).2.2.2.2) hk)
    by_cases hy0x : y0 = x
    · exact ⟨y1, ⟨hy_mem_V true y1 hy1t, hy1Q⟩, fun hEq ↦ hy_ne (hy0x.trans hEq.symm)⟩
    · exact ⟨y0, ⟨hy_mem_V false y0 hy0t, hy0Q⟩, hy0x⟩
  have hL0_sub_Rstar : ∀ (m : CubeIdx d) (r : ℕ) (hr : ¬ m.1 ≤ r),
      L m 0 ⊆ Rstar r (st r) m hr := by
    intro m r hr
    obtain ⟨g, hg⟩ : ∃ g : ℕ, m.1 = r + 1 + g := ⟨m.1 - (r + 1), by omega⟩
    induction g generalizing r with
    | zero =>
      intro y hy
      obtain ⟨t, hyt⟩ := hdest_L (by omega : m.1 + 0 = r + 1) (by omega) hy
      exact hQ_sub_Rs r (st r) m hr (by omega) t hyt
    | succ g ih =>
      have hr' : ¬ m.1 ≤ r + 1 := by omega
      exact (ih (r + 1) hr' (by omega)).trans
        (((hRs_prop (r + 1) (st (r + 1)) m hr').1).trans (hR_sub_Rs r (st r) m hr hr'))
  let Q_cube : Set (∀ m, X m) := Set.univ.pi Q_final
  have hQ_cube_perf : Q_cube ∈ perfectCubes d X :=
    mem_perfectCubes_iff.mpr (isPerfectCube_iff.mpr ⟨Q_final, hQ_final_perf, rfl⟩)
  have hQ_cube_sub : Q_cube ⊆ Set.univ.pi F₀ := fun x hx m _ ↦ by
    obtain ⟨t, hxt⟩ := mem_iUnion.mp (mem_iInter.mp (hx m (mem_univ m)) 0)
    exact ((st (m.1 + 0)).hQ m (Nat.le_add_right m.1 0) t).1 hxt
  refine ⟨Q_cube, hQ_cube_perf, hQ_cube_sub, fun n ↦ ?_⟩
  let ι := {m : CubeIdx d // m.1 ≤ n} → (Fin n → Bool)
  let _ : Fintype {m : CubeIdx d // m.1 ≤ n} := fintypeActiveLe d n
  let U : ι → Set (∀ m, X m) := perfectStageCube (Qstar n (st n)) (Rstar n (st n))
  refine ⟨ι, inferInstance, U, fun τ ↦ ?_, fun τ₁ τ₂ hne ↦ ?_, fun x hx ↦ ?_⟩
  · have hU_perf : U τ ∈ perfectCubes d X := by
      rw [mem_perfectCubes_iff, isPerfectCube_iff]
      refine ⟨fun m ↦ if hm : m.1 ≤ n then Qstar n (st n) m hm (τ ⟨m, hm⟩)
        else Rstar n (st n) m hm, fun m ↦ ?_, rfl⟩
      by_cases hm : m.1 ≤ n
      · simpa [hm] using (hQs_prop n (st n) m hm (τ ⟨m, hm⟩)).2.2
      · simpa [hm] using (hRs_prop n (st n) m hm).2
    have hU_sub : U τ ⊆ Set.univ.pi F₀ := fun y hy m _ ↦ by
      by_cases hm : m.1 ≤ n
      · exact ((st n).hQ m hm _).1 ((hQs_prop n (st n) m hm _).1
          (by simpa [U, perfectStageCube, hm] using hy m trivial))
      · exact ((st n).hR m hm).1 ((hRs_prop n (st n) m hm).1
          (by simpa [U, perfectStageCube, hm] using hy m trivial))
    exact ⟨hU_perf, hU_sub, (mem_perfectCubes_iff.mp hU_perf).isClosed, hΦ_stage n (st n) τ⟩
  · obtain ⟨⟨m, hm⟩, hm_ne⟩ : ∃ m : {m : CubeIdx d // m.1 ≤ n}, τ₁ m ≠ τ₂ m :=
      not_forall.mp (hne ∘ funext)
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have h1 : y m ∈ Qstar n (st n) m hm (τ₁ ⟨m, hm⟩) := by
      simpa [U, perfectStageCube, hm] using hy₁ m (mem_univ m)
    have h2 : y m ∈ Qstar n (st n) m hm (τ₂ ⟨m, hm⟩) := by
      simpa [U, perfectStageCube, hm] using hy₂ m (mem_univ m)
    exact Set.disjoint_left.mp ((st n).hQ_disj m hm hm_ne)
      ((hQs_prop n (st n) m hm _).1 h1) ((hQs_prop n (st n) m hm _).1 h2)
  · have hex_t : ∀ m : {m : CubeIdx d // m.1 ≤ n},
        ∃ t : Fin n → Bool, x m.1 ∈ Qstar n (st n) m.1 m.2 t := by
      rintro ⟨m, hm⟩
      have hmemL : x m ∈ L m (n - m.1 + 1) := mem_iInter.mp (hx m (mem_univ m)) (n - m.1 + 1)
      obtain ⟨t', hxt'⟩ := hdest_L (by omega : m.1 + (n - m.1 + 1) = n + 1)
        (Nat.le_succ_of_le hm) hmemL
      exact ⟨fun i ↦ t' i.castSucc,
        hQ_sub_Qs n (st n) m hm (Nat.le_succ_of_le hm) t' hxt'⟩
    choose τ hτ using hex_t
    refine mem_iUnion.mpr ⟨τ, fun m _ ↦ ?_⟩
    by_cases hm : m.1 ≤ n
    · simpa [U, perfectStageCube, hm] using hτ ⟨m, hm⟩
    · have h0 : x m ∈ L m 0 := mem_iInter.mp (hx m (mem_univ m)) 0
      simpa [U, perfectStageCube, hm] using hL0_sub_Rstar m n hm h0

/-- Relative countable avoidance for perfect $d$-cubes: inside any perfect $d$-cube $P$, a
countable family of sets each null relative to perfect subcubes of $P$ is simultaneously avoided by
a perfect subcube $Q \subseteq P$. -/
theorem exists_perfectCube_subset_disjoint_iUnion {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {P : Set (∀ m, X m)} (hP : P ∈ perfectCubes d X) {A : ℕ → Set (∀ m, X m)}
    (hA : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ perfectCubes d X | Q ⊆ P} (A n)) :
    ∃ Q ∈ perfectCubes d X, Q ⊆ P ∧ Disjoint Q (⋃ n, A n) := by
  obtain ⟨Q, hQ, hQP, hcov⟩ := perfectCube_fusion hP
    (Φ := fun n U ↦ Disjoint U (A n))
    (fun _ _ _ hVU hU ↦ hU.mono_left hVU)
    (fun n U hU hUP ↦ (isMarczewskiBurstinNull_subcubes_iff.mp (hA n)) U hU hUP)
  refine ⟨Q, hQ, hQP, disjoint_iUnion_right.mpr fun n ↦ ?_⟩
  obtain ⟨ι, _, U, hU, -, hQcov⟩ := hcov n
  exact (disjoint_iUnion_left.mpr fun i ↦ (hU i).2.2.2).mono_left hQcov

/-- Relative countable union closure of `IsMarczewskiBurstinNull` inside subcubes of a perfect
$d$-cube $P$. -/
theorem IsMarczewskiSNull.subcubes_iUnion {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {P : Set (∀ m, X m)} {A : ℕ → Set (∀ m, X m)}
    (hA : ∀ n : ℕ, IsMarczewskiBurstinNull {Q ∈ perfectCubes d X | Q ⊆ P} (A n)) :
    IsMarczewskiBurstinNull {Q ∈ perfectCubes d X | Q ⊆ P} (⋃ n, A n) :=
  isMarczewskiBurstinNull_subcubes_iUnion_of_rel_avoid
    (fun _ hQ _ ↦ exists_perfectCube_subset_disjoint_iUnion hQ) hA

/-- The nowhere $(s^d)$-ideal `IsMarczewskiSNull` is closed under countable unions in any product of
completely metrizable spaces. -/
theorem IsMarczewskiSNull.iUnion {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {A : ℕ → Set (∀ m, X m)} (hA : ∀ n : ℕ, IsMarczewskiSNull (A n)) :
    IsMarczewskiSNull (⋃ n, A n) :=
  isMarczewskiBurstinNull_iUnion_of_rel_avoid
    (fun _ hP _ ↦ exists_perfectCube_subset_disjoint_iUnion hP) hA

/-- Countable bounded union closure for `IsMarczewskiSNull`. -/
theorem IsMarczewskiSNull.biUnion_countable {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {ι : Type*} {s : Set ι} (hs : s.Countable) {A : ι → Set (∀ m, X m)}
    (hA : ∀ i ∈ s, IsMarczewskiSNull (A i)) :
    IsMarczewskiSNull (⋃ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isMarczewskiBurstinNull_empty (perfectCubes d X)
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    rw [biUnion_range]
    exact IsMarczewskiSNull.iUnion fun n ↦ hA (f n) (mem_range_self n)

/-- The $(s^d)$-algebra `IsMarczewskiS` is closed under countable unions in any product of
completely metrizable spaces. -/
theorem IsMarczewskiS.iUnion {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {A : ℕ → Set (∀ m, X m)} (hA : ∀ n : ℕ, IsMarczewskiS (A n)) :
    IsMarczewskiS (⋃ n, A n) :=
  isMarczewskiBurstin_iUnion_of_rel_avoid
    (fun _ hP _ ↦ exists_perfectCube_subset_disjoint_iUnion hP) hA

/-- Countable bounded union closure for `IsMarczewskiS`. -/
theorem IsMarczewskiS.biUnion_countable {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {ι : Type*} {s : Set ι} (hs : s.Countable) {A : ι → Set (∀ m, X m)}
    (hA : ∀ i ∈ s, IsMarczewskiS (A i)) :
    IsMarczewskiS (⋃ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using isMarczewskiBurstin_empty (perfectCubes d X)
  · obtain ⟨f, rfl⟩ := hs.exists_eq_range hne
    rw [biUnion_range]
    exact IsMarczewskiS.iUnion fun n ↦ hA (f n) (mem_range_self n)

/-- The $(s^d)$-algebra `IsMarczewskiS` is closed under countable intersections in any product of
completely metrizable spaces. -/
theorem IsMarczewskiS.iInter {d : ℕ∞} {X : CubeIdx d → Type*}
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)]
    {A : ℕ → Set (∀ m, X m)} (hA : ∀ n : ℕ, IsMarczewskiS (A n)) :
    IsMarczewskiS (⋂ n, A n) :=
  isMarczewskiBurstin_iInter_of_iUnion (fun _ ↦ IsMarczewskiS.iUnion) hA

/-- Bundled `MeasurableSpace` structure on $\prod_{m < d} X_m$ whose measurable sets are
`IsMarczewskiS`. -/
@[instance_reducible]
def marczewskiSMeasurableSpace (d : ℕ∞) (X : CubeIdx d → Type*)
    [∀ m, TopologicalSpace (X m)] [∀ m, TopologicalSpace.IsCompletelyMetrizableSpace (X m)] :
    MeasurableSpace (∀ m, X m) :=
  marczewskiBurstinMeasurableSpace (perfectCubes d X)
    (fun _ hP _ ↦ exists_perfectCube_subset_disjoint_iUnion hP)

end PerfectCubeSigmaClosure

end Papers.arxiv_2506_06458
