module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import PaperLib.Analysis.Convex.StrongQuasiconvexProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Real

/-!
# Borel-Measurable Euclidean Projection Selector

Constructs a Borel-measurable Euclidean projection $\Pi_\Theta : \mathbb{R}^d \to \mathbb{R}^d$
onto any closed nonempty set $\Theta \subset \mathbb{R}^d$ via nested dyadic cube bisection.
When $\Theta$ is closed, convex, and nonempty, this selector agrees identically with the unique
Euclidean projection onto $\Theta$, satisfies the convex projection variational inequality, and is
$1$-Lipschitz.

## Main declarations

- `Papers.«arxiv-2506.10354».mleProj`
- `Papers.«arxiv-2506.10354».measurable_mleProj`
- `Papers.«arxiv-2506.10354».mleProj_mem`
- `Papers.«arxiv-2506.10354».norm_sub_mleProj_le`
- `Papers.«arxiv-2506.10354».norm_sub_mleProj_sq_le`
- `Papers.«arxiv-2506.10354».eq_mleProj_iff_inner_le_zero`
- `Papers.«arxiv-2506.10354».inner_sub_mleProj_le_zero`
- `Papers.«arxiv-2506.10354».mleProj_eq_self_of_mem`
- `Papers.«arxiv-2506.10354».norm_mleProj_sub_sq_le_inner`
- `Papers.«arxiv-2506.10354».mleProj_lipschitzWith_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`), Section 1
(`eqn:single-sample-mle`, footnote 4).
-/

open scoped ENNReal NNReal RealInnerProductSpace
open Filter Topology

namespace Papers.arxiv_2506_10354

public section

private def argminSet {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Θ | ‖x - y‖ = Metric.infDist y Θ}

private lemma argminSet_nonempty {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    (argminSet Θ y).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hne' : (Θ ∩ Metric.closedBall y (‖x₀ - y‖ + 1)).Nonempty :=
    ⟨x₀, hx₀, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
  have hcomp : IsCompact (Θ ∩ Metric.closedBall y (‖x₀ - y‖ + 1)) :=
    (isCompact_closedBall y _).inter_left hcl
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖)
      (Θ ∩ Metric.closedBall y (‖x₀ - y‖ + 1)) :=
    (continuous_id.sub continuous_const).norm.continuousOn
  obtain ⟨p, ⟨hpΘ, _⟩, hpmin⟩ := hcomp.exists_isMinOn hne' hcont
  refine ⟨p, hpΘ, ?_⟩
  have hp_le : ∀ x ∈ Θ, dist y p ≤ dist y x := by
    intro x hx
    rw [dist_comm y p, dist_comm y x, dist_eq_norm, dist_eq_norm]
    by_cases hball : x ∈ Metric.closedBall y (‖x₀ - y‖ + 1)
    · exact hpmin ⟨hx, hball⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hball
      have hp0 : ‖p - y‖ ≤ ‖x₀ - y‖ :=
        hpmin ⟨hx₀, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩
      linarith
  have hle : Metric.infDist y Θ ≤ ‖p - y‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hpΘ
  have hge : ‖p - y‖ ≤ Metric.infDist y Θ := by
    rw [← dist_eq_norm, dist_comm]
    exact (Metric.le_infDist ⟨x₀, hx₀⟩).mpr hp_le
  exact le_antisymm hge hle

private lemma isClosed_argminSet {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    IsClosed (argminSet Θ y) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin d) | ‖x - y‖ = Metric.infDist y Θ} :=
    isClosed_eq ((continuous_id.sub continuous_const).norm) continuous_const
  exact hcl.inter h1

private lemma isClosed_setOf_argminSet_inter_nonempty {d : ℕ}
    {Θ K : Set (EuclideanSpace ℝ (Fin d))} (hcl : IsClosed Θ) (hK : IsCompact K) :
    IsClosed {y : EuclideanSpace ℝ (Fin d) | (argminSet Θ y ∩ K).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hyseq hlim
  choose xseq hxseq using hyseq
  have hxK : ∀ n, xseq n ∈ K := fun n ↦ (hxseq n).2
  obtain ⟨x, hxK_lim, φ, hφ_mono, hx_lim⟩ := hK.isSeqCompact hxK
  have hxΘ : x ∈ Θ := hcl.isSeqClosed (fun n ↦ (hxseq (φ n)).1.1) hx_lim
  have hy_sub : Tendsto (yseq ∘ φ) atTop (𝓝 y) := hlim.comp hφ_mono.tendsto_atTop
  have hnorm_lim : Tendsto (fun n ↦ ‖xseq (φ n) - yseq (φ n)‖) atTop (𝓝 ‖x - y‖) :=
    (hx_lim.sub hy_sub).norm
  have hinf_lim :
      Tendsto (fun n ↦ Metric.infDist (yseq (φ n)) Θ) atTop (𝓝 (Metric.infDist y Θ)) :=
    (Metric.continuous_infDist_pt Θ).continuousAt.tendsto.comp hy_sub
  have heq : ∀ n, ‖xseq (φ n) - yseq (φ n)‖ = Metric.infDist (yseq (φ n)) Θ :=
    fun n ↦ (hxseq (φ n)).1.2
  have hxy : ‖x - y‖ = Metric.infDist y Θ :=
    tendsto_nhds_unique hnorm_lim (by simpa only [heq] using hinf_lim)
  exact ⟨x, ⟨hxΘ, hxy⟩, hxK_lim⟩

private def dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, (m i : ℝ) / (2 : ℝ) ^ k ≤ x i ∧ x i ≤ ((m i : ℝ) + 1) / (2 : ℝ) ^ k}

private lemma isCompact_dyadicCube {d : ℕ} (k : ℕ) (m : Fin d → ℤ) :
    IsCompact (dyadicCube k m) := by
  let S : Set (Fin d → ℝ) :=
    Set.univ.pi fun i ↦ Set.Icc ((m i : ℝ) / (2 : ℝ) ^ k) (((m i : ℝ) + 1) / (2 : ℝ) ^ k)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : dyadicCube k m = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' S := by
    ext x
    simp only [dyadicCube, S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage hS

private lemma mem_dyadicCube_zero_floor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ dyadicCube 0 (fun i ↦ ⌊x i⌋) := by
  intro i
  simp only [pow_zero, div_one]
  exact ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩

private lemma dyadicCube_subset_biUnion_children {d : ℕ} (k : ℕ) (m : Fin d → ℤ) :
    dyadicCube k m ⊆
      ⋃ b : Fin d → Bool, dyadicCube (k + 1) (fun i ↦ 2 * m i + if b i then 1 else 0) := by
  intro x hx
  let b : Fin d → Bool := fun i ↦ decide (((2 * (m i : ℝ) + 1) / (2 : ℝ) ^ (k + 1)) ≤ x i)
  refine Set.mem_iUnion.mpr ⟨b, fun i ↦ ?_⟩
  have hxi := hx i
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  by_cases hb : (2 * (m i : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ x i
  · have hbi : b i = true := by simp [b, hb]
    simp only [hbi, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    refine ⟨hb, ?_⟩
    rw [h2k1]
    have h1 : (2 * (m i : ℝ) + 1 + 1) / (2 * (2 : ℝ) ^ k) = ((m i : ℝ) + 1) / (2 : ℝ) ^ k := by
      field_simp [h2k.ne']
      ring
    rw [h1]
    exact hxi.2
  · have hbi : b i = false := by simp [b, hb]
    simp only [hbi, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_mul, Int.cast_ofNat]
    push Not at hb
    refine ⟨?_, hb.le⟩
    rw [h2k1]
    have h1 : 2 * (m i : ℝ) / (2 * (2 : ℝ) ^ k) = (m i : ℝ) / (2 : ℝ) ^ k := by
      field_simp [h2k.ne']
    rw [h1]
    exact hxi.1

private lemma dyadicChild_cube_subset {d : ℕ} (k : ℕ) (m : Fin d → ℤ) (b : Fin d → Bool) :
    dyadicCube (k + 1) (fun i ↦ 2 * m i + if b i then 1 else 0) ⊆ dyadicCube k m := by
  intro x hx i
  have hxi := hx i
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte, add_zero,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h2k1] at hxi
  · constructor
    · linarith [show 2 * (m i : ℝ) / (2 * (2 : ℝ) ^ k) = (m i : ℝ) / (2 : ℝ) ^ k by
        field_simp [h2k.ne']]
    · have : (2 * (m i : ℝ) + 1) / (2 * (2 : ℝ) ^ k) ≤ ((m i : ℝ) + 1) / (2 : ℝ) ^ k := by
        rw [div_le_div_iff₀ (by positivity) h2k]
        nlinarith
      linarith
  · constructor
    · have : (m i : ℝ) / (2 : ℝ) ^ k ≤ (2 * (m i : ℝ) + 1) / (2 * (2 : ℝ) ^ k) := by
        rw [div_le_div_iff₀ h2k (by positivity)]
        nlinarith
      linarith
    · linarith [show (2 * (m i : ℝ) + 1 + 1) / (2 * (2 : ℝ) ^ k) =
        ((m i : ℝ) + 1) / (2 : ℝ) ^ k by field_simp [h2k.ne']; ring]

private noncomputable def dyadicChildCorner {d : ℕ} (m : Fin d → ℤ)
    (j : Fin (Fintype.card (Fin d → Bool))) : Fin d → ℤ :=
  fun i ↦ 2 * m i + if (Fintype.equivFin (Fin d → Bool)).symm j i then 1 else 0

private noncomputable def dyadicCornerStep {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (m : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ := by
  classical
  exact if h : ∃ j : Fin (Fintype.card (Fin d → Bool)),
      (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicChildCorner m j)).Nonempty then
    dyadicChildCorner m (Fin.find (fun j ↦
      (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicChildCorner m j)).Nonempty) h)
  else
    fun i ↦ 2 * m i

private lemma dyadicCornerStep_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℕ} {m : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)}
    (hm : (argminSet Θ y ∩ dyadicCube k m).Nonempty) :
    (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicCornerStep Θ k m y)).Nonempty := by
  classical
  obtain ⟨x, hxA, hxC⟩ := hm
  obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp (dyadicCube_subset_biUnion_children k m hxC)
  have hchild : dyadicChildCorner m (Fintype.equivFin (Fin d → Bool) b) =
      fun i ↦ 2 * m i + if b i then 1 else 0 := by
    ext i
    simp [dyadicChildCorner]
  have hex : ∃ j : Fin (Fintype.card (Fin d → Bool)),
      (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicChildCorner m j)).Nonempty :=
    ⟨Fintype.equivFin (Fin d → Bool) b, x, hxA, hchild.symm ▸ hxb⟩
  unfold dyadicCornerStep
  split_ifs
  exact Fin.find_spec (p := fun j ↦
    (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicChildCorner m j)).Nonempty) hex

private lemma dyadicCornerStep_cube_subset {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (m : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    dyadicCube (k + 1) (dyadicCornerStep Θ k m y) ⊆ dyadicCube k m := by
  classical
  unfold dyadicCornerStep
  split_ifs
  · exact dyadicChild_cube_subset k m _
  · simpa using dyadicChild_cube_subset k m (fun _ ↦ false)

private lemma measurable_dyadicCornerStep {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) (k : ℕ) (m : Fin d → ℤ) :
    Measurable (dyadicCornerStep Θ k m) := by
  classical
  let P : Fin (Fintype.card (Fin d → Bool)) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ {y | (argminSet Θ y ∩ dyadicCube (k + 1) (dyadicChildCorner m j)).Nonempty}
  have hP : ∀ j, MeasurableSet (P j) := fun j ↦
    (isClosed_setOf_argminSet_inter_nonempty hcl (isCompact_dyadicCube _ _)).measurableSet
  refine measurable_to_countable' fun m' ↦ ?_
  have hset : dyadicCornerStep Θ k m ⁻¹' {m'} =
      (⋃ j : Fin (Fintype.card (Fin d → Bool)),
        (P j \ ⋃ l : {l : Fin (Fintype.card (Fin d → Bool)) // l < j}, P l.1) ∩
          {y | dyadicChildCorner m j = m'}) ∪
      ((⋂ j : Fin (Fintype.card (Fin d → Bool)), (P j)ᶜ) ∩
        {y | (fun i ↦ 2 * m i) = m'}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    unfold dyadicCornerStep
    split_ifs with hex
    · set j0 := Fin.find (fun j ↦ y ∈ P j) hex
      have hj0 : y ∈ P j0 := Fin.find_spec (p := fun j ↦ y ∈ P j) hex
      have hmin : ∀ l < j0, y ∉ P l := fun l hl ↦
        Fin.find_min (p := fun j ↦ y ∈ P j) hex hl
      constructor
      · intro heq
        left
        refine ⟨j0, ⟨hj0, ?_⟩, heq⟩
        rintro ⟨⟨l, hl⟩, hyl⟩
        exact hmin l hl hyl
      · rintro (⟨j, ⟨hj, hnot⟩, heq⟩ | ⟨hall, _⟩)
        · have hjj0 : j = j0 := by
            rcases lt_trichotomy j j0 with hlt | rfl | hgt
            · exact absurd hj (hmin j hlt)
            · rfl
            · exact absurd hj0 (fun h ↦ hnot ⟨⟨j0, hgt⟩, h⟩)
          subst hjj0
          exact heq
        · obtain ⟨j, hj⟩ := hex
          exact absurd hj (hall j)
    · have hnot : ∀ j, y ∉ P j := fun j hj ↦ hex ⟨j, hj⟩
      constructor
      · intro heq
        right
        exact ⟨hnot, heq⟩
      · rintro (⟨j, ⟨hj, _⟩, _⟩ | ⟨_, heq⟩)
        · exact absurd hj (hnot j)
        · exact heq
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.iUnion fun j ↦ MeasurableSet.inter ?_ (MeasurableSet.const _)
    exact (hP j).diff (MeasurableSet.iUnion fun l ↦ hP l.1)
  · exact (MeasurableSet.iInter fun j ↦ (hP j).compl).inter (MeasurableSet.const _)

private lemma exists_decode_dyadicCube_zero {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ n : ℕ, ∃ z : Fin d → ℤ,
      Encodable.decode n = some z ∧ (argminSet Θ y ∩ dyadicCube 0 z).Nonempty := by
  obtain ⟨x, hx⟩ := argminSet_nonempty hne hcl y
  exact ⟨Encodable.encode (fun i ↦ ⌊x i⌋), (fun i ↦ ⌊x i⌋),
    Encodable.encodek _, x, hx, mem_dyadicCube_zero_floor x⟩

private noncomputable def dyadicZeroIdx {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact Nat.find (exists_decode_dyadicCube_zero hne hcl y)

private lemma dyadicZeroIdx_spec {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ z : Fin d → ℤ,
      Encodable.decode (dyadicZeroIdx Θ hne hcl y) = some z ∧
        (argminSet Θ y ∩ dyadicCube 0 z).Nonempty := by
  classical
  exact Nat.find_spec (exists_decode_dyadicCube_zero hne hcl y)

private lemma dyadicZeroIdx_min {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) {l : ℕ}
    (hl : l < dyadicZeroIdx Θ hne hcl y) :
    ¬ ∃ z : Fin d → ℤ, Encodable.decode l = some z ∧ (argminSet Θ y ∩ dyadicCube 0 z).Nonempty := by
  classical
  exact Nat.find_min (exists_decode_dyadicCube_zero hne hcl y) hl

private noncomputable def dyadicCorner {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) : ℕ → EuclideanSpace ℝ (Fin d) → (Fin d → ℤ)
  | 0, y => (dyadicZeroIdx_spec hne hcl y).choose
  | k + 1, y => dyadicCornerStep Θ k (dyadicCorner Θ hne hcl k y) y

private lemma dyadicCorner_zero_spec {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    Encodable.decode (dyadicZeroIdx Θ hne hcl y) = some (dyadicCorner Θ hne hcl 0 y) ∧
      (argminSet Θ y ∩ dyadicCube 0 (dyadicCorner Θ hne hcl 0 y)).Nonempty :=
  (dyadicZeroIdx_spec hne hcl y).choose_spec

private lemma dyadicCorner_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    (argminSet Θ y ∩ dyadicCube k (dyadicCorner Θ hne hcl k y)).Nonempty := by
  induction k with
  | zero => exact (dyadicCorner_zero_spec hne hcl y).2
  | succ k ih => exact dyadicCornerStep_mem ih

private lemma dyadicCorner_cube_antitone {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    Antitone fun k ↦ dyadicCube k (dyadicCorner Θ hne hcl k y) :=
  antitone_nat_of_succ_le fun k ↦ dyadicCornerStep_cube_subset Θ k (dyadicCorner Θ hne hcl k y) y

private lemma measurable_dyadicCorner {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (k : ℕ) :
    Measurable (dyadicCorner Θ hne hcl k) := by
  classical
  induction k with
  | zero =>
    let Q : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      match Encodable.decode (α := Fin d → ℤ) n with
      | some z => {y | (argminSet Θ y ∩ dyadicCube 0 z).Nonempty}
      | none => ∅
    have hQ : ∀ n, MeasurableSet (Q n) := fun n ↦ by
      dsimp only [Q]
      cases Encodable.decode (α := Fin d → ℤ) n with
      | none => exact MeasurableSet.empty
      | some z =>
        exact (isClosed_setOf_argminSet_inter_nonempty hcl (isCompact_dyadicCube 0 z)).measurableSet
    refine measurable_to_countable' fun m ↦ ?_
    have hset : dyadicCorner Θ hne hcl 0 ⁻¹' {m} =
        ⋃ n : ℕ, (Q n \ ⋃ l : {l : ℕ // l < n}, Q l.1) ∩
          {y | Encodable.decode (α := Fin d → ℤ) n = some m} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_ofPred_eq]
      set n0 := dyadicZeroIdx Θ hne hcl y
      obtain ⟨hdec0, hmem0⟩ := dyadicCorner_zero_spec hne hcl y
      have hn0 : y ∈ Q n0 := by
        dsimp only [Q]
        rw [hdec0]
        exact hmem0
      have hmin : ∀ l < n0, y ∉ Q l := by
        intro l hl hyl
        have hspec := dyadicZeroIdx_min hne hcl y hl
        dsimp only [Q] at hyl
        cases hdl : Encodable.decode (α := Fin d → ℤ) l with
        | none => rw [hdl] at hyl; exact hyl
        | some zl =>
          rw [hdl] at hyl
          exact hspec ⟨zl, hdl, hyl⟩
      constructor
      · intro heq
        refine ⟨n0, ⟨hn0, ?_⟩, heq ▸ hdec0⟩
        rintro ⟨⟨l, hl⟩, hyl⟩
        exact hmin l hl hyl
      · rintro ⟨n, ⟨hn, hnot⟩, hdec⟩
        have hnn0 : n = n0 := by
          rcases lt_trichotomy n n0 with hlt | rfl | hgt
          · exact absurd hn (hmin n hlt)
          · rfl
          · exact absurd hn0 (fun h ↦ hnot ⟨⟨n0, hgt⟩, h⟩)
        subst hnn0
        rw [hdec0] at hdec
        exact Option.some.inj hdec
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ (MeasurableSet.const _)
    exact (hQ n).diff (MeasurableSet.iUnion fun l ↦ hQ l.1)
  | succ k ih =>
    refine measurable_to_countable' fun m' ↦ ?_
    have hset : dyadicCorner Θ hne hcl (k + 1) ⁻¹' {m'} =
        ⋃ m : Fin d → ℤ,
          (dyadicCorner Θ hne hcl k ⁻¹' {m}) ∩ (dyadicCornerStep Θ k m ⁻¹' {m'}) := by
      ext y
      simp [dyadicCorner]
    rw [hset]
    exact MeasurableSet.iUnion fun m ↦
      (ih (MeasurableSet.singleton m)).inter
        ((measurable_dyadicCornerStep hcl k m) (MeasurableSet.singleton m'))

private noncomputable def dyadicApprox {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (dyadicCorner Θ hne hcl k y i : ℝ) / (2 : ℝ) ^ k

private lemma measurable_dyadicApprox {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (k : ℕ) :
    Measurable (dyadicApprox Θ hne hcl k) :=
  (Measurable.of_discrete (f := fun m : Fin d → ℤ ↦
    WithLp.toLp (2 : ℝ≥0∞) fun i ↦ (m i : ℝ) / (2 : ℝ) ^ k)).comp
      (measurable_dyadicCorner hne hcl k)

private lemma norm_sub_dyadicApprox_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (k : ℕ) (y : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dyadicCube k (dyadicCorner Θ hne hcl k y)) :
    ‖x - dyadicApprox Θ hne hcl k y‖ ≤ Real.sqrt d / (2 : ℝ) ^ k := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖(x - dyadicApprox Θ hne hcl k y) i‖ ^ 2 ≤
      (d : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
    calc ∑ i : Fin d, ‖(x - dyadicApprox Θ hne hcl k y) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / (2 : ℝ) ^ k) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hx i
          have habs : |x i - (dyadicCorner Θ hne hcl k y i : ℝ) / (2 : ℝ) ^ k| ≤
              1 / (2 : ℝ) ^ k := by
            rw [abs_le]
            constructor
            · linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity]
            · linarith [show ((dyadicCorner Θ hne hcl k y i : ℝ) + 1) / (2 : ℝ) ^ k =
                (dyadicCorner Θ hne hcl k y i : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k by ring]
          rw [Real.norm_eq_abs]
          change |x i - (dyadicCorner Θ hne hcl k y i : ℝ) / (2 : ℝ) ^ k| ^ 2 ≤ _
          nlinarith [abs_nonneg (x i - (dyadicCorner Θ hne hcl k y i : ℝ) / (2 : ℝ) ^ k)]
      _ = (d : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc Real.sqrt (∑ i : Fin d, ‖(x - dyadicApprox Θ hne hcl k y) i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) / ((2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d / (2 : ℝ) ^ k := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

private lemma exists_tendsto_dyadicApprox {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ argminSet Θ y, Tendsto (fun k ↦ dyadicApprox Θ hne hcl k y) atTop (𝓝 p) := by
  have hcauchy : CauchySeq (fun k ↦ dyadicApprox Θ hne hcl k y) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (div_pos hε (by positivity : (0 : ℝ) < 2 * (Real.sqrt d + 1)))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨x, _, hxC⟩ := dyadicCorner_mem hne hcl n y
    have hxCm : x ∈ dyadicCube m (dyadicCorner Θ hne hcl m y) :=
      dyadicCorner_cube_antitone hne hcl y hmn hxC
    have h1 := norm_sub_dyadicApprox_le hne hcl m y hxCm
    have h2 := norm_sub_dyadicApprox_le hne hcl n y hxC
    have hpow_m : (1 / (2 : ℝ)) ^ m ≤ (1 / (2 : ℝ)) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hpow_n : (1 / (2 : ℝ)) ^ n ≤ (1 / (2 : ℝ)) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hdiv : ∀ k, Real.sqrt d / (2 : ℝ) ^ k = Real.sqrt d * (1 / 2 : ℝ) ^ k := by
      intro k; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [dist_eq_norm]
    calc ‖dyadicApprox Θ hne hcl m y - dyadicApprox Θ hne hcl n y‖
        = ‖(x - dyadicApprox Θ hne hcl n y) - (x - dyadicApprox Θ hne hcl m y)‖ := by
          congr 1; abel
      _ ≤ ‖x - dyadicApprox Θ hne hcl n y‖ + ‖x - dyadicApprox Θ hne hcl m y‖ := norm_sub_le _ _
      _ ≤ Real.sqrt d / (2 : ℝ) ^ n + Real.sqrt d / (2 : ℝ) ^ m := add_le_add h2 h1
      _ = Real.sqrt d * (1 / 2 : ℝ) ^ n + Real.sqrt d * (1 / 2 : ℝ) ^ m := by
          rw [hdiv n, hdiv m]
      _ ≤ 2 * (Real.sqrt d + 1) * (1 / 2 : ℝ) ^ N := by
          nlinarith [Real.sqrt_nonneg d, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
      _ < ε := by
          have hpos : (0 : ℝ) < 2 * (Real.sqrt d + 1) := by positivity
          calc 2 * (Real.sqrt d + 1) * (1 / 2 : ℝ) ^ N
              < 2 * (Real.sqrt d + 1) * (ε / (2 * (Real.sqrt d + 1))) :=
                mul_lt_mul_of_pos_left hN hpos
            _ = ε := mul_div_cancel₀ ε hpos.ne'
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, ?_, hp⟩
  have hpick : ∀ k, ∃ x ∈ argminSet Θ y,
      ‖x - dyadicApprox Θ hne hcl k y‖ ≤ Real.sqrt d / (2 : ℝ) ^ k := by
    intro k
    obtain ⟨x, hxA, hxC⟩ := dyadicCorner_mem hne hcl k y
    exact ⟨x, hxA, norm_sub_dyadicApprox_le hne hcl k y hxC⟩
  choose xseq hxA hxbound using hpick
  have hx_tendsto : Tendsto xseq atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hp
    obtain ⟨N₁, hN₁⟩ := hp (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one
      (div_pos (half_pos hε) (by positivity : (0 : ℝ) < Real.sqrt d + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_of_max_le_left hk)
    have h2 := hxbound k
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hk)
    have h3 : Real.sqrt d / (2 : ℝ) ^ k < ε / 2 := by
      have hpos : (0 : ℝ) < Real.sqrt d + 1 := by positivity
      calc Real.sqrt d / (2 : ℝ) ^ k
          = Real.sqrt d * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ (Real.sqrt d + 1) * (1 / 2 : ℝ) ^ N₂ := by
            nlinarith [Real.sqrt_nonneg d, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N₂]
        _ < (Real.sqrt d + 1) * ((ε / 2) / (Real.sqrt d + 1)) :=
            mul_lt_mul_of_pos_left hN₂ hpos
        _ = ε / 2 := mul_div_cancel₀ (ε / 2) hpos.ne'
    calc dist (xseq k) p
        ≤ dist (xseq k) (dyadicApprox Θ hne hcl k y) + dist (dyadicApprox Θ hne hcl k y) p :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_eq_norm]
          exact add_lt_add (lt_of_le_of_lt h2 h3) h1
      _ = ε := add_halves ε
  exact (isClosed_argminSet hcl y).isSeqClosed hxA hx_tendsto

/-- The Borel-measurable Euclidean projection (maximum likelihood estimator) $\Pi_\Theta(y) \in
\arg\min_{\vartheta \in \Theta} \|y - \vartheta\|_2^2$ onto any closed nonempty set
$\Theta \subset \mathbb{R}^d$, defaulting to $0$ otherwise. When $\Theta$ is closed convex and
nonempty, this coincides with the unique Euclidean projection. -/
noncomputable def mleProj {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : Θ.Nonempty ∧ IsClosed Θ then
    limUnder atTop fun k ↦ dyadicApprox Θ h.1 h.2 k y
  else
    0

/-- `mleProj Θ` is Borel measurable for every set $\Theta \subset \mathbb{R}^d$. -/
theorem measurable_mleProj {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (mleProj Θ) := by
  classical
  by_cases h : Θ.Nonempty ∧ IsClosed Θ
  · have heq : mleProj Θ = fun y ↦ limUnder atTop fun k ↦ dyadicApprox Θ h.1 h.2 k y := by
      ext y; unfold mleProj; split_ifs; rfl
    rw [heq]
    refine measurable_of_tendsto_metrizable (fun k ↦ measurable_dyadicApprox h.1 h.2 k)
      (tendsto_pi_nhds.mpr fun y ↦ ?_)
    obtain ⟨p, _, hp⟩ := exists_tendsto_dyadicApprox h.1 h.2 y
    rwa [hp.limUnder_eq]
  · have heq : mleProj Θ = 0 := by
      ext y; unfold mleProj; split_ifs; rfl
    rw [heq]
    exact measurable_const

/-- The projection `mleProj Θ y` lies in $\Theta$ whenever $\Theta$ is closed and nonempty. -/
theorem mleProj_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d)) :
    mleProj Θ y ∈ Θ := by
  classical
  have h : Θ.Nonempty ∧ IsClosed Θ := ⟨hne, hcl⟩
  unfold mleProj
  split_ifs
  obtain ⟨p, hpA, hp⟩ := exists_tendsto_dyadicApprox hne hcl y
  rw [hp.limUnder_eq]
  exact hpA.1

/-- Optimality of the Euclidean projection: $\|y - \Pi_\Theta(y)\|_2 \le \|y - \theta\|_2$ for
every $\theta \in \Theta$. -/
theorem norm_sub_mleProj_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ‖y - mleProj Θ y‖ ≤ ‖y - θ‖ := by
  classical
  have h : Θ.Nonempty ∧ IsClosed Θ := ⟨hne, hcl⟩
  unfold mleProj
  split_ifs
  obtain ⟨p, hpA, hp⟩ := exists_tendsto_dyadicApprox hne hcl y
  rw [hp.limUnder_eq, norm_sub_rev, hpA.2, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hθ

/-- Squared optimality of the Euclidean projection:
$\|y - \Pi_\Theta(y)\|_2^2 \le \|y - \theta\|_2^2$ for every $\theta \in \Theta$. -/
theorem norm_sub_mleProj_sq_le {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (y : EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ‖y - mleProj Θ y‖ ^ 2 ≤ ‖y - θ‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_sub_mleProj_le hne hcl y hθ) 2

/-- Variational characterization of the Euclidean projection onto a closed nonempty convex set:
$p = \Pi_\Theta(y)$ iff $p \in \Theta$ and $\langle y - p, \theta - p \rangle \le 0$ for all
$\theta \in \Theta$. -/
theorem eq_mleProj_iff_inner_le_zero {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    {y p : EuclideanSpace ℝ (Fin d)} :
    p = mleProj Θ y ↔ p ∈ Θ ∧ ∀ θ ∈ Θ, ⟪y - p, θ - p⟫ ≤ 0 := by
  have heq : mleProj Θ y = Convex.generalizedProj (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) Θ y := by
    have huniq := Convex.existsUnique_isMinOn_norm_sub hne hcl hconv y
    have hex : ∃ q ∈ Θ, IsMinOn (fun z ↦ ‖y - z‖) Θ q :=
      let ⟨q, hq, _⟩ := huniq; ⟨q, hq⟩
    exact (Convex.eq_generalizedProj_iff_isMinOn Convex.isStronglyQuasiconvex_norm hconv hex).mpr
      ⟨mleProj_mem hne hcl y, fun θ hθ ↦ norm_sub_mleProj_le hne hcl y hθ⟩
  rw [heq]
  exact Convex.eq_generalizedProj_norm_iff_inner_le_zero hne hcl hconv

/-- The variational inequality $\langle y - \Pi_\Theta(y), \theta - \Pi_\Theta(y) \rangle \le 0$
for closed nonempty convex $\Theta$. -/
theorem inner_sub_mleProj_le_zero {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (y : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) :
    ⟪y - mleProj Θ y, θ - mleProj Θ y⟫ ≤ 0 :=
  ((eq_mleProj_iff_inner_le_zero hne hcl hconv).mp rfl).2 θ hθ

/-- Points already in a closed set $\Theta$ are fixed by `mleProj Θ`. -/
theorem mleProj_eq_self_of_mem {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hcl : IsClosed Θ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Θ) :
    mleProj Θ y = y := by
  have h0 : ‖y - mleProj Θ y‖ ≤ ‖y - y‖ := norm_sub_mleProj_le ⟨y, hy⟩ hcl y hy
  simp only [sub_self, norm_zero] at h0
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm

/-- Firm nonexpansiveness of the Euclidean projection onto a closed nonempty convex set:
$\|\Pi_\Theta(x) - \Pi_\Theta(y)\|_2^2 \le \langle x - y, \Pi_\Theta(x) - \Pi_\Theta(y) \rangle$. -/
theorem norm_mleProj_sub_sq_le_inner {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖mleProj Θ x - mleProj Θ y‖ ^ 2 ≤ ⟪x - y, mleProj Θ x - mleProj Θ y⟫ := by
  have h1 := inner_sub_mleProj_le_zero hne hcl hconv x (mleProj_mem hne hcl y)
  have h2 := inner_sub_mleProj_le_zero hne hcl hconv y (mleProj_mem hne hcl x)
  have hsum : ⟪x - mleProj Θ x, mleProj Θ y - mleProj Θ x⟫ +
      ⟪y - mleProj Θ y, mleProj Θ x - mleProj Θ y⟫ ≤ 0 := add_nonpos h1 h2
  have hid : ⟪x - mleProj Θ x, mleProj Θ y - mleProj Θ x⟫ +
      ⟪y - mleProj Θ y, mleProj Θ x - mleProj Θ y⟫ =
      ‖mleProj Θ x - mleProj Θ y‖ ^ 2 - ⟪x - y, mleProj Θ x - mleProj Θ y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hneg : mleProj Θ y - mleProj Θ x = -(mleProj Θ x - mleProj Θ y) := by abel
    rw [hneg, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left]
    have hsub : (y - mleProj Θ y) - (x - mleProj Θ x) =
        (mleProj Θ x - mleProj Θ y) - (x - y) := by abel
    rw [hsub, inner_sub_left]
  linarith

/-- The Euclidean projection onto a closed nonempty convex set is $1$-Lipschitz. -/
theorem mleProj_lipschitzWith_one {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Θ.Nonempty) (hcl : IsClosed Θ) (hconv : Convex ℝ Θ) :
    LipschitzWith 1 (mleProj Θ) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  simp only [NNReal.coe_one, one_mul]
  have hinner := norm_mleProj_sub_sq_le_inner hne hcl hconv x y
  have hle : ‖mleProj Θ x - mleProj Θ y‖ ^ 2 ≤ ‖x - y‖ * ‖mleProj Θ x - mleProj Θ y‖ :=
    hinner.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖mleProj Θ x - mleProj Θ y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by linarith [sq (‖mleProj Θ x - mleProj Θ y‖)])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end

end Papers.arxiv_2506_10354
