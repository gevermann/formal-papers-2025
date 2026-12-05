module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.Coarse.BoundedGeometry
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt

/-!
# Section 1: Coarse Geometry Preliminaries for `arXiv:2511.15855`

This module formalizes Section 1 of V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), using standard Lean axioms:

1. Basic properties of `openBall`, `IsUniformlyDiscrete`, `HasBoundedGeometry`, and the
   implication `HasWeightFreePropertyA X → HasPropertyA X`.
2. `HasPropertyA.satisfiesHigsonRoe` and `HasWeightFreePropertyA.satisfiesHigsonRoe`
   (Theorem 4.2.1 of Nowak–Yu, cited in Sections 1 and 6).
3. Stability of `HasBoundedGeometry` and `SatisfiesHigsonRoe` under subspaces and bilipschitz
   or coarse embeddings (Proposition 4.2.5 of Nowak–Yu, cited in Sections 1, 6, and 7).
4. The metric space structure on `CoarseDisjointUnion D` and Lemma 1
   (`coarseDisjointUnion_coarselyEquivalent`): independence of the coarse disjoint union up to
   coarse equivalence from the choice of basepoints and separation numbers.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal BigOperators

/-! ## Basic Properties of Open Balls, Uniform Discreteness, and Bounded Geometry -/

section Basics

/-- Monotonicity of `openBall` in the radius. -/
theorem openBall_mono {X : Type*} [PseudoMetricSpace X] {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (x : X) :
    openBall r₁ x ⊆ openBall r₂ x :=
  fun _ hy ↦ mem_openBall_iff.mpr (lt_of_lt_of_le (mem_openBall_iff.mp hy) h)

/-- Any pseudometric space in which distinct points have distance at least `1` is uniformly
discrete. -/
theorem isUniformlyDiscrete_of_one_le {X : Type*} [PseudoMetricSpace X]
    (h : ∀ x y : X, x ≠ y → (1 : ℝ) ≤ dist x y) :
    IsUniformlyDiscrete X :=
  isUniformlyDiscrete_iff.mpr ⟨1, zero_lt_one, h⟩

/-- Weight-free property $\mathrm{A}$ implies property $\mathrm{A}$ by embedding $z \mapsto (z, 0)$
into $X \times \mathbb{N}$. -/
theorem HasWeightFreePropertyA.hasPropertyA {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (hX : HasWeightFreePropertyA X) :
    HasPropertyA X := by
  rw [hasPropertyA_iff]
  intro R hR ε hε
  obtain ⟨S, hS, A, hne, hsym, hball⟩ := hasWeightFreePropertyA_iff.mp hX R hR ε hε
  let emb : X ↪ X × ℕ := ⟨fun z ↦ (z, 0), fun _ _ h ↦ congrArg Prod.fst h⟩
  refine ⟨S, hS, fun x ↦ (A x).map emb, isPropertyAWitness_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x
    exact (hne x).map (f := emb)
  · intro x y hxy
    obtain ⟨hinter, hlt⟩ := hsym x y hxy
    have hmap_inter : (A x).map emb ∩ (A y).map emb = (A x ∩ A y).map emb := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        have hab : b = a := emb.injective hba
        exact ⟨a, ⟨ha, hab ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    have hmap_sd : (A x).map emb ∆ (A y).map emb = (A x ∆ A y).map emb := by
      ext p
      simp only [Finset.mem_symmDiff, Finset.mem_map]
      constructor
      · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
        · exact ⟨a, Or.inl ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
        · exact ⟨a, Or.inr ⟨ha, fun h ↦ hnot ⟨a, h, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩ | ⟨ha, hb⟩, rfl⟩
        · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hby, hba⟩ ↦ hb (emb.injective hba ▸ hby)⟩
        · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hbx, hba⟩ ↦ hb (emb.injective hba ▸ hbx)⟩
    refine ⟨?_, ?_⟩
    · rw [hmap_inter]
      exact hinter.map (f := emb)
    · rw [hmap_sd, hmap_inter, Finset.card_map, Finset.card_map]
      exact hlt
  · intro x p hp
    rcases Finset.mem_map.mp hp with ⟨z, hz, rfl⟩
    exact hball x z hz

/-- `HasBoundedGeometry` passes to pullbacks under maps with a coarse lower bound that are
injective (in particular, injective coarse embeddings). -/
theorem HasBoundedGeometry.of_coarse_lower_bound {W X : Type*} [PseudoMetricSpace W]
    [PseudoMetricSpace X] (hX : HasBoundedGeometry X) {f : W → X} (hf_inj : Function.Injective f)
    (hf_born : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
      ∀ w₁ w₂ : W, dist w₁ w₂ < r → dist (f w₁) (f w₂) < s) :
    HasBoundedGeometry W := by
  rw [hasBoundedGeometry_iff]
  intro r hr
  obtain ⟨s, hs, hbd⟩ := hf_born r hr
  obtain ⟨C, hC⟩ := hasBoundedGeometry_iff.mp hX s hs
  refine ⟨C, fun w ↦ ?_⟩
  have hsub : f '' openBall r w ⊆ openBall s (f w) := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_openBall_iff.mpr (hbd w u (mem_openBall_iff.mp hu))
  have hfin_img : (f '' openBall r w).Finite := (hC (f w)).1.subset hsub
  have hfin : (openBall r w).Finite := hfin_img.of_finite_image hf_inj.injOn
  refine ⟨hfin, ?_⟩
  calc
    (openBall r w).ncard = (f '' openBall r w).ncard :=
      (Set.ncard_image_of_injective (openBall r w) hf_inj).symm
    _ ≤ (openBall s (f w)).ncard := Set.ncard_le_ncard hsub (hC (f w)).1
    _ ≤ C := (hC (f w)).2

/-- `HasBoundedGeometry` passes to pullbacks under injective coarse embeddings. -/
theorem HasBoundedGeometry.of_coarseEmbedding {W X : Type*} [PseudoMetricSpace W]
    [PseudoMetricSpace X] (hX : HasBoundedGeometry X) {f : W → X} (hf_inj : Function.Injective f)
    (hf : @CoarseSpace.IsCoarseEmbedding W X (CoarseSpace.ofPseudoMetricSpace W)
      (CoarseSpace.ofPseudoMetricSpace X) f) :
    HasBoundedGeometry W := by
  refine hX.of_coarse_lower_bound hf_inj fun r hr ↦ ?_
  obtain ⟨S, hS, hbd⟩ :=
    (CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mp hf.1) r hr.le
  exact ⟨S + 1, by linarith, fun w₁ w₂ hw ↦ lt_of_le_of_lt (hbd w₁ w₂ hw.le) (by linarith)⟩

/-- `HasBoundedGeometry` passes to arbitrary subspaces. -/
theorem HasBoundedGeometry.subtype {X : Type*} [PseudoMetricSpace X] (hX : HasBoundedGeometry X)
    (p : X → Prop) :
    HasBoundedGeometry (Subtype p) :=
  hX.of_coarse_lower_bound Subtype.val_injective fun r hr ↦ ⟨r, hr, fun _ _ h ↦ h⟩

/-- `HasBoundedGeometry` for a metric space is equivalent to
`CoarseSpace.IsUniformlyLocallyFinite` on its metric coarse structure. -/
theorem hasBoundedGeometry_iff_isUniformlyLocallyFinite {X : Type*} [PseudoMetricSpace X] :
    HasBoundedGeometry X ↔
      @CoarseSpace.IsUniformlyLocallyFinite X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [hasBoundedGeometry_iff, @CoarseSpace.isUniformlyLocallyFinite_iff X
    (CoarseSpace.ofPseudoMetricSpace X)]
  refine ⟨fun h E hE ↦ ?_, fun h r hr ↦ ?_⟩
  · rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR, hbd⟩
    obtain ⟨C, hC⟩ := h (R + 1) (by linarith)
    refine ⟨C, CoarseSpace.hasCapacityLE_iff_finite_ncard_le.mpr fun x ↦ ?_⟩
    have hsub : Set.univ ∩ E.image {x} ⊆ openBall (R + 1) x := by
      rintro y ⟨_, z, hz, hzy⟩
      have hzx : z = x := Set.mem_singleton_iff.mp hz
      subst hzx
      exact mem_openBall_iff.mpr (lt_of_le_of_lt (hbd (z, y) hzy) (by linarith))
    exact ⟨(hC x).1.subset hsub, (Set.ncard_le_ncard hsub (hC x).1).trans (hC x).2⟩
  · let E : SetRel X X := {p : X × X | dist p.1 p.2 ≤ r}
    have hE : @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X) E :=
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨r, hr.le, fun _ hp ↦ hp⟩
    obtain ⟨C, hC⟩ := h hE
    refine ⟨C, fun x ↦ ?_⟩
    have hx := (CoarseSpace.hasCapacityLE_iff_finite_ncard_le.mp hC) x
    have hsub : openBall r x ⊆ Set.univ ∩ E.image {x} := by
      intro y hy
      exact ⟨Set.mem_univ y, x, Set.mem_singleton x, (mem_openBall_iff.mp hy).le⟩
    exact ⟨hx.1.subset hsub, (Set.ncard_le_ncard hsub hx.1).trans hx.2⟩

end Basics

/-! ## Elementary $L^2$ and Square-Root Inequalities -/

section ElementaryInequalities

private lemma sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have h1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    have hle : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2
          = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
        rw [← sq_abs, sq]
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
        mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    have hnonneg : 0 ≤ Real.sqrt a + Real.sqrt b :=
      add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    rw [← abs_of_nonneg hnonneg, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- Finite-sum $L^2$-norm reverse triangle inequality in squared form:
$\left(\sqrt{\sum_{i \in F} a_i^2} - \sqrt{\sum_{i \in F} b_i^2}\right)^2
\le \sum_{i \in F} (a_i - b_i)^2$. -/
theorem sq_sqrt_sum_sq_sub_le {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    (Real.sqrt (∑ i ∈ F, a i ^ 2) - Real.sqrt (∑ i ∈ F, b i ^ 2)) ^ 2 ≤
      ∑ i ∈ F, (a i - b i) ^ 2 := by
  have ha : 0 ≤ ∑ i ∈ F, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ F, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_sq : (∑ i ∈ F, a i * b i) ^ 2 ≤ (∑ i ∈ F, a i ^ 2) * (∑ i ∈ F, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq F a b
  have hcs : ∑ i ∈ F, a i * b i ≤
      Real.sqrt (∑ i ∈ F, a i ^ 2) * Real.sqrt (∑ i ∈ F, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hexp : ∑ i ∈ F, (a i - b i) ^ 2 =
      (∑ i ∈ F, a i ^ 2) - 2 * (∑ i ∈ F, a i * b i) + ∑ i ∈ F, b i ^ 2 := by
    have hpt : ∀ i ∈ F, (a i - b i) ^ 2 = a i ^ 2 - 2 * (a i * b i) + b i ^ 2 := fun i _ ↦ by
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hexp]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma memℓp_of_finite_support {X : Type*} {f : X → ℝ} (hfin : f.support.Finite) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ by
    have hfx : f x = 0 := by
      by_contra hne
      exact hx (hfin.mem_toFinset.mpr hne)
    simp [hfx]

private lemma lp_norm_eq_sqrt_finset_sum {X : Type*} (u : lp (fun _ : X ↦ ℝ) 2)
    (F : Finset X) (hsupp : Function.support (fun z : X ↦ (u : X → ℝ) z) ⊆ (F : Set X)) :
    ‖u‖ = Real.sqrt (∑ z ∈ F, ((u : X → ℝ) z) ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have htsum : ∑' z : X, ‖(u : X → ℝ) z‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ z ∈ F, ((u : X → ℝ) z) ^ 2 := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp [Real.norm_eq_abs]
    · intro z hz
      have huz : (u : X → ℝ) z = 0 := by
        by_contra hne
        exact hz (hsupp hne)
      simp [huz]
  rw [htsum, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

private lemma lp_norm_sub_sq_eq_finset_sum {X : Type*} (u v : lp (fun _ : X ↦ ℝ) 2)
    (F : Finset X)
    (hu : Function.support (fun z : X ↦ (u : X → ℝ) z) ⊆ (F : Set X))
    (hv : Function.support (fun z : X ↦ (v : X → ℝ) z) ⊆ (F : Set X)) :
    ‖u - v‖ ^ 2 = ∑ z ∈ F, ((u : X → ℝ) z - (v : X → ℝ) z) ^ 2 := by
  have hsub : Function.support (fun z : X ↦ ((u - v : lp (fun _ : X ↦ ℝ) 2) : X → ℝ) z) ⊆
      (F : Set X) := by
    intro z hz
    simp only [Function.mem_support, lp.coeFn_sub, Pi.sub_apply, sub_ne_zero] at hz
    by_contra hnotF
    have hzu : (u : X → ℝ) z = 0 := by
      by_contra hne
      exact hnotF (hu hne)
    have hzv : (v : X → ℝ) z = 0 := by
      by_contra hne
      exact hnotF (hv hne)
    exact hz (by rw [hzu, hzv])
  rw [lp_norm_eq_sqrt_finset_sum (u - v) F hsub,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp

end ElementaryInequalities

/-! ## Property A Implies the Higson–Roe Condition -/

section PropertyAImpliesHigsonRoe

private lemma sum_abs_fiber_div_sub_le {X : Type*} [DecidableEq X]
    (A B : Finset (X × ℕ)) (hinter : (A ∩ B).Nonempty) :
    let F := A.image Prod.fst ∪ B.image Prod.fst
    let nA (z : X) : ℝ := ((A.filter fun p ↦ p.1 = z).card : ℝ)
    let nB (z : X) : ℝ := ((B.filter fun p ↦ p.1 = z).card : ℝ)
    ∑ z ∈ F, |nA z / (A.card : ℝ) - nB z / (B.card : ℝ)| ≤
      2 * ((A ∆ B).card : ℝ) / ((A ∩ B).card : ℝ) := by
  classical
  intro F nA nB
  have hI_pos : (0 : ℝ) < ((A ∩ B).card : ℝ) := Nat.cast_pos.mpr hinter.card_pos
  have hA_ge : ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hB_ge : ((A ∩ B).card : ℝ) ≤ (B.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hI_pos hA_ge
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le hI_pos hB_ge
  have hsum_nA : ∑ z ∈ F, nA z = (A.card : ℝ) := by
    have hcard : ∑ z ∈ F, (A.filter fun p ↦ p.1 = z).card = A.card := by
      have hsub : A.image Prod.fst ⊆ F := Finset.subset_union_left
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
          fun hp ↦ ⟨p.1, hsub (Finset.mem_image_of_mem _ hp), hp, rfl⟩⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint (A.filter fun p ↦ p.1 = z₁) (A.filter fun p ↦ p.1 = z₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    dsimp only [nA]
    exact_mod_cast hcard
  have hsum_nB : ∑ z ∈ F, nB z = (B.card : ℝ) := by
    have hcard : ∑ z ∈ F, (B.filter fun p ↦ p.1 = z).card = B.card := by
      have hsub : B.image Prod.fst ⊆ F := Finset.subset_union_right
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
          fun hp ↦ ⟨p.1, hsub (Finset.mem_image_of_mem _ hp), hp, rfl⟩⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint (B.filter fun p ↦ p.1 = z₁) (B.filter fun p ↦ p.1 = z₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    dsimp only [nB]
    exact_mod_cast hcard
  have hpt_diff : ∀ z ∈ F, |nA z - nB z| ≤ (((A ∆ B).filter fun p ↦ p.1 = z).card : ℝ) := by
    intro z _
    let Az := A.filter fun p ↦ p.1 = z
    let Bz := B.filter fun p ↦ p.1 = z
    have hsd : (A ∆ B).filter (fun p ↦ p.1 = z) = (Az \ Bz) ∪ (Bz \ Az) := by
      ext p
      simp only [Az, Bz, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_union,
        Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (Az \ Bz) (Bz \ Az) := disjoint_sdiff_sdiff
    have hcard_sd : ((A ∆ B).filter fun p ↦ p.1 = z).card = (Az \ Bz).card + (Bz \ Az).card := by
      rw [hsd, Finset.card_union_of_disjoint hdisj]
    have hAz_eq : Az.card = (Az ∩ Bz).card + (Az \ Bz).card :=
      (Finset.card_inter_add_card_sdiff Az Bz).symm
    have hBz_eq : Bz.card = (Bz ∩ Az).card + (Bz \ Az).card :=
      (Finset.card_inter_add_card_sdiff Bz Az).symm
    have hinter_eq : (Az ∩ Bz).card = (Bz ∩ Az).card := by rw [Finset.inter_comm]
    have hAz_r : (Az.card : ℝ) = ((Az ∩ Bz).card : ℝ) + ((Az \ Bz).card : ℝ) := by
      exact_mod_cast hAz_eq
    have hBz_r : (Bz.card : ℝ) = ((Az ∩ Bz).card : ℝ) + ((Bz \ Az).card : ℝ) := by
      rw [hinter_eq]
      exact_mod_cast hBz_eq
    have hsd_r : (((A ∆ B).filter fun p ↦ p.1 = z).card : ℝ) =
        ((Az \ Bz).card : ℝ) + ((Bz \ Az).card : ℝ) := by
      exact_mod_cast hcard_sd
    change |(Az.card : ℝ) - (Bz.card : ℝ)| ≤ (((A ∆ B).filter fun p ↦ p.1 = z).card : ℝ)
    rw [hAz_r, hBz_r, hsd_r]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Az \ Bz).card,
      Nat.cast_nonneg (α := ℝ) (Bz \ Az).card]
  have hsum_sd : ∑ z ∈ F, (((A ∆ B).filter fun p ↦ p.1 = z).card : ℝ) = ((A ∆ B).card : ℝ) := by
    have hcard : ∑ z ∈ F, ((A ∆ B).filter fun p ↦ p.1 = z).card = (A ∆ B).card := by
      have hsub : (A ∆ B).image Prod.fst ⊆ F := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
        rcases Finset.mem_symmDiff.mp hp with ⟨hpA, _⟩ | ⟨hpB, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpA)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpB)
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
          fun hp ↦ ⟨p.1, hsub (Finset.mem_image_of_mem _ hp), hp, rfl⟩⟩
      · intro z₁ _ z₂ _ hne
        change Disjoint ((A ∆ B).filter fun p ↦ p.1 = z₁) ((A ∆ B).filter fun p ↦ p.1 = z₂)
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    exact_mod_cast hcard
  have hcard_diff : |(A.card : ℝ) - (B.card : ℝ)| ≤ ((A ∆ B).card : ℝ) := by
    have hA_eq : (A.card : ℝ) = ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff A B).symm
    have hB_eq : (B.card : ℝ) = ((A ∩ B).card : ℝ) + ((B \ A).card : ℝ) := by
      have h := (Finset.card_inter_add_card_sdiff B A).symm
      rw [Finset.inter_comm] at h
      exact_mod_cast h
    have hsd_eq : ((A ∆ B).card : ℝ) = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      push_cast
      rfl
    rw [hA_eq, hB_eq, hsd_eq, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A \ B).card,
      Nat.cast_nonneg (α := ℝ) (B \ A).card]
  have hstep1 : ∑ z ∈ F, |nA z / (A.card : ℝ) - nB z / (B.card : ℝ)| ≤
      ∑ z ∈ F, (|nA z - nB z| / (A.card : ℝ) + nB z * |1 / (A.card : ℝ) - 1 / (B.card : ℝ)|) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hdecomp : nA z / (A.card : ℝ) - nB z / (B.card : ℝ) =
        (nA z - nB z) / (A.card : ℝ) + nB z * (1 / (A.card : ℝ) - 1 / (B.card : ℝ)) := by
      ring
    rw [hdecomp]
    calc
      |(nA z - nB z) / (A.card : ℝ) + nB z * (1 / (A.card : ℝ) - 1 / (B.card : ℝ))|
          ≤ |(nA z - nB z) / (A.card : ℝ)| + |nB z * (1 / (A.card : ℝ) - 1 / (B.card : ℝ))| :=
        abs_add_le _ _
      _ = |nA z - nB z| / (A.card : ℝ) + nB z * |1 / (A.card : ℝ) - 1 / (B.card : ℝ)| := by
        have hnB_nn : 0 ≤ nB z := Nat.cast_nonneg _
        rw [abs_div, abs_of_pos hA_pos, abs_mul, abs_of_nonneg hnB_nn]
  have hstep2 : ∑ z ∈ F, (|nA z - nB z| / (A.card : ℝ) +
      nB z * |1 / (A.card : ℝ) - 1 / (B.card : ℝ)|) ≤
      ((A ∆ B).card : ℝ) / (A.card : ℝ) + |(A.card : ℝ) - (B.card : ℝ)| / (A.card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_nB]
    have h1 : (∑ z ∈ F, |nA z - nB z|) / (A.card : ℝ) ≤ ((A ∆ B).card : ℝ) / (A.card : ℝ) := by
      rw [← hsum_sd]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt_diff) hA_pos.le
    have h2 : (B.card : ℝ) * |1 / (A.card : ℝ) - 1 / (B.card : ℝ)| =
        |(A.card : ℝ) - (B.card : ℝ)| / (A.card : ℝ) := by
      have hfrac : (1 : ℝ) / (A.card : ℝ) - 1 / (B.card : ℝ) =
          ((B.card : ℝ) - (A.card : ℝ)) / ((A.card : ℝ) * (B.card : ℝ)) := by
        field_simp
      rw [hfrac, abs_div, abs_of_pos (mul_pos hA_pos hB_pos), abs_sub_comm]
      field_simp
    linarith
  have hstep3 : ((A ∆ B).card : ℝ) / (A.card : ℝ) + |(A.card : ℝ) - (B.card : ℝ)| / (A.card : ℝ) ≤
      2 * ((A ∆ B).card : ℝ) / ((A ∩ B).card : ℝ) := by
    have hnum : ((A ∆ B).card : ℝ) + |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 * ((A ∆ B).card : ℝ) := by
      linarith
    calc
      ((A ∆ B).card : ℝ) / (A.card : ℝ) + |(A.card : ℝ) - (B.card : ℝ)| / (A.card : ℝ)
          = (((A ∆ B).card : ℝ) + |(A.card : ℝ) - (B.card : ℝ)|) / (A.card : ℝ) := by ring
      _ ≤ (2 * ((A ∆ B).card : ℝ)) / (A.card : ℝ) :=
        div_le_div_of_nonneg_right hnum hA_pos.le
      _ ≤ (2 * ((A ∆ B).card : ℝ)) / ((A ∩ B).card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hI_pos hA_ge
  exact hstep1.trans (hstep2.trans hstep3)

/-- Property $\mathrm{A}$ implies the Higson–Roe condition (Section 1, p. 2 & Section 6,
Theorem 4.2.1 of Nowak–Yu). -/
theorem HasPropertyA.satisfiesHigsonRoe {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (hX : HasPropertyA X) :
    SatisfiesHigsonRoe X := by
  rw [satisfiesHigsonRoe_iff]
  intro R hR ε hε
  obtain ⟨S, hS, A, hAw⟩ := hasPropertyA_iff.mp hX R hR (ε ^ 2 / 2) (by positivity)
  obtain ⟨hne, hsym, hball⟩ := isPropertyAWitness_iff.mp hAw
  let raw (x z : X) : ℝ :=
    Real.sqrt ((((A x).filter fun p ↦ p.1 = z).card : ℝ) / ((A x).card : ℝ))
  have hsupp_sub : ∀ x : X, Function.support (raw x) ⊆ ((A x).image Prod.fst : Set X) := by
    intro x z hz
    simp only [Function.mem_support, raw] at hz
    have hcard_ne : ((A x).filter fun p ↦ p.1 = z).card ≠ 0 := by
      intro h0
      apply hz
      simp [h0]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
    rw [Finset.mem_filter] at hp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩)
  let ξ : X → lp (fun _ : X ↦ ℝ) 2 := fun x ↦
    ⟨raw x, memℓp_of_finite_support (((A x).image Prod.fst).finite_toSet.subset (hsupp_sub x))⟩
  refine ⟨S, hS, ξ, isHigsonRoeWitness_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x
    have hA_pos : (0 : ℝ) < ((A x).card : ℝ) := Nat.cast_pos.mpr (hne x).card_pos
    rw [lp_norm_eq_sqrt_finset_sum (ξ x) ((A x).image Prod.fst) (hsupp_sub x)]
    have hsum : ∑ z ∈ (A x).image Prod.fst, (raw x z) ^ 2 = 1 := by
      have hsq : ∀ z ∈ (A x).image Prod.fst,
          (raw x z) ^ 2 = (((A x).filter fun p ↦ p.1 = z).card : ℝ) / ((A x).card : ℝ) := by
        intro z _
        exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hA_pos.le)
      rw [Finset.sum_congr rfl hsq, ← Finset.sum_div]
      have hcard :
          ∑ z ∈ (A x).image Prod.fst, ((A x).filter fun p ↦ p.1 = z).card = (A x).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
            fun hp ↦ ⟨p.1, Finset.mem_image_of_mem _ hp, hp, rfl⟩⟩
        · intro z₁ _ z₂ _ hne'
          change Disjoint ((A x).filter fun p ↦ p.1 = z₁) ((A x).filter fun p ↦ p.1 = z₂)
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne' ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      have hcard_r : (∑ z ∈ (A x).image Prod.fst, (((A x).filter fun p ↦ p.1 = z).card : ℝ)) =
          ((A x).card : ℝ) := by
        exact_mod_cast hcard
      rw [hcard_r, div_self hA_pos.ne']
    change Real.sqrt (∑ z ∈ (A x).image Prod.fst, (raw x z) ^ 2) = 1
    rw [hsum, Real.sqrt_one]
  · intro x y hxy
    obtain ⟨hinter, hlt⟩ := hsym x y hxy
    let F := (A x).image Prod.fst ∪ (A y).image Prod.fst
    have hFx : Function.support (fun z : X ↦ (ξ x : X → ℝ) z) ⊆ (F : Set X) :=
      (hsupp_sub x).trans (by exact_mod_cast Finset.subset_union_left)
    have hFy : Function.support (fun z : X ↦ (ξ y : X → ℝ) z) ⊆ (F : Set X) :=
      (hsupp_sub y).trans (by exact_mod_cast Finset.subset_union_right)
    have hsq_lt : ‖ξ x - ξ y‖ ^ 2 < ε ^ 2 := by
      rw [lp_norm_sub_sq_eq_finset_sum (ξ x) (ξ y) F hFx hFy]
      have hle1 : ∑ z ∈ F, (raw x z - raw y z) ^ 2 ≤
          ∑ z ∈ F, |(((A x).filter fun p ↦ p.1 = z).card : ℝ) / ((A x).card : ℝ) -
            (((A y).filter fun p ↦ p.1 = z).card : ℝ) / ((A y).card : ℝ)| := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        exact sq_sqrt_sub_sqrt_le_abs (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hle2 := sum_abs_fiber_div_sub_le (A x) (A y) hinter
      have hlt2 : 2 * (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ)) < ε ^ 2 := by
        linarith
      have hmul : 2 * ((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) =
          2 * (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ)) := by ring
      change ∑ z ∈ F, (raw x z - raw y z) ^ 2 < ε ^ 2
      linarith
    have hnorm_nonneg : 0 ≤ ‖ξ x - ξ y‖ := norm_nonneg _
    nlinarith
  · intro x z hz
    have hmem := hsupp_sub x hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨p, hp, rfl⟩
    exact hball x p hp

/-- Weight-free property $\mathrm{A}$ implies the Higson–Roe condition. -/
theorem HasWeightFreePropertyA.satisfiesHigsonRoe {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (hX : HasWeightFreePropertyA X) :
    SatisfiesHigsonRoe X :=
  hX.hasPropertyA.satisfiesHigsonRoe

end PropertyAImpliesHigsonRoe

/-! ## Subspace and Bilipschitz Pullback of the Higson–Roe Condition -/

section HigsonRoePullback

private lemma summable_tsum_fiber_of_nonneg {W X : Type*} {U : Set X} (π : U → W)
    {g : X → ℝ} (hg : Summable g) (hnn : ∀ x, 0 ≤ g x) :
    let fiber (u : W) : Set X := {z : X | ∃ hz : z ∈ U, π ⟨z, hz⟩ = u}
    Summable (fun u : W ↦ ∑' z : fiber u, g z.1) ∧
      ∑' u : W, (∑' z : fiber u, g z.1) = ∑' z : U, g z.1 := by
  intro fiber
  let hequiv : (Σ u : W, fiber u) ≃ U :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      invFun := fun z ↦ ⟨π z, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun ⟨_, _, hz⟩ ↦ by
        rcases hz with ⟨_, rfl⟩
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hgU : Summable (fun z : U ↦ g z.1) := hg.comp_injective Subtype.val_injective
  have hgFiber : ∀ u : W, Summable (fun z : fiber u ↦ g z.1) := fun _ ↦
    hg.comp_injective Subtype.val_injective
  have hofReal_fiber : ∀ u : W,
      ENNReal.ofReal (∑' z : fiber u, g z.1) = ∑' z : fiber u, ENNReal.ofReal (g z.1) := fun u ↦
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hnn _) (hgFiber u)
  have hsigma_eq :
      ∑' u : W, (∑' z : fiber u, ENNReal.ofReal (g z.1)) =
        ENNReal.ofReal (∑' z : U, g z.1) := by
    rw [← tsum_sigma' (fun p : Σ u : W, fiber u ↦ ENNReal.ofReal (g p.2.1))]
    have h1 : (∑' p : Σ u : W, fiber u, ENNReal.ofReal (g p.2.1)) =
        ∑' z : U, ENNReal.ofReal (g z.1) :=
      hequiv.tsum_eq (fun z : U ↦ ENNReal.ofReal (g z.1))
    rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hnn _) hgU]
  have hsumm_outer : Summable (fun u : W ↦ ∑' z : fiber u, g z.1) := by
    refine summable_of_sum_le (c := ∑' z : U, g z.1)
      (fun _ ↦ tsum_nonneg fun _ ↦ hnn _) fun F ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ hnn _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ hnn _)]
    calc
      ∑ u ∈ F, ENNReal.ofReal (∑' z : fiber u, g z.1)
          = ∑ u ∈ F, ∑' z : fiber u, ENNReal.ofReal (g z.1) :=
        Finset.sum_congr rfl fun u _ ↦ hofReal_fiber u
      _ ≤ ∑' u : W, ∑' z : fiber u, ENNReal.ofReal (g z.1) := sum_le_tsum F
      _ = ENNReal.ofReal (∑' z : U, g z.1) := hsigma_eq
  refine ⟨hsumm_outer, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hnn _)
    (tsum_nonneg fun _ ↦ hnn _)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ hnn _) hsumm_outer]
  simpa [hofReal_fiber] using hsigma_eq

/-- Pullback of the Higson–Roe condition along a map $f : W \to X$ with linear lower and upper
metric bounds $c_1 d_W(w_1, w_2) \le d_X(f(w_1), f(w_2)) \le c_2 d_W(w_1, w_2)$ ($0 < c_1 \le c_2$).
This works unconditionally without any finiteness or bounded-geometry assumption on $X$ or $W$ by
pushing forward the $\ell_2$-mass of $\xi(f(w))$ along a nearest-point projection onto $W$ and
applying the $\ell_2$ reverse triangle inequality on each fiber. -/
theorem SatisfiesHigsonRoe.of_bilipschitz {W X : Type*} [PseudoMetricSpace W] [PseudoMetricSpace X]
    (hX : SatisfiesHigsonRoe X) {f : W → X} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlow : ∀ w₁ w₂ : W, c₁ * dist w₁ w₂ ≤ dist (f w₁) (f w₂))
    (hup : ∀ w₁ w₂ : W, dist (f w₁) (f w₂) ≤ c₂ * dist w₁ w₂) :
    SatisfiesHigsonRoe W := by
  classical
  rw [satisfiesHigsonRoe_iff]
  intro R hR ε hε
  obtain ⟨S, hS, ξ, hξw⟩ := satisfiesHigsonRoe_iff.mp hX (c₂ * R) (mul_pos hc₂ hR) ε hε
  obtain ⟨hnorm, hvar, hsupp⟩ := isHigsonRoeWitness_iff.mp hξw
  let U : Set X := ⋃ w : W, openBall S (f w)
  have hU_exists : ∀ z : U, ∃ w : W, z.1 ∈ openBall S (f w) := fun z ↦ Set.mem_iUnion.mp z.2
  choose π hπ using hU_exists
  -- For each `w : W` and `u : W`, define the fiber `L²`-norm squared `mass w u`
  let sqval (w : W) (z : X) : ℝ := ((ξ (f w) : X → ℝ) z) ^ 2
  have hsumm_all : ∀ w : W, Summable (sqval w) := fun w ↦ by
    have hmem := lp.memℓp (ξ (f w))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
    refine hmem.congr fun z ↦ ?_
    simp [sqval, Real.norm_eq_abs]
  have htsum_eq_one : ∀ w : W, ∑' z : X, sqval w z = 1 := fun w ↦ by
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ξ (f w))
    have h2 : ∑' z : X, ‖(ξ (f w) : X → ℝ) z‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      simpa [hnorm (f w)] using h1.symm
    rw [← h2]
    refine tsum_congr fun z ↦ ?_
    simp [sqval, Real.norm_eq_abs]
  -- Partition `X` by assigning `z ∈ U` to `π ⟨z, hz⟩` and `z ∉ U` outside all supports
  let fiber (u : W) : Set X := {z : X | ∃ hz : z ∈ U, π ⟨z, hz⟩ = u}
  let mass (w u : W) : ℝ := ∑' z : fiber u, sqval w z.1
  let raw (w u : W) : ℝ := Real.sqrt (mass w u)
  have hmass_nonneg : ∀ w u : W, 0 ≤ mass w u := fun w u ↦
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hsupp_in_U : ∀ w : W, ∀ z : X, (ξ (f w) : X → ℝ) z ≠ 0 → z ∈ U := fun w z hz ↦
    Set.mem_iUnion.mpr ⟨w, hsupp (f w) hz⟩
  have hsumm_fiber : ∀ w u : W, Summable (fun z : fiber u ↦ sqval w z.1) := fun w u ↦
    (hsumm_all w).comp_injective Subtype.val_injective
  -- Key step: `∑' u : W, mass w u = ∑' z : X, sqval w z = 1`
  have hsumm_mass : ∀ w : W, Summable (mass w) ∧ ∑' u : W, mass w u = 1 := by
    intro w
    have hU_sum : ∑' z : U, sqval w z.1 = ∑' z : X, sqval w z := by
      rw [tsum_subtype_eq_of_support_subset]
      intro z hz
      simp only [Function.mem_support, sqval, ne_eq, sq_eq_zero_iff] at hz
      exact hsupp_in_U w z hz
    obtain ⟨hs, heq⟩ := summable_tsum_fiber_of_nonneg π (hsumm_all w) (fun _ ↦ sq_nonneg _)
    exact ⟨hs, heq.trans (hU_sum.trans (htsum_eq_one w))⟩
  have hmem_lp : ∀ w : W, Memℓp (raw w) 2 := by
    intro w
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (hsumm_mass w).1.congr fun u ↦ ?_
    have hnonneg : 0 ≤ raw w u := Real.sqrt_nonneg _
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.rpow_two]
    exact (Real.sq_sqrt (hmass_nonneg w u)).symm
  let η : W → lp (fun _ : W ↦ ℝ) 2 := fun w ↦ ⟨raw w, hmem_lp w⟩
  -- For any `w₁ w₂ : W`, fiberwise reverse triangle inequality on infinite sums
  have hfiber_le : ∀ w₁ w₂ u : W,
      (raw w₁ u - raw w₂ u) ^ 2 ≤
        ∑' z : fiber u, ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2 := by
    intro w₁ w₂ u
    have hdiff_summ : Summable (fun z : fiber u ↦
        ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2) := by
      have hmem := lp.memℓp (ξ (f w₁) - ξ (f w₂))
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
      refine (hmem.comp_injective Subtype.val_injective).congr fun z ↦ ?_
      simp [Real.norm_eq_abs]
    have ha_sum := hsumm_fiber w₁ u
    have hb_sum := hsumm_fiber w₂ u
    have htend_lhs : Filter.Tendsto
        (fun F : Finset (fiber u) ↦
          (Real.sqrt (∑ z ∈ F, sqval w₁ z.1) - Real.sqrt (∑ z ∈ F, sqval w₂ z.1)) ^ 2)
        Filter.atTop (nhds ((raw w₁ u - raw w₂ u) ^ 2)) := by
      have ha_f : Filter.Tendsto (fun F : Finset (fiber u) ↦ ∑ z ∈ F, sqval w₁ z.1)
          Filter.atTop (nhds (mass w₁ u)) := ha_sum.hasSum
      have hb_f : Filter.Tendsto (fun F : Finset (fiber u) ↦ ∑ z ∈ F, sqval w₂ z.1)
          Filter.atTop (nhds (mass w₂ u)) := hb_sum.hasSum
      exact ((Real.continuous_sqrt.continuousAt.tendsto.comp ha_f).sub
        (Real.continuous_sqrt.continuousAt.tendsto.comp hb_f)).pow 2
    have htend_rhs : Filter.Tendsto
        (fun F : Finset (fiber u) ↦
          ∑ z ∈ F, ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2)
        Filter.atTop
        (nhds (∑' z : fiber u, ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2)) :=
      hdiff_summ.hasSum
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Filter.Eventually.of_forall fun F ↦
        sq_sqrt_sum_sq_sub_le F (fun z ↦ (ξ (f w₁) : X → ℝ) z.1)
          (fun z ↦ (ξ (f w₂) : X → ℝ) z.1))
  refine ⟨2 * S / c₁, by positivity, η, isHigsonRoeWitness_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · -- Condition (0): `‖η w‖ = 1`
    intro w
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have htsum : ∑' u : W, ‖(η w : W → ℝ) u‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      rw [← (hsumm_mass w).2]
      refine tsum_congr fun u ↦ ?_
      have hnonneg : 0 ≤ raw w u := Real.sqrt_nonneg _
      change ‖raw w u‖ ^ (2 : ℝ≥0∞).toReal = mass w u
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.rpow_two]
      exact Real.sq_sqrt (hmass_nonneg w u)
    rw [htsum, Real.one_rpow]
  · -- Condition (1): `dist w₁ w₂ ≤ R → ‖η w₁ - η w₂‖ < ε`
    intro w₁ w₂ hw
    have hdist_f : dist (f w₁) (f w₂) ≤ c₂ * R :=
      (hup w₁ w₂).trans (mul_le_mul_of_nonneg_left hw hc₂.le)
    have hlt_X : ‖ξ (f w₁) - ξ (f w₂)‖ < ε := hvar (f w₁) (f w₂) hdist_f
    -- Sum `hfiber_le` over `u : W`
    have hdiff_summ_X : Summable (fun z : X ↦
        ((ξ (f w₁) : X → ℝ) z - (ξ (f w₂) : X → ℝ) z) ^ 2) := by
      have hmem := lp.memℓp (ξ (f w₁) - ξ (f w₂))
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
      refine hmem.congr fun z ↦ ?_
      simp [Real.norm_eq_abs]
    have hdiff_summ_W : Summable (fun u : W ↦ (raw w₁ u - raw w₂ u) ^ 2) := by
      have hmem := lp.memℓp (η w₁ - η w₂)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
      refine hmem.congr fun u ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rfl
    obtain ⟨hsumm_fib, heq_fib⟩ :=
      summable_tsum_fiber_of_nonneg π hdiff_summ_X (fun _ ↦ sq_nonneg _)
    have htsum_le : ∑' u : W, (raw w₁ u - raw w₂ u) ^ 2 ≤
        ∑' z : X, ((ξ (f w₁) : X → ℝ) z - (ξ (f w₂) : X → ℝ) z) ^ 2 := by
      have h1 : ∑' u : W, (raw w₁ u - raw w₂ u) ^ 2 ≤
          ∑' u : W, ∑' z : fiber u,
            ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2 :=
        hdiff_summ_W.tsum_le_tsum (hfiber_le w₁ w₂) hsumm_fib
      have h2 : ∑' z : U, ((ξ (f w₁) : X → ℝ) z.1 - (ξ (f w₂) : X → ℝ) z.1) ^ 2 ≤
          ∑' z : X, ((ξ (f w₁) : X → ℝ) z - (ξ (f w₂) : X → ℝ) z) ^ 2 := by
        let dX : X → ℝ := fun z ↦ ((ξ (f w₁) : X → ℝ) z - (ξ (f w₂) : X → ℝ) z) ^ 2
        change ∑' z : U, dX z.1 ≤ ∑' z : X, dX z
        rw [tsum_subtype U dX]
        exact (hdiff_summ_X.indicator U).tsum_le_tsum
          (fun z ↦ by by_cases hz : z ∈ U <;> simp [Set.indicator, hz, dX, sq_nonneg])
          hdiff_summ_X
      exact h1.trans (heq_fib.le.trans h2)
    have hnorm_W : ‖η w₁ - η w₂‖ = Real.sqrt (∑' u : W, (raw w₁ u - raw w₂ u) ^ 2) := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
      congr 1
      refine tsum_congr fun u ↦ ?_
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rfl
    have hnorm_X : ‖ξ (f w₁) - ξ (f w₂)‖ =
        Real.sqrt (∑' z : X, ((ξ (f w₁) : X → ℝ) z - (ξ (f w₂) : X → ℝ) z) ^ 2) := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
        Real.sqrt_eq_rpow]
      congr 1
      refine tsum_congr fun z ↦ ?_
      simp [Real.norm_eq_abs]
    have hle_norm : ‖η w₁ - η w₂‖ ≤ ‖ξ (f w₁) - ξ (f w₂)‖ := by
      rw [hnorm_W, hnorm_X]
      exact Real.sqrt_le_sqrt htsum_le
    exact lt_of_le_of_lt hle_norm hlt_X
  · -- Condition (2): `Function.support (η w) ⊆ openBall (2 * S / c₁) w`
    intro w u hu
    simp only [Function.mem_support, η, raw] at hu
    have hmass_ne : mass w u ≠ 0 := by
      intro h0
      apply hu
      simp [h0]
    have hex : ∃ z : fiber u, sqval w z.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hmass_ne
      simp [mass, hall]
    rcases hex with ⟨⟨z, hzU, hπz⟩, hsq_ne⟩
    have hξ_ne : (ξ (f w) : X → ℝ) z ≠ 0 := by
      intro h0
      exact hsq_ne (by simp [sqval, h0])
    have h1 : dist (f w) z < S := mem_openBall_iff.mp (hsupp (f w) hξ_ne)
    have h2 : dist (f u) z < S := by
      rw [← hπz]
      exact mem_openBall_iff.mp (hπ ⟨z, hzU⟩)
    have htri : dist (f w) (f u) < 2 * S := by
      calc
        dist (f w) (f u) ≤ dist (f w) z + dist z (f u) := dist_triangle _ _ _
        _ = dist (f w) z + dist (f u) z := by rw [dist_comm z (f u)]
        _ < S + S := add_lt_add h1 h2
        _ = 2 * S := by ring
    have hmul : c₁ * dist w u < 2 * S := lt_of_le_of_lt (hlow w u) htri
    exact mem_openBall_iff.mpr ((lt_div_iff₀ hc₁).mpr (by linarith))

/-- The Higson–Roe condition passes to arbitrary subspaces (Proposition 4.2.5 of Nowak–Yu,
cited in Section 6, p. 11). -/
theorem SatisfiesHigsonRoe.subtype {X : Type*} [PseudoMetricSpace X] (hX : SatisfiesHigsonRoe X)
    (p : X → Prop) :
    SatisfiesHigsonRoe (Subtype p) :=
  hX.of_bilipschitz (f := Subtype.val) zero_lt_one zero_lt_one
    (fun _ _ ↦ by simp [Subtype.dist_eq]) (fun _ _ ↦ by simp [Subtype.dist_eq])

end HigsonRoePullback

/-! ## Coarse Disjoint Union Metric and Lemma 1 -/

section CoarseDisjointUnion

variable {ι : Type*} {X : ι → Type*}

private lemma coarseDisjointUnionDist_self [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a : CoarseDisjointUnion D) :
    coarseDisjointUnionDist D a a = 0 := by
  rcases a with ⟨i, y⟩
  simp

private lemma coarseDisjointUnionDist_comm [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a b : CoarseDisjointUnion D) :
    coarseDisjointUnionDist D a b = coarseDisjointUnionDist D b a := by
  rcases a with ⟨i, y⟩
  rcases b with ⟨j, z⟩
  by_cases h : i = j
  · subst h
    simp [dist_comm]
  · have h' : j ≠ i := Ne.symm h
    rw [coarseDisjointUnionDist_ne D h, coarseDisjointUnionDist_ne D h', D.sep_comm i j]
    ring

private lemma coarseDisjointUnionDist_triangle [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a b c : CoarseDisjointUnion D) :
    coarseDisjointUnionDist D a c ≤
      coarseDisjointUnionDist D a b + coarseDisjointUnionDist D b c := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rcases c with ⟨k, z⟩
  by_cases hik : i = k
  · subst hik
    by_cases hij : i = j
    · subst hij
      simpa using dist_triangle x y z
    · have hji : j ≠ i := Ne.symm hij
      rw [coarseDisjointUnionDist_same, coarseDisjointUnionDist_ne D hij,
        coarseDisjointUnionDist_ne D hji]
      have htri : dist x z ≤ dist x (D.basepoint i) + dist z (D.basepoint i) := by
        simpa [dist_comm (D.basepoint i) z] using dist_triangle x (D.basepoint i) z
      linarith [dist_nonneg (x := y) (y := D.basepoint j), D.sep_nonneg i j, D.sep_nonneg j i]
  · rw [coarseDisjointUnionDist_ne D hik]
    by_cases hij : i = j
    · subst hij
      rw [coarseDisjointUnionDist_same, coarseDisjointUnionDist_ne D hik]
      linarith [dist_triangle x y (D.basepoint i)]
    · by_cases hjk : j = k
      · subst hjk
        rw [coarseDisjointUnionDist_ne D hij, coarseDisjointUnionDist_same]
        have htri : dist z (D.basepoint j) ≤ dist y z + dist y (D.basepoint j) := by
          simpa [dist_comm z y] using dist_triangle z y (D.basepoint j)
        linarith
      · rw [coarseDisjointUnionDist_ne D hij, coarseDisjointUnionDist_ne D hjk]
        have hsep : D.sep i k ≤ D.sep i j + D.sep j k := D.sep_triangle i j k
        linarith [dist_nonneg (x := y) (y := D.basepoint j)]

private lemma coarseDisjointUnionDist_nonneg [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a b : CoarseDisjointUnion D) :
    0 ≤ coarseDisjointUnionDist D a b := by
  rcases a with ⟨i, y⟩
  rcases b with ⟨j, z⟩
  by_cases h : i = j
  · subst h
    rw [coarseDisjointUnionDist_same]
    exact dist_nonneg
  · rw [coarseDisjointUnionDist_ne D h]
    linarith [dist_nonneg (x := y) (y := D.basepoint i),
      dist_nonneg (x := z) (y := D.basepoint j), D.sep_nonneg i j]

/-- `PseudoMetricSpace` structure on `CoarseDisjointUnion D` (Section 1, p. 2). -/
@[instance_reducible]
noncomputable def CoarseDisjointUnion.pseudoMetricSpace [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) : PseudoMetricSpace (CoarseDisjointUnion D) where
  dist := coarseDisjointUnionDist D
  dist_self := coarseDisjointUnionDist_self D
  dist_comm := coarseDisjointUnionDist_comm D
  dist_triangle := coarseDisjointUnionDist_triangle D

/-- `MetricSpace` structure on `CoarseDisjointUnion D` when each component is a `MetricSpace`
(Section 1, p. 2). -/
@[instance_reducible]
noncomputable def CoarseDisjointUnion.metricSpace [∀ i, MetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) : MetricSpace (CoarseDisjointUnion D) where
  dist := coarseDisjointUnionDist D
  dist_self := coarseDisjointUnionDist_self D
  dist_comm := coarseDisjointUnionDist_comm D
  dist_triangle := coarseDisjointUnionDist_triangle D
  eq_of_dist_eq_zero := fun {a b} h ↦ by
    rcases a with ⟨i, y⟩
    rcases b with ⟨j, z⟩
    by_cases hij : i = j
    · subst hij
      rw [coarseDisjointUnionDist_same] at h
      rw [dist_eq_zero.mp h]
    · rw [coarseDisjointUnionDist_ne D hij] at h
      have hpos : 0 < D.sep i j := D.sep_pos i j hij
      linarith [dist_nonneg (x := y) (y := D.basepoint i),
        dist_nonneg (x := z) (y := D.basepoint j)]

@[simp]
theorem CoarseDisjointUnion.dist_eq [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a b : CoarseDisjointUnion D) :
    @dist (CoarseDisjointUnion D) (CoarseDisjointUnion.pseudoMetricSpace D).toDist a b =
      coarseDisjointUnionDist D a b := by
  rfl

theorem CoarseDisjointUnion.metric_dist_eq [∀ i, MetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (a b : CoarseDisjointUnion D) :
    @dist (CoarseDisjointUnion D) (CoarseDisjointUnion.metricSpace D).toDist a b =
      coarseDisjointUnionDist D a b := by
  rfl

/-- Piecewise-linear strictly increasing interpolation on `[0, ∞)` through knots `(k, y k)`. -/
private noncomputable def pwLinear (y : ℕ → ℝ) (t : ℝ) : ℝ :=
  let k := Nat.floor t
  y k + (t - (k : ℝ)) * (y (k + 1) - y k)

private lemma pwLinear_of_nat (y : ℕ → ℝ) (k : ℕ) : pwLinear y (k : ℝ) = y k := by
  simp [pwLinear]

private lemma pwLinear_nonneg {y : ℕ → ℝ} (hy0 : y 0 = 0)
    (hstep : ∀ k, y k + 1 ≤ y (k + 1)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pwLinear y t := by
  have hy_nn : ∀ k, 0 ≤ y k := by
    intro k
    induction k with
    | zero => rw [hy0]
    | succ k ih => linarith [hstep k]
  dsimp only [pwLinear]
  have hfl : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht
  have h1 : 0 ≤ t - (Nat.floor t : ℝ) := sub_nonneg.mpr hfl
  have h2 : 0 ≤ y (Nat.floor t + 1) - y (Nat.floor t) := by linarith [hstep (Nat.floor t)]
  nlinarith [hy_nn (Nat.floor t)]

private lemma pwLinear_ge_self {y : ℕ → ℝ} (hy0 : y 0 = 0)
    (hstep : ∀ k, y k + 1 ≤ y (k + 1)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ pwLinear y t := by
  have hy_ge : ∀ k : ℕ, (k : ℝ) ≤ y k := by
    intro k
    induction k with
    | zero => simp [hy0]
    | succ k ih => push_cast; linarith [hstep k]
  dsimp only [pwLinear]
  have hfl : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht
  have h1 : 0 ≤ t - (Nat.floor t : ℝ) := sub_nonneg.mpr hfl
  have h2 : 1 ≤ y (Nat.floor t + 1) - y (Nat.floor t) := by linarith [hstep (Nat.floor t)]
  nlinarith [hy_ge (Nat.floor t)]

private lemma pwLinear_strictMonoOn {y : ℕ → ℝ} (hstep : ∀ k, y k + 1 ≤ y (k + 1)) :
    StrictMonoOn (pwLinear y) (Set.Ici (0 : ℝ)) := by
  have hy_mono : ∀ {a b : ℕ}, a ≤ b → y a ≤ y b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => linarith [hstep m]
  intro s hs t ht hst
  dsimp only [pwLinear]
  set ks := Nat.floor s
  set kt := Nat.floor t
  have hks_le : (ks : ℝ) ≤ s := Nat.floor_le hs
  have hks_lt : s < (ks : ℝ) + 1 := Nat.lt_floor_add_one s
  have hkt_le : (kt : ℝ) ≤ t := Nat.floor_le ht
  have hle : ks ≤ kt := Nat.floor_mono hst.le
  by_cases heq : ks = kt
  · rw [heq]
    have hslope : 0 < y (kt + 1) - y kt := by linarith [hstep kt]
    nlinarith
  · have hlt : ks + 1 ≤ kt := Nat.succ_le_of_lt (lt_of_le_of_ne hle heq)
    have h1 : y ks + (s - (ks : ℝ)) * (y (ks + 1) - y ks) < y (ks + 1) := by
      have hslope : 0 < y (ks + 1) - y ks := by linarith [hstep ks]
      nlinarith
    have h2 : y (ks + 1) ≤ y kt := hy_mono hlt
    have h3 : 0 ≤ (t - (kt : ℝ)) * (y (kt + 1) - y kt) :=
      mul_nonneg (sub_nonneg.mpr hkt_le) (by linarith [hstep kt])
    linarith

private lemma pwLinear_continuousOn {y : ℕ → ℝ} :
    ContinuousOn (pwLinear y) (Set.Ici (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨t, ht⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let k := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
  have hk_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  let M : ℝ := max (|y (k + 1) - y k|) (if k = 0 then 1 else |y k - y (k - 1)|) + 1
  have hM : 0 < M := by positivity
  by_cases htk : t = (k : ℝ)
  · refine ⟨min (1 / 2) (ε / M), lt_min (by norm_num) (div_pos hε hM), ?_⟩
    rintro ⟨s, hs⟩ hds
    have hdist : |s - t| < min (1 / 2) (ε / M) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hds
    have hdist_half : |s - t| < 1 / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist_eps : |s - t| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    have hpw_t : pwLinear y t = y k := by rw [htk]; exact pwLinear_of_nat y k
    change |pwLinear y s - pwLinear y t| < ε
    rw [hpw_t]
    by_cases hge : (k : ℝ) ≤ s
    · have hfl_s : Nat.floor s = k := by
        rw [Nat.floor_eq_iff hs]
        exact ⟨hge, by linarith [(abs_lt.mp hdist_half).2]⟩
      have hpw_s : pwLinear y s = y k + (s - (k : ℝ)) * (y (k + 1) - y k) := by
        simp [pwLinear, hfl_s]
      rw [hpw_s, add_sub_cancel_left, abs_mul]
      have h1 : |y (k + 1) - y k| ≤ M := by
        dsimp [M]; linarith [le_max_left (|y (k + 1) - y k|)
          (if k = 0 then 1 else |y k - y (k - 1)|)]
      have h2 : |s - (k : ℝ)| < ε / M := by rwa [← htk]
      calc |s - (k : ℝ)| * |y (k + 1) - y k|
          ≤ |s - (k : ℝ)| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right h2 hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    · have hlt_s : s < (k : ℝ) := lt_of_not_ge hge
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, Nat.cast_zero] at hlt_s
        have hs0 : (0 : ℝ) ≤ s := hs
        linarith
      have hk_pred : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        exact_mod_cast this
      have hfl_s : Nat.floor s = k - 1 := by
        rw [Nat.floor_eq_iff hs]
        exact ⟨by linarith [(abs_lt.mp hdist_half).1], by rwa [hk_pred]⟩
      have hpw_s : pwLinear y s = y (k - 1) + (s - ((k - 1 : ℕ) : ℝ)) * (y k - y (k - 1)) := by
        simp [pwLinear, hfl_s, Nat.sub_add_cancel hk_pos]
      rw [hpw_s]
      have hdiff : y (k - 1) + (s - ((k - 1 : ℕ) : ℝ)) * (y k - y (k - 1)) - y k =
          (s - (k : ℝ)) * (y k - y (k - 1)) := by
        rw [← hk_pred]; ring
      rw [hdiff, abs_mul]
      have h1 : |y k - y (k - 1)| ≤ M := by
        dsimp [M]
        have hne0 : k ≠ 0 := hk_pos.ne'
        simp only [hne0, ↓reduceIte]
        linarith [le_max_right (|y (k + 1) - y k|) (|y k - y (k - 1)|)]
      have h2 : |s - (k : ℝ)| < ε / M := by rwa [← htk]
      calc |s - (k : ℝ)| * |y k - y (k - 1)|
          ≤ |s - (k : ℝ)| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right h2 hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
  · have hlt_low : (k : ℝ) < t := lt_of_le_of_ne hk_le (Ne.symm htk)
    let δ := min (min (t - (k : ℝ)) ((k : ℝ) + 1 - t)) (ε / M)
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hM)
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨s, hs⟩ hds
    have hdist : |s - t| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hds
    have hlow : (k : ℝ) < s := by
      have := (abs_lt.mp (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))).1
      linarith
    have hhigh : s < (k : ℝ) + 1 := by
      have := (abs_lt.mp (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))).2
      linarith
    have hfl_s : Nat.floor s = k := (Nat.floor_eq_iff hs).mpr ⟨hlow.le, hhigh⟩
    change |pwLinear y s - pwLinear y t| < ε
    have hdiff : pwLinear y s - pwLinear y t = (s - t) * (y (k + 1) - y k) := by
      simp [pwLinear, hfl_s, k]; ring
    rw [hdiff, abs_mul]
    have h1 : |y (k + 1) - y k| ≤ M := by
      dsimp [M]; linarith [le_max_left (|y (k + 1) - y k|)
        (if k = 0 then 1 else |y k - y (k - 1)|)]
    have h2 : |s - t| < ε / M := lt_of_lt_of_le hdist (min_le_right _ _)
    calc |s - t| * |y (k + 1) - y k|
        ≤ |s - t| * M := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right h2 hM
      _ = ε := div_mul_cancel₀ ε hM.ne'

private noncomputable def nnrealHomeoOfStrictMono {f : NNReal → NNReal}
    (hf_mono : StrictMono f) (hf_cont : Continuous f)
    (hf0 : f 0 = 0) (hf_ge : ∀ t : NNReal, t ≤ f t) :
    NNReal ≃ₜ NNReal := by
  have hsurj : Function.Surjective f := by
    intro y
    have h0y : (0 : NNReal) ≤ y := zero_le
    have hmem : y ∈ Set.Icc (f 0) (f y) := ⟨by rw [hf0]; exact h0y, hf_ge y⟩
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc h0y hf_cont.continuousOn hmem
    exact ⟨x, hfx⟩
  exact (hf_mono.orderIsoOfSurjective f hsurj).toHomeomorph

private lemma exists_dominating_homeo [∀ i, PseudoMetricSpace (X i)]
    (D₁ D₂ : CoarseDisjointUnionData ι X) :
    ∃ φ : NNReal ≃ₜ NNReal,
      StrictMono φ ∧ φ 0 = 0 ∧ (∀ t : NNReal, t ≤ φ t) ∧
      ∀ i j : ι, i ≠ j →
        D₂.sep i j + dist (D₁.basepoint i) (D₂.basepoint i) +
          dist (D₁.basepoint j) (D₂.basepoint j) <
        ((φ ⟨D₁.sep i j, D₁.sep_nonneg i j⟩ : NNReal) : ℝ) := by
  classical
  let S₁ : Set (ι × ι) := {p : ι × ι | p.1 ≠ p.2 ∧ D₁.sep p.1 p.2 ≤ 1}
  have hS₁ : S₁.Finite := D₁.finite_le 1
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i j : ι, i ≠ j → δ ≤ D₁.sep i j := by
    by_cases hne : hS₁.toFinset.Nonempty
    · let m := hS₁.toFinset.inf' hne (fun p ↦ D₁.sep p.1 p.2)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact D₁.sep_pos p.1 p.2 (hS₁.mem_toFinset.mp hp).1
      refine ⟨min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _, fun i j hij ↦ ?_⟩
      by_cases hle : D₁.sep i j ≤ 1
      · have hmem : (i, j) ∈ hS₁.toFinset := hS₁.mem_toFinset.mpr ⟨hij, hle⟩
        exact (min_le_right _ _).trans (Finset.inf'_le (fun p ↦ D₁.sep p.1 p.2) hmem)
      · exact (min_le_left _ _).trans (le_of_not_ge hle)
    · refine ⟨1, zero_lt_one, le_rfl, fun i j hij ↦ ?_⟩
      by_contra hlt
      have hlt' : D₁.sep i j < 1 := lt_of_not_ge hlt
      exact hne ⟨(i, j), hS₁.mem_toFinset.mpr ⟨hij, hlt'.le⟩⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_low⟩ := hδ_ex
  let target (p : ι × ι) : ℝ :=
    D₂.sep p.1 p.2 + dist (D₁.basepoint p.1) (D₂.basepoint p.1) +
      dist (D₁.basepoint p.2) (D₂.basepoint p.2)
  let B (k : ℕ) : ℝ :=
    if hne : (D₁.finite_le (((k : ℝ) + 1) * δ)).toFinset.Nonempty then
      (D₁.finite_le (((k : ℝ) + 1) * δ)).toFinset.sup' hne target
    else 0
  have hB_ge : ∀ (k : ℕ) (i j : ι), i ≠ j → D₁.sep i j ≤ ((k : ℝ) + 1) * δ →
      target (i, j) ≤ B k := by
    intro k i j hij hle
    have hmem : (i, j) ∈ (D₁.finite_le (((k : ℝ) + 1) * δ)).toFinset :=
      (D₁.finite_le _).mem_toFinset.mpr ⟨hij, hle⟩
    have hne : (D₁.finite_le (((k : ℝ) + 1) * δ)).toFinset.Nonempty := ⟨(i, j), hmem⟩
    simp only [B, hne, ↓reduceDIte]
    exact Finset.le_sup' target hmem
  let y : ℕ → ℝ := Nat.rec 0 (fun k yk ↦ max (yk + 1) (B (k + 1) + 1))
  have hy0 : y 0 = 0 := rfl
  have hstep : ∀ k : ℕ, y k + 1 ≤ y (k + 1) := fun k ↦ le_max_left _ _
  have hy_gt_B : ∀ k : ℕ, 1 ≤ k → B k < y k := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have : B (m + 1) + 1 ≤ y (m + 1) := le_max_right _ _
      linarith
  let f : NNReal → NNReal := fun t ↦
    ⟨pwLinear y ((t : ℝ) / δ), pwLinear_nonneg hy0 hstep (div_nonneg t.2 hδ_pos.le)⟩
  have hf_mono : StrictMono f := by
    intro a b hab
    change pwLinear y ((a : ℝ) / δ) < pwLinear y ((b : ℝ) / δ)
    exact pwLinear_strictMonoOn hstep (div_nonneg a.2 hδ_pos.le) (div_nonneg b.2 hδ_pos.le)
      (div_lt_div_of_pos_right hab hδ_pos)
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have hdiv : Continuous (fun t : NNReal ↦ (t : ℝ) / δ) :=
      continuous_subtype_val.div_const δ
    exact pwLinear_continuousOn.comp_continuous hdiv (fun t ↦ div_nonneg t.2 hδ_pos.le)
  have hf0 : f 0 = 0 := by
    ext
    change pwLinear y ((0 : ℝ) / δ) = 0
    rw [zero_div]
    simpa [hy0] using pwLinear_of_nat y 0
  have hf_ge : ∀ t : NNReal, t ≤ f t := by
    intro t
    change (t : ℝ) ≤ pwLinear y ((t : ℝ) / δ)
    have h1 : (t : ℝ) ≤ (t : ℝ) / δ := by
      rw [le_div_iff₀ hδ_pos]
      exact mul_le_of_le_one_right t.2 hδ_le
    exact h1.trans (pwLinear_ge_self hy0 hstep (div_nonneg t.2 hδ_pos.le))
  let φ : NNReal ≃ₜ NNReal := nnrealHomeoOfStrictMono hf_mono hf_cont hf0 hf_ge
  refine ⟨φ, hf_mono, hf0, hf_ge, fun i j hij ↦ ?_⟩
  change target (i, j) < pwLinear y (D₁.sep i j / δ)
  have hratio_ge : 1 ≤ D₁.sep i j / δ := (one_le_div hδ_pos).mpr (hδ_low i j hij)
  let k := Nat.floor (D₁.sep i j / δ)
  have hk_ge : 1 ≤ k := Nat.le_floor (by exact_mod_cast hratio_ge)
  have hratio_nn : 0 ≤ D₁.sep i j / δ := div_nonneg (D₁.sep_nonneg i j) hδ_pos.le
  have hk_le : (k : ℝ) ≤ D₁.sep i j / δ := Nat.floor_le hratio_nn
  have hk_lt : D₁.sep i j / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsep_le : D₁.sep i j ≤ ((k : ℝ) + 1) * δ :=
    (div_le_iff₀ hδ_pos).mp hk_lt.le
  have h1 : target (i, j) ≤ B k := hB_ge k i j hij hsep_le
  have h2 : B k < y k := hy_gt_B k hk_ge
  have h3 : y k ≤ pwLinear y (D₁.sep i j / δ) := by
    rw [← pwLinear_of_nat y k]
    exact (pwLinear_strictMonoOn hstep).monotoneOn (Nat.cast_nonneg k) hratio_nn hk_le
  linarith

/-- Different choices of the fixed basepoints $x_i \in X_i$ and proper separation numbers
$\alpha_{ij}$ give coarsely equivalent metrics on the coarse disjoint union
$\bigsqcup_{i \in \iota} X_i$. -/
theorem coarseDisjointUnion_coarselyEquivalent [∀ i, MetricSpace (X i)]
    (D₁ D₂ : CoarseDisjointUnionData ι X) :
    @IsCoarseEquivalence (CoarseDisjointUnion D₁) (CoarseDisjointUnion D₂)
      (CoarseDisjointUnion.metricSpace D₁).toPseudoMetricSpace
      (CoarseDisjointUnion.metricSpace D₂).toPseudoMetricSpace id := by
  obtain ⟨φ₁, hφ₁_mono, hφ₁_0, hφ₁_ge, hφ₁_dom⟩ := exists_dominating_homeo D₁ D₂
  obtain ⟨φ₂, hφ₂_mono, hφ₂_0, hφ₂_ge, hφ₂_dom⟩ := exists_dominating_homeo D₂ D₁
  let Φfun : NNReal → NNReal := fun t ↦ max (φ₁ t + t) (φ₂ t + t)
  have hΦ_mono : StrictMono Φfun := by
    intro a b hab
    exact max_lt_max (add_lt_add (hφ₁_mono hab) hab) (add_lt_add (hφ₂_mono hab) hab)
  have hΦ_cont : Continuous Φfun :=
    (φ₁.continuous.add continuous_id).max (φ₂.continuous.add continuous_id)
  have hΦ_0 : Φfun 0 = 0 := by simp [Φfun, hφ₁_0, hφ₂_0]
  have hΦ_ge : ∀ t : NNReal, t ≤ Φfun t := fun t ↦
    (le_add_of_nonneg_left (zero_le : (0 : NNReal) ≤ φ₁ t)).trans (le_max_left _ _)
  let Φ : NNReal ≃ₜ NNReal := nnrealHomeoOfStrictMono hΦ_mono hΦ_cont hΦ_0 hΦ_ge
  have hΦ_apply : ∀ t : NNReal, Φ t = Φfun t := fun _ ↦ rfl
  have hbound : ∀ (Da Db : CoarseDisjointUnionData ι X)
      (φ : NNReal ≃ₜ NNReal), StrictMono φ → (∀ t : NNReal, t ≤ φ t) →
      (∀ i j : ι, i ≠ j →
        Db.sep i j + dist (Da.basepoint i) (Db.basepoint i) +
          dist (Da.basepoint j) (Db.basepoint j) <
        ((φ ⟨Da.sep i j, Da.sep_nonneg i j⟩ : NNReal) : ℝ)) →
      ∀ a b : Σ i, X i, a ≠ b →
        coarseDisjointUnionDist Db a b <
          ((φ ⟨coarseDisjointUnionDist Da a b,
            coarseDisjointUnionDist_nonneg Da a b⟩ : NNReal) : ℝ) +
          coarseDisjointUnionDist Da a b := by
    intro Da Db φ hφ_m hφ_g hφ_d ⟨i, yi⟩ ⟨j, yj⟩ hab
    by_cases hij : i = j
    · subst hij
      have hsame_a : coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨i, yj⟩ = dist yi yj :=
        coarseDisjointUnionDist_same Da i yi yj
      have hsame_b : coarseDisjointUnionDist Db ⟨i, yi⟩ ⟨i, yj⟩ = dist yi yj :=
        coarseDisjointUnionDist_same Db i yi yj
      have hyne : yi ≠ yj := fun h ↦ hab (by rw [h])
      have hpos : 0 < dist yi yj := dist_pos.mpr hyne
      have hle : coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨i, yj⟩ ≤
          ((φ ⟨coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨i, yj⟩,
            coarseDisjointUnionDist_nonneg Da ⟨i, yi⟩ ⟨i, yj⟩⟩ : NNReal) : ℝ) := by
        exact_mod_cast hφ_g ⟨coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨i, yj⟩,
          coarseDisjointUnionDist_nonneg Da ⟨i, yi⟩ ⟨i, yj⟩⟩
      linarith
    · have hne_a : coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨j, yj⟩ =
          dist yi (Da.basepoint i) + dist yj (Da.basepoint j) + Da.sep i j :=
        coarseDisjointUnionDist_ne Da hij yi yj
      have hne_b : coarseDisjointUnionDist Db ⟨i, yi⟩ ⟨j, yj⟩ =
          dist yi (Db.basepoint i) + dist yj (Db.basepoint j) + Db.sep i j :=
        coarseDisjointUnionDist_ne Db hij yi yj
      have htri_i : dist yi (Db.basepoint i) ≤
          dist yi (Da.basepoint i) + dist (Da.basepoint i) (Db.basepoint i) :=
        dist_triangle _ _ _
      have htri_j : dist yj (Db.basepoint j) ≤
          dist yj (Da.basepoint j) + dist (Da.basepoint j) (Db.basepoint j) :=
        dist_triangle _ _ _
      have hdom := hφ_d i j hij
      have hle_nn : (⟨Da.sep i j, Da.sep_nonneg i j⟩ : NNReal) ≤
          ⟨coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨j, yj⟩,
            coarseDisjointUnionDist_nonneg Da ⟨i, yi⟩ ⟨j, yj⟩⟩ := by
        change Da.sep i j ≤ coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨j, yj⟩
        rw [hne_a]
        linarith [dist_nonneg (x := yi) (y := Da.basepoint i),
          dist_nonneg (x := yj) (y := Da.basepoint j)]
      have hmono : ((φ ⟨Da.sep i j, Da.sep_nonneg i j⟩ : NNReal) : ℝ) ≤
          ((φ ⟨coarseDisjointUnionDist Da ⟨i, yi⟩ ⟨j, yj⟩,
            coarseDisjointUnionDist_nonneg Da ⟨i, yi⟩ ⟨j, yj⟩⟩ : NNReal) : ℝ) := by
        exact_mod_cast hφ_m.monotone hle_nn
      have hpos : 0 < Da.sep i j := Da.sep_pos i j hij
      linarith
  rw [@isCoarseEquivalence_iff (CoarseDisjointUnion D₁) (CoarseDisjointUnion D₂)
    (CoarseDisjointUnion.metricSpace D₁).toPseudoMetricSpace
    (CoarseDisjointUnion.metricSpace D₂).toPseudoMetricSpace]
  refine ⟨Φ, fun a b hab ↦ ?_⟩
  let d₁ : NNReal := ⟨coarseDisjointUnionDist D₁ a b, coarseDisjointUnionDist_nonneg D₁ a b⟩
  let d₂ : NNReal := ⟨coarseDisjointUnionDist D₂ a b, coarseDisjointUnionDist_nonneg D₂ a b⟩
  have h1 : (d₂ : ℝ) < (Φ d₁ : ℝ) := by
    have hlt : (d₂ : ℝ) < (φ₁ d₁ : ℝ) + (d₁ : ℝ) :=
      hbound D₁ D₂ φ₁ hφ₁_mono hφ₁_ge hφ₁_dom a b hab
    have hle : (φ₁ d₁ : ℝ) + (d₁ : ℝ) ≤ (Φ d₁ : ℝ) := by
      have : φ₁ d₁ + d₁ ≤ Φ d₁ := le_max_left (φ₁ d₁ + d₁) (φ₂ d₁ + d₁)
      exact_mod_cast this
    linarith
  have h2 : (d₁ : ℝ) < (Φ d₂ : ℝ) := by
    have hlt : (d₁ : ℝ) < (φ₂ d₂ : ℝ) + (d₂ : ℝ) :=
      hbound D₂ D₁ φ₂ hφ₂_mono hφ₂_ge hφ₂_dom a b hab
    have hle : (φ₂ d₂ : ℝ) + (d₂ : ℝ) ≤ (Φ d₂ : ℝ) := by
      have : φ₂ d₂ + d₂ ≤ Φ d₂ := le_max_right (φ₁ d₂ + d₂) (φ₂ d₂ + d₂)
      exact_mod_cast this
    linarith
  have h2_nn : d₁ < Φ d₂ := by exact_mod_cast h2
  have hsymm_lt : (Φ.symm d₁ : ℝ) < (d₂ : ℝ) := by
    have hlt_nn : Φ.symm d₁ < d₂ := by
      by_contra hnot
      have hle : d₂ ≤ Φ.symm d₁ := le_of_not_gt hnot
      have hmono : Φ d₂ ≤ Φ (Φ.symm d₁) := by
        rw [hΦ_apply, hΦ_apply]
        exact hΦ_mono.monotone hle
      rw [Φ.apply_symm_apply] at hmono
      exact not_lt_of_ge hmono h2_nn
    exact_mod_cast hlt_nn
  exact ⟨hsymm_lt, h1⟩

end CoarseDisjointUnion

end Papers.arxiv_2511_15855
