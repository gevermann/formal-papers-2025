module

public import PaperLib.Combinatorics.PlanarIncidence.DiracMotzkin

/-!
# Counterexamples Showing Sharpness of Concurrency and Full Three-Line Containment

This module constructs and verifies under standard Lean axioms the two infinite families of
planar point arrangements of Akiyama, Ito, Kobayashi, and Nakamura ($n = 4k + 1$ for $k \ge 2$,
illustrated for $n = 17$, $k = 4$) discussed by Jan Florek in *On Dirac and Motzkin problem in
discrete geometry* (`arXiv:2501.18406v1`, *Graphs and Combinatorics*, 2025). Both families are
first constructed in the real projective plane `ℙ ℝ (Fin 3 → ℝ)` and then transferred to the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` via
`Projectivization.exists_euclideanPlane_realization`:

1. **Three non-concurrent lines**: for every $k \ge 2$, a set $\mathcal{X}$ of $4k + 1$
   non-collinear points in `EuclideanSpace ℝ (Fin 2)` covered by three pairwise-intersecting
   non-concurrent affine lines with `maxIncidentLines ℝ 𝒳 ≤ 2 * k` and therefore no ordinary
   point (`⌈(4k + 1) / 2⌉ = 2k + 1`).
2. **Three concurrent lines with one exceptional point**: for every $k \ge 2$, a set $\mathcal{X}$
   of $4k + 1$ non-collinear points in `EuclideanSpace ℝ (Fin 2)` such that three distinct affine
   lines concur at a point $A \in \mathcal{X}$ and contain all points of $\mathcal{X}$ except a
   single point $P_0 \in \mathcal{X}$, while `maxIncidentLines ℝ 𝒳 ≤ 2 * k` and no point of
   $\mathcal{X}$ is ordinary.

Together these two infinite families show that both structural hypotheses of Florek's theorem —
concurrency of the three lines and containment of all $n$ points without even one exception — are
sharp for every $n = 4k + 1 \ge 9$.

## Main declarations

- **Projective counterexample families** (`namespace Papers.arxiv_2501_18406.Projectivization`):
  `Papers.arxiv_2501_18406.Projectivization.exists_three_nonConcurrent_projLines_max_le`,
  `Papers.arxiv_2501_18406.Projectivization.exists_three_concurrent_projLines_except_one_max_le`.
- **Euclidean counterexample families and $n = 17$ instances**
  (`namespace Papers.arxiv_2501_18406.AffineSubspace`):
  `Papers.arxiv_2501_18406.AffineSubspace.exists_three_nonConcurrent_lines_no_isOrdinaryPoint`,
  `AffineSubspace.exists_seventeen_nonConcurrent_three_lines_no_isOrdinaryPoint`,
  `AffineSubspace.exists_three_concurrent_lines_except_one_no_isOrdinaryPoint`,
  `AffineSubspace.exists_seventeen_concurrent_three_lines_except_one_no_isOrdinaryPoint`.

## Source correspondence

Corresponds to `arXiv:2501.18406v1`, Section 1 (Introduction):
- Three non-concurrent lines ($n = 4k + 1$, $k \ge 2$, and Fig. 1 for $n = 17$):
  `Papers.arxiv_2501_18406.Projectivization.exists_three_nonConcurrent_projLines_max_le`,
  `Papers.arxiv_2501_18406.AffineSubspace.exists_three_nonConcurrent_lines_no_isOrdinaryPoint`,
  `AffineSubspace.exists_seventeen_nonConcurrent_three_lines_no_isOrdinaryPoint`.
- Three concurrent lines except one point ($n = 4k + 1$, $k \ge 2$, and Fig. 2 for $n = 17$):
  `Papers.arxiv_2501_18406.Projectivization.exists_three_concurrent_projLines_except_one_max_le`,
  `AffineSubspace.exists_three_concurrent_lines_except_one_no_isOrdinaryPoint`,
  `AffineSubspace.exists_seventeen_concurrent_three_lines_except_one_no_isOrdinaryPoint`.
-/

@[expose] public section

namespace Papers.arxiv_2501_18406

open scoped LinearAlgebra.Projectivization

namespace Projectivization

open _root_.Projectivization

/-! ### 1. Linear-Form Projective Lines and Covering Degree Bounds in `ℙ ℝ (Fin 3 → ℝ)` -/

section LinearFormLines

private abbrev ProjPt := ℙ ℝ (Fin 3 → ℝ)
private abbrev ProjSub := Projectivization.Subspace ℝ (Fin 3 → ℝ)

private def dotForm (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := w 0 * u 0 + w 1 * u 1 + w 2 * u 2
  map_add' u v := by simp; ring
  map_smul' c u := by simp; ring

private noncomputable def kerLine (w : Fin 3 → ℝ) : ProjSub :=
  (LinearMap.ker (dotForm w)).projectivization

private lemma mk_mem_kerLine_iff {w v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ kerLine w ↔ w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
  rw [kerLine, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker]; rfl

private lemma vec3_ne_zero_of_ne {v : Fin 3 → ℝ} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun hv ↦ h (by simp [hv])

private lemma isProjLine_kerLine {w : Fin 3 → ℝ} (hw : w ≠ 0) : (kerLine w).IsProjLine := by
  rw [Subspace.isProjLine_iff_finrank_submodule_eq_two, kerLine,
    Subspace.submodule.apply_symm_apply]
  have hsq : 0 < w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := by
    by_contra hle; push Not at hle
    have h0 : w 0 = 0 := by nlinarith
    have h1 : w 1 = 0 := by nlinarith
    have h2 : w 2 = 0 := by nlinarith
    exact hw (by ext i; fin_cases i <;> assumption)
  let d : ℝ := w 0 * w 0 + w 1 * w 1 + w 2 * w 2
  have hd : d ≠ 0 := hsq.ne'
  have hrange : LinearMap.range (dotForm w) = ⊤ := by
    rw [eq_top_iff]; intro r _; refine ⟨(r / d) • w, ?_⟩
    change w 0 * ((r / d) * w 0) + w 1 * ((r / d) * w 1) + w 2 * ((r / d) * w 2) = r
    have hring : w 0 * ((r / d) * w 0) + w 1 * ((r / d) * w 1) + w 2 * ((r / d) * w 2) =
        r / d * d := by ring
    rw [hring, div_mul_cancel₀ r hd]
  have hnull := LinearMap.finrank_range_add_finrank_ker (dotForm w)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
  omega

private lemma mk_ne_mk_of_cross_ne {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (i j : Fin 3) (h : u i * v j ≠ u j * v i) :
    Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv := by
  intro hEq
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ u v hu hv).mp hEq
  have hi : a * v i = u i := congr_fun ha i
  have hj : a * v j = u j := congr_fun ha j
  exact h (by rw [← hi, ← hj]; ring)

private lemma mk_ne_of_same_zero {a b₁ b₂ c₁ c₂ : ℝ} (ha : a ≠ 0) (hb : b₁ ≠ b₂)
    (hu : ![a, b₁, c₁] ≠ 0) (hv : ![a, b₂, c₂] ≠ 0) :
    Projectivization.mk ℝ ![a, b₁, c₁] hu ≠ Projectivization.mk ℝ ![a, b₂, c₂] hv := by
  refine mk_ne_mk_of_cross_ne hu hv 0 1 (sub_ne_zero.mp ?_)
  have hEq : ![a, b₁, c₁] 0 * ![a, b₂, c₂] 1 - ![a, b₁, c₁] 1 * ![a, b₂, c₂] 0 =
      a * (b₂ - b₁) := by simp; ring
  rw [hEq]
  exact mul_ne_zero ha (sub_ne_zero.mpr hb.symm)

private lemma mem_spannedProjLines_of_two_mem {S : Finset ProjPt} {L : ProjSub}
    (hL : L.IsProjLine) {x y : ProjPt} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hxL : x ∈ L) (hyL : y ∈ L) : L ∈ spannedProjLines S := by
  rw [hL.eq_span_pair hxy hxL hyL]
  exact span_pair_mem_spannedProjLines hxS hyS hxy

private lemma projIncidentLineCount_le_of_cover {S : Finset ProjPt} {p : ProjPt} (hp : p ∈ S)
    (ℱ : Finset ProjSub) (hcov : ∀ q ∈ S, q ≠ p → ∃ L ∈ ℱ, L.IsProjLine ∧ p ∈ L ∧ q ∈ L) :
    projIncidentLineCount S p ≤ ℱ.card := by
  classical
  rw [projIncidentLineCount_def]
  refine Finset.card_le_card fun L₀ hL₀ ↦ ?_
  rw [projIncidentSpannedLines_eq_image_erase hp, Finset.mem_image] at hL₀
  obtain ⟨q, hq_erase, rfl⟩ := hL₀
  obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq_erase
  obtain ⟨L, hLℱ, hLline, hpL, hqL⟩ := hcov q hqS hqp
  rwa [← hLline.eq_span_pair hqp.symm hpL hqL]

private lemma projIncidentLineCount_le_of_cover_rem {S : Finset ProjPt} {p : ProjPt} (hp : p ∈ S)
    (ℱ₀ : Finset ProjSub) (R : Finset ProjPt)
    (hcov : ∀ q ∈ S, q ≠ p → (∃ L ∈ ℱ₀, L.IsProjLine ∧ p ∈ L ∧ q ∈ L) ∨ q ∈ R) :
    projIncidentLineCount S p ≤ ℱ₀.card + R.card := by
  classical
  let ℱ : Finset ProjSub := ℱ₀ ∪ R.image (fun q ↦ Subspace.span ({p, q} : Set ProjPt))
  have hle : projIncidentLineCount S p ≤ ℱ.card := by
    refine projIncidentLineCount_le_of_cover hp ℱ fun q hqS hqp ↦ ?_
    rcases hcov q hqS hqp with ⟨L, hLℱ₀, hLline, hpL, hqL⟩ | hqR
    · exact ⟨L, Finset.mem_union_left _ hLℱ₀, hLline, hpL, hqL⟩
    · refine ⟨Subspace.span ({p, q} : Set ProjPt),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqR),
        Subspace.isProjLine_span_pair hqp.symm, Subspace.subset_span _ (Set.mem_insert _ _),
        Subspace.subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  exact hle.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private lemma card_insert_image_le {α β : Type*} [DecidableEq β] (b : β) (S : Finset α)
    (f : α → β) : (insert b (S.image f)).card ≤ S.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private lemma card_insert₂_image_le {α β : Type*} [DecidableEq β] (b₁ b₂ : β) (S : Finset α)
    (f : α → β) : (insert b₁ (insert b₂ (S.image f))).card ≤ S.card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_image_le b₂ S f) 1)

private lemma card_union_image_le {α β : Type*} [DecidableEq β] (S : Finset α)
    (f g : α → β) : (S.image f ∪ S.image g).card ≤ S.card + S.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

end LinearFormLines

/-! ### 2. First Family: Three Non-Concurrent Projective Lines -/

section NonConcurrentProjective

private abbrev fam1M (k : ℕ) : ℤ := (k : ℤ) - 1

private lemma fam1_two_mul_M_ne_zero {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) * (fam1M k : ℝ) ≠ 0 := by
  have hM : (1 : ℤ) ≤ fam1M k := by dsimp [fam1M]; omega
  have hMr : (1 : ℝ) ≤ (fam1M k : ℝ) := by exact_mod_cast hM
  linarith

private noncomputable def fam1L0 : ProjSub := kerLine ![1, 0, 0]
private noncomputable def fam1L1 : ProjSub := kerLine ![1, 1, -1]
private noncomputable def fam1L2 : ProjSub := kerLine ![1, -1, -1]

private lemma isProjLine_fam1L0 : fam1L0.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)
private lemma isProjLine_fam1L1 : fam1L1.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)
private lemma isProjLine_fam1L2 : fam1L2.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)

private lemma fam1_inter_empty :
    (fam1L0 : Set ProjPt) ∩ (fam1L1 : Set ProjPt) ∩ (fam1L2 : Set ProjPt) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hp0, hp1⟩ hp2
  induction p using Projectivization.ind with | h u hu =>
  rw [fam1L0, mk_mem_kerLine_iff] at hp0
  rw [fam1L1, mk_mem_kerLine_iff] at hp1
  rw [fam1L2, mk_mem_kerLine_iff] at hp2
  simp at hp0 hp1 hp2
  have hu0 : u 0 = 0 := by linarith
  have hu1 : u 1 = 0 := by linarith
  have hu2 : u 2 = 0 := by linarith
  exact hu (by ext i; fin_cases i <;> assumption)

private noncomputable def fam1O : ProjPt :=
  Projectivization.mk ℝ ![0, 0, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)
private noncomputable def fam1PInf : ProjPt :=
  Projectivization.mk ℝ ![0, 1, 0] (vec3_ne_zero_of_ne 1 one_ne_zero)
private noncomputable def fam1AInf : ProjPt :=
  Projectivization.mk ℝ ![0, 1, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)
private noncomputable def fam1BInf : ProjPt :=
  Projectivization.mk ℝ ![0, -1, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)

private noncomputable def fam1PtA {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : ProjPt :=
  Projectivization.mk ℝ ![2 * (fam1M k : ℝ), (m : ℝ), 2 * (fam1M k : ℝ) + (m : ℝ)]
    (vec3_ne_zero_of_ne 0 (fam1_two_mul_M_ne_zero hk))

private noncomputable def fam1PtB {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : ProjPt :=
  Projectivization.mk ℝ ![2 * (fam1M k : ℝ), (m : ℝ), 2 * (fam1M k : ℝ) - (m : ℝ)]
    (vec3_ne_zero_of_ne 0 (fam1_two_mul_M_ne_zero hk))

private noncomputable def fam1Ray {k : ℕ} (_ : 2 ≤ k) (m : ℤ) : ProjSub :=
  kerLine ![(m : ℝ), -(2 * (fam1M k : ℝ)), 0]
private noncomputable def fam1Vert {k : ℕ} (_ : 2 ≤ k) (m : ℤ) : ProjSub :=
  kerLine ![2 * (fam1M k : ℝ) + (m : ℝ), 0, -(2 * (fam1M k : ℝ))]

private lemma isProjLine_fam1Ray {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : (fam1Ray hk m).IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 1 (neg_ne_zero.mpr (fam1_two_mul_M_ne_zero hk)))
private lemma isProjLine_fam1Vert {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : (fam1Vert hk m).IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 2 (neg_ne_zero.mpr (fam1_two_mul_M_ne_zero hk)))

private lemma fam1O_mem_L0 : fam1O ∈ fam1L0 := by rw [fam1O, fam1L0, mk_mem_kerLine_iff]; norm_num
private lemma fam1PInf_mem_L0 : fam1PInf ∈ fam1L0 := by
  rw [fam1PInf, fam1L0, mk_mem_kerLine_iff]; norm_num
private lemma fam1AInf_mem_L0 : fam1AInf ∈ fam1L0 := by
  rw [fam1AInf, fam1L0, mk_mem_kerLine_iff]; norm_num
private lemma fam1BInf_mem_L0 : fam1BInf ∈ fam1L0 := by
  rw [fam1BInf, fam1L0, mk_mem_kerLine_iff]; norm_num
private lemma fam1AInf_mem_L1 : fam1AInf ∈ fam1L1 := by
  rw [fam1AInf, fam1L1, mk_mem_kerLine_iff]; norm_num
private lemma fam1BInf_mem_L2 : fam1BInf ∈ fam1L2 := by
  rw [fam1BInf, fam1L2, mk_mem_kerLine_iff]; norm_num

private lemma mk_notMem_fam1L0 {a b c : ℝ} (ha : a ≠ 0) (hv : ![a, b, c] ≠ 0) :
    Projectivization.mk ℝ ![a, b, c] hv ∉ fam1L0 := by
  rw [fam1L0, mk_mem_kerLine_iff]; simpa using ha

private lemma fam1PtA_notMem_L0 {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtA hk m ∉ fam1L0 :=
  mk_notMem_fam1L0 (fam1_two_mul_M_ne_zero hk) _
private lemma fam1PtB_notMem_L0 {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtB hk m ∉ fam1L0 :=
  mk_notMem_fam1L0 (fam1_two_mul_M_ne_zero hk) _
private lemma fam1PtA_mem_L1 {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtA hk m ∈ fam1L1 := by
  rw [fam1PtA, fam1L1, mk_mem_kerLine_iff]; simp
private lemma fam1PtB_mem_L2 {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtB hk m ∈ fam1L2 := by
  rw [fam1PtB, fam1L2, mk_mem_kerLine_iff]; simp; ring

private lemma fam1PtB_notMem_L1 {k : ℕ} (hk : 2 ≤ k) {m : ℤ} (hm : m ≠ 0) :
    fam1PtB hk m ∉ fam1L1 := by
  rw [fam1PtB, fam1L1, mk_mem_kerLine_iff]
  have hmr : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  intro h; apply hmr; simp at h; linarith

private lemma fam1PtA_zero_eq_PtB_zero {k : ℕ} (hk : 2 ≤ k) : fam1PtA hk 0 = fam1PtB hk 0 := by
  rw [fam1PtA, fam1PtB, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by ext i; fin_cases i <;> simp⟩

private lemma fam1O_mem_ray {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1O ∈ fam1Ray hk m := by
  rw [fam1O, fam1Ray, mk_mem_kerLine_iff]; simp
private lemma fam1PtA_mem_ray {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtA hk m ∈ fam1Ray hk m := by
  rw [fam1PtA, fam1Ray, mk_mem_kerLine_iff]; simp; ring
private lemma fam1PtB_mem_ray {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtB hk m ∈ fam1Ray hk m := by
  rw [fam1PtB, fam1Ray, mk_mem_kerLine_iff]; simp; ring
private lemma fam1PInf_mem_vert {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PInf ∈ fam1Vert hk m := by
  rw [fam1PInf, fam1Vert, mk_mem_kerLine_iff]; simp
private lemma fam1PtA_mem_vert {k : ℕ} (hk : 2 ≤ k) (m : ℤ) : fam1PtA hk m ∈ fam1Vert hk m := by
  rw [fam1PtA, fam1Vert, mk_mem_kerLine_iff]; simp; ring
private lemma fam1PtB_neg_mem_vert {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    fam1PtB hk (-m) ∈ fam1Vert hk m := by
  rw [fam1PtB, fam1Vert, mk_mem_kerLine_iff]; simp; ring

private lemma fam1PtA_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (fam1PtA hk) :=
  fun _ _ hEq ↦ by_contra fun hne ↦
    mk_ne_of_same_zero (fam1_two_mul_M_ne_zero hk) (Int.cast_injective.ne hne) _ _ hEq

private lemma fam1PtB_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (fam1PtB hk) :=
  fun _ _ hEq ↦ by_contra fun hne ↦
    mk_ne_of_same_zero (fam1_two_mul_M_ne_zero hk) (Int.cast_injective.ne hne) _ _ hEq

private abbrev fam1Icc (k : ℕ) : Finset ℤ := Finset.Icc (-fam1M k) (fam1M k)
private abbrev fam1IccNz (k : ℕ) : Finset ℤ := (fam1Icc k).erase 0

private lemma card_fam1Icc {k : ℕ} (hk : 2 ≤ k) : (fam1Icc k).card = 2 * k - 1 := by
  rw [fam1Icc, Int.card_Icc]; dsimp [fam1M]; omega
private lemma zero_mem_fam1Icc {k : ℕ} (hk : 2 ≤ k) : (0 : ℤ) ∈ fam1Icc k := by
  rw [fam1Icc, Finset.mem_Icc]; dsimp [fam1M]; omega
private lemma card_fam1IccNz {k : ℕ} (hk : 2 ≤ k) : (fam1IccNz k).card = 2 * k - 2 := by
  rw [fam1IccNz, Finset.card_erase_of_mem (zero_mem_fam1Icc hk), card_fam1Icc hk]; omega
private lemma neg_mem_fam1Icc_iff {k : ℕ} {m : ℤ} : -m ∈ fam1Icc k ↔ m ∈ fam1Icc k := by
  simp only [fam1Icc, Finset.mem_Icc]; omega

private lemma card_fam1IccNz_erase_pair {k : ℕ} (hk : 2 ≤ k) {m : ℤ} (hm : m ∈ fam1IccNz k) :
    (((fam1IccNz k).erase m).erase (-m)).card = 2 * k - 4 := by
  obtain ⟨hm0, hmI⟩ := Finset.mem_erase.mp hm
  have hneg : -m ∈ (fam1IccNz k).erase m := by
    rw [Finset.mem_erase, fam1IccNz, Finset.mem_erase]
    exact ⟨by omega, by omega, neg_mem_fam1Icc_iff.mpr hmI⟩
  rw [Finset.card_erase_of_mem hneg, Finset.card_erase_of_mem hm, card_fam1IccNz hk]; omega

private noncomputable def fam1InfSet : Finset ProjPt := by
  classical exact {fam1O, fam1PInf, fam1AInf, fam1BInf}
private noncomputable def fam1Set {k : ℕ} (hk : 2 ≤ k) : Finset ProjPt := by
  classical exact fam1InfSet ∪ (fam1Icc k).image (fam1PtA hk) ∪ (fam1IccNz k).image (fam1PtB hk)

private lemma mem_fam1InfSet_iff {p : ProjPt} :
    p ∈ fam1InfSet ↔ p = fam1O ∨ p = fam1PInf ∨ p = fam1AInf ∨ p = fam1BInf := by
  unfold fam1InfSet; simp

private lemma mem_fam1L0_of_mem_fam1InfSet {p : ProjPt} (hp : p ∈ fam1InfSet) : p ∈ fam1L0 := by
  rcases mem_fam1InfSet_iff.mp hp with rfl | rfl | rfl | rfl
  · exact fam1O_mem_L0
  · exact fam1PInf_mem_L0
  · exact fam1AInf_mem_L0
  · exact fam1BInf_mem_L0

private lemma card_fam1InfSet : fam1InfSet.card = 4 := by
  classical
  have hOP : fam1O ≠ fam1PInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hOA : fam1O ≠ fam1AInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hOB : fam1O ≠ fam1BInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hPA : fam1PInf ≠ fam1AInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hPB : fam1PInf ≠ fam1BInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hAB : fam1AInf ≠ fam1BInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hdef : fam1InfSet = {fam1O, fam1PInf, fam1AInf, fam1BInf} := by
    ext p; simp [mem_fam1InfSet_iff]
  rw [hdef, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair hAB] <;> simp [hOP, hOA, hOB, hPA, hPB]

private lemma card_fam1Set {k : ℕ} (hk : 2 ≤ k) : (fam1Set hk).card = 4 * k + 1 := by
  classical
  have hdef : fam1Set hk =
      fam1InfSet ∪ (fam1Icc k).image (fam1PtA hk) ∪ (fam1IccNz k).image (fam1PtB hk) := by
    unfold fam1Set; ext p; simp
  have hd1 : Disjoint fam1InfSet ((fam1Icc k).image (fam1PtA hk)) := by
    rw [Finset.disjoint_left]; rintro p hpInf hpA
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hpA
    exact fam1PtA_notMem_L0 hk m (mem_fam1L0_of_mem_fam1InfSet hpInf)
  have hd2 : Disjoint
      (fam1InfSet ∪ (fam1Icc k).image (fam1PtA hk)) ((fam1IccNz k).image (fam1PtB hk)) := by
    rw [Finset.disjoint_left]; rintro p hp12 hpB
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hpB
    rcases Finset.mem_union.mp hp12 with hpInf | hpA
    · exact fam1PtB_notMem_L0 hk m (mem_fam1L0_of_mem_fam1InfSet hpInf)
    · obtain ⟨m', _, hEq⟩ := Finset.mem_image.mp hpA
      exact fam1PtB_notMem_L1 hk (Finset.mem_erase.mp hm).1 (hEq ▸ fam1PtA_mem_L1 hk m')
  rw [hdef, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_fam1InfSet, Finset.card_image_of_injective _ (fam1PtA_injective hk),
    Finset.card_image_of_injective _ (fam1PtB_injective hk), card_fam1Icc hk, card_fam1IccNz hk]
  omega

private lemma mem_fam1Set_iff {k : ℕ} (hk : 2 ≤ k) {p : ProjPt} :
    p ∈ fam1Set hk ↔ p ∈ fam1InfSet ∨ (∃ m ∈ fam1Icc k, fam1PtA hk m = p) ∨
      (∃ m ∈ fam1IccNz k, fam1PtB hk m = p) := by
  classical unfold fam1Set; simp

private lemma fam1_deg_O {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam1Set hk) fam1O ≤ 2 * k := by
  classical
  have hp : fam1O ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inl rfl)))
  let ℱ₀ := insert fam1L0 ((fam1Icc k).image (fam1Ray hk))
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact ⟨fam1L0, Finset.mem_insert_self _ _, isProjLine_fam1L0, fam1O_mem_L0,
        mem_fam1L0_of_mem_fam1InfSet hqInf⟩
    · exact ⟨fam1Ray hk m, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm),
        isProjLine_fam1Ray hk m, fam1O_mem_ray hk m, fam1PtA_mem_ray hk m⟩
    · exact ⟨fam1Ray hk m,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hm)),
        isProjLine_fam1Ray hk m, fam1O_mem_ray hk m, fam1PtB_mem_ray hk m⟩
  have hcard : ℱ₀.card ≤ (fam1Icc k).card + 1 := card_insert_image_le _ _ _
  rw [card_fam1Icc hk] at hcard; omega

private lemma fam1_deg_PInf {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam1Set hk) fam1PInf ≤ 2 * k := by
  classical
  have hp : fam1PInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inl rfl))))
  let ℱ₀ := insert fam1L0 ((fam1Icc k).image (fam1Vert hk))
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact ⟨fam1L0, Finset.mem_insert_self _ _, isProjLine_fam1L0, fam1PInf_mem_L0,
        mem_fam1L0_of_mem_fam1InfSet hqInf⟩
    · exact ⟨fam1Vert hk m, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm),
        isProjLine_fam1Vert hk m, fam1PInf_mem_vert hk m, fam1PtA_mem_vert hk m⟩
    · have hneg : -m ∈ fam1Icc k := neg_mem_fam1Icc_iff.mpr (Finset.mem_of_mem_erase hm)
      refine ⟨fam1Vert hk (-m), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hneg),
        isProjLine_fam1Vert hk (-m), fam1PInf_mem_vert hk (-m), ?_⟩
      simpa using fam1PtB_neg_mem_vert hk (-m)
  have hcard : ℱ₀.card ≤ (fam1Icc k).card + 1 := card_insert_image_le _ _ _
  rw [card_fam1Icc hk] at hcard; omega

private lemma fam1_deg_AInf {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam1Set hk) fam1AInf ≤ 2 * k := by
  classical
  have hp : fam1AInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  let ℱ₀ : Finset ProjSub := {fam1L0, fam1L1}
  let R := (fam1IccNz k).image (fam1PtB hk)
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m, _, rfl⟩ | ⟨m, hm, rfl⟩
    · exact Or.inl ⟨fam1L0, by simp [ℱ₀], isProjLine_fam1L0, fam1AInf_mem_L0,
        mem_fam1L0_of_mem_fam1InfSet hqInf⟩
    · exact Or.inl ⟨fam1L1, by simp [ℱ₀], isProjLine_fam1L1, fam1AInf_mem_L1, fam1PtA_mem_L1 hk m⟩
    · exact Or.inr (Finset.mem_image_of_mem _ hm)
  have hℱ : ℱ₀.card ≤ 2 := Finset.card_le_two
  have hR : R.card ≤ 2 * k - 2 := Finset.card_image_le.trans (card_fam1IccNz hk).le
  omega

private lemma fam1_deg_BInf {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam1Set hk) fam1BInf ≤ 2 * k := by
  classical
  have hp : fam1BInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  let ℱ₀ : Finset ProjSub := {fam1L0, fam1L2}
  let R := (fam1IccNz k).image (fam1PtA hk)
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m, hm, rfl⟩ | ⟨m, _, rfl⟩
    · exact Or.inl ⟨fam1L0, by simp [ℱ₀], isProjLine_fam1L0, fam1BInf_mem_L0,
        mem_fam1L0_of_mem_fam1InfSet hqInf⟩
    · by_cases hm0 : m = 0
      · subst m
        exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2, fam1BInf_mem_L2,
          (fam1PtA_zero_eq_PtB_zero hk).symm ▸ fam1PtB_mem_L2 hk 0⟩
      · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm0, hm⟩))
    · exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2, fam1BInf_mem_L2, fam1PtB_mem_L2 hk m⟩
  have hℱ : ℱ₀.card ≤ 2 := Finset.card_le_two
  have hR : R.card ≤ 2 * k - 2 := Finset.card_image_le.trans (card_fam1IccNz hk).le
  omega

private lemma fam1_deg_PtA_zero {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam1Set hk) (fam1PtA hk 0) ≤ 2 * k := by
  classical
  have hp : fam1PtA hk 0 ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inr (Or.inl ⟨0, zero_mem_fam1Icc hk, rfl⟩))
  have hpL2 : fam1PtA hk 0 ∈ fam1L2 := (fam1PtA_zero_eq_PtB_zero hk).symm ▸ fam1PtB_mem_L2 hk 0
  let ℱ₀ : Finset ProjSub := {fam1L1, fam1L2}
  let R : Finset ProjPt := {fam1O, fam1PInf}
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
    · rcases mem_fam1InfSet_iff.mp hqInf with rfl | rfl | rfl | rfl
      · exact Or.inr (by simp [R])
      · exact Or.inr (by simp [R])
      · exact Or.inl ⟨fam1L1, by simp [ℱ₀], isProjLine_fam1L1,
          fam1PtA_mem_L1 hk 0, fam1AInf_mem_L1⟩
      · exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2, hpL2, fam1BInf_mem_L2⟩
    · exact Or.inl ⟨fam1L1, by simp [ℱ₀], isProjLine_fam1L1,
        fam1PtA_mem_L1 hk 0, fam1PtA_mem_L1 hk m⟩
    · exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2, hpL2, fam1PtB_mem_L2 hk m⟩
  have hℱ : ℱ₀.card ≤ 2 := Finset.card_le_two
  have hR : R.card ≤ 2 := Finset.card_le_two
  omega

private lemma fam1_deg_PtA_nz {k : ℕ} (hk : 2 ≤ k) {m : ℤ} (hm : m ∈ fam1IccNz k) :
    projIncidentLineCount (fam1Set hk) (fam1PtA hk m) ≤ 2 * k := by
  classical
  have hp : fam1PtA hk m ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inr (Or.inl ⟨m, Finset.mem_of_mem_erase hm, rfl⟩))
  let ℱ₀ : Finset ProjSub := {fam1L1, fam1Ray hk m, fam1Vert hk m}
  let R := insert fam1BInf ((((fam1IccNz k).erase m).erase (-m)).image (fam1PtB hk))
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m', _, rfl⟩ | ⟨m', hm', rfl⟩
    · rcases mem_fam1InfSet_iff.mp hqInf with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨fam1Ray hk m, by simp [ℱ₀], isProjLine_fam1Ray hk m,
          fam1PtA_mem_ray hk m, fam1O_mem_ray hk m⟩
      · exact Or.inl ⟨fam1Vert hk m, by simp [ℱ₀], isProjLine_fam1Vert hk m,
          fam1PtA_mem_vert hk m, fam1PInf_mem_vert hk m⟩
      · exact Or.inl ⟨fam1L1, by simp [ℱ₀], isProjLine_fam1L1,
          fam1PtA_mem_L1 hk m, fam1AInf_mem_L1⟩
      · exact Or.inr (Finset.mem_insert_self _ _)
    · exact Or.inl ⟨fam1L1, by simp [ℱ₀], isProjLine_fam1L1,
        fam1PtA_mem_L1 hk m, fam1PtA_mem_L1 hk m'⟩
    · by_cases h1 : m' = m
      · subst m'
        exact Or.inl ⟨fam1Ray hk m, by simp [ℱ₀], isProjLine_fam1Ray hk m,
          fam1PtA_mem_ray hk m, fam1PtB_mem_ray hk m⟩
      · by_cases h2 : m' = -m
        · subst m'
          exact Or.inl ⟨fam1Vert hk m, by simp [ℱ₀], isProjLine_fam1Vert hk m,
            fam1PtA_mem_vert hk m, fam1PtB_neg_mem_vert hk m⟩
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hm'⟩⟩)))
  have hℱ : ℱ₀.card ≤ 3 := Finset.card_le_three
  have hR : R.card ≤ (((fam1IccNz k).erase m).erase (-m)).card + 1 := card_insert_image_le _ _ _
  rw [card_fam1IccNz_erase_pair hk hm] at hR; omega

private lemma fam1_deg_PtB_nz {k : ℕ} (hk : 2 ≤ k) {m : ℤ} (hm : m ∈ fam1IccNz k) :
    projIncidentLineCount (fam1Set hk) (fam1PtB hk m) ≤ 2 * k := by
  classical
  have hp : fam1PtB hk m ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inr (Or.inr ⟨m, hm, rfl⟩))
  have hpVert : fam1PtB hk m ∈ fam1Vert hk (-m) := by simpa using fam1PtB_neg_mem_vert hk (-m)
  let ℱ₀ : Finset ProjSub := {fam1L2, fam1Ray hk m, fam1Vert hk (-m)}
  let R := insert fam1AInf ((((fam1IccNz k).erase m).erase (-m)).image (fam1PtA hk))
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases (mem_fam1Set_iff hk).mp hq with hqInf | ⟨m', hm', rfl⟩ | ⟨m', _, rfl⟩
    · rcases mem_fam1InfSet_iff.mp hqInf with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨fam1Ray hk m, by simp [ℱ₀], isProjLine_fam1Ray hk m,
          fam1PtB_mem_ray hk m, fam1O_mem_ray hk m⟩
      · exact Or.inl ⟨fam1Vert hk (-m), by simp [ℱ₀], isProjLine_fam1Vert hk (-m),
          hpVert, fam1PInf_mem_vert hk (-m)⟩
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2,
          fam1PtB_mem_L2 hk m, fam1BInf_mem_L2⟩
    · by_cases h0 : m' = 0
      · subst m'
        exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2, fam1PtB_mem_L2 hk m,
          (fam1PtA_zero_eq_PtB_zero hk).symm ▸ fam1PtB_mem_L2 hk 0⟩
      · by_cases h1 : m' = m
        · subst m'
          exact Or.inl ⟨fam1Ray hk m, by simp [ℱ₀], isProjLine_fam1Ray hk m,
            fam1PtB_mem_ray hk m, fam1PtA_mem_ray hk m⟩
        · by_cases h2 : m' = -m
          · subst m'
            exact Or.inl ⟨fam1Vert hk (-m), by simp [ℱ₀], isProjLine_fam1Vert hk (-m),
              hpVert, fam1PtA_mem_vert hk (-m)⟩
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
              (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr
                ⟨h1, Finset.mem_erase.mpr ⟨h0, hm'⟩⟩⟩)))
    · exact Or.inl ⟨fam1L2, by simp [ℱ₀], isProjLine_fam1L2,
        fam1PtB_mem_L2 hk m, fam1PtB_mem_L2 hk m'⟩
  have hℱ : ℱ₀.card ≤ 3 := Finset.card_le_three
  have hR : R.card ≤ (((fam1IccNz k).erase m).erase (-m)).card + 1 := card_insert_image_le _ _ _
  rw [card_fam1IccNz_erase_pair hk hm] at hR; omega

/-- For every `k ≥ 2`, there exist a finite set `S` of `4 * k + 1` points in `ℙ ℝ (Fin 3 → ℝ)`
and three spanned projective lines `L₀, L₁, L₂ ∈ spannedProjLines S` with empty triple
intersection such that `S ⊆ L₀ ∪ L₁ ∪ L₂`, `S` is not contained in `L₀`, and
`projMaxIncidentLines S ≤ 2 * k`. -/
theorem exists_three_nonConcurrent_projLines_max_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ (S : Finset (ℙ ℝ (Fin 3 → ℝ)))
      (L₀ L₁ L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)),
      S.card = 4 * k + 1 ∧
      L₀ ∈ spannedProjLines S ∧ L₁ ∈ spannedProjLines S ∧ L₂ ∈ spannedProjLines S ∧
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ L₀ ∧ y ∈ L₀) ∧ (∃ z ∈ S, z ∉ L₀) ∧
      ((L₀ : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ (L₁ : Set (ℙ ℝ (Fin 3 → ℝ))) ∩
        (L₂ : Set (ℙ ℝ (Fin 3 → ℝ))) = ∅) ∧
      (S : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆
        (L₀ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪ (L₁ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪
          (L₂ : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
      projMaxIncidentLines S ≤ 2 * k := by
  have hO_mem : fam1O ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inl rfl)))
  have hPInf_mem : fam1PInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inl rfl))))
  have hAInf_mem : fam1AInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hBInf_mem : fam1BInf ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inl (mem_fam1InfSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have hA0_mem : fam1PtA hk 0 ∈ fam1Set hk :=
    (mem_fam1Set_iff hk).mpr (Or.inr (Or.inl ⟨0, zero_mem_fam1Icc hk, rfl⟩))
  have hOP : fam1O ≠ fam1PInf := mk_ne_mk_of_cross_ne _ _ 1 2 (by norm_num)
  have hAA0 : fam1AInf ≠ fam1PtA hk 0 := fun hEq ↦ fam1PtA_notMem_L0 hk 0 (hEq ▸ fam1AInf_mem_L0)
  have hBB0 : fam1BInf ≠ fam1PtA hk 0 := fun hEq ↦ fam1PtA_notMem_L0 hk 0 (hEq ▸ fam1BInf_mem_L0)
  refine ⟨fam1Set hk, fam1L0, fam1L1, fam1L2, card_fam1Set hk,
    mem_spannedProjLines_of_two_mem isProjLine_fam1L0 hO_mem hPInf_mem hOP
      fam1O_mem_L0 fam1PInf_mem_L0,
    mem_spannedProjLines_of_two_mem isProjLine_fam1L1 hAInf_mem hA0_mem hAA0
      fam1AInf_mem_L1 (fam1PtA_mem_L1 hk 0),
    mem_spannedProjLines_of_two_mem isProjLine_fam1L2 hBInf_mem hA0_mem hBB0
      fam1BInf_mem_L2 ((fam1PtA_zero_eq_PtB_zero hk).symm ▸ fam1PtB_mem_L2 hk 0),
    ⟨fam1O, hO_mem, fam1PInf, hPInf_mem, hOP, fam1O_mem_L0, fam1PInf_mem_L0⟩,
    ⟨fam1PtA hk 0, hA0_mem, fam1PtA_notMem_L0 hk 0⟩, fam1_inter_empty, ?_, ?_⟩
  · intro p hp
    rcases (mem_fam1Set_iff hk).mp hp with hpInf | ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩
    · exact Or.inl (Or.inl (mem_fam1L0_of_mem_fam1InfSet hpInf))
    · exact Or.inl (Or.inr (fam1PtA_mem_L1 hk m))
    · exact Or.inr (fam1PtB_mem_L2 hk m)
  · rw [projMaxIncidentLines_le_iff]; intro p hp
    rcases (mem_fam1Set_iff hk).mp hp with hpInf | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · rcases mem_fam1InfSet_iff.mp hpInf with rfl | rfl | rfl | rfl
      · exact fam1_deg_O hk
      · exact fam1_deg_PInf hk
      · exact fam1_deg_AInf hk
      · exact fam1_deg_BInf hk
    · by_cases hm0 : m = 0
      · subst m; exact fam1_deg_PtA_zero hk
      · exact fam1_deg_PtA_nz hk (Finset.mem_erase.mpr ⟨hm0, hm⟩)
    · exact fam1_deg_PtB_nz hk hm

end NonConcurrentProjective

/-! ### 3. Second Family: Three Concurrent Projective Lines Except One Point -/

section ConcurrentExceptOneProjective

private noncomputable def fam2H0 : ProjSub := kerLine ![0, 1, 0]
private noncomputable def fam2H1 : ProjSub := kerLine ![0, 1, -1]
private noncomputable def fam2H2 : ProjSub := kerLine ![0, 1, -2]
private noncomputable def fam2LInf : ProjSub := kerLine ![0, 0, 1]
private noncomputable def fam2Vert (j : ℕ) : ProjSub := kerLine ![1, 0, -(j : ℝ)]
private noncomputable def fam2SlantA (i j : ℕ) : ProjSub :=
  kerLine ![1, -((j : ℝ) - 2 * (i : ℝ)), -(2 * (i : ℝ))]
private noncomputable def fam2SlantC (i j : ℕ) : ProjSub :=
  kerLine ![1, (j : ℝ) - 2 * (i : ℝ), -(2 * (j : ℝ)) + 2 * (i : ℝ)]

private lemma isProjLine_fam2H0 : fam2H0.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 1 one_ne_zero)
private lemma isProjLine_fam2H1 : fam2H1.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 1 one_ne_zero)
private lemma isProjLine_fam2H2 : fam2H2.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 1 one_ne_zero)
private lemma isProjLine_fam2LInf : fam2LInf.IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 2 one_ne_zero)
private lemma isProjLine_fam2Vert (j : ℕ) : (fam2Vert j).IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)
private lemma isProjLine_fam2SlantA (i j : ℕ) : (fam2SlantA i j).IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)
private lemma isProjLine_fam2SlantC (i j : ℕ) : (fam2SlantC i j).IsProjLine :=
  isProjLine_kerLine (vec3_ne_zero_of_ne 0 one_ne_zero)

private noncomputable def fam2QInf1 : ProjPt :=
  Projectivization.mk ℝ ![1, 0, 0] (vec3_ne_zero_of_ne 0 one_ne_zero)
private noncomputable def fam2QInf2 : ProjPt :=
  Projectivization.mk ℝ ![0, 1, 0] (vec3_ne_zero_of_ne 1 one_ne_zero)
private noncomputable def fam2PA (i : ℕ) : ProjPt :=
  Projectivization.mk ℝ ![2 * (i : ℝ), 0, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)
private noncomputable def fam2PB (j : ℕ) : ProjPt :=
  Projectivization.mk ℝ ![(j : ℝ), 1, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)
private noncomputable def fam2PC (i : ℕ) : ProjPt :=
  Projectivization.mk ℝ ![2 * (i : ℝ), 2, 1] (vec3_ne_zero_of_ne 2 one_ne_zero)

private lemma fam2QInf1_mem_H0 : fam2QInf1 ∈ fam2H0 := by
  rw [fam2QInf1, fam2H0, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf1_mem_H1 : fam2QInf1 ∈ fam2H1 := by
  rw [fam2QInf1, fam2H1, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf1_mem_H2 : fam2QInf1 ∈ fam2H2 := by
  rw [fam2QInf1, fam2H2, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf1_mem_LInf : fam2QInf1 ∈ fam2LInf := by
  rw [fam2QInf1, fam2LInf, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf2_notMem_H0 : fam2QInf2 ∉ fam2H0 := by
  rw [fam2QInf2, fam2H0, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf2_notMem_H1 : fam2QInf2 ∉ fam2H1 := by
  rw [fam2QInf2, fam2H1, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf2_notMem_H2 : fam2QInf2 ∉ fam2H2 := by
  rw [fam2QInf2, fam2H2, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf2_mem_LInf : fam2QInf2 ∈ fam2LInf := by
  rw [fam2QInf2, fam2LInf, mk_mem_kerLine_iff]; norm_num
private lemma fam2PA_mem_H0 (i : ℕ) : fam2PA i ∈ fam2H0 := by
  rw [fam2PA, fam2H0, mk_mem_kerLine_iff]; simp
private lemma fam2PA_notMem_H1 (i : ℕ) : fam2PA i ∉ fam2H1 := by
  rw [fam2PA, fam2H1, mk_mem_kerLine_iff]; norm_num
private lemma fam2PA_notMem_H2 (i : ℕ) : fam2PA i ∉ fam2H2 := by
  rw [fam2PA, fam2H2, mk_mem_kerLine_iff]; norm_num
private lemma fam2PA_notMem_LInf (i : ℕ) : fam2PA i ∉ fam2LInf := by
  rw [fam2PA, fam2LInf, mk_mem_kerLine_iff]; norm_num
private lemma fam2PB_notMem_H0 (j : ℕ) : fam2PB j ∉ fam2H0 := by
  rw [fam2PB, fam2H0, mk_mem_kerLine_iff]; norm_num
private lemma fam2PB_mem_H1 (j : ℕ) : fam2PB j ∈ fam2H1 := by
  rw [fam2PB, fam2H1, mk_mem_kerLine_iff]; norm_num
private lemma fam2PB_notMem_H2 (j : ℕ) : fam2PB j ∉ fam2H2 := by
  rw [fam2PB, fam2H2, mk_mem_kerLine_iff]; norm_num
private lemma fam2PB_notMem_LInf (j : ℕ) : fam2PB j ∉ fam2LInf := by
  rw [fam2PB, fam2LInf, mk_mem_kerLine_iff]; norm_num
private lemma fam2PC_notMem_H0 (i : ℕ) : fam2PC i ∉ fam2H0 := by
  rw [fam2PC, fam2H0, mk_mem_kerLine_iff]; norm_num
private lemma fam2PC_notMem_H1 (i : ℕ) : fam2PC i ∉ fam2H1 := by
  rw [fam2PC, fam2H1, mk_mem_kerLine_iff]; norm_num
private lemma fam2PC_mem_H2 (i : ℕ) : fam2PC i ∈ fam2H2 := by
  rw [fam2PC, fam2H2, mk_mem_kerLine_iff]; norm_num
private lemma fam2PC_notMem_LInf (i : ℕ) : fam2PC i ∉ fam2LInf := by
  rw [fam2PC, fam2LInf, mk_mem_kerLine_iff]; norm_num
private lemma fam2QInf2_mem_vert (j : ℕ) : fam2QInf2 ∈ fam2Vert j := by
  rw [fam2QInf2, fam2Vert, mk_mem_kerLine_iff]; simp
private lemma fam2PA_mem_vert (i : ℕ) : fam2PA i ∈ fam2Vert (2 * i) := by
  rw [fam2PA, fam2Vert, mk_mem_kerLine_iff]; push_cast; simp
private lemma fam2PB_mem_vert (j : ℕ) : fam2PB j ∈ fam2Vert j := by
  rw [fam2PB, fam2Vert, mk_mem_kerLine_iff]; simp
private lemma fam2PC_mem_vert (i : ℕ) : fam2PC i ∈ fam2Vert (2 * i) := by
  rw [fam2PC, fam2Vert, mk_mem_kerLine_iff]; push_cast; simp
private lemma fam2PA_mem_slantA (i j : ℕ) : fam2PA i ∈ fam2SlantA i j := by
  rw [fam2PA, fam2SlantA, mk_mem_kerLine_iff]; simp
private lemma fam2PB_mem_slantA (i j : ℕ) : fam2PB j ∈ fam2SlantA i j := by
  rw [fam2PB, fam2SlantA, mk_mem_kerLine_iff]; simp
private lemma fam2PC_mem_slantA (i i' : ℕ) : fam2PC i' ∈ fam2SlantA i (i + i') := by
  rw [fam2PC, fam2SlantA, mk_mem_kerLine_iff]; push_cast; simp; ring
private lemma fam2PC_mem_slantC (i j : ℕ) : fam2PC i ∈ fam2SlantC i j := by
  rw [fam2PC, fam2SlantC, mk_mem_kerLine_iff]; simp; ring
private lemma fam2PB_mem_slantC (i j : ℕ) : fam2PB j ∈ fam2SlantC i j := by
  rw [fam2PB, fam2SlantC, mk_mem_kerLine_iff]; simp; ring
private lemma fam2PA_mem_slantC (i i' : ℕ) : fam2PA i' ∈ fam2SlantC i (i + i') := by
  rw [fam2PA, fam2SlantC, mk_mem_kerLine_iff]; push_cast; simp; ring

private lemma fam2PA_injective : Function.Injective fam2PA :=
  fun _ _ hEq ↦ by_contra fun hne ↦ mk_ne_mk_of_cross_ne _ _ 0 2 (by simp [hne]) hEq
private lemma fam2PB_injective : Function.Injective fam2PB :=
  fun _ _ hEq ↦ by_contra fun hne ↦ mk_ne_mk_of_cross_ne _ _ 0 2 (by simp [hne]) hEq
private lemma fam2PC_injective : Function.Injective fam2PC :=
  fun _ _ hEq ↦ by_contra fun hne ↦ mk_ne_mk_of_cross_ne _ _ 0 2 (by simp [hne]) hEq

private noncomputable def fam2Set (k : ℕ) : Finset ProjPt := by
  classical exact {fam2QInf1, fam2QInf2} ∪ (Finset.range k).image fam2PA ∪
    (Finset.range (2 * k - 1)).image fam2PB ∪ (Finset.range k).image fam2PC

private lemma mem_fam2Set_iff {k : ℕ} {p : ProjPt} :
    p ∈ fam2Set k ↔ p = fam2QInf1 ∨ p = fam2QInf2 ∨ (∃ i ∈ Finset.range k, fam2PA i = p) ∨
      (∃ j ∈ Finset.range (2 * k - 1), fam2PB j = p) ∨ (∃ i ∈ Finset.range k, fam2PC i = p) := by
  classical unfold fam2Set; simp

private lemma card_fam2Set {k : ℕ} (hk : 2 ≤ k) : (fam2Set k).card = 4 * k + 1 := by
  classical
  have hdef : fam2Set k = {fam2QInf1, fam2QInf2} ∪ (Finset.range k).image fam2PA ∪
      (Finset.range (2 * k - 1)).image fam2PB ∪ (Finset.range k).image fam2PC := by
    unfold fam2Set; ext p; simp
  have hQne : fam2QInf1 ≠ fam2QInf2 := mk_ne_mk_of_cross_ne _ _ 0 1 (by norm_num)
  have hmemInf : ∀ p : ProjPt, p ∈ ({fam2QInf1, fam2QInf2} : Finset _) → p ∈ fam2LInf := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact fam2QInf1_mem_LInf
    · rw [Finset.mem_singleton.mp hp']; exact fam2QInf2_mem_LInf
  have hd1 : Disjoint ({fam2QInf1, fam2QInf2} : Finset _) ((Finset.range k).image fam2PA) := by
    rw [Finset.disjoint_left]; rintro p hpInf hpA; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpA
    exact fam2PA_notMem_LInf i (hmemInf _ hpInf)
  have hd2 : Disjoint ({fam2QInf1, fam2QInf2} ∪ (Finset.range k).image fam2PA)
      ((Finset.range (2 * k - 1)).image fam2PB) := by
    rw [Finset.disjoint_left]; rintro p hp1 hpB; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpB
    rcases Finset.mem_union.mp hp1 with hpInf | hpA
    · exact fam2PB_notMem_LInf j (hmemInf _ hpInf)
    · obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hpA
      exact fam2PB_notMem_H0 j (hEq ▸ fam2PA_mem_H0 i)
  have hd3 : Disjoint ({fam2QInf1, fam2QInf2} ∪ (Finset.range k).image fam2PA ∪
      (Finset.range (2 * k - 1)).image fam2PB) ((Finset.range k).image fam2PC) := by
    rw [Finset.disjoint_left]; rintro p hp12 hpC; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpC
    rcases Finset.mem_union.mp hp12 with hp1 | hpB
    · rcases Finset.mem_union.mp hp1 with hpInf | hpA
      · exact fam2PC_notMem_LInf i (hmemInf _ hpInf)
      · obtain ⟨i', _, hEq⟩ := Finset.mem_image.mp hpA
        exact fam2PC_notMem_H0 i (hEq ▸ fam2PA_mem_H0 i')
    · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hpB
      exact fam2PC_notMem_H1 i (hEq ▸ fam2PB_mem_H1 j)
  rw [hdef, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, Finset.card_pair hQne,
    Finset.card_image_of_injective _ fam2PA_injective,
    Finset.card_image_of_injective _ fam2PB_injective,
    Finset.card_image_of_injective _ fam2PC_injective, Finset.card_range, Finset.card_range]
  omega

private lemma fam2_deg_QInf1 {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam2Set k) fam2QInf1 ≤ 2 * k := by
  classical
  have hp : fam2QInf1 ∈ fam2Set k := mem_fam2Set_iff.mpr (Or.inl rfl)
  let ℱ₀ : Finset ProjSub := {fam2H0, fam2H1, fam2H2, fam2LInf}
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact ⟨fam2H0, by simp [ℱ₀], isProjLine_fam2H0, fam2QInf1_mem_H0, fam2QInf1_mem_H0⟩
    · exact ⟨fam2LInf, by simp [ℱ₀], isProjLine_fam2LInf, fam2QInf1_mem_LInf, fam2QInf2_mem_LInf⟩
    · exact ⟨fam2H0, by simp [ℱ₀], isProjLine_fam2H0, fam2QInf1_mem_H0, fam2PA_mem_H0 i⟩
    · exact ⟨fam2H1, by simp [ℱ₀], isProjLine_fam2H1, fam2QInf1_mem_H1, fam2PB_mem_H1 j⟩
    · exact ⟨fam2H2, by simp [ℱ₀], isProjLine_fam2H2, fam2QInf1_mem_H2, fam2PC_mem_H2 i⟩
  have hℱ : ℱ₀.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
  omega

private lemma fam2_deg_QInf2 {k : ℕ} (hk : 2 ≤ k) :
    projIncidentLineCount (fam2Set k) fam2QInf2 ≤ 2 * k := by
  classical
  have hp : fam2QInf2 ∈ fam2Set k := mem_fam2Set_iff.mpr (Or.inr (Or.inl rfl))
  let ℱ₀ := insert fam2LInf ((Finset.range (2 * k - 1)).image fam2Vert)
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨fam2LInf, Finset.mem_insert_self _ _, isProjLine_fam2LInf,
        fam2QInf2_mem_LInf, fam2QInf1_mem_LInf⟩
    · exact ⟨fam2LInf, Finset.mem_insert_self _ _, isProjLine_fam2LInf,
        fam2QInf2_mem_LInf, fam2QInf2_mem_LInf⟩
    · have h2i : 2 * i ∈ Finset.range (2 * k - 1) := by rw [Finset.mem_range] at hi ⊢; omega
      exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h2i),
        isProjLine_fam2Vert (2 * i), fam2QInf2_mem_vert (2 * i), fam2PA_mem_vert i⟩
    · exact ⟨fam2Vert j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj),
        isProjLine_fam2Vert j, fam2QInf2_mem_vert j, fam2PB_mem_vert j⟩
    · have h2i : 2 * i ∈ Finset.range (2 * k - 1) := by rw [Finset.mem_range] at hi ⊢; omega
      exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h2i),
        isProjLine_fam2Vert (2 * i), fam2QInf2_mem_vert (2 * i), fam2PC_mem_vert i⟩
  have hℱ : ℱ₀.card ≤ (Finset.range (2 * k - 1)).card + 1 := card_insert_image_le _ _ _
  rw [Finset.card_range] at hℱ; omega

private lemma fam2_deg_PA {k i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.range k) :
    projIncidentLineCount (fam2Set k) (fam2PA i) ≤ 2 * k := by
  classical
  have hp : fam2PA i ∈ fam2Set k := mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  let J := (Finset.range (2 * k - 1)).erase (2 * i)
  let ℱ₀ := insert fam2H0 (insert (fam2Vert (2 * i)) (J.image (fam2SlantA i)))
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i', _, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i', hi', rfl⟩
    · exact ⟨fam2H0, Finset.mem_insert_self _ _, isProjLine_fam2H0,
        fam2PA_mem_H0 i, fam2QInf1_mem_H0⟩
    · exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        isProjLine_fam2Vert (2 * i), fam2PA_mem_vert i, fam2QInf2_mem_vert (2 * i)⟩
    · exact ⟨fam2H0, Finset.mem_insert_self _ _, isProjLine_fam2H0,
        fam2PA_mem_H0 i, fam2PA_mem_H0 i'⟩
    · by_cases hj2i : j = 2 * i
      · subst j
        exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          isProjLine_fam2Vert (2 * i), fam2PA_mem_vert i, fam2PB_mem_vert (2 * i)⟩
      · exact ⟨fam2SlantA i j, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj2i, hj⟩))),
          isProjLine_fam2SlantA i j, fam2PA_mem_slantA i j, fam2PB_mem_slantA i j⟩
    · by_cases hii' : i' = i
      · subst i'
        exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          isProjLine_fam2Vert (2 * i), fam2PA_mem_vert i, fam2PC_mem_vert i⟩
      · have hjJ : i + i' ∈ J := by
          rw [Finset.mem_range] at hi hi'; rw [Finset.mem_erase, Finset.mem_range]; omega
        exact ⟨fam2SlantA i (i + i'), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hjJ)),
          isProjLine_fam2SlantA i (i + i'), fam2PA_mem_slantA i (i + i'), fam2PC_mem_slantA i i'⟩
  have h2i_mem : 2 * i ∈ Finset.range (2 * k - 1) := by rw [Finset.mem_range] at hi ⊢; omega
  have hJ : J.card = 2 * k - 2 := by rw [Finset.card_erase_of_mem h2i_mem, Finset.card_range]; omega
  have hℱ : ℱ₀.card ≤ J.card + 2 := card_insert₂_image_le _ _ _ _
  omega

private lemma fam2_deg_PC {k i : ℕ} (hk : 2 ≤ k) (hi : i ∈ Finset.range k) :
    projIncidentLineCount (fam2Set k) (fam2PC i) ≤ 2 * k := by
  classical
  have hp : fam2PC i ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))
  let J := (Finset.range (2 * k - 1)).erase (2 * i)
  let ℱ₀ := insert fam2H2 (insert (fam2Vert (2 * i)) (J.image (fam2SlantC i)))
  have hle := projIncidentLineCount_le_of_cover hp ℱ₀ fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i', hi', rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i', _, rfl⟩
    · exact ⟨fam2H2, Finset.mem_insert_self _ _, isProjLine_fam2H2,
        fam2PC_mem_H2 i, fam2QInf1_mem_H2⟩
    · exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        isProjLine_fam2Vert (2 * i), fam2PC_mem_vert i, fam2QInf2_mem_vert (2 * i)⟩
    · by_cases hii' : i' = i
      · subst i'
        exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          isProjLine_fam2Vert (2 * i), fam2PC_mem_vert i, fam2PA_mem_vert i⟩
      · have hjJ : i + i' ∈ J := by
          rw [Finset.mem_range] at hi hi'; rw [Finset.mem_erase, Finset.mem_range]; omega
        exact ⟨fam2SlantC i (i + i'), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hjJ)),
          isProjLine_fam2SlantC i (i + i'), fam2PC_mem_slantC i (i + i'), fam2PA_mem_slantC i i'⟩
    · by_cases hj2i : j = 2 * i
      · subst j
        exact ⟨fam2Vert (2 * i), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          isProjLine_fam2Vert (2 * i), fam2PC_mem_vert i, fam2PB_mem_vert (2 * i)⟩
      · exact ⟨fam2SlantC i j, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj2i, hj⟩))),
          isProjLine_fam2SlantC i j, fam2PC_mem_slantC i j, fam2PB_mem_slantC i j⟩
    · exact ⟨fam2H2, Finset.mem_insert_self _ _, isProjLine_fam2H2,
        fam2PC_mem_H2 i, fam2PC_mem_H2 i'⟩
  have h2i_mem : 2 * i ∈ Finset.range (2 * k - 1) := by rw [Finset.mem_range] at hi ⊢; omega
  have hJ : J.card = 2 * k - 2 := by rw [Finset.card_erase_of_mem h2i_mem, Finset.card_range]; omega
  have hℱ : ℱ₀.card ≤ J.card + 2 := card_insert₂_image_le _ _ _ _
  omega

private lemma fam2_deg_PB_even {k m : ℕ} (hk : 2 ≤ k) (hj : 2 * m ∈ Finset.range (2 * k - 1)) :
    projIncidentLineCount (fam2Set k) (fam2PB (2 * m)) ≤ 2 * k := by
  classical
  have hp : fam2PB (2 * m) ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * m, hj, rfl⟩))))
  let I' := (Finset.range k).erase m
  let ℱ₀ : Finset ProjSub := {fam2H1, fam2Vert (2 * m)}
  let R := I'.image fam2PA ∪ I'.image fam2PC
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j', _, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨fam2H1, by simp [ℱ₀], isProjLine_fam2H1, fam2PB_mem_H1 _, fam2QInf1_mem_H1⟩
    · exact Or.inl ⟨fam2Vert (2 * m), by simp [ℱ₀], isProjLine_fam2Vert _,
        fam2PB_mem_vert _, fam2QInf2_mem_vert _⟩
    · by_cases him : i = m
      · subst i
        exact Or.inl ⟨fam2Vert (2 * m), by simp [ℱ₀], isProjLine_fam2Vert _,
          fam2PB_mem_vert _, fam2PA_mem_vert m⟩
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨him, hi⟩)))
    · exact Or.inl ⟨fam2H1, by simp [ℱ₀], isProjLine_fam2H1, fam2PB_mem_H1 _, fam2PB_mem_H1 j'⟩
    · by_cases him : i = m
      · subst i
        exact Or.inl ⟨fam2Vert (2 * m), by simp [ℱ₀], isProjLine_fam2Vert _,
          fam2PB_mem_vert _, fam2PC_mem_vert m⟩
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨him, hi⟩)))
  have hm_mem : m ∈ Finset.range k := by rw [Finset.mem_range] at hj ⊢; omega
  have hI' : I'.card = k - 1 := by rw [Finset.card_erase_of_mem hm_mem, Finset.card_range]
  have hℱ : ℱ₀.card ≤ 2 := Finset.card_le_two
  have hR : R.card ≤ I'.card + I'.card := card_union_image_le _ _ _
  omega

private lemma fam2_deg_PB_odd {k m : ℕ} (hk : 2 ≤ k)
    (hj : 2 * m + 1 ∈ Finset.range (2 * k - 1)) :
    projIncidentLineCount (fam2Set k) (fam2PB (2 * m + 1)) ≤ 2 * k := by
  classical
  have hp : fam2PB (2 * m + 1) ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * m + 1, hj, rfl⟩))))
  let I'' := ((Finset.range k).erase m).erase (m + 1)
  let ℱ₀ : Finset ProjSub :=
    {fam2H1, fam2Vert (2 * m + 1), fam2SlantA m (2 * m + 1), fam2SlantC m (2 * m + 1)}
  let R := I''.image fam2PA ∪ I''.image fam2PC
  have hsum : m + (m + 1) = 2 * m + 1 := by omega
  have hle := projIncidentLineCount_le_of_cover_rem hp ℱ₀ R fun q hq _ ↦ by
    rcases mem_fam2Set_iff.mp hq with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j', _, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨fam2H1, by simp [ℱ₀], isProjLine_fam2H1, fam2PB_mem_H1 _, fam2QInf1_mem_H1⟩
    · exact Or.inl ⟨fam2Vert (2 * m + 1), by simp [ℱ₀], isProjLine_fam2Vert _,
        fam2PB_mem_vert _, fam2QInf2_mem_vert _⟩
    · by_cases him : i = m
      · subst i
        exact Or.inl ⟨fam2SlantA m (2 * m + 1), by simp [ℱ₀], isProjLine_fam2SlantA _ _,
          fam2PB_mem_slantA _ _, fam2PA_mem_slantA m (2 * m + 1)⟩
      · by_cases him1 : i = m + 1
        · subst i
          exact Or.inl ⟨fam2SlantC m (2 * m + 1), by simp [ℱ₀], isProjLine_fam2SlantC _ _,
            fam2PB_mem_slantC _ _, hsum ▸ fam2PA_mem_slantC m (m + 1)⟩
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨him1, Finset.mem_erase.mpr ⟨him, hi⟩⟩)))
    · exact Or.inl ⟨fam2H1, by simp [ℱ₀], isProjLine_fam2H1, fam2PB_mem_H1 _, fam2PB_mem_H1 j'⟩
    · by_cases him : i = m
      · subst i
        exact Or.inl ⟨fam2SlantC m (2 * m + 1), by simp [ℱ₀], isProjLine_fam2SlantC _ _,
          fam2PB_mem_slantC _ _, fam2PC_mem_slantC m (2 * m + 1)⟩
      · by_cases him1 : i = m + 1
        · subst i
          exact Or.inl ⟨fam2SlantA m (2 * m + 1), by simp [ℱ₀], isProjLine_fam2SlantA _ _,
            fam2PB_mem_slantA _ _, hsum ▸ fam2PC_mem_slantA m (m + 1)⟩
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨him1, Finset.mem_erase.mpr ⟨him, hi⟩⟩)))
  have hm_mem : m ∈ Finset.range k := by rw [Finset.mem_range] at hj ⊢; omega
  have hm1_mem : m + 1 ∈ (Finset.range k).erase m := by
    rw [Finset.mem_erase, Finset.mem_range]; rw [Finset.mem_range] at hj; omega
  have hI'' : I''.card = k - 2 := by
    rw [Finset.card_erase_of_mem hm1_mem, Finset.card_erase_of_mem hm_mem, Finset.card_range]; omega
  have hℱ : ℱ₀.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
  have hR : R.card ≤ I''.card + I''.card := card_union_image_le _ _ _
  omega

/-- For every `k ≥ 2`, there exist a finite set `S` of `4 * k + 1` points in `ℙ ℝ (Fin 3 → ℝ)`,
three pairwise distinct spanned projective lines `H₀, H₁, H₂ ∈ spannedProjLines S`, a common
intersection point `Q₁ ∈ S ∩ H₀ ∩ H₁ ∩ H₂`, and an exceptional point `Q₂ ∈ S \ (H₀ ∪ H₁ ∪ H₂)`
such that every `x ∈ S` with `x ≠ Q₂` lies in `H₀ ∪ H₁ ∪ H₂` and
`projMaxIncidentLines S ≤ 2 * k`. -/
theorem exists_three_concurrent_projLines_except_one_max_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ (S : Finset (ℙ ℝ (Fin 3 → ℝ)))
      (H₀ H₁ H₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ))
      (Q₁ Q₂ : ℙ ℝ (Fin 3 → ℝ)),
      S.card = 4 * k + 1 ∧
      H₀ ∈ spannedProjLines S ∧ H₁ ∈ spannedProjLines S ∧ H₂ ∈ spannedProjLines S ∧
      H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
      Q₁ ∈ S ∧ Q₁ ∈ H₀ ∧ Q₁ ∈ H₁ ∧ Q₁ ∈ H₂ ∧
      (∃ x ∈ S, x ≠ Q₁ ∧ x ∈ H₀) ∧
      Q₂ ∈ S ∧
      Q₂ ∉ (H₀ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪ (H₁ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪
        (H₂ : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
      (∀ x ∈ S, x ≠ Q₂ →
        x ∈ (H₀ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪ (H₁ : Set (ℙ ℝ (Fin 3 → ℝ))) ∪
          (H₂ : Set (ℙ ℝ (Fin 3 → ℝ)))) ∧
      projMaxIncidentLines S ≤ 2 * k := by
  have hQ1 : fam2QInf1 ∈ fam2Set k := mem_fam2Set_iff.mpr (Or.inl rfl)
  have hQ2 : fam2QInf2 ∈ fam2Set k := mem_fam2Set_iff.mpr (Or.inr (Or.inl rfl))
  have h0k : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h02k : 0 ∈ Finset.range (2 * k - 1) := Finset.mem_range.mpr (by omega)
  have hPA0 : fam2PA 0 ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, h0k, rfl⟩)))
  have hPB0 : fam2PB 0 ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, h02k, rfl⟩))))
  have hPC0 : fam2PC 0 ∈ fam2Set k :=
    mem_fam2Set_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, h0k, rfl⟩))))
  have hneA : fam2QInf1 ≠ fam2PA 0 := fun h ↦ fam2PA_notMem_LInf 0 (h ▸ fam2QInf1_mem_LInf)
  have hneB : fam2QInf1 ≠ fam2PB 0 := fun h ↦ fam2PB_notMem_LInf 0 (h ▸ fam2QInf1_mem_LInf)
  have hneC : fam2QInf1 ≠ fam2PC 0 := fun h ↦ fam2PC_notMem_LInf 0 (h ▸ fam2QInf1_mem_LInf)
  refine ⟨fam2Set k, fam2H0, fam2H1, fam2H2, fam2QInf1, fam2QInf2, card_fam2Set hk,
    mem_spannedProjLines_of_two_mem isProjLine_fam2H0 hQ1 hPA0 hneA
      fam2QInf1_mem_H0 (fam2PA_mem_H0 0),
    mem_spannedProjLines_of_two_mem isProjLine_fam2H1 hQ1 hPB0 hneB
      fam2QInf1_mem_H1 (fam2PB_mem_H1 0),
    mem_spannedProjLines_of_two_mem isProjLine_fam2H2 hQ1 hPC0 hneC
      fam2QInf1_mem_H2 (fam2PC_mem_H2 0),
    fun h ↦ fam2PA_notMem_H1 0 (h ▸ fam2PA_mem_H0 0),
    fun h ↦ fam2PA_notMem_H2 0 (h ▸ fam2PA_mem_H0 0),
    fun h ↦ fam2PB_notMem_H2 0 (h ▸ fam2PB_mem_H1 0),
    hQ1, fam2QInf1_mem_H0, fam2QInf1_mem_H1, fam2QInf1_mem_H2,
    ⟨fam2PA 0, hPA0, hneA.symm, fam2PA_mem_H0 0⟩, hQ2, ?_, ?_, ?_⟩
  · simp [fam2QInf2_notMem_H0, fam2QInf2_notMem_H1, fam2QInf2_notMem_H2]
  · intro x hx hxQ2
    rcases mem_fam2Set_iff.mp hx with rfl | rfl | ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact Or.inl (Or.inl fam2QInf1_mem_H0)
    · exact (hxQ2 rfl).elim
    · exact Or.inl (Or.inl (fam2PA_mem_H0 i))
    · exact Or.inl (Or.inr (fam2PB_mem_H1 j))
    · exact Or.inr (fam2PC_mem_H2 i)
  · rw [projMaxIncidentLines_le_iff]; intro p hp
    rcases mem_fam2Set_iff.mp hp with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact fam2_deg_QInf1 hk
    · exact fam2_deg_QInf2 hk
    · exact fam2_deg_PA hk hi
    · rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
      · exact fam2_deg_PB_even hk hj
      · exact fam2_deg_PB_odd hk hj
    · exact fam2_deg_PC hk hi

end ConcurrentExceptOneProjective

end Projectivization

namespace AffineSubspace

open _root_.AffineSubspace

/-! ### 4. Euclidean Plane Realizations and Sharpness Counterexamples -/

section EuclideanCounterexamples

private abbrev EucPlane := EuclideanSpace ℝ (Fin 2)

private lemma not_collinear_of_two_mem_and_notMem {𝒳 : Finset EucPlane}
    {p : AffineSubspace ℝ EucPlane} (hp : p.IsAffineLine)
    {x y z : EucPlane} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hz : z ∈ 𝒳)
    (hxy : x ≠ y) (hxp : x ∈ p) (hyp : y ∈ p) (hzp : z ∉ p) :
    ¬ Collinear ℝ (𝒳 : Set EucPlane) := by
  intro hcol
  have hz_span : z ∈ line[ℝ, x, y] := hcol.mem_affineSpan_of_mem_of_ne hx hy hz hxy
  rw [← hp.eq_affineSpan_pair hxy hxp hyp] at hz_span
  exact hzp hz_span

private lemma not_exists_isOrdinaryPoint_of_card_eq_four_mul_add_one
    {𝒳 : Finset EucPlane} {k : ℕ}
    (hcard : 𝒳.card = 4 * k + 1) (hmax : maxIncidentLines ℝ 𝒳 ≤ 2 * k) :
    ¬ ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  rintro ⟨P, hP⟩
  obtain ⟨hP𝒳, hle⟩ := isOrdinaryPoint_iff_le_two_mul.mp hP
  have hdeg : incidentLineCount ℝ 𝒳 P ≤ 2 * k :=
    (incidentLineCount_le_maxIncidentLines hP𝒳).trans hmax
  omega

/-- **First Infinite Counterexample Family (Three Non-Concurrent Lines)**: for every `k ≥ 2`,
there exist a finite set `𝒳` of `4 * k + 1` non-collinear points in `EuclideanSpace ℝ (Fin 2)`
and three affine lines `p`, `q`, `r` with empty triple intersection `(p ∩ q ∩ r) = ∅` covering `𝒳`
such that `maxIncidentLines ℝ 𝒳 ≤ 2 * k` and `𝒳` has no ordinary point. -/
theorem exists_three_nonConcurrent_lines_no_isOrdinaryPoint {k : ℕ} (hk : 2 ≤ k) :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      𝒳.card = 4 * k + 1 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      ((p : Set (EuclideanSpace ℝ (Fin 2))) ∩ (q : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (r : Set (EuclideanSpace ℝ (Fin 2))) = ∅) ∧
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (r : Set (EuclideanSpace ℝ (Fin 2))) ∧
      maxIncidentLines ℝ 𝒳 ≤ 2 * k ∧
      ¬ ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  obtain ⟨S, L₀, L₁, L₂, hScard, hL₀, hL₁, hL₂, ⟨x, hxS, y, hyS, hxy, hxL₀, hyL₀⟩,
    ⟨z, hzS, hzL₀⟩, hinter, hsub, hmaxS⟩ :=
    Projectivization.exists_three_nonConcurrent_projLines_max_le hk
  obtain ⟨Φ, 𝒳, ψ, eL, hbij, -, heL_chart, heL_mem, hcard, -, -, -, hmax⟩ :=
    Projectivization.exists_euclideanPlane_realization S
  let p : AffineSubspace ℝ EucPlane := eL ⟨L₀, hL₀⟩
  let q : AffineSubspace ℝ EucPlane := eL ⟨L₁, hL₁⟩
  let r : AffineSubspace ℝ EucPlane := eL ⟨L₂, hL₂⟩
  have hp : p.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨L₀, hL₀⟩).2
  have hq : q.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨L₁, hL₁⟩).2
  have hr : r.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨L₂, hL₂⟩).2
  have hcard' : 𝒳.card = 4 * k + 1 := hcard.trans hScard
  have hmax' : maxIncidentLines ℝ 𝒳 ≤ 2 * k := hmax.trans_le hmaxS
  refine ⟨𝒳, p, q, r, hcard', ?_, hp, hq, hr, ?_, ?_, hmax',
    not_exists_isOrdinaryPoint_of_card_eq_four_mul_add_one hcard' hmax'⟩
  · exact not_collinear_of_two_mem_and_notMem hp (hbij.mapsTo hxS) (hbij.mapsTo hyS)
      (hbij.mapsTo hzS) (hbij.injOn.ne hxS hyS hxy)
      ((heL_mem x hxS ⟨L₀, hL₀⟩).mp hxL₀) ((heL_mem y hyS ⟨L₀, hL₀⟩).mp hyL₀)
      (fun hzp ↦ hzL₀ ((heL_mem z hzS ⟨L₀, hL₀⟩).mpr hzp))
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hwp, hwq⟩ hwr
    have hw0 := (heL_chart w ⟨L₀, hL₀⟩).mp hwp
    have hw1 := (heL_chart w ⟨L₁, hL₁⟩).mp hwq
    have hw2 := (heL_chart w ⟨L₂, hL₂⟩).mp hwr
    have hmem : Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
        (Projectivization.euclideanPlaneChartEmbedding w) ∈
        (L₀ : Set (ℙ ℝ (Fin 3 → ℝ))) ∩ (L₁ : Set (ℙ ℝ (Fin 3 → ℝ))) ∩
          (L₂ : Set (ℙ ℝ (Fin 3 → ℝ))) := ⟨⟨hw0, hw1⟩, hw2⟩
    rw [hinter] at hmem; exact hmem
  · intro w hw; obtain ⟨s, hsS, rfl⟩ := hbij.surjOn hw
    rcases hsub hsS with (hs0 | hs1) | hs2
    · exact Or.inl (Or.inl ((heL_mem s hsS ⟨L₀, hL₀⟩).mp hs0))
    · exact Or.inl (Or.inr ((heL_mem s hsS ⟨L₁, hL₁⟩).mp hs1))
    · exact Or.inr ((heL_mem s hsS ⟨L₂, hL₂⟩).mp hs2)

/-- **Seventeen-Point Non-Concurrent Three-Line Counterexample**: there exist a set `𝒳` of `17`
non-collinear points in `EuclideanSpace ℝ (Fin 2)` and three non-concurrent affine lines `p`, `q`,
`r` covering `𝒳` such that `maxIncidentLines ℝ 𝒳 ≤ 8` and `𝒳` has no ordinary point. -/
theorem exists_seventeen_nonConcurrent_three_lines_no_isOrdinaryPoint :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      𝒳.card = 17 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      ((p : Set (EuclideanSpace ℝ (Fin 2))) ∩ (q : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (r : Set (EuclideanSpace ℝ (Fin 2))) = ∅) ∧
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (r : Set (EuclideanSpace ℝ (Fin 2))) ∧
      maxIncidentLines ℝ 𝒳 ≤ 8 ∧
      ¬ ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  simpa using exists_three_nonConcurrent_lines_no_isOrdinaryPoint (k := 4) (by decide)

/-- **Second Infinite Counterexample Family (Three Concurrent Lines Except One Point)**: for every
`k ≥ 2`, there exist a finite set `𝒳` of `4 * k + 1` non-collinear points in
`EuclideanSpace ℝ (Fin 2)`, three pairwise distinct affine lines `p`, `q`, `r` concurrent at a
point `A ∈ 𝒳`, and a point `P₀ ∈ 𝒳` outside `p ∪ q ∪ r` such that every `x ∈ 𝒳` with `x ≠ P₀`
lies on `p ∪ q ∪ r`, `maxIncidentLines ℝ 𝒳 ≤ 2 * k`, and `𝒳` has no ordinary point. -/
theorem exists_three_concurrent_lines_except_one_no_isOrdinaryPoint {k : ℕ} (hk : 2 ≤ k) :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (A P₀ : EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 4 * k + 1 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      A ∈ 𝒳 ∧ A ∈ p ∧ A ∈ q ∧ A ∈ r ∧
      P₀ ∈ 𝒳 ∧
      P₀ ∉ (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (r : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x ∈ 𝒳, x ≠ P₀ →
        x ∈ (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (r : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      maxIncidentLines ℝ 𝒳 ≤ 2 * k ∧
      ¬ ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  obtain ⟨S, H₀, H₁, H₂, Q₁, Q₂, hScard, hH₀, hH₁, hH₂, hne01, hne02, hne12,
    hQ₁S, hQ₁0, hQ₁1, hQ₁2, ⟨x₀, hx₀S, hx₀Q₁, hx₀0⟩, hQ₂S, hQ₂not, hcovS, hmaxS⟩ :=
    Projectivization.exists_three_concurrent_projLines_except_one_max_le hk
  obtain ⟨_, 𝒳, ψ, eL, hbij, -, -, heL_mem, hcard, -, -, -, hmax⟩ :=
    Projectivization.exists_euclideanPlane_realization S
  let p : AffineSubspace ℝ EucPlane := eL ⟨H₀, hH₀⟩
  let q : AffineSubspace ℝ EucPlane := eL ⟨H₁, hH₁⟩
  let r : AffineSubspace ℝ EucPlane := eL ⟨H₂, hH₂⟩
  have hp : p.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨H₀, hH₀⟩).2
  have hq : q.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨H₁, hH₁⟩).2
  have hr : r.IsAffineLine := isAffineLine_of_mem_spannedLines (eL ⟨H₂, hH₂⟩).2
  have hpq : p ≠ q := fun hEq ↦ hne01 (congrArg Subtype.val (eL.injective (Subtype.ext hEq)))
  have hpr : p ≠ r := fun hEq ↦ hne02 (congrArg Subtype.val (eL.injective (Subtype.ext hEq)))
  have hqr : q ≠ r := fun hEq ↦ hne12 (congrArg Subtype.val (eL.injective (Subtype.ext hEq)))
  have hcard' : 𝒳.card = 4 * k + 1 := hcard.trans hScard
  have hmax' : maxIncidentLines ℝ 𝒳 ≤ 2 * k := hmax.trans_le hmaxS
  have hP₀_not : ψ Q₂ ∉ (p : Set EucPlane) ∪ (q : Set EucPlane) ∪ (r : Set EucPlane) := by
    rintro ((h0 | h1) | h2)
    · exact hQ₂not (Or.inl (Or.inl ((heL_mem Q₂ hQ₂S ⟨H₀, hH₀⟩).mpr h0)))
    · exact hQ₂not (Or.inl (Or.inr ((heL_mem Q₂ hQ₂S ⟨H₁, hH₁⟩).mpr h1)))
    · exact hQ₂not (Or.inr ((heL_mem Q₂ hQ₂S ⟨H₂, hH₂⟩).mpr h2))
  refine ⟨𝒳, p, q, r, ψ Q₁, ψ Q₂, hcard', ?_, hp, hq, hr, hpq, hpr, hqr,
    hbij.mapsTo hQ₁S, (heL_mem Q₁ hQ₁S ⟨H₀, hH₀⟩).mp hQ₁0,
    (heL_mem Q₁ hQ₁S ⟨H₁, hH₁⟩).mp hQ₁1, (heL_mem Q₁ hQ₁S ⟨H₂, hH₂⟩).mp hQ₁2,
    hbij.mapsTo hQ₂S, hP₀_not, ?_, hmax',
    not_exists_isOrdinaryPoint_of_card_eq_four_mul_add_one hcard' hmax'⟩
  · exact not_collinear_of_two_mem_and_notMem hp (hbij.mapsTo hQ₁S) (hbij.mapsTo hx₀S)
      (hbij.mapsTo hQ₂S) (hbij.injOn.ne hQ₁S hx₀S hx₀Q₁.symm)
      ((heL_mem Q₁ hQ₁S ⟨H₀, hH₀⟩).mp hQ₁0) ((heL_mem x₀ hx₀S ⟨H₀, hH₀⟩).mp hx₀0)
      (fun hmem ↦ hP₀_not (Or.inl (Or.inl hmem)))
  · intro w hw hwP₀; obtain ⟨s, hsS, rfl⟩ := hbij.surjOn hw
    have hsQ₂ : s ≠ Q₂ := fun hEq ↦ hwP₀ (congrArg ψ hEq)
    rcases hcovS s hsS hsQ₂ with (hs0 | hs1) | hs2
    · exact Or.inl (Or.inl ((heL_mem s hsS ⟨H₀, hH₀⟩).mp hs0))
    · exact Or.inl (Or.inr ((heL_mem s hsS ⟨H₁, hH₁⟩).mp hs1))
    · exact Or.inr ((heL_mem s hsS ⟨H₂, hH₂⟩).mp hs2)

/-- **Seventeen-Point Concurrent-Except-One Three-Line Counterexample**: there exist a set `𝒳` of
`17` non-collinear points in `EuclideanSpace ℝ (Fin 2)`, three pairwise distinct affine lines `p`,
`q`, `r` concurrent at `A ∈ 𝒳`, and a single exceptional point `P₀ ∈ 𝒳` outside `p ∪ q ∪ r` such
that every `x ∈ 𝒳` with `x ≠ P₀` lies on `p ∪ q ∪ r`, `maxIncidentLines ℝ 𝒳 ≤ 8`, and `𝒳` has no
ordinary point. -/
theorem exists_seventeen_concurrent_three_lines_except_one_no_isOrdinaryPoint :
    ∃ (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (p q r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (A P₀ : EuclideanSpace ℝ (Fin 2)),
      𝒳.card = 17 ∧
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      p.IsAffineLine ∧ q.IsAffineLine ∧ r.IsAffineLine ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      A ∈ 𝒳 ∧ A ∈ p ∧ A ∈ q ∧ A ∈ r ∧
      P₀ ∈ 𝒳 ∧
      P₀ ∉ (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (r : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x ∈ 𝒳, x ≠ P₀ →
        x ∈ (p : Set (EuclideanSpace ℝ (Fin 2))) ∪ (q : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (r : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      maxIncidentLines ℝ 𝒳 ≤ 8 ∧
      ¬ ∃ P, IsOrdinaryPoint ℝ 𝒳 P := by
  simpa using exists_three_concurrent_lines_except_one_no_isOrdinaryPoint (k := 4) (by decide)

end EuclideanCounterexamples

end AffineSubspace

end Papers.arxiv_2501_18406
