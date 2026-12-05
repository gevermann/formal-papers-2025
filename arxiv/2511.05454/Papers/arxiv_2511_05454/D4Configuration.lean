module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Papers.arxiv_2511_05454.D4Kettinger
public import Papers.arxiv_2511_05454.ProjectiveStabilizer

/-!
# The $D_4$ Configuration Groupoid: Theorem `D4S3` and Remark 2

Final part of Section 3 of Kettinger (arXiv:2511.05454) over arbitrary fields $K$ under standard
Lean axioms:

* Proof of Theorem `D4S3` (`d4_S3` and `d4_distinctGroupoid_S3`): the group of both the full and
  distinct-line $D_4$ configuration groupoids is isomorphic to $S_3$.
* Remark 2 (`d4Six_S3` and `d4Six_distinctGroupoid_S3`): the $6$-line subconfiguration
  $\{L_1, L_4, L_8, L_{10}, L_{14}, L_{15}\}$ already induces a connected groupoid with group
  $S_3$.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

section D4GroupS3

private lemma intCast_ne_zero_of_natAbs_eq_one {K : Type*} [Field K] {n : ℤ}
    (h : n.natAbs = 1) : (n : K) ≠ 0 := by
  rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp

private def det4Z (a b c d : Fin 4 → ℤ) : ℤ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
    b 3 * (c 1 * d 2 - c 2 * d 1)) - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) -
    b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
  a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
    b 3 * (c 0 * d 1 - c 1 * d 0)) - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) -
    b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

private lemma det4Z_eq (a b c d : Fin 4 → ℤ) : det4 a b c d = det4Z a b c d := by
  rw [det4_eq]; rfl

private noncomputable def d4VertexToPermFin3 {K : Type*} [Field K] [DecidableEq K]
    (S : Subgroupoid (ProjLine K)) (hSL : S ≤ lineConfigSubgroupoid (d4LineSet K))
    {i : Fin 16} (hi : i = 0 ∨ i = 1) (hmem : d4Line K i ∈ S.objs) :
    ((⟨d4Line K i, hmem⟩ : ↑S.objs) ⟶ ⟨d4Line K i, hmem⟩) →* Equiv.Perm (Fin 3) :=
  let toStab : ((⟨d4Line K i, hmem⟩ : ↑S.objs) ⟶ ⟨d4Line K i, hmem⟩) →*
      stabSetPGL (d4StdThreePts K) :=
    { toFun := fun γ ↦ ⟨vertexGroupToPGL (d4ParamLine K i) γ.1, by
        rw [mem_stabSetPGL_iff]
        have hpres : ∀ P : ℙ K (d4Line K i).coe.submodule,
            d4EmbPt (d4Line K i) P ∈ d4PointSet K ↔
              d4EmbPt (d4Line K i) (γ.1.toEquiv P) ∈ d4PointSet K :=
          d4_groupoid_preserves_points ((Subgroupoid.le_iff _ _).mp hSL γ.2)
        intro z
        rw [vertexGroupToPGL_apply, ← d4_paramEquiv_stdPts_iff hi z,
          ← d4_paramEquiv_stdPts_iff hi ((homToPGL γ.1)⁻¹ • z),
          hpres ((d4ParamLine K i).paramEquiv ((homToPGL γ.1)⁻¹ • z)),
          ← homToPGL_apply γ.1, smul_inv_smul]⟩
      map_one' := Subtype.ext (vertexGroupToPGL (d4ParamLine K i)).map_one
      map_mul' := fun x y ↦ Subtype.ext ((vertexGroupToPGL (d4ParamLine K i)).map_mul x.1 y.1) }
  let e3 : d4StdThreePts K ≃ Fin 3 :=
    (Equiv.ofBijective (fun a : Fin 3 ↦
        (⟨![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞] a, by
          fin_cases a <;> simp⟩ : d4StdThreePts K))
      ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢,
       fun ⟨z, hz⟩ ↦ by
         rcases (mem_d4StdThreePts_iff K z).mp hz with rfl | rfl | rfl
         · exact ⟨0, rfl⟩
         · exact ⟨1, rfl⟩
         · exact ⟨2, rfl⟩⟩).symm
  let ePerm : Equiv.Perm (d4StdThreePts K) ≃* Equiv.Perm (Fin 3) :=
    { toEquiv := Equiv.permCongr e3
      map_mul' := fun σ τ ↦ Equiv.ext fun x ↦ by simp }
  ePerm.toMonoidHom.comp ((stabSetPGL.toPerm (d4StdThreePts K)).comp toStab)

private lemma d4VertexToPermFin3_injective {K : Type*} [Field K] [DecidableEq K]
    (S : Subgroupoid (ProjLine K)) (hSL : S ≤ lineConfigSubgroupoid (d4LineSet K))
    {i : Fin 16} (hi : i = 0 ∨ i = 1) (hmem : d4Line K i ∈ S.objs) :
    Function.Injective (d4VertexToPermFin3 S hSL hi hmem) := by
  have h1 : Function.Injective (stabSetPGL.toPerm (d4StdThreePts K)) :=
    stabSetPGL.toPerm_injective ⟨((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞,
      by simp, by simp, by simp,
      by simp, by simp, by simp⟩
  refine (Equiv.permCongr _).injective.comp (h1.comp fun x y hxy ↦ Subtype.ext ?_)
  exact vertexGroupToPGL_injective (d4ParamLine K i) (congrArg Subtype.val hxy)

private lemma mulEquiv_perm_fin3_of_orders {G : Type*} [Group G] (φ : G →* Equiv.Perm (Fin 3))
    (hφ : Function.Injective φ) {x y : G} (hx1 : x ≠ 1) (hx2 : x ^ 2 = 1)
    (hy1 : y ≠ 1) (hy3 : y ^ 3 = 1) : Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  have : Finite G := Finite.of_injective φ hφ
  have hox : orderOf (φ x) = 2 := by
    have hne : φ x ≠ 1 := fun h ↦ hx1 (hφ (h.trans (map_one φ).symm))
    exact ((Nat.Prime.dvd_iff_eq Nat.prime_two (mt orderOf_eq_one_iff.mp hne)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, hx2, map_one]))).symm
  have hoy : orderOf (φ y) = 3 := by
    have hne : φ y ≠ 1 := fun h ↦ hy1 (hφ (h.trans (map_one φ).symm))
    exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) (mt orderOf_eq_one_iff.mp hne)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow, hy3, map_one]))).symm
  let gx : φ.range := ⟨φ x, MonoidHom.mem_range.mpr ⟨x, rfl⟩⟩
  let gy : φ.range := ⟨φ y, MonoidHom.mem_range.mpr ⟨y, rfl⟩⟩
  have hox_sub : orderOf gx = 2 := by
    change orderOf (⟨φ x, _⟩ : φ.range) = 2
    rw [Subgroup.orderOf_mk]; exact hox
  have hoy_sub : orderOf gy = 3 := by
    change orderOf (⟨φ y, _⟩ : φ.range) = 3
    rw [Subgroup.orderOf_mk]; exact hoy
  have h2dvd : 2 ∣ Nat.card φ.range := by simpa [hox_sub] using orderOf_dvd_natCard gx
  have h3dvd : 3 ∣ Nat.card φ.range := by simpa [hoy_sub] using orderOf_dvd_natCard gy
  have h6 : 6 ∣ Nat.card φ.range := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2dvd h3dvd
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hge : 6 ≤ Nat.card φ.range := Nat.le_of_dvd Nat.card_pos h6
  have hle : Nat.card φ.range ≤ 6 := by
    rw [← hcard, ← Subgroup.card_top (G := Equiv.Perm (Fin 3))]
    exact Subgroup.card_le_of_le le_top
  have hr : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (le_antisymm hle hge |>.trans hcard.symm)
  exact ⟨MulEquiv.ofBijective φ ⟨hφ, MonoidHom.range_eq_top.mp hr⟩⟩

private def d4SigMatZ (i j k : Fin 16) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![-det4Z (d4RowVec i 0) (d4RowVec j 0) (d4RowVec j 1) (d4RowVec k 1),
      -det4Z (d4RowVec i 1) (d4RowVec j 0) (d4RowVec j 1) (d4RowVec k 1)],
    ![det4Z (d4RowVec i 0) (d4RowVec j 0) (d4RowVec j 1) (d4RowVec k 0),
      det4Z (d4RowVec i 1) (d4RowVec j 0) (d4RowVec j 1) (d4RowVec k 0)]]

private def d4SigMat (i j k : Fin 16) : Matrix (Fin 2) (Fin 2) ℤ :=
  projSignatureMatrix (d4RowVec i 0) (d4RowVec i 1) (d4RowVec j 0) (d4RowVec j 1)
    (d4RowVec k 0) (d4RowVec k 1)

private lemma d4SigMat_eq_Z (i j k : Fin 16) : d4SigMat i j k = d4SigMatZ i j k := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [d4SigMat, d4SigMatZ, projSignatureMatrix_def, det4Z_eq]

private lemma signatureMatrix_d4ParamLine {K : Type*} [Field K] (i j k : Fin 16) :
    (d4ParamLine K i).signatureMatrix (d4ParamLine K j) (d4ParamLine K k) =
      (d4SigMat i j k).map (Int.castRingHom K) := by
  have hp₀ (m : Fin 16) : (d4ParamLine K m).p₀ = Int.castRingHom K ∘ d4RowVec m 0 :=
    funext fun j ↦ by rw [d4ParamLine_p₀]; rfl
  have hp₁ (m : Fin 16) : (d4ParamLine K m).p₁ = Int.castRingHom K ∘ d4RowVec m 1 :=
    funext fun j ↦ by rw [d4ParamLine_p₁]; rfl
  ext a b
  match a, b with
  | 0, 0 =>
    simp only [ParamLine.signatureMatrix_def, d4SigMat, projSignatureMatrix_def,
      Matrix.cons_val_zero, hp₀, hp₁]
    change -det4 _ _ _ _ = Int.castRingHom K (-det4 _ _ _ _)
    rw [map_neg, det4_map (Int.castRingHom K)]
  | 0, 1 =>
    simp only [ParamLine.signatureMatrix_def, d4SigMat, projSignatureMatrix_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp₀, hp₁]
    change -det4 _ _ _ _ = Int.castRingHom K (-det4 _ _ _ _)
    rw [map_neg, det4_map (Int.castRingHom K)]
  | 1, 0 =>
    simp only [ParamLine.signatureMatrix_def, d4SigMat, projSignatureMatrix_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp₀, hp₁]
    exact (det4_map (Int.castRingHom K) _ _ _ _).symm
  | 1, 1 =>
    simp only [ParamLine.signatureMatrix_def, d4SigMat, projSignatureMatrix_def,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hp₀, hp₁]
    exact (det4_map (Int.castRingHom K) _ _ _ _).symm

private lemma homToPGL_d4LineProjHom {K : Type*} [Field K] {i j k : Fin 16}
    (h₁₂ : AreSkew (d4Line K i) (d4Line K j)) (h₂₃ : AreSkew (d4Line K j) (d4Line K k))
    (hdet : (Int.castRingHom K) (d4SigMat i j k).det ≠ 0) :
    homToPGL (lineProjHom h₁₂ h₂₃) = RingHom.mapPGL (Int.castRingHom K) (d4SigMat i j k) hdet := by
  rw [homToPGL_lineProjHom, ParamLine.signaturePGL_def, RingHom.mapPGL_def, pglOfMat_def]
  congr 1
  apply Units.ext
  exact signatureMatrix_d4ParamLine i j k

private lemma d4_skew_of_decide {K : Type*} [Field K] (i j : Fin 16)
    (h : ∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel j t) : AreSkew (d4Line K i) (d4Line K j) :=
  (d4_areSkew_iff K i j).mpr h

private lemma d4_order2_at_L4_mat :
    d4SigMat 1 15 4 * d4SigMat 8 14 1 * d4SigMat 4 1 8 = Matrix.of ![![1, 0], ![1, -1]] ∧
      (d4SigMat 4 1 8).det.natAbs = 1 ∧ (d4SigMat 8 14 1).det.natAbs = 1 ∧
      (d4SigMat 1 15 4).det.natAbs = 1 ∧
      (Matrix.of ![![(1 : ℤ), 0], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    match a, b with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · rw [Matrix.det_fin_two]
    simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · rw [Matrix.det_fin_two]
    simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · rw [Matrix.det_fin_two]
    simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · ext a b
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    match a, b with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp

private lemma d4_order3_at_L1_mat :
    d4SigMat 4 10 1 * d4SigMat 1 15 4 = Matrix.of ![![0, 1], ![-1, 1]] ∧
      (d4SigMat 1 15 4).det.natAbs = 1 ∧ (d4SigMat 4 10 1).det.natAbs = 1 ∧
      (Matrix.of ![![(0 : ℤ), 1], ![-1, 1]] : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 =
        Matrix.of ![![-1, 0], ![0, -1]] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    match a, b with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · rw [Matrix.det_fin_two]
    simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · rw [Matrix.det_fin_two]
    simp [d4SigMat_eq_Z, d4SigMatZ, det4Z, d4RowVec_six_eq]
  · ext a b
    rw [pow_three, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    match a, b with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp

/-- The 6-line subconfiguration $\{L_1, L_4, L_8, L_{10}, L_{14}, L_{15}\}$ of Remark 2. -/
def d4SixLineSet (K : Type*) [Field K] : Set (ProjLine K) :=
  {d4Line K 1, d4Line K 4, d4Line K 8, d4Line K 10, d4Line K 14, d4Line K 15}

/-- Membership in `d4SixLineSet K`. -/
@[simp]
theorem mem_d4SixLineSet_iff (K : Type*) [Field K] (L : ProjLine K) :
    L ∈ d4SixLineSet K ↔ L = d4Line K 1 ∨ L = d4Line K 4 ∨ L = d4Line K 8 ∨
      L = d4Line K 10 ∨ L = d4Line K 14 ∨ L = d4Line K 15 := Iff.rfl

/-- `d4SixLineSet K` is a subset of `d4LineSet K`. -/
theorem d4SixLineSet_subset (K : Type*) [Field K] : d4SixLineSet K ⊆ d4LineSet K := by
  rintro L (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact d4Line_mem_d4LineSet K _

/-- `d4SixLineSet K` has cardinality $6$. -/
theorem d4SixLineSet_ncard (K : Type*) [Field K] : (d4SixLineSet K).ncard = 6 := by
  let f : Fin 6 → ProjLine K := fun idx ↦ d4Line K (![1, 4, 8, 10, 14, 15] idx)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have hidx := d4Lines_injective K hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hrange : d4SixLineSet K = Set.range f := by
    ext L; simp only [mem_d4SixLineSet_iff, Set.mem_range, f]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
  rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_fin]

private lemma d4_lineProjHom_six_mem {K : Type*} [Field K] {i j k : Fin 16}
    (hi : d4Line K i ∈ d4SixLineSet K) (hj : d4Line K j ∈ d4SixLineSet K)
    (hk : d4Line K k ∈ d4SixLineSet K) (hik : i ≠ k)
    (h₁₂ : AreSkew (d4Line K i) (d4Line K j)) (h₂₃ : AreSkew (d4Line K j) (d4Line K k)) :
    lineProjHom h₁₂ h₂₃ ∈
      (lineConfigDistinctSubgroupoid (d4SixLineSet K)).arrows (d4Line K i) (d4Line K k) :=
  lineProjHom_mem_lineConfigDistinctSubgroupoid hi hj hk h₁₂ h₂₃ ((d4Lines_injective K).ne hik)

/-- The distinct-line configuration groupoid on the 6-line subconfiguration
$\{L_1, L_4, L_8, L_{10}, L_{14}, L_{15}\}$ is connected. -/
theorem d4Six_distinctGroupoid_connected (K : Type*) [Field K] :
    IsConnectedGroupoid ↥(lineConfigDistinctSubgroupoid (d4SixLineSet K)).objs := by
  rw [isConnectedGroupoid_iff]
  have h1 : d4Line K 1 ∈ d4SixLineSet K := by simp
  have h4 : d4Line K 4 ∈ d4SixLineSet K := by simp
  have h8 : d4Line K 8 ∈ d4SixLineSet K := by simp
  have h10 : d4Line K 10 ∈ d4SixLineSet K := by simp
  have h14 : d4Line K 14 ∈ d4SixLineSet K := by simp
  have h15 : d4Line K 15 ∈ d4SixLineSet K := by simp
  have h14s : AreSkew (d4Line K 1) (d4Line K 4) := d4_skew_of_decide 1 4 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h1e_s : AreSkew (d4Line K 1) (d4Line K 14) := d4_skew_of_decide 1 14 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h18s : AreSkew (d4Line K 1) (d4Line K 8) := d4_skew_of_decide 1 8 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h8e_s : AreSkew (d4Line K 8) (d4Line K 14) := d4_skew_of_decide 8 14 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h4t_s : AreSkew (d4Line K 4) (d4Line K 10) := d4_skew_of_decide 4 10 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h1f_s : AreSkew (d4Line K 1) (d4Line K 15) := d4_skew_of_decide 1 15 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have hf4_s : AreSkew (d4Line K 15) (d4Line K 4) := d4_skew_of_decide 15 4 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have hto1 : ∀ {L : ProjLine K} (hL : L ∈ d4SixLineSet K),
      Nonempty ((⟨d4Line K 1, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr h1⟩ :
          (lineConfigDistinctSubgroupoid (d4SixLineSet K)).objs) ⟶
        ⟨L, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL⟩) := by
    intro L hL
    rcases (mem_d4SixLineSet_iff K L).mp hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨𝟙 _⟩
    · exact ⟨⟨lineProjHom h1f_s hf4_s, d4_lineProjHom_six_mem h1 h15 h4 (by decide) h1f_s hf4_s⟩⟩
    · exact ⟨⟨lineProjHom h1e_s h8e_s.symm,
        d4_lineProjHom_six_mem h1 h14 h8 (by decide) h1e_s h8e_s.symm⟩⟩
    · exact ⟨⟨lineProjHom h14s h4t_s, d4_lineProjHom_six_mem h1 h4 h10 (by decide) h14s h4t_s⟩⟩
    · exact ⟨⟨lineProjHom h18s h8e_s, d4_lineProjHom_six_mem h1 h8 h14 (by decide) h18s h8e_s⟩⟩
    · exact ⟨⟨lineProjHom h14s hf4_s.symm,
        d4_lineProjHom_six_mem h1 h4 h15 (by decide) h14s hf4_s.symm⟩⟩
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigDistinctSubgroupoid_objs_iff] at hL₁ hL₂
  obtain ⟨f₁⟩ := hto1 hL₁
  obtain ⟨f₂⟩ := hto1 hL₂
  exact ⟨inv f₁ ≫ f₂⟩

/-- The full configuration groupoid on `d4SixLineSet K` is connected. -/
theorem d4Six_groupoid_connected (K : Type*) [Field K] :
    IsConnectedGroupoid ↥(lineConfigSubgroupoid (d4SixLineSet K)).objs := by
  rw [isConnectedGroupoid_iff]
  rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
  rw [mem_lineConfigSubgroupoid_objs_iff] at hL₁ hL₂
  obtain ⟨⟨γ, hγ⟩⟩ := (isConnectedGroupoid_iff.mp (d4Six_distinctGroupoid_connected K))
    ⟨L₁, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₁⟩
    ⟨L₂, (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₂⟩
  exact ⟨⟨γ, (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le (d4SixLineSet K)) hγ⟩⟩

private lemma d4_vertex_iso_S3_of_generators {K : Type*} [Field K]
    (S : Subgroupoid (ProjLine K))
    (h1S : d4Line K 1 ∈ S.objs)
    (h4S : d4Line K 4 ∈ S.objs)
    (hproj : ∀ {i j k : Fin 16},
      d4Line K i ∈ d4SixLineSet K → d4Line K j ∈ d4SixLineSet K →
      d4Line K k ∈ d4SixLineSet K → i ≠ k →
      ∀ (h₁₂ : AreSkew (d4Line K i) (d4Line K j)) (h₂₃ : AreSkew (d4Line K j) (d4Line K k)),
        lineProjHom h₁₂ h₂₃ ∈ S.arrows (d4Line K i) (d4Line K k))
    (hSL : S ≤ lineConfigSubgroupoid (d4LineSet K)) :
    Nonempty (((⟨d4Line K 1, h1S⟩ : ↑S.objs) ⟶ ⟨d4Line K 1, h1S⟩) ≃* Equiv.Perm (Fin 3)) := by
  have h1 : d4Line K 1 ∈ d4SixLineSet K := by simp
  have h4 : d4Line K 4 ∈ d4SixLineSet K := by simp
  have h8 : d4Line K 8 ∈ d4SixLineSet K := by simp
  have h10 : d4Line K 10 ∈ d4SixLineSet K := by simp
  have h14 : d4Line K 14 ∈ d4SixLineSet K := by simp
  have h15 : d4Line K 15 ∈ d4SixLineSet K := by simp
  have h1f : AreSkew (d4Line K 1) (d4Line K 15) := d4_skew_of_decide 1 15 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have hf4 : AreSkew (d4Line K 15) (d4Line K 4) := d4_skew_of_decide 15 4 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h4t : AreSkew (d4Line K 4) (d4Line K 10) := d4_skew_of_decide 4 10 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have ht1 : AreSkew (d4Line K 10) (d4Line K 1) := d4_skew_of_decide 10 1 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h41 : AreSkew (d4Line K 4) (d4Line K 1) := d4_skew_of_decide 4 1 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h18 : AreSkew (d4Line K 1) (d4Line K 8) := d4_skew_of_decide 1 8 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have h8e : AreSkew (d4Line K 8) (d4Line K 14) := d4_skew_of_decide 8 14 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  have he1 : AreSkew (d4Line K 14) (d4Line K 1) := d4_skew_of_decide 14 1 (by
    simp only [d4LineLabel_def, d4TagA_def, d4TagB_def]; decide)
  let g1 := lineProjHom h1f hf4
  let g2 := lineProjHom h4t ht1
  have hg1 : g1 ∈ S.arrows (d4Line K 1) (d4Line K 4) := hproj h1 h15 h4 (by decide) h1f hf4
  have hg2 : g2 ∈ S.arrows (d4Line K 4) (d4Line K 1) := hproj h4 h10 h1 (by decide) h4t ht1
  let γ₃ : (⟨d4Line K 1, h1S⟩ : ↑S.objs) ⟶ ⟨d4Line K 1, h1S⟩ :=
    ⟨g1 ≫ g2, S.mul hg1 hg2⟩
  obtain ⟨hmul3, hd1, hd2, hpow3⟩ := d4_order3_at_L1_mat
  let M₃ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![-1, 1]]
  have hM3det : Int.castRingHom K M₃.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [M₃]
  have hM3 : homToPGL γ₃.1 = RingHom.mapPGL (Int.castRingHom K) M₃ hM3det := by
    change homToPGL (g1 ≫ g2) = _
    rw [homToPGL_comp, homToPGL_d4LineProjHom h1f hf4 (intCast_ne_zero_of_natAbs_eq_one hd1),
      homToPGL_d4LineProjHom h4t ht1 (intCast_ne_zero_of_natAbs_eq_one hd2), RingHom.mapPGL_mul]
    simp only [hmul3]
    rfl
  have hγ₃1 : γ₃ ≠ 1 := fun h1eq ↦ by
    have hpgl : homToPGL γ₃.1 = 1 := by rw [h1eq]; exact homToPGL_id _
    rw [hM3, RingHom.mapPGL_def, pglOfMat_eq_one_iff] at hpgl
    have h01 : ((M₃ 0 1 : ℤ) : K) = 0 := hpgl.1
    have hval : M₃ 0 1 = 1 := rfl
    rw [hval, Int.cast_one] at h01
    exact one_ne_zero h01
  have hγ₃3 : γ₃ ^ 3 = 1 := Subtype.ext <| homToPGL_injective <| by
    have hp3 : homToPGL (γ₃ ^ 3).1 = (homToPGL γ₃.1) ^ 3 := by
      rw [pow_three]
      change homToPGL (γ₃.1 ≫ γ₃.1 ≫ γ₃.1) = _
      simp only [homToPGL_comp, mul_assoc, pow_three]
    change homToPGL (γ₃ ^ 3).1 = homToPGL (𝟙 (d4Line K 1))
    rw [hp3, hM3, RingHom.mapPGL_pow, homToPGL_id, RingHom.mapPGL_def, pglOfMat_eq_one_iff]
    have hM3p : M₃ ^ 3 = Matrix.of ![![-1, 0], ![0, -1]] := hpow3
    rw [hM3p]
    exact ⟨by simp, by simp, by simp⟩
  let a1 := lineProjHom h41 h18
  let a2 := lineProjHom h8e he1
  have ha1 : a1 ∈ S.arrows (d4Line K 4) (d4Line K 8) := hproj h4 h1 h8 (by decide) h41 h18
  have ha2 : a2 ∈ S.arrows (d4Line K 8) (d4Line K 1) := hproj h8 h14 h1 (by decide) h8e he1
  let γ₄ : (⟨d4Line K 4, h4S⟩ : ↑S.objs) ⟶ ⟨d4Line K 4, h4S⟩ :=
    ⟨a1 ≫ a2 ≫ g1, S.mul ha1 (S.mul ha2 hg1)⟩
  obtain ⟨hmul2, hd1', hd2', hd3', hpow2⟩ := d4_order2_at_L4_mat
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![1, -1]]
  have hM2det : Int.castRingHom K M₂.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [M₂]
  have hM2 : homToPGL γ₄.1 = RingHom.mapPGL (Int.castRingHom K) M₂ hM2det := by
    change homToPGL (a1 ≫ a2 ≫ g1) = _
    rw [homToPGL_comp, homToPGL_comp,
      homToPGL_d4LineProjHom h41 h18 (intCast_ne_zero_of_natAbs_eq_one hd1'),
      homToPGL_d4LineProjHom h8e he1 (intCast_ne_zero_of_natAbs_eq_one hd2'),
      homToPGL_d4LineProjHom h1f hf4 (intCast_ne_zero_of_natAbs_eq_one hd3'),
      RingHom.mapPGL_mul, RingHom.mapPGL_mul]
    simp only [hmul2]
    rfl
  have hγ₄1 : γ₄ ≠ 1 := fun h1eq ↦ by
    have hpgl : homToPGL γ₄.1 = 1 := by rw [h1eq]; exact homToPGL_id _
    rw [hM2, RingHom.mapPGL_def, pglOfMat_eq_one_iff] at hpgl
    have h10 : ((M₂ 1 0 : ℤ) : K) = 0 := hpgl.2.1
    have hval : M₂ 1 0 = 1 := rfl
    rw [hval, Int.cast_one] at h10
    exact one_ne_zero h10
  have hγ₄2 : γ₄ ^ 2 = 1 := Subtype.ext <| homToPGL_injective <| by
    have hp2 : homToPGL (γ₄ ^ 2).1 = (homToPGL γ₄.1) ^ 2 := by
      rw [pow_two]; change homToPGL (γ₄.1 ≫ γ₄.1) = _
      simp only [homToPGL_comp, pow_two]
    change homToPGL (γ₄ ^ 2).1 = homToPGL (𝟙 (d4Line K 4))
    rw [hp2, hM2, RingHom.mapPGL_pow, homToPGL_id, RingHom.mapPGL_def, pglOfMat_eq_one_iff]
    have hM2p : M₂ ^ 2 = 1 := hpow2
    rw [hM2p]
    exact ⟨by simp, by simp, by simp⟩
  let φ : ((⟨d4Line K 4, h4S⟩ : ↑S.objs) ⟶ ⟨d4Line K 4, h4S⟩) ≃*
      ((⟨d4Line K 1, h1S⟩ : ↑S.objs) ⟶ ⟨d4Line K 1, h1S⟩) :=
    Groupoid.vertexGroupIsomOfMap
      (⟨g2, hg2⟩ : (⟨d4Line K 4, h4S⟩ : ↑S.objs) ⟶ ⟨d4Line K 1, h1S⟩)
  let γ₂ := φ γ₄
  have hγ₂1 : γ₂ ≠ 1 := fun h ↦ hγ₄1 (φ.injective (h.trans (map_one φ).symm))
  have hγ₂2 : γ₂ ^ 2 = 1 := by rw [← map_pow, hγ₄2, map_one]
  classical
  exact mulEquiv_perm_fin3_of_orders (d4VertexToPermFin3 S hSL (Or.inr rfl) h1S)
    (d4VertexToPermFin3_injective S hSL (Or.inr rfl) h1S) hγ₂1 hγ₂2 hγ₃1 hγ₃3

/-- **Remark 2 (distinct-triple 6-line groupoid)**: the distinct-triple groupoid generated by the
$6$ lines $\{L_1, L_4, L_8, L_{10}, L_{14}, L_{15}\}$ has group $S_3$. -/
theorem d4Six_distinctGroupoid_S3 (K : Type*) [Field K] :
    HasGroupOfGroupoid ↥(lineConfigDistinctSubgroupoid (d4SixLineSet K)).objs
      (Equiv.Perm (Fin 3)) := by
  have h1 : d4Line K 1 ∈ (lineConfigDistinctSubgroupoid (d4SixLineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr (by simp)
  have h4 : d4Line K 4 ∈ (lineConfigDistinctSubgroupoid (d4SixLineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr (by simp)
  have hSL : lineConfigDistinctSubgroupoid (d4SixLineSet K) ≤
      lineConfigSubgroupoid (d4LineSet K) :=
    (lineConfigDistinctSubgroupoid_le _).trans <| lineConfigSubgroupoid_le
      (fun L hL ↦ Subtype.prop (𝟙 (⟨L, (mem_lineConfigSubgroupoid_objs_iff _ _).mpr
        (d4SixLineSet_subset K hL)⟩ : (lineConfigSubgroupoid (d4LineSet K)).objs)))
      (fun hL₁ hL₂ hL₃ h₁₂ h₂₃ ↦ lineProjHom_mem_lineConfigSubgroupoid
        (d4SixLineSet_subset K hL₁) (d4SixLineSet_subset K hL₂)
        (d4SixLineSet_subset K hL₃) h₁₂ h₂₃)
  obtain ⟨e⟩ := d4_vertex_iso_S3_of_generators _ h1 h4
    (fun hi hj hk hik h₁₂ h₂₃ ↦ d4_lineProjHom_six_mem hi hj hk hik h₁₂ h₂₃) hSL
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (d4Six_distinctGroupoid_connected K)
    ⟨d4Line K 1, h1⟩ e

/-- **Remark 2 (full 6-line groupoid)**: the full groupoid generated by
$\{L_1, L_4, L_8, L_{10}, L_{14}, L_{15}\}$ has group $S_3$. -/
theorem d4Six_S3 (K : Type*) [Field K] :
    HasGroupOfGroupoid ↥(lineConfigSubgroupoid (d4SixLineSet K)).objs (Equiv.Perm (Fin 3)) := by
  have h1 : d4Line K 1 ∈ (lineConfigSubgroupoid (d4SixLineSet K)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr (by simp)
  have h4 : d4Line K 4 ∈ (lineConfigSubgroupoid (d4SixLineSet K)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr (by simp)
  have hSL : lineConfigSubgroupoid (d4SixLineSet K) ≤ lineConfigSubgroupoid (d4LineSet K) :=
    lineConfigSubgroupoid_le
      (fun L hL ↦ Subtype.prop (𝟙 (⟨L, (mem_lineConfigSubgroupoid_objs_iff _ _).mpr
        (d4SixLineSet_subset K hL)⟩ : (lineConfigSubgroupoid (d4LineSet K)).objs)))
      (fun hL₁ hL₂ hL₃ h₁₂ h₂₃ ↦ lineProjHom_mem_lineConfigSubgroupoid
        (d4SixLineSet_subset K hL₁) (d4SixLineSet_subset K hL₂)
        (d4SixLineSet_subset K hL₃) h₁₂ h₂₃)
  obtain ⟨e⟩ := d4_vertex_iso_S3_of_generators _ h1 h4
    (fun hi hj hk _ h₁₂ h₂₃ ↦ lineProjHom_mem_lineConfigSubgroupoid hi hj hk h₁₂ h₂₃) hSL
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (d4Six_groupoid_connected K)
    ⟨d4Line K 1, h1⟩ e

/-- **Theorem `D4S3` (distinct-triple groupoid)**: the distinct-triple $D_4$ configuration groupoid
$(\mathcal{L}, \Pi^*)$ has automorphism group isomorphic to $S_3$. -/
theorem d4_distinctGroupoid_S3 (K : Type*) [Field K] :
    HasGroupOfGroupoid ↥(lineConfigDistinctSubgroupoid (d4LineSet K)).objs
      (Equiv.Perm (Fin 3)) := by
  have h1 : d4Line K 1 ∈ (lineConfigDistinctSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr (d4Line_mem_d4LineSet K 1)
  have h4 : d4Line K 4 ∈ (lineConfigDistinctSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr (d4Line_mem_d4LineSet K 4)
  obtain ⟨e⟩ := d4_vertex_iso_S3_of_generators _ h1 h4
    (fun hi hj hk hik h₁₂ h₂₃ ↦ lineProjHom_mem_lineConfigDistinctSubgroupoid
      (d4SixLineSet_subset K hi) (d4SixLineSet_subset K hj) (d4SixLineSet_subset K hk)
      h₁₂ h₂₃ ((d4Lines_injective K).ne hik))
    (lineConfigDistinctSubgroupoid_le _)
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (d4_distinctGroupoid_connected K)
    ⟨d4Line K 1, h1⟩ e

/-- **Theorem `D4S3`**: the group of the groupoid of the $D_4$ configuration $(\mathcal{L}, \Pi)$
is isomorphic to $S_3$. -/
theorem d4_S3 (K : Type*) [Field K] :
    HasGroupOfGroupoid ↥(lineConfigSubgroupoid (d4LineSet K)).objs (Equiv.Perm (Fin 3)) := by
  have h1 : d4Line K 1 ∈ (lineConfigSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr (d4Line_mem_d4LineSet K 1)
  have h4 : d4Line K 4 ∈ (lineConfigSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigSubgroupoid_objs_iff _ _).mpr (d4Line_mem_d4LineSet K 4)
  obtain ⟨e⟩ := d4_vertex_iso_S3_of_generators _ h1 h4
    (fun hi hj hk _ h₁₂ h₂₃ ↦ lineProjHom_mem_lineConfigSubgroupoid
      (d4SixLineSet_subset K hi) (d4SixLineSet_subset K hj) (d4SixLineSet_subset K hk)
      h₁₂ h₂₃)
    le_rfl
  exact hasGroupOfGroupoid_of_isConnectedGroupoid (d4_groupoid_connected K) ⟨d4Line K 1, h1⟩ e

end D4GroupS3

end Papers.arxiv_2511_05454
