module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v1), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.MDSLCDCodes

/-!
# Verification Helpers for MDS and AMDS $E_p$-LCD Tables

This module provides reusable verification and monomial-inequivalence lemmas for concrete
generator matrices lifts `epSpanMatrix (liftMatrix p G)` used in `MDSLCDTableE2` and
`MDSLCDTableE3`.

## Main declarations

- `verify_free_epLCD_mds_or_amds`: certifies left $E_p$-LCD property, minimum Hamming distance, and
  MDS/AMDS status from finite matrix determinant and weight checks.
- `verify_free_epLCD_top`: certifies $r I_n$ generates an MDS left $E_p$-LCD code of distance $1$.
- `verify_free_epLCD_hyperplane_amds`: certifies $(n-1) \times n$ hyperplane codes via orthogonal
  complement vector $h$.
- `not_isEpMonomialEquivalent_of_dim_ne`, `not_isEpMonomialEquivalent_of_dist_ne`,
  `not_isEpMonomialEquivalent_of_dist_ne_codes`,
  `not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS`,
  `not_isEpMonomialEquivalent_of_weightCount_ne`,
  `not_isEpMonomialEquivalent_of_hyperplane_zeros_ne`,
  `pairwise_not_isEpMonomialEquivalent_of_tags`: inequivalence criteria.

## Source correspondence

- Subsection 3.1 (`Classification_of_LCD_and_self-dual_codes.tex`,
  lines 530–890): helper criteria supporting Tables 5 and 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section TableVerificationHelpers

/-- Verify that the free lift of a full-rank $\mathbb{F}_p$-LCD generator matrix $G$ of minimum
distance $d$ is a left $E_p$-LCD code of minimum distance $d$ and satisfies MDS/AMDS when
$k + d = n + 1$ or $k + d = n$. -/
theorem verify_free_epLCD_mds_or_amds
    {p k n d : ℕ} [Fact p.Prime] [NeZero k]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hdet : (G * Gᵀ).det ≠ 0)
    (hmin : ∀ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 → d ≤ hammingNorm (Matrix.vecMul a G))
    (hex : ∃ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 ∧ hammingNorm (Matrix.vecMul a G) = d) :
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d ∧
    (k + d = n + 1 → IsEpMDS (epSpanMatrix (liftMatrix p G))) ∧
    (k + d = n → IsEpAMDS (epSpanMatrix (liftMatrix p G))) := by
  classical
  have ⟨hlin, hres_lcd⟩ :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix]
    exact ⟨hfree, hres_lcd⟩
  have hdim : Module.finrank (ZMod p) G.generatedBy = k := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
    rwa [Fintype.card_fin] at h
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank (ZMod p) (⊥ : LinearCode (ZMod p) (Fin n)) = k := hbot ▸ hdim
    simp only [finrank_bot] at h1
    exact NeZero.ne k h1.symm
  have hd_res : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod p)) = d := by
    apply le_antisymm
    · rcases hex with ⟨a, ha0, hawt⟩
      exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem G.generatedBy)
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) ha0).trans hawt.le
    · refine (Set.le_hammingMinDist_iff_hammingNorm (E := G.generatedBy.toAddSubgroup)
        (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := d)).mpr ?_
      intro u hu hu0
      rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
      exact hmin a hu0
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix]; exact hne_bot)
  have hd_C : Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d := by
    rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hd_res]
  refine ⟨hLCD, hd_C, ?_, ?_⟩
  · intro hmds_eq
    rw [hfree.isEpMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hmds_eq
  · intro hamds_eq
    rw [hfree.isEpAMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isAMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hamds_eq

/-- Verify that the free lift of the $n \times n$ identity matrix ($r I_n$) over $E_p$ ($n \ge 1$)
is an MDS left $E_p$-LCD code of minimum distance $1$. -/
theorem verify_free_epLCD_top
    {p n : ℕ} [Fact p.Prime] [NeZero n] :
    let G : Matrix (Fin n) (Fin n) (ZMod p) := 1
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 ∧
    IsEpMDS (epSpanMatrix (liftMatrix p G)) := by
  classical
  intro G
  have hgen : G.generatedBy = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Matrix.mem_generatedBy_iff.mpr ⟨x, by simp [G]⟩
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix, hgen]
    exact ⟨hfree, Submodule.isLCD_top⟩
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e0 : Fin n → ZMod p := Pi.single i0 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrFun h i0
    simp [e0] at this
  have he0_norm : hammingNorm e0 = 1 := by
    have hflt : (Finset.univ.filter fun j : Fin n ↦ e0 j ≠ 0) = {i0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      by_cases hj : j = i0
      · subst hj; simp
      · simp [hj]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hd_top :
      Set.hammingMinDist ((⊤ : LinearCode (ZMod p) (Fin n)) : Set (Fin n → ZMod p)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) trivial he0_ne).trans
        he0_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, trivial, e0, trivial, he0_ne.symm⟩
  have htop_ne : (⊤ : LinearCode (ZMod p) (Fin n)) ≠ ⊥ := by
    intro hbot
    have : e0 ∈ (⊥ : LinearCode (ZMod p) (Fin n)) := hbot ▸ trivial
    rw [Submodule.mem_bot] at this
    exact he0_ne this
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix, hgen]; exact htop_ne)
  refine ⟨hLCD, ?_, ?_⟩
  · rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hgen, hd_top]
  · rw [hfree.isEpMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, hgen]
    exact TauCeti.isMDS_top

/-- Verify that a $(n-1) \times n$ matrix $G$ orthogonal to a non-isotropic vector $h$ with at
least one zero entry generates an AMDS left $E_p$-LCD code of minimum distance $1$, and count
the weight-$1$ vectors in `G.generatedBy`. -/
theorem verify_free_epLCD_hyperplane_amds
    {p k n : ℕ} [Fact p.Prime]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (h : Fin n → ZMod p)
    (hkn : k + 1 = n)
    (hdet : (G * Gᵀ).det ≠ 0)
    (horth : ∀ i : Fin k, ∑ j : Fin n, G i j * h j = 0)
    (hh : ∑ j : Fin n, h j * h j ≠ 0)
    (hzero : ∃ j : Fin n, h j = 0) :
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 ∧
    IsEpAMDS (epSpanMatrix (liftMatrix p G)) ∧
    (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G) = 1).card =
      (Finset.univ.filter fun j : Fin n ↦ h j = 0).card * (p - 1) := by
  classical
  have ⟨hlin, hres_lcd⟩ :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix]
    exact ⟨hfree, hres_lcd⟩
  have hdim : Module.finrank (ZMod p) G.generatedBy = k := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
    rwa [Fintype.card_fin] at h
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ ∑ j : Fin n, x j * h j
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hle_ker : G.generatedBy ≤ LinearMap.ker φ := by
    intro x hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ j : Fin n, (∑ i : Fin k, a i * G i j) * h j = 0
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, horth]
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = k := by
    have hsurj : Function.Surjective φ := by
      intro c
      refine ⟨(c * (φ h)⁻¹) • h, ?_⟩
      have hφh : φ h ≠ 0 := by simpa [φ] using hh
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφh, mul_one]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  have hgen_eq_ker : G.generatedBy = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle_ker (hdim.trans hker_dim.symm)
  rcases hzero with ⟨j0, hj0⟩
  let e0 : Fin n → ZMod p := Pi.single j0 (1 : ZMod p)
  have he0_mem : e0 ∈ G.generatedBy := by
    rw [hgen_eq_ker, LinearMap.mem_ker]
    change ∑ j : Fin n, (Pi.single j0 (1 : ZMod p) : Fin n → ZMod p) j * h j = 0
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j0))
  have he0_ne : e0 ≠ 0 := by
    intro h0; have := congrFun h0 j0; simp [e0] at this
  have he0_norm : hammingNorm e0 = 1 := by
    have hflt : (Finset.univ.filter fun j : Fin n ↦ e0 j ≠ 0) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      by_cases hj : j = j0
      · subst hj; simp
      · simp [hj]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mem_bot] at he0_mem; exact he0_ne he0_mem
  have hd_res : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod p)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) he0_mem he0_ne).trans
        he0_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, Submodule.zero_mem _, e0, he0_mem, he0_ne.symm⟩
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix]; exact hne_bot)
  have hd_C : Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 := by
    rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hd_res]
  have hamds : IsEpAMDS (epSpanMatrix (liftMatrix p G)) := by
    rw [hfree.isEpAMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isAMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hkn
  have hinj : Function.Injective (fun a : Fin k → ZMod p ↦ Matrix.vecMul a G) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (a - b) hsum i)
  let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ h j = 0
  let NZ : Finset (ZMod p) := Finset.univ.filter fun c : ZMod p ↦ c ≠ 0
  have hnz_card : NZ.card = p - 1 := by
    have heq : NZ = Finset.univ.erase (0 : ZMod p) := by
      ext c; simp [NZ, Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hex_single : ∀ p0 : Fin n × ZMod p, p0 ∈ Z ×ˢ NZ →
      ∃ a : Fin k → ZMod p, Matrix.vecMul a G = (Pi.single p0.1 p0.2 : Fin n → ZMod p) := by
    rintro ⟨j, c⟩ hjc
    simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hjc
    have hmem : (Pi.single j c : Fin n → ZMod p) ∈ G.generatedBy := by
      rw [hgen_eq_ker, LinearMap.mem_ker]
      change ∑ col : Fin n, (Pi.single j c : Fin n → ZMod p) col * h col = 0
      rw [Finset.sum_eq_single j]
      · simp [hjc.1]
      · intro col _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    exact Matrix.mem_generatedBy_iff.mp hmem
  choose g hg using fun p0 : {p0 // p0 ∈ Z ×ˢ NZ} ↦ hex_single p0.1 p0.2
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨j₁, c₁⟩, h1⟩ ⟨⟨j₂, c₂⟩, h2⟩ h12
    have heq1 : (Pi.single j₁ c₁ : Fin n → ZMod p) = Pi.single j₂ c₂ := by
      rw [← hg ⟨⟨j₁, c₁⟩, h1⟩, ← hg ⟨⟨j₂, c₂⟩, h2⟩, h12]
    simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hj : j₁ = j₂ := by
      by_contra hne
      have := congrFun heq1 j₁
      simp [Pi.single_eq_of_ne hne, h1.2] at this
    subst hj
    have hc : c₁ = c₂ := by simpa using congrFun heq1 j₁
    subst hc
    rfl
  have hbij :
      (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G) = 1).card =
      (Z ×ˢ NZ).card := by
    symm
    refine Finset.card_bij (fun p0 hp0 ↦ g ⟨p0, hp0⟩) ?_ ?_ ?_
    · intro p0 hp0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hg ⟨p0, hp0⟩]
      simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
      have hflt : (Finset.univ.filter fun col : Fin n ↦
          (Pi.single p0.1 p0.2 : Fin n → ZMod p) col ≠ 0) = {p0.1} := by
        ext col
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hcol : col = p0.1
        · subst hcol; simp [hp0.2]
        · simp [hcol]
      rw [hammingNorm, hflt, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂ h12
      exact congrArg Subtype.val (hg_inj h12)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ha
      have hj_mem : j ∈ Finset.univ.filter fun col : Fin n ↦ Matrix.vecMul a G col ≠ 0 := by
        rw [hj]; exact Finset.mem_singleton_self j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
      have hsingle : Matrix.vecMul a G = (Pi.single j (Matrix.vecMul a G j) : Fin n → ZMod p) := by
        funext col
        by_cases hcol : col = j
        · subst hcol; simp
        · rw [Pi.single_eq_of_ne hcol]
          by_contra hnz
          have hmem' : col ∈ Finset.univ.filter fun col : Fin n ↦ Matrix.vecMul a G col ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
          rw [hj, Finset.mem_singleton] at hmem'
          exact hcol hmem'
      have hker_a : φ (Matrix.vecMul a G) = 0 := by
        rw [← LinearMap.mem_ker, ← hgen_eq_ker]
        exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
      have hhj0 : h j = 0 := by
        have hsum0 : ∑ col : Fin n,
            (Pi.single j (Matrix.vecMul a G j) : Fin n → ZMod p) col * h col = 0 := by
          rw [← hsingle]; exact hker_a
        rw [Finset.sum_eq_single j] at hsum0
        · simp only [Pi.single_eq_same, mul_eq_zero] at hsum0
          exact hsum0.resolve_left hj_mem
        · intro col _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      have hp0_mem : (j, Matrix.vecMul a G j) ∈ Z ×ˢ NZ := by
        simp [Z, NZ, hhj0, hj_mem]
      refine ⟨(j, Matrix.vecMul a G j), hp0_mem, hinj ?_⟩
      exact (hg ⟨(j, Matrix.vecMul a G j), hp0_mem⟩).trans hsingle.symm
  refine ⟨hLCD, hd_C, hamds, ?_⟩
  rw [hbij, Finset.card_product, hnz_card]

private lemma hammingNorm_monomialEquiv {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (u : ι → Fˣ) (e : ι ≃ ι) (x : ι → F) :
    hammingNorm (TauCeti.monomialEquiv u e x) = hammingNorm x := by
  classical
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      TauCeti.monomialEquiv_apply] at hj ⊢
    intro hx0
    exact hj (by simp [hx0])
  · intro j₁ _ j₂ _ h
    exact e.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
    refine ⟨e i, ?_, Equiv.symm_apply_apply e i⟩
    simp only [TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply, mul_eq_zero,
      Units.ne_zero, false_or]
    exact hi

private lemma weightCount_le_of_isMonomialEquivalent
    {p k n w : ℕ} [Fact p.Prime]
    {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p)}
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy) :
    (Finset.univ.filter fun a : Fin k → ZMod p ↦
      hammingNorm (Matrix.vecMul a G₁) = w).card ≤
    (Finset.univ.filter fun b : Fin k → ZMod p ↦
      hammingNorm (Matrix.vecMul b G₂) = w).card := by
  classical
  have hlin₁ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₁).mp hdet₁ |>.1
  have hlin₂ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₂).mp hdet₂ |>.1
  have hinj₁ : Function.Injective (fun a : Fin k → ZMod p ↦ Matrix.vecMul a G₁) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G₁.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin₁ (a - b) hsum i)
  have hinj₂ : Function.Injective (fun b : Fin k → ZMod p ↦ Matrix.vecMul b G₂) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G₂.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin₂ (a - b) hsum i)
  rcases TauCeti.isMonomialEquivalent_iff.mp hmeq with ⟨u, e, hmap⟩
  have hex_b : ∀ a : Fin k → ZMod p,
      ∃ b : Fin k → ZMod p,
        Matrix.vecMul b G₂ = TauCeti.monomialEquiv u e (Matrix.vecMul a G₁) := by
    intro a
    have hmem : TauCeti.monomialEquiv u e (Matrix.vecMul a G₁) ∈ G₂.generatedBy := by
      rw [← hmap]
      exact Submodule.mem_map.mpr
        ⟨Matrix.vecMul a G₁, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, rfl⟩
    exact Matrix.mem_generatedBy_iff.mp hmem
  choose f hf using hex_b
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h12
    have heq1 : Matrix.vecMul (f a₁) G₂ = Matrix.vecMul (f a₂) G₂ :=
      congrArg (Matrix.vecMul · G₂) h12
    rw [hf a₁, hf a₂] at heq1
    exact hinj₁ ((TauCeti.monomialEquiv u e).injective heq1)
  have hf_img : Finset.image f
      (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G₁) = w) ⊆
      Finset.univ.filter fun b : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul b G₂) = w := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hf a, hammingNorm_monomialEquiv, ha]
  calc (Finset.univ.filter fun a : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul a G₁) = w).card
      = (Finset.image f
          (Finset.univ.filter fun a : Fin k → ZMod p ↦
            hammingNorm (Matrix.vecMul a G₁) = w)).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter fun b : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul b G₂) = w).card :=
        Finset.card_le_card hf_img

/-- Two full-rank generator matrices of different row counts generate monomial inequivalent free
$E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_dim_ne
    {p k₁ k₂ n : ℕ} [Fact p.Prime]
    (G₁ : Matrix (Fin k₁) (Fin n) (ZMod p)) (G₂ : Matrix (Fin k₂) (Fin n) (ZMod p))
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0) (hk : k₁ ≠ k₂) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  have hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
    simpa [resCode_epSpanMatrix_liftMatrix] using
      (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix G₁)
        (isFreeEpCode_epSpanMatrix_liftMatrix G₂)).mp heq
  have hlin₁ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₁).mp hdet₁ |>.1
  have hlin₂ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₂).mp hdet₂ |>.1
  have hdim₁ : Module.finrank (ZMod p) G₁.generatedBy = k₁ := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₁) hlin₁).symm
    rwa [Fintype.card_fin] at h
  have hdim₂ : Module.finrank (ZMod p) G₂.generatedBy = k₂ := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₂) hlin₂).symm
    rwa [Fintype.card_fin] at h
  exact hk (hdim₁.symm.trans (hmeq.finrank_eq.trans hdim₂))

/-- Two codes of different Hamming minimum distances are not monomial equivalent over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_dist_ne
    {p k₁ k₂ n d₁ d₂ : ℕ} [Fact p.Prime]
    (G₁ : Matrix (Fin k₁) (Fin n) (ZMod p)) (G₂ : Matrix (Fin k₂) (Fin n) (ZMod p))
    (hd₁ : Set.hammingMinDist (epSpanMatrix (liftMatrix p G₁) : Set (Fin n → Ep p)) = d₁)
    (hd₂ : Set.hammingMinDist (epSpanMatrix (liftMatrix p G₂) : Set (Fin n → Ep p)) = d₂)
    (hd : d₁ ≠ d₂) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  exact hd (hd₁.symm.trans (heq.hammingMinDist_eq.trans hd₂))

/-- Two full-rank generator matrices whose residue codes have different numbers of vectors of
Hamming weight $w$ generate monomial inequivalent free $E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_weightCount_ne
    {p k n w : ℕ} [Fact p.Prime]
    (G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p))
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (hcnt : (Finset.univ.filter fun a : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul a G₁) = w).card ≠
      (Finset.univ.filter fun b : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul b G₂) = w).card) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  have hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
    simpa [resCode_epSpanMatrix_liftMatrix] using
      (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix G₁)
        (isFreeEpCode_epSpanMatrix_liftMatrix G₂)).mp heq
  exact hcnt (le_antisymm
    (weightCount_le_of_isMonomialEquivalent hdet₁ hdet₂ hmeq)
    (weightCount_le_of_isMonomialEquivalent hdet₂ hdet₁ hmeq.symm))

/-- Two $(n-1) \times n$ hyperplane $\mathbb{F}_p$-LCD generator matrices orthogonal to
non-isotropic vectors $h_1, h_2$ with different numbers of zero coordinates generate monomial
inequivalent free $E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    {p k n : ℕ} [Fact p.Prime]
    (G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p))
    (h₁ h₂ : Fin n → ZMod p)
    (hkn : k + 1 = n)
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (horth₁ : ∀ i : Fin k, ∑ j : Fin n, G₁ i j * h₁ j = 0)
    (horth₂ : ∀ i : Fin k, ∑ j : Fin n, G₂ i j * h₂ j = 0)
    (hh₁ : ∑ j : Fin n, h₁ j * h₁ j ≠ 0)
    (hh₂ : ∑ j : Fin n, h₂ j * h₂ j ≠ 0)
    (hzero₁ : ∃ j : Fin n, h₁ j = 0)
    (hzero₂ : ∃ j : Fin n, h₂ j = 0)
    (hcard : (Finset.univ.filter fun j : Fin n ↦ h₁ j = 0).card ≠
      (Finset.univ.filter fun j : Fin n ↦ h₂ j = 0).card) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  have h1 := (verify_free_epLCD_hyperplane_amds G₁ h₁ hkn hdet₁ horth₁ hh₁ hzero₁).2.2.2
  have h2 := (verify_free_epLCD_hyperplane_amds G₂ h₂ hkn hdet₂ horth₂ hh₂ hzero₂).2.2.2
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  refine not_isEpMonomialEquivalent_of_weightCount_ne G₁ G₂ hdet₁ hdet₂ (w := 1) ?_
  rw [h1, h2]
  intro heq
  exact hcard (Nat.eq_of_mul_eq_mul_right hp heq)

/-- Two $E_p$-linear codes of different minimum Hamming distances are not monomial equivalent
over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_dist_ne_codes
    {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C₁ : EpCode p ι} {C₂ : EpCode p κ} {d₁ d₂ : ℕ}
    (hd₁ : Set.hammingMinDist (C₁ : Set (ι → Ep p)) = d₁)
    (hd₂ : Set.hammingMinDist (C₂ : Set (κ → Ep p)) = d₂)
    (hd : d₁ ≠ d₂) :
    ¬ IsEpMonomialEquivalent C₁ C₂ := by
  intro heq
  exact hd (hd₁.symm.trans (heq.hammingMinDist_eq.trans hd₂))

/-- An MDS code and an AMDS code of the same length and minimum Hamming distance over $E_p$ are
not monomial equivalent over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
    {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {C₁ C₂ : EpCode p ι}
    (hd : Set.hammingMinDist (C₁ : Set (ι → Ep p)) =
      Set.hammingMinDist (C₂ : Set (ι → Ep p)))
    (hmds : IsEpMDS C₁) (hamds : IsEpAMDS C₂) :
    ¬ IsEpMonomialEquivalent C₁ C₂ := by
  intro heq
  have hcard : Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C₁ : Set (ι → Ep p)) + 1) =
      Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C₂ : Set (ι → Ep p))) :=
    ((isEpMDS_iff C₁).mp hmds).2.symm.trans (heq.card_eq.trans ((isEpAMDS_iff C₂).mp hamds).2)
  have hgt1 : 1 < Fintype.card (Ep p) := by
    rw [Ep.card_eq]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    nlinarith
  have hexp := (Nat.pow_right_inj hgt1).mp hcard
  omega

/-- Certify pairwise monomial inequivalence across an indexed family of $E_p$-codes of length $n$
using their minimum-distance and MDS/AMDS tags, checking only the explicitly listed same-tag pairs
`(i, j)` with `i < j`. -/
theorem pairwise_not_isEpMonomialEquivalent_of_tags
    {p m n : ℕ} [Fact p.Prime]
    (codes : Fin m → EpCode p (Fin n))
    (dist : Fin m → ℕ)
    (isMDS : Fin m → Bool)
    (hdist : ∀ i : Fin m, Set.hammingMinDist (codes i : Set (Fin n → Ep p)) = dist i)
    (hclass : ∀ i : Fin m, if isMDS i then IsEpMDS (codes i) else IsEpAMDS (codes i))
    (sameTagPairs : List (Fin m × Fin m))
    (hcov : ∀ i j : Fin m, i.1 < j.1 → dist i = dist j → isMDS i = isMDS j →
      (i, j) ∈ sameTagPairs)
    (hsame : ∀ pq ∈ sameTagPairs, ¬ IsEpMonomialEquivalent (codes pq.1) (codes pq.2)) :
    ∀ i j : Fin m, i ≠ j → ¬ IsEpMonomialEquivalent (codes i) (codes j) := by
  intro i j hij
  by_cases hdeq : dist i = dist j
  · by_cases hmeq : isMDS i = isMDS j
    · rcases lt_trichotomy i.1 j.1 with hlt | heqv | hgt
      · exact hsame (i, j) (hcov i j hlt hdeq hmeq)
      · exact absurd (Fin.ext heqv) hij
      · have hne := hsame (j, i) (hcov j i hgt hdeq.symm hmeq.symm)
        exact fun heq ↦ hne heq.symm
    · cases h1 : isMDS i <;> cases h2 : isMDS j
      · exact absurd (h1.trans h2.symm) hmeq
      · have hA : IsEpAMDS (codes i) := by simpa [h1] using hclass i
        have hM : IsEpMDS (codes j) := by simpa [h2] using hclass j
        have hne := not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
          ((hdist j).trans ((hdeq.symm).trans (hdist i).symm)) hM hA
        exact fun heq ↦ hne heq.symm
      · have hM : IsEpMDS (codes i) := by simpa [h1] using hclass i
        have hA : IsEpAMDS (codes j) := by simpa [h2] using hclass j
        exact not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
          ((hdist i).trans (hdeq.trans (hdist j).symm)) hM hA
      · exact absurd (h1.trans h2.symm) hmeq
  · exact not_isEpMonomialEquivalent_of_dist_ne_codes (hdist i) (hdist j) hdeq

end TableVerificationHelpers

end EpCode

end Papers.arxiv_2501_03016
